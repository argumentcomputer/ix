import IxCCAiur.Compression.CompressWrapCoreSpec
import IxCCAiur.Compression.WireBridge.Batch
import CryptixProofs.CertiFRI.P3.GoldilocksExt3

/-! # The mirror's field arithmetic in CertiFRI's field model (`WireBridge.ExtModel`)

The mirror computes in `ExtGl`, triples of natural numbers read modulo `p = 2^64 - 2^32 + 1`
through `glAdd`, `glSub`, `glMul`, `glInv`; CertiFRI computes in `GoldilocksExt3`, which its
proofs package maps onto the field `Fp3Model = GF(p)[X] / (X^3 - X - 1)` by `toModel`.

`toF3` maps an `ExtGl` onto `Fp3Model` by casting each coordinate into `ZMod p`. It sends every
operation of the mirror to the field operation (`toF3_extAdd`, `toF3_extMul`,
`toF3_extInvDirect`, ...), and an `ExtGl` related to a `GoldilocksExt3` by `ExtRel` to that
element's model (`toF3_of_extRel`). Equalities between the mirror's values and CertiFRI's are
then equalities in a field, where they follow by ring arithmetic.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Cryptix.CertiFRI Cryptix.CertiFRI.P3

/-- The prime field `ZMod p` of the Goldilocks prime. -/
abbrev ZP : Type := ZMod Goldilocks.order

theorem glPrime_eq_order : glPrime = Goldilocks.order := rfl

/-- An `ExtGl` in the field model: each coordinate modulo `p`. -/
def toF3 (x : ExtGl) : Fp3Model := ⟨(x.c0 : ZP), (x.c1 : ZP), (x.c2 : ZP)⟩

@[simp] theorem toF3_c0 (x : ExtGl) : (toF3 x).c0 = (x.c0 : ZP) := rfl
@[simp] theorem toF3_c1 (x : ExtGl) : (toF3 x).c1 = (x.c1 : ZP) := rfl
@[simp] theorem toF3_c2 (x : ExtGl) : (toF3 x).c2 = (x.c2 : ZP) := rfl

/-! ## The base field -/

theorem cast_mod (n : Nat) : (((n % glPrime : Nat)) : ZP) = (n : ZP) := by
  rw [glPrime_eq_order, ZMod.natCast_mod]

theorem cast_glAdd (a b : Nat) : ((glAdd a b : Nat) : ZP) = (a : ZP) + (b : ZP) := by
  unfold glAdd; rw [cast_mod, Nat.cast_add]

theorem cast_glMul (a b : Nat) : ((glMul a b : Nat) : ZP) = (a : ZP) * (b : ZP) := by
  unfold glMul; rw [cast_mod, Nat.cast_mul]

theorem cast_glSub (a b : Nat) : ((glSub a b : Nat) : ZP) = (a : ZP) - (b : ZP) := by
  unfold glSub
  rw [cast_mod]
  have hlt : b % glPrime < glPrime := Nat.mod_lt b (by decide)
  have hadd : (a + glPrime - b % glPrime) + b % glPrime = a + glPrime := by omega
  have hcast := congrArg (Nat.cast : Nat → ZP) hadd
  simp only [Nat.cast_add, glPrime_eq_order, ZMod.natCast_self, add_zero, ZMod.natCast_mod]
    at hcast
  exact eq_sub_of_add_eq hcast

theorem cast_glNeg (a : Nat) : ((glNeg a : Nat) : ZP) = -(a : ZP) := by
  unfold glNeg
  split
  · rename_i h
    have h0 : a % glPrime = 0 := by simpa using h
    have : (a : ZP) = 0 := by rw [← cast_mod, h0, Nat.cast_zero]
    rw [this, neg_zero, Nat.cast_zero]
  · have hlt : a % glPrime < glPrime := Nat.mod_lt a (by decide)
    rw [Nat.cast_sub hlt.le, ← cast_mod a, glPrime_eq_order, ZMod.natCast_self, zero_sub]

theorem cast_eq_iff (a b : Nat) : (a : ZP) = (b : ZP) ↔ a % glPrime = b % glPrime := by
  rw [glPrime_eq_order]; exact ZMod.natCast_eq_natCast_iff' a b Goldilocks.order

theorem cast_zero_iff (a : Nat) : (a : ZP) = 0 ↔ a % glPrime = 0 := by
  have h := cast_eq_iff a 0
  rw [Nat.cast_zero, Nat.zero_mod] at h
  exact h

/-! ### The extended Euclidean inverse -/

private theorem mul_mod_right_p (p a b : Nat) : (a * (b % p)) % p = (a * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem two_mul_mod_lt_nat (r0 r1 : Nat) (hr1 : 0 < r1) (hle : r1 ≤ r0) :
    2 * (r0 % r1) < r0 := by
  have hdm : r1 * (r0 / r1) + r0 % r1 = r0 := Nat.div_add_mod r0 r1
  have hmod : r0 % r1 < r1 := Nat.mod_lt r0 hr1
  have hq : 1 ≤ r0 / r1 := Nat.div_pos hle hr1
  by_cases hq1 : r0 / r1 = 1
  · rw [hq1, Nat.mul_one] at hdm; omega
  · have hq2 : 2 ≤ r0 / r1 := by omega
    have hmul : r1 * 2 ≤ r1 * (r0 / r1) := Nat.mul_le_mul_left r1 hq2
    omega

private theorem add_mod_right_cancel_p (p x y z : Nat) (hp : 0 < p)
    (hx : x < p) (hy : y < p)
    (h : (x + z) % p = (y + z) % p) : x = y := by
  have hz : z % p < p := Nat.mod_lt z hp
  have hx' : (x + z) % p = (x + z % p) % p := by
    rw [Nat.add_mod x z p, Nat.mod_eq_of_lt hx]
  have hy' : (y + z) % p = (y + z % p) % p := by
    rw [Nat.add_mod y z p, Nat.mod_eq_of_lt hy]
  rw [hx', hy'] at h
  generalize z % p = z' at hz h
  by_cases h1 : x + z' < p
  · rw [Nat.mod_eq_of_lt h1] at h
    by_cases h2 : y + z' < p
    · rw [Nat.mod_eq_of_lt h2] at h; omega
    · have hsub : (y + z') % p = y + z' - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h; omega
  · have hsub1 : (x + z') % p = x + z' - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub1] at h
    by_cases h2 : y + z' < p
    · rw [Nat.mod_eq_of_lt h2] at h; omega
    · have hsub2 : (y + z') % p = y + z' - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub2] at h; omega

private theorem gl_bezout_step (p a r0 r1 t0 t1 : Nat) (hp : 0 < p)
    (ht0 : (a * t0) % p = r0 % p)
    (ht1 : (a * t1) % p = r1 % p) :
    let q := r0 / r1
    let r2 := r0 % r1
    let qt1 := (q * t1) % p
    let t2 := (t0 + p - qt1) % p
    t2 < p ∧ (a * t2) % p = r2 % p := by
  intro q r2 qt1 t2
  have hqt1Lt : qt1 < p := Nat.mod_lt (q * t1) hp
  have ht2Lt : t2 < p := Nat.mod_lt (t0 + p - qt1) hp
  refine ⟨ht2Lt, ?_⟩
  have hsumMod : (t2 + qt1) % p = t0 % p := by
    have h1 : (t2 + qt1) % p = ((t0 + p - qt1) + qt1) % p := by
      rw [Nat.add_mod, show t2 % p = (t0 + p - qt1) % p from Nat.mod_mod _ _,
        ← Nat.add_mod]
    have h2 : (t0 + p - qt1) + qt1 = t0 + p := by omega
    rw [h1, h2, Nat.add_mod_right]
  have hmulSum : (a * t2 + a * qt1) % p = r0 % p := by
    rw [← Nat.mul_add, Nat.mul_mod, hsumMod, ← Nat.mul_mod, ht0]
  have haqt1 : (a * qt1) % p = (q * r1) % p := by
    calc
      (a * qt1) % p = (a * ((q * t1) % p)) % p := rfl
      _ = (a * (q * t1)) % p := mul_mod_right_p p a (q * t1)
      _ = (q * (a * t1)) % p := by rw [Nat.mul_left_comm]
      _ = (q * ((a * t1) % p)) % p := (mul_mod_right_p p q (a * t1)).symm
      _ = (q * (r1 % p)) % p := by rw [ht1]
      _ = (q * r1) % p := mul_mod_right_p p q r1
  have hr0Eq : r2 + q * r1 = r0 := by
    have hdm : r1 * q + r2 = r0 := Nat.div_add_mod r0 r1
    rw [Nat.mul_comm r1 q, Nat.add_comm] at hdm; exact hdm
  have hEq : ((a * t2) % p + (q * r1) % p) % p =
      (r2 % p + (q * r1) % p) % p := by
    calc
      ((a * t2) % p + (q * r1) % p) % p
        = ((a * t2) % p + (a * qt1) % p) % p := by rw [haqt1]
      _ = (a * t2 + a * qt1) % p := by rw [← Nat.add_mod]
      _ = r0 % p := hmulSum
      _ = (r2 + q * r1) % p := by rw [hr0Eq]
      _ = (r2 % p + (q * r1) % p) % p := Nat.add_mod r2 (q * r1) p
  exact add_mod_right_cancel_p p ((a * t2) % p) (r2 % p) ((q * r1) % p) hp
    (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hEq

private theorem gcd_step_nat (r0 r1 : Nat) : Nat.gcd r1 (r0 % r1) = Nat.gcd r0 r1 := by
  rw [Nat.gcd_comm r1 (r0 % r1), ← Nat.gcd_rec r1 r0, Nat.gcd_comm]

private theorem glEgcdStep_spec (p a : Nat) (hp : 2 ≤ p) :
    ∀ (k fuel r0 r1 t0 t1 : Nat),
      2 * k + 1 ≤ fuel →
      r0 < pow2Nat k →
      r1 ≤ r0 →
      t0 < p →
      t1 < p →
      (a * t0) % p = r0 % p →
      (a * t1) % p = r1 % p →
      Nat.gcd r0 r1 = 1 →
      let out := glEgcdStep p fuel r0 r1 t0 t1
      out < p ∧ (a * out) % p = 1 := by
  intro k
  induction k with
  | zero =>
    intro fuel r0 r1 t0 t1 _ hr0 hle _ _ _ _ hgcd
    have hr0z : r0 = 0 := by have : pow2Nat 0 = 1 := rfl; omega
    have hr1z : r1 = 0 := by omega
    subst hr0z; subst hr1z; simp at hgcd
  | succ k ih =>
    intro fuel r0 r1 t0 t1 hfuel hr0 hle ht0Lt ht1Lt ht0 ht1 hgcd
    have hpPos : 0 < p := by omega
    obtain ⟨fuel1, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    cases r1 with
    | zero =>
      have hr0One : r0 = 1 := by simpa using hgcd
      subst hr0One
      change t0 < p ∧ (a * t0) % p = 1
      exact ⟨ht0Lt, by simpa [Nat.mod_eq_of_lt (show 1 < p by omega)] using ht0⟩
    | succ r1' =>
      let d := r1' + 1
      have hdPos : 0 < d := Nat.succ_pos r1'
      have hbz1 := gl_bezout_step p a r0 d t0 t1 hpPos ht0 ht1
      let q1 := r0 / d
      let r2 := r0 % d
      let t2 := (t0 + p - (q1 * t1) % p) % p
      have ht2Lt : t2 < p := hbz1.1
      have ht2Eq : (a * t2) % p = r2 % p := hbz1.2
      have hgcd1 : Nat.gcd d r2 = 1 := by rw [gcd_step_nat r0 d]; exact hgcd
      have h2r2 : 2 * r2 < r0 := two_mul_mod_lt_nat r0 d hdPos hle
      have hr2Pow : r2 < pow2Nat k := by
        have : pow2Nat (k + 1) = 2 * pow2Nat k := rfl; omega
      obtain ⟨fuel2, rfl⟩ : ∃ m, fuel1 = m + 1 := ⟨fuel1 - 1, by omega⟩
      have hstep1 : glEgcdStep p (fuel2 + 1 + 1) r0 d t0 t1 =
          glEgcdStep p (fuel2 + 1) d r2 t1 t2 := rfl
      show let out := glEgcdStep p (fuel2 + 1 + 1) r0 d t0 t1; out < p ∧ (a * out) % p = 1
      rw [hstep1]
      cases hr2Case : r2 with
      | zero =>
        rw [hr2Case] at hgcd1
        have hdOne : d = 1 := by simpa using hgcd1
        have ht1d : (a * t1) % p = d % p := ht1
        rw [hdOne] at ht1d ⊢
        change t1 < p ∧ (a * t1) % p = 1
        exact ⟨ht1Lt, by simpa [Nat.mod_eq_of_lt (show 1 < p by omega)] using ht1d⟩
      | succ r2' =>
        have hr2Pos : 0 < r2 := by omega
        have hbz2 := gl_bezout_step p a d r2 t1 t2 hpPos ht1 ht2Eq
        let q2 := d / r2
        let r3 := d % r2
        let t3 := (t1 + p - (q2 * t2) % p) % p
        have hstep2 : glEgcdStep p (fuel2 + 1) d (r2' + 1) t1 t2 =
            glEgcdStep p fuel2 r2 r3 t2 t3 := by
          change glEgcdStep p fuel2 (r2' + 1) (d % (r2' + 1)) t2
            ((t1 + p - (d / (r2' + 1) * t2) % p) % p) =
            glEgcdStep p fuel2 r2 (d % r2) t2 ((t1 + p - (d / r2 * t2) % p) % p)
          rw [hr2Case]
        rw [hstep2]
        have hgcd2 : Nat.gcd r2 r3 = 1 := by rw [gcd_step_nat d r2]; exact hgcd1
        have hr3Le : r3 ≤ r2 := Nat.le_of_lt (Nat.mod_lt d hr2Pos)
        exact ih fuel2 r2 r3 t2 t3 (by omega) hr2Pow hr3Le ht2Lt hbz2.1 ht2Eq hbz2.2 hgcd2

theorem cast_glInv (a : Nat) : ((glInv a : Nat) : ZP) = (a : ZP)⁻¹ := by
  by_cases h0 : a % glPrime = 0
  · have hz : (a : ZP) = 0 := (cast_zero_iff a).mpr h0
    unfold glInv
    rw [ite_eq_left (show (a % glPrime == 0) = true by simpa using h0), hz, inv_zero, Nat.cast_zero]
  · have hcop : Nat.gcd glPrime (a % glPrime) = 1 := by
      have hp : Nat.Prime glPrime := goldilocks_prime
      rcases Nat.coprime_or_dvd_of_prime hp (a % glPrime) with h | h
      · exact h
      · exact absurd (Nat.eq_zero_of_dvd_of_lt h (Nat.mod_lt a (by decide))) h0
    have hspec := glEgcdStep_spec glPrime a (by decide) 65 131 glPrime (a % glPrime) 0 1
      (by decide) (by decide) (Nat.le_of_lt (Nat.mod_lt a (by decide)))
      (by decide) (by decide) (by simp) (by simp) hcop
    unfold glInv
    rw [ite_eq_right (show ¬ (a % glPrime == 0) = true by simpa using h0)]
    have hmul : (a : ZP) * ((glEgcdStep glPrime 131 glPrime (a % glPrime) 0 1 : Nat) : ZP) = 1 := by
      rw [← Nat.cast_mul, ← cast_mod, hspec.2, Nat.cast_one]
    exact (eq_inv_of_mul_eq_one_right hmul)

/-! ## The extension field -/

theorem toF3_ext {x y : ExtGl} (h0 : (x.c0 : ZP) = y.c0) (h1 : (x.c1 : ZP) = y.c1)
    (h2 : (x.c2 : ZP) = y.c2) : toF3 x = toF3 y := by
  simp only [toF3, h0, h1, h2]

theorem toF3_extAdd (a b : ExtGl) : toF3 (extAdd a b) = toF3 a + toF3 b := by
  ext <;> simp [extAdd, cast_glAdd]

theorem toF3_extSub (a b : ExtGl) : toF3 (extSub a b) = toF3 a - toF3 b := by
  ext <;> simp [extSub, cast_glSub]

theorem toF3_extNeg (a : ExtGl) : toF3 (extNeg a) = -toF3 a := by
  ext <;> simp [extNeg, cast_glNeg]

theorem toF3_extMul (a b : ExtGl) : toF3 (extMul a b) = toF3 a * toF3 b := by
  ext <;> simp only [extMul, toF3_c0, toF3_c1, toF3_c2, cast_glAdd, cast_glSub, cast_glMul,
    Fp3Model.mul_c0, Fp3Model.mul_c1, Fp3Model.mul_c2] <;> ring

theorem toF3_extSquare (a : ExtGl) : toF3 (extSquare a) = toF3 a * toF3 a :=
  toF3_extMul a a

theorem toF3_extOfBase (x : Nat) : toF3 (extOfBase x) = Fp3Model.embed (x : ZP) := by
  ext <;> simp [extOfBase]

theorem toF3_extScale (a : ExtGl) (k : Nat) :
    toF3 (extScale a k) = Fp3Model.embed (k : ZP) * toF3 a := by
  ext <;> simp [extScale, cast_glMul] <;> ring

theorem toF3_extZero : toF3 extZero = 0 := by ext <;> simp [extZero]

theorem toF3_extOne : toF3 extOne = 1 := by ext <;> simp [extOne]

theorem toF3_eq_zero_iff (a : ExtGl) : toF3 a = 0 ↔ extIsZero a = 1 := by
  rw [CompressWrapSpec.extIsZero_eq_one_iff, ← cast_zero_iff, ← cast_zero_iff, ← cast_zero_iff]
  constructor
  · intro h; exact ⟨congrArg Fp3Model.c0 h, congrArg Fp3Model.c1 h, congrArg Fp3Model.c2 h⟩
  · rintro ⟨h0, h1, h2⟩; ext <;> simp [h0, h1, h2]

theorem toF3_eq_iff (a b : ExtGl) : toF3 a = toF3 b ↔ extEq a b = 1 := by
  rw [CompressWrapSpec.extEq_eq_one_iff, ← cast_eq_iff, ← cast_eq_iff, ← cast_eq_iff]
  constructor
  · intro h; exact ⟨congrArg Fp3Model.c0 h, congrArg Fp3Model.c1 h, congrArg Fp3Model.c2 h⟩
  · rintro ⟨h0, h1, h2⟩; exact toF3_ext h0 h1 h2

theorem extIsZero_zero_or_one (a : ExtGl) : extIsZero a = 0 ∨ extIsZero a = 1 := by
  unfold extIsZero glIsZero
  by_cases h0 : a.c0 % glPrime = 0 <;> by_cases h1 : a.c1 % glPrime = 0 <;>
    by_cases h2 : a.c2 % glPrime = 0 <;> simp [h0, h1, h2]

theorem extEq_zero_or_one (a b : ExtGl) : extEq a b = 0 ∨ extEq a b = 1 := by
  unfold extEq glEq
  by_cases h0 : a.c0 % glPrime = b.c0 % glPrime <;> by_cases h1 : a.c1 % glPrime = b.c1 % glPrime <;>
    by_cases h2 : a.c2 % glPrime = b.c2 % glPrime <;> simp [h0, h1, h2]

theorem toF3_extInvDirect (a : ExtGl) : toF3 (extInvDirect a) = (toF3 a)⁻¹ := by
  unfold extInvDirect
  by_cases hz : extIsZero a = 1
  · rw [ite_eq_left (show (extIsZero a == 1) = true by simpa using hz), (toF3_eq_zero_iff a).mpr hz,
      inv_zero, toF3_extZero]
  · rw [ite_eq_right (show ¬ (extIsZero a == 1) = true by simpa using hz)]
    have hne : toF3 a ≠ 0 := fun h => hz ((toF3_eq_zero_iff a).mp h)
    have hn : (toF3 a).norm ≠ 0 := Fp3Model.norm_ne_zero_of_ne_zero hne
    show _ = Fp3Model.inv (toF3 a)
    unfold Fp3Model.inv
    rw [ite_eq_right hn, toF3_extScale, cast_glInv]
    have hadj : toF3 (extAdj a) = (toF3 a).adjugate := by
      ext <;> simp [extAdj, Fp3Model.adjugate, cast_glAdd, cast_glSub, cast_glMul]
    have hnorm : ((glAdd (glAdd (glMul a.c0 (extAdj a).c0) (glMul a.c2 (extAdj a).c1))
        (glMul a.c1 (extAdj a).c2) : Nat) : ZP) = (toF3 a).norm := by
      have h0 : ((extAdj a).c0 : ZP) = (toF3 a).adjugate.c0 := congrArg Fp3Model.c0 hadj
      have h1 : ((extAdj a).c1 : ZP) = (toF3 a).adjugate.c1 := congrArg Fp3Model.c1 hadj
      have h2 : ((extAdj a).c2 : ZP) = (toF3 a).adjugate.c2 := congrArg Fp3Model.c2 hadj
      simp only [cast_glAdd, cast_glMul, h0, h1, h2, Fp3Model.norm, toF3_c0, toF3_c1, toF3_c2]
    rw [hadj, hnorm, Fp3Model.embedHom_apply]

theorem toF3_extExpPow2 (a : ExtGl) : ∀ k : Nat, toF3 (extExpPow2 a k) = toF3 a ^ (2 ^ k)
  | 0 => by simp [extExpPow2]
  | k + 1 => by
    rw [extExpPow2, toF3_extExpPow2 _ k, toF3_extSquare, ← sq, ← pow_mul, pow_succ, mul_comm]

theorem cast_glPow2 : ∀ k : Nat, ((glPow2 k : Nat) : ZP) = (2 : ZP) ^ k
  | 0 => by simp [glPow2]
  | k + 1 => by
    rw [glPow2, cast_glAdd, cast_glPow2 k, pow_succ]; ring

theorem cast_glExpPow2 (b : Nat) : ∀ k : Nat, ((glExpPow2 b k : Nat) : ZP) = (b : ZP) ^ (2 ^ k)
  | 0 => by simp [glExpPow2]
  | k + 1 => by
    rw [glExpPow2, cast_glExpPow2 _ k, cast_glMul, ← sq, ← pow_mul, pow_succ, mul_comm]

/-! ## CertiFRI's field elements -/

theorem toZMod_eq_cast (a : Goldilocks) : Goldilocks.toZMod a = ((a.toNat : Nat) : ZP) := rfl

theorem toF3_extGlOf (a : GoldilocksExt3) : toF3 (extGlOf a) = GoldilocksExt3.toModel a := rfl

theorem toF3_of_extRel {x : ExtGl} {a : GoldilocksExt3} (h : ExtRel x a) :
    toF3 x = GoldilocksExt3.toModel a := by
  rw [h]; rfl

theorem toModel_embed (a : Goldilocks) :
    GoldilocksExt3.toModel (ExtensionOps.embed (F := Goldilocks) a : GoldilocksExt3) =
      Fp3Model.embed (Goldilocks.toZMod a) := by
  show GoldilocksExt3.toModel (GoldilocksExt3.embed a) = _
  ext <;> simp [GoldilocksExt3.embed, GoldilocksExt3.toModel] <;> exact Goldilocks.toZMod_zero

/-- `fieldPowTwo x k` is `x ^ (2 ^ k)` in the model. -/
theorem toModel_fieldPowTwo (x : GoldilocksExt3) : ∀ k : Nat,
    GoldilocksExt3.toModel (fieldPowTwo x k) = GoldilocksExt3.toModel x ^ (2 ^ k)
  | 0 => by simp [fieldPowTwo]
  | k + 1 => by
    show GoldilocksExt3.toModel (fieldPowTwo x k * fieldPowTwo x k) = _
    rw [GoldilocksExt3.toModel_mul, toModel_fieldPowTwo x k, ← sq, ← pow_mul, pow_succ,
      mul_comm (2 ^ k)]

/-- Equality in `GoldilocksExt3` is equality of models. -/
theorem eq_of_toModel {a b : GoldilocksExt3}
    (h : GoldilocksExt3.toModel a = GoldilocksExt3.toModel b) : a = b := by
  have := (GoldilocksExt3.beq_iff_toModel a b).mpr h
  exact of_decide_eq_true this

end WireBridge

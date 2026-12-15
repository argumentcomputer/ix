import IxMP.Field.Fp128

/-!
# Certified Quadratic Extension Field `Fp128Ext2` (`IxMP.Field.Fp128Ext2`)

Unboxed quadratic extension `𝔽_{q^2} = 𝔽_q[u] / (u^2 - 7)` over the 128-bit Crandall prime
field `Fp128` (`q = 2^128 - 1780711455`).

Since `q ≡ 1 (mod 4)` and `7` is the smallest quadratic non-residue modulo `q` (certified by
`Fp128.no_sqrt_seven`), `u^2 - 7` is irreducible over `𝔽_q` and `norm(a) = a0^2 - 7 a1^2 ≠ 0`
for every nonzero `a ∈ 𝔽_{q^2}`.

- `mul` uses 3-multiplication Karatsuba and `sqr` uses 2-multiplication quadratic squaring over
  `Fp128`, both paired with direct wide-product `Fp128.mul7`.
- `inv` computes `a⁻¹ = norm(a)⁻¹ · conj(a)` using a single `Fp128.inv`.
- Proves canonical invariants, full commutative ring laws, conjugation/norm homomorphisms,
  `sqr_eq_mul`, `norm_ne_zero`, and unconditional `mul_inv_cancel` / `inv_mul_cancel`.
-/

set_option autoImplicit false

namespace IxMP.Field

/-- Element `c0 + c1 * u` of `𝔽_{q^2} = 𝔽_q[u] / (u^2 - 7)`. -/
structure Fp128Ext2 where
  c0 : Fp128
  c1 : Fp128
  deriving DecidableEq, Repr, BEq

namespace Fp128Ext2

/-- Componentwise canonical predicate. -/
def Canonical (a : Fp128Ext2) : Prop :=
  a.c0.Canonical ∧ a.c1.Canonical

/-- Nonzero predicate modulo `q`. -/
def IsNonZero (a : Fp128Ext2) : Prop :=
  a.c0.toNat ≠ 0 ∨ a.c1.toNat ≠ 0

/-- Componentwise canonicalization. -/
@[inline] def canonicalize (a : Fp128Ext2) : Fp128Ext2 :=
  ⟨a.c0.canonicalize, a.c1.canonicalize⟩

@[inline] def zero : Fp128Ext2 := ⟨Fp128.zero, Fp128.zero⟩
@[inline] def one : Fp128Ext2 := ⟨Fp128.one, Fp128.zero⟩
@[inline] def ofBase (x : Fp128) : Fp128Ext2 := ⟨x.canonicalize, Fp128.zero⟩

/-- Multiply an `Fp128` element by `7` via direct Crandall-folded `Fp128.mul7`. -/
@[inline] def mul7 (x : Fp128) : Fp128 :=
  Fp128.mul7 x

@[inline] def add (a b : Fp128Ext2) : Fp128Ext2 :=
  ⟨Fp128.add a.c0 b.c0, Fp128.add a.c1 b.c1⟩

@[inline] def sub (a b : Fp128Ext2) : Fp128Ext2 :=
  ⟨Fp128.sub a.c0 b.c0, Fp128.sub a.c1 b.c1⟩

@[inline] def neg (a : Fp128Ext2) : Fp128Ext2 :=
  ⟨Fp128.neg a.c0, Fp128.neg a.c1⟩

/-- Frobenius conjugation `c0 + c1 * u ↦ c0 - c1 * u`. -/
@[inline] def conj (a : Fp128Ext2) : Fp128Ext2 :=
  ⟨a.c0.canonicalize, Fp128.neg a.c1⟩

/-- Field norm `N(c0 + c1 * u) = c0^2 - 7 * c1^2 ∈ 𝔽_q`. -/
@[inline] def norm (a : Fp128Ext2) : Fp128 :=
  Fp128.sub (Fp128.sqr a.c0) (mul7 (Fp128.sqr a.c1))

/-- Scalar multiplication by a base-field element `s ∈ 𝔽_q`. -/
@[inline] def mulBase (s : Fp128) (a : Fp128Ext2) : Fp128Ext2 :=
  ⟨Fp128.mul s a.c0, Fp128.mul s a.c1⟩

/-- Karatsuba multiplication in `𝔽_q[u] / (u^2 - 7)` (3 `Fp128.mul`s). -/
@[inline] def mul (a b : Fp128Ext2) : Fp128Ext2 :=
  let t0 := Fp128.mul a.c0 b.c0
  let t1 := Fp128.mul a.c1 b.c1
  let sA := Fp128.add a.c0 a.c1
  let sB := Fp128.add b.c0 b.c1
  let cross := Fp128.sub (Fp128.mul sA sB) (Fp128.add t0 t1)
  ⟨Fp128.add t0 (mul7 t1), cross⟩

/-- Dedicated 2-multiplication quadratic squaring in `𝔽_q[u] / (u^2 - 7)`:
`(c0 + c1·u)² = ((c0 + c1)(c0 + 7·c1) - 8·c0·c1) + (2·c0·c1)·u`. -/
@[inline] def sqr (a : Fp128Ext2) : Fp128Ext2 :=
  let p := Fp128.mul a.c0 a.c1
  let s := Fp128.mul (Fp128.add a.c0 a.c1) (Fp128.add a.c0 (mul7 a.c1))
  let p2 := Fp128.add p p
  let p4 := Fp128.add p2 p2
  let p8 := Fp128.add p4 p4
  ⟨Fp128.sub s p8, p2⟩

/-- Binary exponentiation loop. -/
def powLoop (acc base : Fp128Ext2) : Nat → Fp128Ext2
  | 0 => acc
  | n + 1 =>
    let e := n + 1
    let acc' := if e % 2 = 1 then mul acc base else acc
    powLoop acc' (sqr base) (e / 2)
termination_by n => n

/-- Binary exponentiation by a `Nat` exponent. -/
def pow (a : Fp128Ext2) (e : Nat) : Fp128Ext2 := powLoop one a e

/-- Multiplicative inverse `a⁻¹ = norm(a)⁻¹ · conj(a)` (returns `zero` on `zero`). -/
@[inline] def inv (a : Fp128Ext2) : Fp128Ext2 :=
  mulBase (Fp128.inv (norm a)) (conj a)

/-! ## Modular Arithmetic Helpers -/

private theorem q_pos : 0 < Fp128.modulus := by decide

private theorem mod_sub_of_ge {a m : Nat} (hge : m ≤ a) (hlt : a < 2 * m) :
    a % m = a - m := by
  have h1 : a = (a - m) + m := by omega
  have h2 : a % m = ((a - m) + m) % m := congrArg (· % m) h1
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem mod_add_cancel_right (x y m : Nat) (hm : 0 < m) :
    ((x + y) % m + m - x % m) % m = y % m := by
  have hx := Nat.mod_lt x hm
  have hy := Nat.mod_lt y hm
  have hxy : (x + y) % m = (x % m + y % m) % m := Nat.add_mod x y m
  rw [hxy]
  by_cases h : x % m + y % m < m
  · rw [Nat.mod_eq_of_lt h]
    have heq : x % m + y % m + m - x % m = y % m + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  · have hmod := mod_sub_of_ge (a := x % m + y % m) (m := m) (by omega) (by omega)
    rw [hmod]
    have heq : x % m + y % m - m + m - x % m = y % m := by omega
    rw [heq, Nat.mod_eq_of_lt hy]

private theorem mod_eq_of_sub_mod_eq_zero {x y m : Nat} (hm : 0 < m)
    (h : (x % m + m - y % m) % m = 0) : x % m = y % m := by
  have hx := Nat.mod_lt x hm
  have hy := Nat.mod_lt y hm
  by_cases hle : y % m ≤ x % m
  · have heq : x % m + m - y % m = (x % m - y % m) + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

private theorem neg_mod_of_sum_dvd {X Y m : Nat} (hm : 0 < m)
    (hsum : (X + Y) % m = 0) : X % m = (m - Y % m) % m := by
  have hXlt := Nat.mod_lt X hm
  have hYlt := Nat.mod_lt Y hm
  have hxy0 : (X % m + Y % m) % m = 0 := by rw [← Nat.add_mod]; exact hsum
  by_cases hY0 : Y % m = 0
  · rw [hY0, Nat.add_zero, Nat.mod_eq_of_lt hXlt] at hxy0
    rw [hY0, Nat.sub_zero, Nat.mod_self, hxy0]
  · have hge : m ≤ X % m + Y % m := Nat.le_of_not_lt fun hlt => by
      rw [Nat.mod_eq_of_lt hlt] at hxy0; omega
    have hmod := mod_sub_of_ge (a := X % m + Y % m) (m := m) hge (by omega)
    rw [hmod] at hxy0
    rw [Nat.mod_eq_of_lt (by omega : m - Y % m < m)]
    omega

private theorem strip_add_mul_L (a b c m : Nat) :
    (a % m * b + c) % m = (a * b + c) % m := by
  rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]

private theorem strip_add_mul_R (a b c m : Nat) :
    (a * (b % m) + c) % m = (a * b + c) % m := by
  rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]

private theorem strip_add_R_mul_L (a b c m : Nat) :
    (a + b % m * c) % m = (a + b * c) % m := by
  rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]

private theorem strip_add_R_mul_R (a b c m : Nat) :
    (a + b * (c % m)) % m = (a + b * c) % m := by
  rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]

private theorem strip_mul_mul_R (a b c m : Nat) :
    (a * (b * (c % m))) % m = (a * (b * c)) % m := by
  rw [Nat.mul_mod a (b * (c % m)), Nat.mul_mod_mod b c m, ← Nat.mul_mod]

private theorem strip_mul_mul_L (a b c m : Nat) :
    (a * (b % m * c)) % m = (a * (b * c)) % m := by
  rw [Nat.mul_mod a (b % m * c), Nat.mod_mul_mod b c m, ← Nat.mul_mod]

private theorem strip_add_R_mul7_L (a k b c m : Nat) :
    (a + k * (b % m * c)) % m = (a + k * (b * c)) % m := by
  rw [Nat.add_mod, strip_mul_mul_L, ← Nat.add_mod]

private theorem strip_add_R_mul7_R (a k b c m : Nat) :
    (a + k * (b * (c % m))) % m = (a + k * (b * c)) % m := by
  rw [Nat.add_mod, strip_mul_mul_R, ← Nat.add_mod]

/-! ## Canonical & Coordinate Specifications -/

theorem eq_of_toNat_eq {a b : Fp128Ext2} (ha : a.Canonical) (hb : b.Canonical)
    (h0 : a.c0.toNat = b.c0.toNat) (h1 : a.c1.toNat = b.c1.toNat) : a = b := by
  cases a; cases b
  congr 1
  · exact Fp128.eq_of_toNat_eq ha.1 hb.1 h0
  · exact Fp128.eq_of_toNat_eq ha.2 hb.2 h1

theorem canonical_zero : zero.Canonical := by
  unfold zero Canonical; exact ⟨Fp128.canonical_zero, Fp128.canonical_zero⟩

theorem canonical_one : one.Canonical := by
  unfold one Canonical; exact ⟨Fp128.canonical_one, Fp128.canonical_zero⟩

theorem canonical_ofBase (x : Fp128) : (ofBase x).Canonical := by
  unfold ofBase Canonical; exact ⟨Fp128.canonical_canonicalize x, Fp128.canonical_zero⟩

theorem canonical_canonicalize (a : Fp128Ext2) : (canonicalize a).Canonical := by
  unfold canonicalize Canonical
  exact ⟨Fp128.canonical_canonicalize a.c0, Fp128.canonical_canonicalize a.c1⟩

theorem canonical_mul7 (x : Fp128) : (mul7 x).Canonical :=
  Fp128.canonical_mul7 x

theorem canonical_add (a b : Fp128Ext2) : (add a b).Canonical := by
  unfold add Canonical; exact ⟨Fp128.canonical_add a.c0 b.c0, Fp128.canonical_add a.c1 b.c1⟩

theorem canonical_sub (a b : Fp128Ext2) : (sub a b).Canonical := by
  unfold sub Canonical; exact ⟨Fp128.canonical_sub a.c0 b.c0, Fp128.canonical_sub a.c1 b.c1⟩

theorem canonical_neg (a : Fp128Ext2) : (neg a).Canonical := by
  unfold neg Canonical; exact ⟨Fp128.canonical_neg a.c0, Fp128.canonical_neg a.c1⟩

theorem canonical_conj (a : Fp128Ext2) : (conj a).Canonical := by
  unfold conj Canonical; exact ⟨Fp128.canonical_canonicalize a.c0, Fp128.canonical_neg a.c1⟩

theorem canonical_norm (a : Fp128Ext2) : (norm a).Canonical := by
  unfold norm; exact Fp128.canonical_sub (Fp128.sqr a.c0) (mul7 (Fp128.sqr a.c1))

theorem canonical_mulBase (s : Fp128) (a : Fp128Ext2) : (mulBase s a).Canonical := by
  unfold mulBase Canonical; dsimp only
  exact ⟨Fp128.canonical_mul s a.c0, Fp128.canonical_mul s a.c1⟩

theorem canonical_mul (a b : Fp128Ext2) : (mul a b).Canonical := by
  unfold mul Canonical; dsimp only
  constructor
  · apply Fp128.canonical_add
  · apply Fp128.canonical_sub

theorem canonical_sqr (a : Fp128Ext2) : (sqr a).Canonical := by
  unfold sqr Canonical; dsimp only
  exact ⟨Fp128.canonical_sub _ _, Fp128.canonical_add _ _⟩

theorem canonical_inv (a : Fp128Ext2) : (inv a).Canonical := by
  unfold inv; exact canonical_mulBase (Fp128.inv (norm a)) (conj a)

private theorem canonical_powLoop : ∀ (n : Nat) (acc base : Fp128Ext2),
    acc.Canonical → (powLoop acc base n).Canonical := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc base hacc
    match n with
    | 0 => unfold powLoop; exact hacc
    | n + 1 =>
      rw [powLoop]
      have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      apply ih ((n + 1) / 2) hlt
      split
      · exact canonical_mul acc base
      · exact hacc

theorem canonical_pow (a : Fp128Ext2) (n : Nat) : (pow a n).Canonical :=
  canonical_powLoop n one a canonical_one

theorem toNat_mul7 (x : Fp128) : (mul7 x).toNat = (7 * x.toNat) % Fp128.modulus :=
  Fp128.toNat_mul7 x

theorem toNat_mul_c0 (a b : Fp128Ext2) :
    (mul a b).c0.toNat =
      (a.c0.toNat * b.c0.toNat + 7 * (a.c1.toNat * b.c1.toNat)) % Fp128.modulus := by
  unfold mul
  dsimp only
  simp only [Fp128.toNat_add, toNat_mul7, Fp128.toNat_mul,
    Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod]

theorem toNat_mul_c1 (a b : Fp128Ext2) :
    (mul a b).c1.toNat =
      (a.c0.toNat * b.c1.toNat + a.c1.toNat * b.c0.toNat) % Fp128.modulus := by
  unfold mul
  dsimp only
  rw [Fp128.toNat_sub, Fp128.toNat_mul, Fp128.toNat_add, Fp128.toNat_add,
    Fp128.toNat_add, Fp128.toNat_mul, Fp128.toNat_mul]
  have hlhs : ((a.c0.toNat + a.c1.toNat) % Fp128.modulus *
      ((b.c0.toNat + b.c1.toNat) % Fp128.modulus)) % Fp128.modulus =
      ((a.c0.toNat * b.c0.toNat + a.c1.toNat * b.c1.toNat) +
       (a.c0.toNat * b.c1.toNat + a.c1.toNat * b.c0.toNat)) % Fp128.modulus := by
    rw [← Nat.mul_mod]
    congr 1
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have hrhs : (a.c0.toNat * b.c0.toNat % Fp128.modulus +
      a.c1.toNat * b.c1.toNat % Fp128.modulus) % Fp128.modulus =
      (a.c0.toNat * b.c0.toNat + a.c1.toNat * b.c1.toNat) % Fp128.modulus := by
    rw [← Nat.add_mod]
  rw [hlhs, hrhs]
  exact mod_add_cancel_right _ _ Fp128.modulus q_pos

private theorem add_self_toNat (x : Fp128) :
    (Fp128.add x x).toNat = (2 * x.toNat) % Fp128.modulus := by
  rw [Fp128.toNat_add, ← Nat.two_mul]

theorem sqr_eq_mul (a : Fp128Ext2) : sqr a = mul a a := by
  apply eq_of_toNat_eq (canonical_sqr a) (canonical_mul a a)
  · rw [toNat_mul_c0]
    unfold sqr; dsimp only
    rw [Fp128.toNat_sub, add_self_toNat, add_self_toNat, add_self_toNat,
      Fp128.toNat_mul a.c0 a.c1, Fp128.toNat_mul, Fp128.toNat_add, Fp128.toNat_add, toNat_mul7]
    have hp8 :
        (2 * ((2 * ((2 * ((a.c0.toNat * a.c1.toNat) % Fp128.modulus)) % Fp128.modulus)) %
          Fp128.modulus)) % Fp128.modulus =
        (8 * (a.c0.toNat * a.c1.toNat)) % Fp128.modulus := by
      simp only [Nat.mul_mod_mod, ← Nat.mul_assoc]
    have hs : ((a.c0.toNat + a.c1.toNat) % Fp128.modulus *
        ((a.c0.toNat + 7 * a.c1.toNat % Fp128.modulus) % Fp128.modulus)) % Fp128.modulus =
        (8 * (a.c0.toNat * a.c1.toNat) +
         (a.c0.toNat * a.c0.toNat + 7 * (a.c1.toNat * a.c1.toNat))) % Fp128.modulus := by
      rw [Nat.add_mod_mod, ← Nat.mul_mod]
      congr 1
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add,
        show a.c0.toNat * (7 * a.c1.toNat) = 7 * (a.c0.toNat * a.c1.toNat) from
          Nat.mul_left_comm _ _ _,
        show a.c1.toNat * (7 * a.c1.toNat) = 7 * (a.c1.toNat * a.c1.toNat) from
          Nat.mul_left_comm _ _ _,
        Nat.mul_comm a.c1.toNat a.c0.toNat]
      omega
    rw [hs, hp8]
    exact mod_add_cancel_right _ _ Fp128.modulus q_pos
  · rw [toNat_mul_c1]
    unfold sqr; dsimp only
    rw [add_self_toNat, Fp128.toNat_mul, Nat.mul_mod_mod, Nat.two_mul,
      Nat.mul_comm a.c1.toNat a.c0.toNat]

theorem toNat_norm (a : Fp128Ext2) :
    (norm a).toNat =
      (a.c0.toNat * a.c0.toNat % Fp128.modulus + Fp128.modulus -
        (7 * (a.c1.toNat * a.c1.toNat)) % Fp128.modulus) % Fp128.modulus := by
  unfold norm
  rw [Fp128.toNat_sub, toNat_mul7, Fp128.toNat_sqr, Fp128.toNat_sqr, Nat.mul_mod_mod]

/-! ## Ring Laws -/

theorem add_comm (a b : Fp128Ext2) : add a b = add b a := by
  unfold add; rw [Fp128.add_comm a.c0, Fp128.add_comm a.c1]

theorem add_assoc (a b c : Fp128Ext2) : add (add a b) c = add a (add b c) := by
  unfold add; dsimp only; rw [Fp128.add_assoc, Fp128.add_assoc]

theorem zero_add (a : Fp128Ext2) : add zero a = canonicalize a := by
  unfold add zero canonicalize; dsimp only; rw [Fp128.zero_add, Fp128.zero_add]

theorem add_zero (a : Fp128Ext2) : add a zero = canonicalize a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : Fp128Ext2) : add a (neg a) = zero := by
  unfold add neg zero; dsimp only; rw [Fp128.add_neg_cancel, Fp128.add_neg_cancel]

theorem sub_eq_add_neg (a b : Fp128Ext2) : sub a b = add a (neg b) := by
  unfold sub add neg; dsimp only; rw [Fp128.sub_eq_add_neg, Fp128.sub_eq_add_neg]

theorem mul_comm (a b : Fp128Ext2) : mul a b = mul b a := by
  apply eq_of_toNat_eq (canonical_mul a b) (canonical_mul b a)
  · rw [toNat_mul_c0, toNat_mul_c0, Nat.mul_comm a.c0.toNat, Nat.mul_comm a.c1.toNat]
  · rw [toNat_mul_c1, toNat_mul_c1, Nat.mul_comm a.c0.toNat, Nat.mul_comm a.c1.toNat, Nat.add_comm]

theorem mul_assoc (a b c : Fp128Ext2) : mul (mul a b) c = mul a (mul b c) := by
  apply eq_of_toNat_eq (canonical_mul (mul a b) c) (canonical_mul a (mul b c))
  · rw [toNat_mul_c0, toNat_mul_c0, toNat_mul_c1, toNat_mul_c0, toNat_mul_c0, toNat_mul_c1]
    rw [strip_add_mul_L, strip_add_R_mul7_L, strip_add_mul_R, strip_add_R_mul7_R]
    congr 1
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    have h7b : a.c0.toNat * (7 * (b.c1.toNat * c.c1.toNat)) =
        7 * (a.c0.toNat * (b.c1.toNat * c.c1.toNat)) := Nat.mul_left_comm _ _ _
    rw [h7b]; omega
  · rw [toNat_mul_c1, toNat_mul_c0, toNat_mul_c1, toNat_mul_c1, toNat_mul_c1, toNat_mul_c0]
    rw [strip_add_mul_L, strip_add_R_mul_L, strip_add_mul_R, strip_add_R_mul_R]
    congr 1
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    have h7c : 7 * (a.c1.toNat * (b.c1.toNat * c.c1.toNat)) =
        a.c1.toNat * (7 * (b.c1.toNat * c.c1.toNat)) := Nat.mul_left_comm _ _ _
    rw [h7c]; omega

theorem one_mul (a : Fp128Ext2) : mul one a = canonicalize a := by
  apply eq_of_toNat_eq (canonical_mul one a) (canonical_canonicalize a)
  · rw [toNat_mul_c0]
    unfold one canonicalize; dsimp only
    rw [Fp128.toNat_one, Fp128.toNat_zero, Nat.one_mul, Nat.zero_mul, Nat.mul_zero,
      Nat.add_zero, Nat.mod_eq_of_lt (Fp128.toNat_lt a.c0), Fp128.toNat_canonicalize]
  · rw [toNat_mul_c1]
    unfold one canonicalize; dsimp only
    rw [Fp128.toNat_one, Fp128.toNat_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero,
      Nat.mod_eq_of_lt (Fp128.toNat_lt a.c1), Fp128.toNat_canonicalize]

theorem mul_one (a : Fp128Ext2) : mul a one = canonicalize a := by
  rw [mul_comm, one_mul]

theorem zero_mul (a : Fp128Ext2) : mul zero a = zero := by
  apply eq_of_toNat_eq (canonical_mul zero a) canonical_zero
  · rw [toNat_mul_c0]
    unfold zero; dsimp only
    simp only [Fp128.toNat_zero, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_mod]
  · rw [toNat_mul_c1]
    unfold zero; dsimp only
    simp only [Fp128.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_mod]

theorem mul_zero (a : Fp128Ext2) : mul a zero = zero := by
  rw [mul_comm, zero_mul]

theorem mul_add (a b c : Fp128Ext2) : mul a (add b c) = add (mul a b) (mul a c) := by
  apply eq_of_toNat_eq (canonical_mul a (add b c)) (canonical_add (mul a b) (mul a c))
  · rw [toNat_mul_c0]
    unfold add; dsimp only
    rw [Fp128.toNat_add, Fp128.toNat_add, Fp128.toNat_add, toNat_mul_c0, toNat_mul_c0]
    rw [strip_add_mul_R, strip_add_R_mul7_R, Nat.add_mod_mod, Nat.mod_add_mod]
    congr 1
    simp only [Nat.mul_add]; omega
  · rw [toNat_mul_c1]
    unfold add; dsimp only
    rw [Fp128.toNat_add, Fp128.toNat_add, Fp128.toNat_add, toNat_mul_c1, toNat_mul_c1]
    rw [strip_add_mul_R, strip_add_R_mul_R, Nat.add_mod_mod, Nat.mod_add_mod]
    congr 1
    simp only [Nat.mul_add]; omega

theorem add_mul (a b c : Fp128Ext2) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

/-! ## Conjugation, Norm, and Multiplicative Inverse -/

theorem conj_conj (a : Fp128Ext2) : conj (conj a) = canonicalize a := by
  apply eq_of_toNat_eq (canonical_conj (conj a)) (canonical_canonicalize a)
  · unfold conj canonicalize; dsimp only
    rw [Fp128.toNat_canonicalize]
  · unfold conj canonicalize; dsimp only
    rw [Fp128.toNat_neg, Fp128.toNat_neg, Fp128.toNat_canonicalize]
    have hlt := Fp128.toNat_lt a.c1
    by_cases h0 : a.c1.toNat = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega : Fp128.modulus - a.c1.toNat < Fp128.modulus),
        show Fp128.modulus - (Fp128.modulus - a.c1.toNat) = a.c1.toNat by omega,
        Nat.mod_eq_of_lt hlt]

theorem conj_add (a b : Fp128Ext2) : conj (add a b) = add (conj a) (conj b) := by
  apply eq_of_toNat_eq (canonical_conj (add a b)) (canonical_add (conj a) (conj b))
  · unfold conj add; dsimp only
    rw [Fp128.toNat_canonicalize, Fp128.toNat_add, Fp128.toNat_add,
      Fp128.toNat_canonicalize, Fp128.toNat_canonicalize]
  · unfold conj add; dsimp only
    rw [Fp128.toNat_neg, Fp128.toNat_add, Fp128.toNat_add, Fp128.toNat_neg, Fp128.toNat_neg]
    rw [Nat.add_mod_mod, Nat.mod_add_mod]
    have ha := Fp128.toNat_lt a.c1
    have hb := Fp128.toNat_lt b.c1
    by_cases hsum : a.c1.toNat + b.c1.toNat < Fp128.modulus
    · rw [Nat.mod_eq_of_lt hsum]
      have heq : (Fp128.modulus - a.c1.toNat) + (Fp128.modulus - b.c1.toNat) =
          (Fp128.modulus - (a.c1.toNat + b.c1.toNat)) + Fp128.modulus := by omega
      rw [heq, Nat.add_mod_right]
    · have hmod := mod_sub_of_ge (a := a.c1.toNat + b.c1.toNat) (m := Fp128.modulus)
        (by omega) (by omega)
      rw [hmod]
      have heq : Fp128.modulus - (a.c1.toNat + b.c1.toNat - Fp128.modulus) =
          (Fp128.modulus - a.c1.toNat) + (Fp128.modulus - b.c1.toNat) := by omega
      rw [heq]

theorem conj_mul (a b : Fp128Ext2) : conj (mul a b) = mul (conj a) (conj b) := by
  apply eq_of_toNat_eq (canonical_conj (mul a b)) (canonical_mul (conj a) (conj b))
  · unfold conj; dsimp only
    rw [Fp128.toNat_canonicalize, toNat_mul_c0, toNat_mul_c0]
    dsimp only
    rw [Fp128.toNat_canonicalize, Fp128.toNat_canonicalize, Fp128.toNat_neg, Fp128.toNat_neg]
    have ha := Fp128.toNat_lt a.c1
    have hb := Fp128.toNat_lt b.c1
    have hnegProd : ((Fp128.modulus - a.c1.toNat) * (Fp128.modulus - b.c1.toNat)) % Fp128.modulus =
        (a.c1.toNat * b.c1.toNat) % Fp128.modulus := by
      have heq : (Fp128.modulus - a.c1.toNat) * (Fp128.modulus - b.c1.toNat) +
          (a.c1.toNat + b.c1.toNat) * Fp128.modulus =
          Fp128.modulus * Fp128.modulus + a.c1.toNat * b.c1.toNat := by
        have h1 : (Fp128.modulus - a.c1.toNat) * (Fp128.modulus - b.c1.toNat) +
            a.c1.toNat * (Fp128.modulus - b.c1.toNat) =
            Fp128.modulus * (Fp128.modulus - b.c1.toNat) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt ha)]
        have h2 : a.c1.toNat * (Fp128.modulus - b.c1.toNat) + a.c1.toNat * b.c1.toNat =
            a.c1.toNat * Fp128.modulus := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hb)]
        have h3 : Fp128.modulus * (Fp128.modulus - b.c1.toNat) + Fp128.modulus * b.c1.toNat =
            Fp128.modulus * Fp128.modulus := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hb)]
        have h4 : (a.c1.toNat + b.c1.toNat) * Fp128.modulus =
            a.c1.toNat * Fp128.modulus + Fp128.modulus * b.c1.toNat := by
          rw [Nat.add_mul, Nat.mul_comm b.c1.toNat Fp128.modulus]
        omega
      have hmod1 := Nat.add_mul_mod_self_right
        ((Fp128.modulus - a.c1.toNat) * (Fp128.modulus - b.c1.toNat))
        (a.c1.toNat + b.c1.toNat) Fp128.modulus
      have hmod2 := Nat.mul_add_mod Fp128.modulus Fp128.modulus (a.c1.toNat * b.c1.toNat)
      rw [← hmod1, heq, hmod2]
    symm
    rw [strip_add_R_mul7_L, strip_add_R_mul7_R, Nat.add_mod, Nat.mul_mod 7, hnegProd,
      ← Nat.mul_mod 7, ← Nat.add_mod]
  · unfold conj; dsimp only
    rw [Fp128.toNat_neg, toNat_mul_c1, toNat_mul_c1]
    dsimp only
    rw [Fp128.toNat_canonicalize, Fp128.toNat_canonicalize, Fp128.toNat_neg, Fp128.toNat_neg]
    have ha := Fp128.toNat_lt a.c1
    have hb := Fp128.toNat_lt b.c1
    rw [strip_add_mul_R, strip_add_R_mul_L]
    have hsum : ((a.c0.toNat * (Fp128.modulus - b.c1.toNat) +
        (Fp128.modulus - a.c1.toNat) * b.c0.toNat) +
        (a.c0.toNat * b.c1.toNat + a.c1.toNat * b.c0.toNat)) % Fp128.modulus = 0 := by
      have heq : (a.c0.toNat * (Fp128.modulus - b.c1.toNat) +
          (Fp128.modulus - a.c1.toNat) * b.c0.toNat) +
          (a.c0.toNat * b.c1.toNat + a.c1.toNat * b.c0.toNat) =
          (a.c0.toNat + b.c0.toNat) * Fp128.modulus := by
        have h1 : a.c0.toNat * (Fp128.modulus - b.c1.toNat) + a.c0.toNat * b.c1.toNat =
            a.c0.toNat * Fp128.modulus := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hb)]
        have h2 : (Fp128.modulus - a.c1.toNat) * b.c0.toNat + a.c1.toNat * b.c0.toNat =
            Fp128.modulus * b.c0.toNat := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt ha)]
        rw [Nat.add_mul, Nat.mul_comm b.c0.toNat Fp128.modulus]
        omega
      rw [heq, Nat.mul_mod_left]
    exact (neg_mod_of_sum_dvd q_pos hsum).symm

theorem mul_conj_eq_ofBase (a : Fp128Ext2) : mul a (conj a) = ofBase (norm a) := by
  apply eq_of_toNat_eq (canonical_mul a (conj a)) (canonical_ofBase (norm a))
  · rw [toNat_mul_c0]
    unfold conj ofBase; dsimp only
    rw [Fp128.toNat_canonicalize, Fp128.toNat_canonicalize, Fp128.toNat_neg, toNat_norm]
    have ha := Fp128.toNat_lt a.c1
    have hnegMul : (7 * (a.c1.toNat * (Fp128.modulus - a.c1.toNat))) % Fp128.modulus =
        (Fp128.modulus - (7 * (a.c1.toNat * a.c1.toNat)) % Fp128.modulus) % Fp128.modulus := by
      have hsum : (7 * (a.c1.toNat * (Fp128.modulus - a.c1.toNat)) +
          7 * (a.c1.toNat * a.c1.toNat)) % Fp128.modulus = 0 := by
        have heq : 7 * (a.c1.toNat * (Fp128.modulus - a.c1.toNat)) +
            7 * (a.c1.toNat * a.c1.toNat) = (7 * a.c1.toNat) * Fp128.modulus := by
          rw [← Nat.mul_add, ← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt ha), Nat.mul_assoc]
        rw [heq, Nat.mul_mod_left]
      exact neg_mod_of_sum_dvd q_pos hsum
    have hYlt := Nat.mod_lt (7 * (a.c1.toNat * a.c1.toNat)) q_pos
    rw [show a.c0.toNat * a.c0.toNat % Fp128.modulus + Fp128.modulus -
        7 * (a.c1.toNat * a.c1.toNat) % Fp128.modulus =
      a.c0.toNat * a.c0.toNat % Fp128.modulus +
        (Fp128.modulus - 7 * (a.c1.toNat * a.c1.toNat) % Fp128.modulus) by omega]
    rw [strip_add_R_mul7_R, Nat.add_mod (a.c0.toNat * a.c0.toNat), hnegMul,
      Nat.add_mod_mod, Nat.mod_add_mod]
  · rw [toNat_mul_c1]
    unfold conj ofBase; dsimp only
    rw [Fp128.toNat_canonicalize, Fp128.toNat_neg, Fp128.toNat_zero]
    have ha := Fp128.toNat_lt a.c1
    rw [strip_add_mul_R, Nat.mul_comm a.c1.toNat a.c0.toNat, ← Nat.mul_add,
      Nat.sub_add_cancel (Nat.le_of_lt ha), Nat.mul_mod_left]

theorem ofBase_mul (x y : Fp128) : mul (ofBase x) (ofBase y) = ofBase (Fp128.mul x y) := by
  apply eq_of_toNat_eq (canonical_mul (ofBase x) (ofBase y)) (canonical_ofBase (Fp128.mul x y))
  · rw [toNat_mul_c0]
    unfold ofBase; dsimp only
    rw [Fp128.toNat_canonicalize, Fp128.toNat_canonicalize, Fp128.toNat_canonicalize,
      Fp128.toNat_zero, Nat.mul_zero, Nat.add_zero, Fp128.toNat_mul]
  · rw [toNat_mul_c1]
    unfold ofBase; dsimp only
    rw [Fp128.toNat_zero, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_mod]

theorem mulBase_eq_mul_ofBase (s : Fp128) (a : Fp128Ext2) :
    mulBase s a = mul (ofBase s) a := by
  apply eq_of_toNat_eq (canonical_mulBase s a) (canonical_mul (ofBase s) a)
  · rw [toNat_mul_c0]
    unfold mulBase ofBase; dsimp only
    rw [Fp128.toNat_canonicalize, Fp128.toNat_zero, Nat.zero_mul, Nat.mul_zero, Nat.add_zero,
      Fp128.toNat_mul]
  · rw [toNat_mul_c1]
    unfold mulBase ofBase; dsimp only
    rw [Fp128.toNat_canonicalize, Fp128.toNat_zero, Nat.zero_mul, Nat.add_zero, Fp128.toNat_mul]

private theorem ofBase_injective {x y : Fp128} (hx : x.Canonical) (hy : y.Canonical)
    (h : ofBase x = ofBase y) : x = y := by
  have hc0 : x.canonicalize = y.canonicalize := congrArg Fp128Ext2.c0 h
  have hto : x.canonicalize.toNat = y.canonicalize.toNat := congrArg Fp128.toNat hc0
  rw [Fp128.toNat_canonicalize, Fp128.toNat_canonicalize] at hto
  exact Fp128.eq_of_toNat_eq hx hy hto

theorem norm_mul (a b : Fp128Ext2) : norm (mul a b) = Fp128.mul (norm a) (norm b) := by
  apply ofBase_injective (canonical_norm (mul a b)) (Fp128.canonical_mul (norm a) (norm b))
  calc ofBase (norm (mul a b))
    _ = mul (mul a b) (conj (mul a b)) := (mul_conj_eq_ofBase (mul a b)).symm
    _ = mul (mul a b) (mul (conj a) (conj b)) := by rw [conj_mul]
    _ = mul (mul a (conj a)) (mul b (conj b)) := by
      rw [mul_assoc, ← mul_assoc b (conj a), mul_comm b (conj a),
        mul_assoc (conj a) b, ← mul_assoc]
    _ = mul (ofBase (norm a)) (ofBase (norm b)) := by
      rw [mul_conj_eq_ofBase, mul_conj_eq_ofBase]
    _ = ofBase (Fp128.mul (norm a) (norm b)) := ofBase_mul _ _

private theorem no_sqrt_seven_from_norm {x y invY : Nat}
    (heq : x * x % Fp128.modulus = (7 * (y * y)) % Fp128.modulus)
    (hinv : (y * invY) % Fp128.modulus = 1) : False := by
  have hrSq : (x * invY) * (x * invY) % Fp128.modulus = 7 := by
    have h1 : (x * invY) * (x * invY) = (x * x) * (invY * invY) := by
      rw [Nat.mul_assoc x, Nat.mul_left_comm invY x, ← Nat.mul_assoc]
    rw [h1, Nat.mul_mod (x * x), heq, ← Nat.mul_mod]
    have h2 : 7 * (y * y) * (invY * invY) = 7 * ((y * invY) * (y * invY)) := by
      rw [Nat.mul_assoc 7]; congr 1
      rw [Nat.mul_assoc y, Nat.mul_left_comm y invY, ← Nat.mul_assoc]
    rw [h2, Nat.mul_mod 7, Nat.mul_mod (y * invY), hinv]
    decide
  exact Fp128.no_sqrt_seven (x * invY) hrSq

/-- Every nonzero element of `𝔽_{q^2} = 𝔽_q[u]/(u^2 - 7)` has nonzero norm. -/
theorem norm_ne_zero {a : Fp128Ext2} (ha : a.IsNonZero) : (norm a).toNat ≠ 0 := by
  intro h0
  rw [toNat_norm] at h0
  have heq := mod_eq_of_sub_mod_eq_zero q_pos h0
  by_cases hc1 : a.c1.toNat = 0
  · rw [hc1, Nat.zero_mul, Nat.mul_zero, Nat.zero_mod] at heq
    have hmul0 : (Fp128.mul a.c0 a.c0).toNat = 0 := by rw [Fp128.toNat_mul]; exact heq
    rcases (Fp128.mul_eq_zero_iff a.c0 a.c0).mp hmul0 with h | h
    · rcases ha with h0' | h1'
      · exact h0' h
      · exact h1' hc1
    · rcases ha with h0' | h1'
      · exact h0' h
      · exact h1' hc1
  · have hinv : (a.c1.toNat * (Fp128.inv a.c1).toNat) % Fp128.modulus = 1 := by
      have hc := congrArg Fp128.toNat (Fp128.mul_inv_cancel hc1)
      rwa [Fp128.toNat_mul, Fp128.toNat_one] at hc
    exact no_sqrt_seven_from_norm heq hinv

/-- **Multiplicative inverse cancellation**: `a * inv a = 1` for every nonzero `a ∈ Fp128Ext2`. -/
theorem mul_inv_cancel {a : Fp128Ext2} (ha : a.IsNonZero) : mul a (inv a) = one := by
  unfold inv
  rw [mulBase_eq_mul_ofBase, mul_comm (ofBase (Fp128.inv (norm a))), ← mul_assoc,
    mul_conj_eq_ofBase, ofBase_mul, Fp128.mul_inv_cancel (norm_ne_zero ha)]
  rfl

theorem inv_mul_cancel {a : Fp128Ext2} (ha : a.IsNonZero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv_cancel ha]

theorem inv_zero : inv zero = zero := by
  apply eq_of_toNat_eq (canonical_inv zero) canonical_zero
  · unfold inv mulBase conj zero; dsimp only
    rw [Fp128.toNat_mul, Fp128.toNat_canonicalize, Fp128.toNat_zero, Nat.mul_zero, Nat.zero_mod]
  · unfold inv mulBase conj zero; dsimp only
    rw [Fp128.toNat_mul, Fp128.toNat_neg, Fp128.toNat_zero, Nat.sub_zero, Nat.mod_self,
      Nat.mul_zero, Nat.zero_mod]

end Fp128Ext2
end IxMP.Field

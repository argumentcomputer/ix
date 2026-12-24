import IxMP.Word
import IxMP.Field.Prime

/-!
# Certified 128-bit Prime Field `Fp128` (`IxMP.Field.Fp128`)

2-limb (`lo, hi : UInt64`) arithmetic over the 128-bit Crandall prime
`q = 2^128 - 1780711455 = 340282366920938463463374607429987500001`.

- `reduce256` implements Crandall folding (`2^128 ≡ C = 1780711455 < 2^31` mod `q`) on any
  256-bit product `(r0, r1, r2, r3)` using `IxMP.Word` primitives with zero `Nat` literals `≥ 2^63`
  in runtime code.
- `inv` computes `a ^ (q - 2)` via two 64-bit `UInt64` exponentiation loops (`Q_HI` and `Q_LO - 2`).
- `fp128_primRoot` and `fp128_prime` are proved unconditionally via a complete recursive Pratt
  primality tree (`q - 1 = 2^5 · 3^3 · 5^8 · 6635108027 · 151955935914427270231`, generator `g = 7`),
  also certifying `seven_not_square` (`7^((q-1)/2) ≡ q - 1 (mod q)`) for `Fp128Ext2`.
-/

set_option autoImplicit false

namespace IxMP.Field

/-- The 128-bit Crandall prime `q = 2^128 - 1780711455`. -/
abbrev fp128Mod : Nat := 340282366920938463463374607429987500001

/-- 2-limb element `lo + hi * 2^64` of `𝔽_q`. -/
structure Fp128 where
  lo : UInt64
  hi : UInt64
  deriving DecidableEq, Repr, BEq

namespace Fp128

open IxMP.Word IxMP.Spec

abbrev modulus : Nat := fp128Mod

/-- Crandall offset `C = 1780711455 < 2^31`, satisfying `2^128 ≡ C (mod q)`. -/
@[inline] def C_U64 : UInt64 := 1780711455

/-- Low word of `q`: `2^64 - C`. -/
@[inline] def Q_LO : UInt64 := 0 - C_U64

/-- High word of `q`: `2^64 - 1`. -/
@[inline] def Q_HI : UInt64 := 0 - 1

theorem c_toNat : C_U64.toNat = 1780711455 := rfl
theorem qLo_toNat : Q_LO.toNat = 2 ^ 64 - 1780711455 := rfl
theorem qHi_toNat : Q_HI.toNat = 2 ^ 64 - 1 := rfl
theorem modulus_eq : modulus = 2 ^ 128 - 1780711455 := rfl

/-- Raw 128-bit unsigned value `lo + hi * 2^64`. -/
def rawNat (a : Fp128) : Nat := a.lo.toNat + a.hi.toNat * 2 ^ 64

/-- Canonical representative predicate `lo + hi * 2^64 < q`. -/
def Canonical (a : Fp128) : Prop := a.rawNat < modulus

/-- Semantic residue in `[0, q)` (defined unconditionally for every `(lo, hi)`). -/
def toNat (a : Fp128) : Nat := a.rawNat % modulus

/-- Canonicalize a 2-limb value `(lo, hi)` into `[0, q)`. -/
@[inline] def canonicalizePair (lo hi : UInt64) : Fp128 :=
  if Q_HI ≤ hi then
    if Q_LO ≤ lo then ⟨lo - Q_LO, 0⟩ else ⟨lo, hi⟩
  else ⟨lo, hi⟩

@[inline] def canonicalize (a : Fp128) : Fp128 := canonicalizePair a.lo a.hi
@[inline] def zero : Fp128 := ⟨0, 0⟩
@[inline] def one : Fp128 := ⟨1, 0⟩
@[inline] def ofUInt64 (x : UInt64) : Fp128 := ⟨x, 0⟩

def ofNat (n : Nat) : Fp128 :=
  let r := n % modulus
  ⟨UInt64.ofNat (r % 2 ^ 64), UInt64.ofNat (r / 2 ^ 64)⟩

/-- Addition modulo `q`, returning a canonical representative (no input canonicalization). -/
@[inline] def add (a b : Fp128) : Fp128 :=
  let s0 := addCarryLo a.lo b.lo 0
  let c0 := addCarryOut a.lo b.lo 0
  let s1 := addCarryLo a.hi b.hi c0
  let c1 := addCarryOut a.hi b.hi c0
  if c1 < 1 then canonicalizePair s0 s1
  else
    let r0 := addCarryLo s0 C_U64 0
    let rc := addCarryOut s0 C_U64 0
    let r1 := addCarryLo s1 0 rc
    let rc2 := addCarryOut s1 0 rc
    if rc2 < 1 then canonicalizePair r0 r1
    else ⟨r0 + C_U64, 0⟩

/-- Subtraction modulo `q`, returning a canonical representative. -/
@[inline] def sub (a b : Fp128) : Fp128 :=
  let x := canonicalize a
  let y := canonicalize b
  let d0 := subBorrowLo x.lo y.lo 0
  let b0 := subBorrowOut x.lo y.lo 0
  let d1 := subBorrowLo x.hi y.hi b0
  let b1 := subBorrowOut x.hi y.hi b0
  if b1 < 1 then ⟨d0, d1⟩
  else
    let r0 := subBorrowLo d0 C_U64 0
    let rb := subBorrowOut d0 C_U64 0
    let r1 := subBorrowLo d1 0 rb
    ⟨r0, r1⟩

/-- Additive inverse modulo `q`, returning a canonical representative. -/
@[inline] def neg (a : Fp128) : Fp128 :=
  let x := canonicalize a
  if x.lo < 1 then
    if x.hi < 1 then zero
    else
      let d0 := subBorrowLo Q_LO x.lo 0
      let b0 := subBorrowOut Q_LO x.lo 0
      let d1 := subBorrowLo Q_HI x.hi b0
      ⟨d0, d1⟩
  else
    let d0 := subBorrowLo Q_LO x.lo 0
    let b0 := subBorrowOut Q_LO x.lo 0
    let d1 := subBorrowLo Q_HI x.hi b0
    ⟨d0, d1⟩

/-- Reduce any 256-bit integer `r0 + r1·2^64 + r2·2^128 + r3·2^192` modulo `q = 2^128 - C`
via two Crandall folds (`2^128 ≡ C`). -/
@[inline] def reduce256 (r0 r1 r2 r3 : UInt64) : Fp128 :=
  let p2lo := mulWideLo r2 C_U64
  let p2hi := mulWideHi r2 C_U64
  let p3lo := mulWideLo r3 C_U64
  let p3hi := mulWideHi r3 C_U64
  let s0 := addCarryLo r0 p2lo 0
  let c0 := addCarryOut r0 p2lo 0
  let t1 := addCarryLo r1 p2hi c0
  let c1a := addCarryOut r1 p2hi c0
  let s1 := addCarryLo t1 p3lo 0
  let c1b := addCarryOut t1 p3lo 0
  let s2 := p3hi + c1a + c1b
  let f := s2 * C_U64
  let u0 := addCarryLo s0 f 0
  let uc0 := addCarryOut s0 f 0
  let u1 := addCarryLo s1 0 uc0
  let uc1 := addCarryOut s1 0 uc0
  if uc1 < 1 then canonicalizePair u0 u1
  else ⟨u0 + C_U64, 0⟩

/-- Multiplication modulo `q` via 2×2 schoolbook wide product + Crandall reduction. -/
def mul (a b : Fp128) : Fp128 :=
  let p00lo := mulWideLo a.lo b.lo
  let p00hi := mulWideHi a.lo b.lo
  let p01lo := mulWideLo a.lo b.hi
  let p01hi := mulWideHi a.lo b.hi
  let p10lo := mulWideLo a.hi b.lo
  let p10hi := mulWideHi a.hi b.lo
  let p11lo := mulWideLo a.hi b.hi
  let p11hi := mulWideHi a.hi b.hi
  let m1 := addCarryLo p00hi p01lo 0
  let mc1 := addCarryOut p00hi p01lo 0
  let r1 := addCarryLo m1 p10lo 0
  let mc2 := addCarryOut m1 p10lo 0
  let m2a := addCarryLo p01hi p10hi mc1
  let mc3 := addCarryOut p01hi p10hi mc1
  let r2 := addCarryLo m2a p11lo mc2
  let mc4 := addCarryOut m2a p11lo mc2
  let r3 := p11hi + mc3 + mc4
  reduce256 p00lo r1 r2 r3

/-- Dedicated squaring modulo `q` via 3 wide products (`lo²`, `lo·hi`, `hi²`), 1-bit doubling,
and Crandall reduction. -/
def sqr (a : Fp128) : Fp128 :=
  let p00hi := mulWideHi a.lo a.lo
  let p00lo := mulWideLo a.lo a.lo
  let p01hi := mulWideHi a.lo a.hi
  let p01lo := mulWideLo a.lo a.hi
  let p11hi := mulWideHi a.hi a.hi
  let p11lo := mulWideLo a.hi a.hi
  let d1 := addCarryLo p01lo p01lo 0
  let dc1 := addCarryOut p01lo p01lo 0
  let d2 := addCarryLo p01hi p01hi dc1
  let d3 := addCarryOut p01hi p01hi dc1
  let r1 := addCarryLo p00hi d1 0
  let c1 := addCarryOut p00hi d1 0
  let r2 := addCarryLo p11lo d2 c1
  let c2 := addCarryOut p11lo d2 c1
  let r3 := addCarryLo p11hi d3 c2
  reduce256 p00lo r1 r2 r3

/-- Multiply by `7` modulo `q` via two 64×64 wide products and a single Crandall fold
(`hiCarry * C < 7 * C < 2^34`). Works unconditionally for non-canonical inputs. -/
@[inline] def mul7 (a : Fp128) : Fp128 :=
  let p0hi := mulWideHi a.lo 7
  let p0lo := mulWideLo a.lo 7
  let p1hi := mulWideHi a.hi 7
  let p1lo := mulWideLo a.hi 7
  let s1 := addCarryLo p0hi p1lo 0
  let c1 := addCarryOut p0hi p1lo 0
  let s2 := p1hi + c1
  let f := s2 * C_U64
  let u0 := addCarryLo p0lo f 0
  let uc0 := addCarryOut p0lo f 0
  let u1 := addCarryLo s1 0 uc0
  let uc1 := addCarryOut s1 0 uc0
  if uc1 < 1 then canonicalizePair u0 u1
  else ⟨u0 + C_U64, 0⟩

/-- Repeated squaring `a ^ (2 ^ k)`. -/
def sqrN : Nat → Fp128 → Fp128
  | 0, a => a
  | k + 1, a => sqrN k (sqr a)

/-- Binary exponentiation with a `UInt64` exponent (`k` low bits). -/
def powU64Loop (acc base : Fp128) (e : UInt64) : Nat → Fp128
  | 0 => acc
  | k + 1 =>
    let acc' := if (e &&& 1) < 1 then acc else mul acc base
    powU64Loop acc' (sqr base) (e >>> 1) k

@[inline] def powU64 (a : Fp128) (e : UInt64) : Fp128 :=
  powU64Loop one a e 64

/-- Binary exponentiation `a ^ e (mod q)` for arbitrary `Nat` exponent `e`. -/
def powLoop (acc base : Fp128) : Nat → Fp128
  | 0 => acc
  | e + 1 =>
    let e' := e + 1
    let acc' := if e' % 2 = 1 then mul acc base else acc
    powLoop acc' (sqr base) (e' / 2)
termination_by e => e

def pow (a : Fp128) (e : Nat) : Fp128 := powLoop one a e

/-- Multiplicative inverse via Fermat's Little Theorem `a ^ (q - 2)` using pure `UInt64`
exponents (`q - 2 = (Q_LO - 2) + Q_HI * 2^64`). Returns `0` for `0`. -/
def inv (a : Fp128) : Fp128 :=
  mul (sqrN 64 (powU64 a Q_HI)) (powU64 a (Q_LO - 2))

instance : Zero Fp128 := ⟨zero⟩
instance : One Fp128 := ⟨one⟩
instance : Add Fp128 := ⟨add⟩
instance : Sub Fp128 := ⟨sub⟩
instance : Neg Fp128 := ⟨neg⟩
instance : Mul Fp128 := ⟨mul⟩
instance : Pow Fp128 Nat := ⟨pow⟩

/-! ## Canonicalization & Arithmetic Correctness Proofs -/

private theorem carry_zero_lt_one (c : UInt64) : (c < 1) ↔ c.toNat = 0 := by
  constructor
  · intro h; have := UInt64.lt_iff_toNat_lt.mp h; have h1 : (1 : UInt64).toNat = 1 := rfl; omega
  · intro h; apply UInt64.lt_iff_toNat_lt.mpr; have h1 : (1 : UInt64).toNat = 1 := rfl; omega

theorem rawNat_lt (a : Fp128) : a.rawNat < 2 ^ 128 := by
  unfold rawNat
  have h0 := UInt64.toNat_lt a.lo
  have h1 := UInt64.toNat_lt a.hi
  omega

theorem toNat_lt (a : Fp128) : a.toNat < modulus :=
  Nat.mod_lt _ (by decide)

theorem toNat_eq_rawNat_of_canonical {a : Fp128} (ha : a.Canonical) : a.toNat = a.rawNat :=
  Nat.mod_eq_of_lt ha

theorem eq_of_toNat_eq {a b : Fp128} (ha : a.Canonical) (hb : b.Canonical)
    (h : a.toNat = b.toNat) : a = b := by
  rw [toNat_eq_rawNat_of_canonical ha, toNat_eq_rawNat_of_canonical hb] at h
  unfold rawNat at h
  have ha0 := UInt64.toNat_lt a.lo
  have hb0 := UInt64.toNat_lt b.lo
  cases a; cases b
  dsimp only at h ha0 hb0
  congr 1
  · exact UInt64.toNat_inj.mp (by omega)
  · exact UInt64.toNat_inj.mp (by omega)

theorem canonicalizePair_spec (lo hi : UInt64) :
    (canonicalizePair lo hi).Canonical ∧
    (canonicalizePair lo hi).rawNat = (lo.toNat + hi.toNat * 2 ^ 64) % modulus := by
  have hlo := UInt64.toNat_lt lo
  have hhi := UInt64.toNat_lt hi
  unfold canonicalizePair Canonical rawNat
  by_cases h1 : Q_HI ≤ hi
  · have h1' : 2 ^ 64 - 1 ≤ hi.toNat := by rw [← qHi_toNat]; exact UInt64.le_iff_toNat_le.mp h1
    rw [ite_eq_left h1]
    by_cases h2 : Q_LO ≤ lo
    · have h2' : 2 ^ 64 - 1780711455 ≤ lo.toNat := by
        rw [← qLo_toNat]; exact UInt64.le_iff_toNat_le.mp h2
      rw [ite_eq_left h2]
      dsimp only
      rw [UInt64.toNat_sub, qLo_toNat, UInt64.toNat_zero]
      dsimp only [modulus, fp128Mod]
      exact ⟨by omega, by omega⟩
    · have h2' : lo.toNat < 2 ^ 64 - 1780711455 := by
        have := mt UInt64.le_iff_toNat_le.mpr h2; rw [qLo_toNat] at this; omega
      rw [ite_eq_right h2]
      dsimp only
      dsimp only [modulus, fp128Mod]
      exact ⟨by omega, by omega⟩
  · have h1' : hi.toNat < 2 ^ 64 - 1 := by
      have := mt UInt64.le_iff_toNat_le.mpr h1; rw [qHi_toNat] at this; omega
    rw [ite_eq_right h1]
    dsimp only
    dsimp only [modulus, fp128Mod]
    exact ⟨by omega, by omega⟩

theorem canonical_canonicalize (a : Fp128) : (canonicalize a).Canonical :=
  (canonicalizePair_spec a.lo a.hi).1

theorem toNat_canonicalize (a : Fp128) : (canonicalize a).toNat = a.toNat := by
  rw [toNat_eq_rawNat_of_canonical (canonical_canonicalize a)]
  exact (canonicalizePair_spec a.lo a.hi).2

theorem canonical_zero : zero.Canonical := by unfold Canonical rawNat zero; decide
theorem canonical_one : one.Canonical := by unfold Canonical rawNat one; decide
theorem canonical_ofUInt64 (x : UInt64) : (ofUInt64 x).Canonical := by
  unfold Canonical rawNat ofUInt64
  have := UInt64.toNat_lt x
  rw [UInt64.toNat_zero]
  dsimp only [modulus, fp128Mod]; omega

theorem canonical_ofNat (n : Nat) : (ofNat n).Canonical := by
  unfold Canonical rawNat ofNat
  dsimp only
  have hr : n % modulus < modulus := Nat.mod_lt n (by decide)
  rw [uint64_toNat_ofNat, uint64_toNat_ofNat]
  have h1 : n % modulus % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have h2 : n % modulus / 2 ^ 64 < 2 ^ 64 := by dsimp only [modulus, fp128Mod] at hr ⊢; omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  dsimp only [modulus, fp128Mod] at hr ⊢
  omega

theorem toNat_zero : zero.toNat = 0 := rfl
theorem toNat_one : one.toNat = 1 := rfl
theorem toNat_ofUInt64 (x : UInt64) : (ofUInt64 x).toNat = x.toNat := by
  rw [toNat_eq_rawNat_of_canonical (canonical_ofUInt64 x)]
  unfold rawNat ofUInt64; simp

theorem toNat_ofNat (n : Nat) : (ofNat n).toNat = n % modulus := by
  rw [toNat_eq_rawNat_of_canonical (canonical_ofNat n)]
  unfold rawNat ofNat
  dsimp only
  have hr : n % modulus < modulus := Nat.mod_lt n (by decide)
  rw [uint64_toNat_ofNat, uint64_toNat_ofNat]
  have h1 : n % modulus % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have h2 : n % modulus / 2 ^ 64 < 2 ^ 64 := by dsimp only [modulus, fp128Mod] at hr ⊢; omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  omega

theorem add_spec (a b : Fp128) :
    (add a b).Canonical ∧ (add a b).toNat = (a.toNat + b.toNat) % modulus := by
  unfold add
  dsimp only
  let s0 := addCarryLo a.lo b.lo 0
  let c0 := addCarryOut a.lo b.lo 0
  let s1 := addCarryLo a.hi b.hi c0
  let c1 := addCarryOut a.hi b.hi c0
  have h0 : s0.toNat + c0.toNat * 2 ^ 64 = a.lo.toNat + b.lo.toNat := by
    have h := addCarry_spec a.lo b.lo 0
    rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at h
    exact h
  have h1 : s1.toNat + c1.toNat * 2 ^ 64 = a.hi.toNat + b.hi.toNat + c0.toNat := by
    have h := addCarry_spec a.hi b.hi c0
    rw [carryOf_of_le_one (addCarryOut_le_one a.lo b.lo 0)] at h
    exact h
  have hsum : s0.toNat + s1.toNat * 2 ^ 64 + c1.toNat * 2 ^ 128 = a.rawNat + b.rawNat := by
    unfold rawNat; omega
  have hc1Le : c1.toNat ≤ 1 := addCarryOut_le_one a.hi b.hi c0
  by_cases hc1 : c1 < 1
  · rw [ite_eq_left hc1]
    have hc1z := (carry_zero_lt_one _).mp hc1
    rw [hc1z, Nat.zero_mul, Nat.add_zero] at hsum
    have hcp := canonicalizePair_spec s0 s1
    refine ⟨hcp.1, ?_⟩
    rw [toNat_eq_rawNat_of_canonical hcp.1, hcp.2, hsum, toNat, toNat, ← Nat.add_mod]
  · rw [ite_eq_right hc1]
    have hc1ne := mt (carry_zero_lt_one _).mpr hc1
    have hc1eq : c1.toNat = 1 := by omega
    rw [hc1eq, Nat.one_mul] at hsum
    let r0 := addCarryLo s0 C_U64 0
    let rc := addCarryOut s0 C_U64 0
    let r1 := addCarryLo s1 0 rc
    let rc2 := addCarryOut s1 0 rc
    have hr0 : r0.toNat + rc.toNat * 2 ^ 64 = s0.toNat + 1780711455 := by
      have h := addCarry_spec s0 C_U64 0
      rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero, c_toNat] at h
      exact h
    have hr1 : r1.toNat + rc2.toNat * 2 ^ 64 = s1.toNat + rc.toNat := by
      have h := addCarry_spec s1 0 rc
      rw [carryOf_of_le_one (addCarryOut_le_one s0 C_U64 0), UInt64.toNat_zero, Nat.add_zero] at h
      exact h
    have hrc2Le : rc2.toNat ≤ 1 := addCarryOut_le_one s1 0 rc
    have hrsum : r0.toNat + r1.toNat * 2 ^ 64 + rc2.toNat * 2 ^ 128 =
        s0.toNat + s1.toNat * 2 ^ 64 + 1780711455 := by
      omega
    have hmodEq : (r0.toNat + r1.toNat * 2 ^ 64 + rc2.toNat * 2 ^ 128) % modulus =
        (a.toNat + b.toNat) % modulus := by
      have hrel : a.rawNat + b.rawNat =
          (s0.toNat + s1.toNat * 2 ^ 64 + 1780711455) + modulus := by
        dsimp only [modulus, fp128Mod]; omega
      rw [hrsum, toNat, toNat, ← Nat.add_mod, hrel, Nat.add_mod_right]
    by_cases hrc2 : rc2 < 1
    · rw [ite_eq_left hrc2]
      have hrc2z := (carry_zero_lt_one _).mp hrc2
      rw [hrc2z, Nat.zero_mul, Nat.add_zero] at hmodEq
      have hcp := canonicalizePair_spec r0 r1
      exact ⟨hcp.1, by rw [toNat_eq_rawNat_of_canonical hcp.1, hcp.2, hmodEq]⟩
    · rw [ite_eq_right hrc2]
      have hrc2ne := mt (carry_zero_lt_one _).mpr hrc2
      have hrc2eq : rc2.toNat = 1 := by omega
      rw [hrc2eq, Nat.one_mul] at hmodEq
      have hs0Lt := UInt64.toNat_lt s0
      have hs1Lt := UInt64.toNat_lt s1
      have hr0Lt := UInt64.toNat_lt r0
      have hr1Lt := UInt64.toNat_lt r1
      have hr10 : r1.toNat = 0 := by omega
      have hr0Small : r0.toNat < 1780711455 := by omega
      have haddN : (r0 + C_U64).toNat = r0.toNat + 1780711455 := by
        rw [UInt64.toNat_add, c_toNat]; exact Nat.mod_eq_of_lt (by omega)
      have hcan : (⟨r0 + C_U64, 0⟩ : Fp128).Canonical := by
        unfold Canonical rawNat; dsimp only; rw [haddN, UInt64.toNat_zero]
        dsimp only [modulus, fp128Mod]; omega
      refine ⟨hcan, ?_⟩
      rw [toNat_eq_rawNat_of_canonical hcan]
      unfold rawNat; dsimp only
      rw [haddN, UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero, ← hmodEq, hr10]
      dsimp only [modulus, fp128Mod]
      omega

theorem canonical_add (a b : Fp128) : (add a b).Canonical := (add_spec a b).1

theorem toNat_add (a b : Fp128) : (add a b).toNat = (a.toNat + b.toNat) % modulus :=
  (add_spec a b).2

theorem canonical_sub (a b : Fp128) : (sub a b).Canonical := by
  unfold sub Canonical rawNat
  dsimp only
  let x := canonicalize a
  let y := canonicalize b
  have hxC : x.rawNat < modulus := (canonicalizePair_spec a.lo a.hi).1
  have hyC : y.rawNat < modulus := (canonicalizePair_spec b.lo b.hi).1
  have h0 := subBorrow_spec x.lo y.lo 0
  rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at h0
  have h1 := subBorrow_spec x.hi y.hi (subBorrowOut x.lo y.lo 0)
  have hb0N := subBorrowOut_toNat x.lo y.lo 0
  have hb0Car : carryOf (subBorrowOut x.lo y.lo 0).toNat = (subBorrowOut x.lo y.lo 0).toNat := by
    unfold carryOf; split at hb0N <;> simp [hb0N]
  rw [hb0Car] at h1
  have hdiff : (subBorrowLo x.lo y.lo 0).toNat + (subBorrowLo x.hi y.hi (subBorrowOut x.lo y.lo 0)).toNat * 2 ^ 64 +
      y.rawNat = x.rawNat + (subBorrowOut x.hi y.hi (subBorrowOut x.lo y.lo 0)).toNat * 2 ^ 128 := by
    unfold rawNat; omega
  have hb1N := subBorrowOut_toNat x.hi y.hi (subBorrowOut x.lo y.lo 0)
  have hb1Le : (subBorrowOut x.hi y.hi (subBorrowOut x.lo y.lo 0)).toNat ≤ 1 := by
    split at hb1N <;> omega
  by_cases hb1 : subBorrowOut x.hi y.hi (subBorrowOut x.lo y.lo 0) < 1
  · rw [ite_eq_left hb1]
    have hb1z := (carry_zero_lt_one _).mp hb1
    rw [hb1z, Nat.zero_mul, Nat.add_zero] at hdiff
    dsimp only
    change (subBorrowLo x.lo y.lo 0).toNat + (subBorrowLo x.hi y.hi (subBorrowOut x.lo y.lo 0)).toNat * 2 ^ 64 < modulus
    omega
  · rw [ite_eq_right hb1]
    have hb1ne := mt (carry_zero_lt_one _).mpr hb1
    have hb1eq : (subBorrowOut x.hi y.hi (subBorrowOut x.lo y.lo 0)).toNat = 1 := by omega
    rw [hb1eq, Nat.one_mul] at hdiff
    let d0 := subBorrowLo x.lo y.lo 0
    let d1 := subBorrowLo x.hi y.hi (subBorrowOut x.lo y.lo 0)
    have hd0Lt := UInt64.toNat_lt d0
    have hd1Lt := UInt64.toNat_lt d1
    have hdiff' : d0.toNat + d1.toNat * 2 ^ 64 + y.rawNat = x.rawNat + 2 ^ 128 := hdiff
    have hr0 := subBorrow_spec d0 C_U64 0
    rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero, c_toNat] at hr0
    have hr1 := subBorrow_spec d1 0 (subBorrowOut d0 C_U64 0)
    have hrbN := subBorrowOut_toNat d0 C_U64 0
    rw [c_toNat, show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at hrbN
    have hrbCar : carryOf (subBorrowOut d0 C_U64 0).toNat = (subBorrowOut d0 C_U64 0).toNat := by
      unfold carryOf; split at hrbN <;> simp [hrbN]
    rw [hrbCar, UInt64.toNat_zero, Nat.add_zero] at hr1
    have hnoUn : (subBorrowOut d1 0 (subBorrowOut d0 C_U64 0)).toNat = 0 := by
      have hrb1 := subBorrowOut_toNat d1 0 (subBorrowOut d0 C_U64 0)
      rw [UInt64.toNat_zero, hrbCar, Nat.zero_add] at hrb1
      dsimp only [modulus, fp128Mod] at hxC hyC
      split at hrb1 <;> (try split at hrbN) <;> omega
    rw [hnoUn, Nat.zero_mul, Nat.add_zero] at hr1
    dsimp only
    change (subBorrowLo d0 C_U64 0).toNat + (subBorrowLo d1 0 (subBorrowOut d0 C_U64 0)).toNat * 2 ^ 64 < modulus
    dsimp only [modulus, fp128Mod] at hxC hyC ⊢
    omega

theorem toNat_sub (a b : Fp128) : (sub a b).toNat = (a.toNat + modulus - b.toNat) % modulus := by
  rw [toNat_eq_rawNat_of_canonical (canonical_sub a b)]
  unfold sub rawNat
  dsimp only
  let x := canonicalize a
  let y := canonicalize b
  have hx := canonicalizePair_spec a.lo a.hi
  have hy := canonicalizePair_spec b.lo b.hi
  have hxC : x.rawNat < modulus := hx.1
  have hyC : y.rawNat < modulus := hy.1
  have hxE : x.rawNat = a.toNat := hx.2
  have hyE : y.rawNat = b.toNat := hy.2
  have h0 := subBorrow_spec x.lo y.lo 0
  rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at h0
  have h1 := subBorrow_spec x.hi y.hi (subBorrowOut x.lo y.lo 0)
  have hb0N := subBorrowOut_toNat x.lo y.lo 0
  have hb0Car : carryOf (subBorrowOut x.lo y.lo 0).toNat = (subBorrowOut x.lo y.lo 0).toNat := by
    unfold carryOf; split at hb0N <;> simp [hb0N]
  rw [hb0Car] at h1
  have hdiff : (subBorrowLo x.lo y.lo 0).toNat + (subBorrowLo x.hi y.hi (subBorrowOut x.lo y.lo 0)).toNat * 2 ^ 64 +
      y.rawNat = x.rawNat + (subBorrowOut x.hi y.hi (subBorrowOut x.lo y.lo 0)).toNat * 2 ^ 128 := by
    unfold rawNat; omega
  have hb1N := subBorrowOut_toNat x.hi y.hi (subBorrowOut x.lo y.lo 0)
  have hb1Le : (subBorrowOut x.hi y.hi (subBorrowOut x.lo y.lo 0)).toNat ≤ 1 := by
    split at hb1N <;> omega
  by_cases hb1 : subBorrowOut x.hi y.hi (subBorrowOut x.lo y.lo 0) < 1
  · rw [ite_eq_left hb1]
    have hb1z := (carry_zero_lt_one _).mp hb1
    rw [hb1z, Nat.zero_mul, Nat.add_zero] at hdiff
    dsimp only
    change (subBorrowLo x.lo y.lo 0).toNat + (subBorrowLo x.hi y.hi (subBorrowOut x.lo y.lo 0)).toNat * 2 ^ 64 =
      (a.toNat + modulus - b.toNat) % modulus
    rw [← hxE, ← hyE]
    dsimp only [modulus, fp128Mod] at hxC hyC ⊢
    omega
  · rw [ite_eq_right hb1]
    have hb1ne := mt (carry_zero_lt_one _).mpr hb1
    have hb1eq : (subBorrowOut x.hi y.hi (subBorrowOut x.lo y.lo 0)).toNat = 1 := by omega
    rw [hb1eq, Nat.one_mul] at hdiff
    let d0 := subBorrowLo x.lo y.lo 0
    let d1 := subBorrowLo x.hi y.hi (subBorrowOut x.lo y.lo 0)
    have hd0Lt := UInt64.toNat_lt d0
    have hd1Lt := UInt64.toNat_lt d1
    have hdiff' : d0.toNat + d1.toNat * 2 ^ 64 + y.rawNat = x.rawNat + 2 ^ 128 := hdiff
    have hr0 := subBorrow_spec d0 C_U64 0
    rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero, c_toNat] at hr0
    have hr1 := subBorrow_spec d1 0 (subBorrowOut d0 C_U64 0)
    have hrbN := subBorrowOut_toNat d0 C_U64 0
    rw [c_toNat, show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at hrbN
    have hrbCar : carryOf (subBorrowOut d0 C_U64 0).toNat = (subBorrowOut d0 C_U64 0).toNat := by
      unfold carryOf; split at hrbN <;> simp [hrbN]
    rw [hrbCar, UInt64.toNat_zero, Nat.add_zero] at hr1
    have hnoUn : (subBorrowOut d1 0 (subBorrowOut d0 C_U64 0)).toNat = 0 := by
      have hrb1 := subBorrowOut_toNat d1 0 (subBorrowOut d0 C_U64 0)
      rw [UInt64.toNat_zero, hrbCar, Nat.zero_add] at hrb1
      dsimp only [modulus, fp128Mod] at hxC hyC
      split at hrb1 <;> (try split at hrbN) <;> omega
    rw [hnoUn, Nat.zero_mul, Nat.add_zero] at hr1
    dsimp only
    change (subBorrowLo d0 C_U64 0).toNat + (subBorrowLo d1 0 (subBorrowOut d0 C_U64 0)).toNat * 2 ^ 64 =
      (a.toNat + modulus - b.toNat) % modulus
    rw [← hxE, ← hyE]
    dsimp only [modulus, fp128Mod] at hxC hyC ⊢
    omega

theorem neg_eq_sub_zero (a : Fp128) : neg a = sub zero a := by
  let x := canonicalize a
  have hx := canonicalizePair_spec a.lo a.hi
  have hxC : x.rawNat < modulus := hx.1
  have hxE : x.rawNat = a.toNat := hx.2
  have hsubZero : ∀ (hxPos : 0 < x.rawNat),
      let d0 := subBorrowLo Q_LO x.lo 0
      let b0 := subBorrowOut Q_LO x.lo 0
      let d1 := subBorrowLo Q_HI x.hi b0
      (⟨d0, d1⟩ : Fp128).Canonical ∧ (⟨d0, d1⟩ : Fp128).rawNat = modulus - x.rawNat := by
    intro hxPos
    have h0 := subBorrow_spec Q_LO x.lo 0
    rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero, qLo_toNat] at h0
    have h1 := subBorrow_spec Q_HI x.hi (subBorrowOut Q_LO x.lo 0)
    have hb0N := subBorrowOut_toNat Q_LO x.lo 0
    rw [qLo_toNat, show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at hb0N
    have hb0Car : carryOf (subBorrowOut Q_LO x.lo 0).toNat = (subBorrowOut Q_LO x.lo 0).toNat := by
      unfold carryOf; split at hb0N <;> simp [hb0N]
    rw [hb0Car, qHi_toNat] at h1
    have hnoUn : (subBorrowOut Q_HI x.hi (subBorrowOut Q_LO x.lo 0)).toNat = 0 := by
      have hrb := subBorrowOut_toNat Q_HI x.hi (subBorrowOut Q_LO x.lo 0)
      rw [qHi_toNat, hb0Car] at hrb
      unfold rawNat at hxC
      dsimp only [modulus, fp128Mod] at hxC
      have hxlo := UInt64.toNat_lt x.lo
      have hxhi := UInt64.toNat_lt x.hi
      split at hrb <;> (try split at hb0N) <;> omega
    rw [hnoUn, Nat.zero_mul, Nat.add_zero] at h1
    unfold Canonical rawNat at hxC hxPos ⊢
    dsimp only [modulus, fp128Mod] at hxC ⊢
    exact ⟨by omega, by omega⟩
  unfold neg
  dsimp only
  by_cases hlo : x.lo < 1
  · rw [ite_eq_left hlo]
    have hlo0 := (carry_zero_lt_one _).mp hlo
    by_cases hhi : x.hi < 1
    · rw [ite_eq_left hhi]
      have hhi0 := (carry_zero_lt_one _).mp hhi
      have ha0 : a.toNat = 0 := by rw [← hxE]; unfold rawNat; omega
      apply eq_of_toNat_eq canonical_zero (canonical_sub zero a)
      rw [toNat_zero, toNat_sub, toNat_zero, ha0, Nat.zero_add, Nat.sub_zero, Nat.mod_self]
    · rw [ite_eq_right hhi]
      have hhiNe := mt (carry_zero_lt_one _).mpr hhi
      have hxPos : 0 < x.rawNat := by unfold rawNat; omega
      obtain ⟨hc, hr⟩ := hsubZero hxPos
      apply eq_of_toNat_eq hc (canonical_sub zero a)
      rw [toNat_eq_rawNat_of_canonical hc, hr, toNat_sub, toNat_zero, Nat.zero_add, ← hxE,
        Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right hlo]
    have hloNe := mt (carry_zero_lt_one _).mpr hlo
    have hxPos : 0 < x.rawNat := by unfold rawNat; omega
    obtain ⟨hc, hr⟩ := hsubZero hxPos
    apply eq_of_toNat_eq hc (canonical_sub zero a)
    rw [toNat_eq_rawNat_of_canonical hc, hr, toNat_sub, toNat_zero, Nat.zero_add, ← hxE,
      Nat.mod_eq_of_lt (by omega)]

theorem canonical_neg (a : Fp128) : (neg a).Canonical := by
  rw [neg_eq_sub_zero]; exact canonical_sub zero a

theorem toNat_neg (a : Fp128) : (neg a).toNat = (modulus - a.toNat) % modulus := by
  rw [neg_eq_sub_zero, toNat_sub, toNat_zero, Nat.zero_add]

theorem reduce256_spec (r0 r1 r2 r3 : UInt64) :
    (reduce256 r0 r1 r2 r3).Canonical ∧
    (reduce256 r0 r1 r2 r3).toNat =
      (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192) % modulus := by
  unfold reduce256
  dsimp only
  have hr0 := UInt64.toNat_lt r0
  have hr1 := UInt64.toNat_lt r1
  have hr2 := UInt64.toNat_lt r2
  have hr3 := UInt64.toNat_lt r3
  have hp2 := mulWide_spec r2 C_U64
  have hp3 := mulWide_spec r3 C_U64
  rw [c_toNat] at hp2 hp3
  have hp2hiLt : (mulWideHi r2 C_U64).toNat < 1780711455 := by omega
  have hp3hiLt : (mulWideHi r3 C_U64).toNat < 1780711455 := by omega
  -- Stage 1: `s0 + s1*2^64 + s2*2^128 = (r0 + r1*2^64) + (r2 + r3*2^64) * C`
  let s0 := addCarryLo r0 (mulWideLo r2 C_U64) 0
  let c0 := addCarryOut r0 (mulWideLo r2 C_U64) 0
  let t1 := addCarryLo r1 (mulWideHi r2 C_U64) c0
  let c1a := addCarryOut r1 (mulWideHi r2 C_U64) c0
  let s1 := addCarryLo t1 (mulWideLo r3 C_U64) 0
  let c1b := addCarryOut t1 (mulWideLo r3 C_U64) 0
  let s2 := mulWideHi r3 C_U64 + c1a + c1b
  have hs0 : s0.toNat + c0.toNat * 2 ^ 64 = r0.toNat + (mulWideLo r2 C_U64).toNat := by
    have h := addCarry_spec r0 (mulWideLo r2 C_U64) 0
    rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at h
    exact h
  have hc0Le : c0.toNat ≤ 1 := addCarryOut_le_one r0 (mulWideLo r2 C_U64) 0
  have hc0Car : carryOf c0.toNat = c0.toNat := by unfold carryOf; split <;> omega
  have ht1 : t1.toNat + c1a.toNat * 2 ^ 64 = r1.toNat + (mulWideHi r2 C_U64).toNat + c0.toNat := by
    have h := addCarry_spec r1 (mulWideHi r2 C_U64) c0
    rw [hc0Car] at h; exact h
  have hc1aLe : c1a.toNat ≤ 1 := addCarryOut_le_one r1 (mulWideHi r2 C_U64) c0
  have hs1 : s1.toNat + c1b.toNat * 2 ^ 64 = t1.toNat + (mulWideLo r3 C_U64).toNat := by
    have h := addCarry_spec t1 (mulWideLo r3 C_U64) 0
    rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at h
    exact h
  have hc1bLe : c1b.toNat ≤ 1 := addCarryOut_le_one t1 (mulWideLo r3 C_U64) 0
  have hs2N : s2.toNat = (mulWideHi r3 C_U64).toNat + c1a.toNat + c1b.toNat := by
    dsimp only [s2]
    rw [UInt64.toNat_add, UInt64.toNat_add]
    omega
  have hs2Lt : s2.toNat ≤ 1780711456 := by omega
  have hstage1 : s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128 =
      r0.toNat + r1.toNat * 2 ^ 64 + (r2.toNat + r3.toNat * 2 ^ 64) * 1780711455 := by
    omega
  -- Stage 2: fold `s2 * 2^128 ≡ s2 * C`
  let f := s2 * C_U64
  have hfN : f.toNat = s2.toNat * 1780711455 := by
    dsimp only [f]
    rw [UInt64.toNat_mul, c_toNat]
    have hmul : s2.toNat * 1780711455 < 2 ^ 64 := by
      have := Nat.mul_le_mul_right 1780711455 hs2Lt
      omega
    exact Nat.mod_eq_of_lt hmul
  have hfLt : f.toNat ≤ 1780711456 * 1780711455 := by
    rw [hfN]; exact Nat.mul_le_mul_right 1780711455 hs2Lt
  let u0 := addCarryLo s0 f 0
  let uc0 := addCarryOut s0 f 0
  let u1 := addCarryLo s1 0 uc0
  let uc1 := addCarryOut s1 0 uc0
  have hu0 : u0.toNat + uc0.toNat * 2 ^ 64 = s0.toNat + f.toNat := by
    have h := addCarry_spec s0 f 0
    rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at h
    exact h
  have huc0Le : uc0.toNat ≤ 1 := addCarryOut_le_one s0 f 0
  have huc0Car : carryOf uc0.toNat = uc0.toNat := by unfold carryOf; split <;> omega
  have hu1 : u1.toNat + uc1.toNat * 2 ^ 64 = s1.toNat + uc0.toNat := by
    have h := addCarry_spec s1 0 uc0
    rw [huc0Car, UInt64.toNat_zero, Nat.add_zero] at h
    exact h
  have huc1Le : uc1.toNat ≤ 1 := addCarryOut_le_one s1 0 uc0
  have hstage2 : u0.toNat + u1.toNat * 2 ^ 64 + uc1.toNat * 2 ^ 128 =
      s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 1780711455 := by
    omega
  -- Congruence `r0 + r1*2^64 + r2*2^128 + r3*2^192 ≡ s0 + s1*2^64 + s2*C (mod q)`.
  have hmodEq : (u0.toNat + u1.toNat * 2 ^ 64 + uc1.toNat * 2 ^ 128) % modulus =
      (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192) % modulus := by
    have hC : 2 ^ 128 = 1780711455 + modulus := by decide
    have hstepA : (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192) % modulus =
        (r0.toNat + r1.toNat * 2 ^ 64 + (r2.toNat + r3.toNat * 2 ^ 64) * 1780711455) % modulus := by
      have heq : r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192 =
          (r0.toNat + r1.toNat * 2 ^ 64 + (r2.toNat + r3.toNat * 2 ^ 64) * 1780711455) +
          (r2.toNat + r3.toNat * 2 ^ 64) * modulus := by
        have h192 : 2 ^ 192 = 2 ^ 64 * 2 ^ 128 := by decide
        have hpair : r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192 = (r2.toNat + r3.toNat * 2 ^ 64) * 2 ^ 128 := by
          rw [h192, ← Nat.mul_assoc r3.toNat (2 ^ 64) (2 ^ 128), ← Nat.add_mul]
        rw [Nat.add_assoc (r0.toNat + r1.toNat * 2 ^ 64), hpair, hC, Nat.mul_add, ← Nat.add_assoc]
      rw [heq, Nat.add_mul_mod_self_right]
    have hstepB : (s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128) % modulus =
        (s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 1780711455) % modulus := by
      have heq : s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128 =
          (s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 1780711455) + s2.toNat * modulus := by
        rw [hC, Nat.mul_add, ← Nat.add_assoc]
      rw [heq, Nat.add_mul_mod_self_right]
    rw [hstage2, ← hstepB, hstage1, ← hstepA]
  by_cases huc : uc1 < 1
  · rw [ite_eq_left huc]
    have huc0 := (carry_zero_lt_one _).mp huc
    rw [huc0, Nat.zero_mul, Nat.add_zero] at hmodEq
    have hcp := canonicalizePair_spec u0 u1
    exact ⟨hcp.1, by rw [toNat_eq_rawNat_of_canonical hcp.1, hcp.2, hmodEq]⟩
  · rw [ite_eq_right huc]
    have hucNe := mt (carry_zero_lt_one _).mpr huc
    have huc1 : uc1.toNat = 1 := by omega
    rw [huc1, Nat.one_mul] at hmodEq
    have hs0Lt := UInt64.toNat_lt s0
    have hs1Lt := UInt64.toNat_lt s1
    have hu0Lt := UInt64.toNat_lt u0
    have hu1Lt := UInt64.toNat_lt u1
    -- Since `uc1 = 1`, `u1 = 0` and `u0 < f ≤ 1780711456 * 1780711455 < 2^62`.
    have hu10 : u1.toNat = 0 := by omega
    have hu0Small : u0.toNat < 1780711456 * 1780711455 := by omega
    have haddN : (u0 + C_U64).toNat = u0.toNat + 1780711455 := by
      rw [UInt64.toNat_add, c_toNat]; exact Nat.mod_eq_of_lt (by omega)
    have hcan : (⟨u0 + C_U64, 0⟩ : Fp128).Canonical := by
      unfold Canonical rawNat; dsimp only; rw [haddN, UInt64.toNat_zero]
      dsimp only [modulus, fp128Mod]; omega
    refine ⟨hcan, ?_⟩
    rw [toNat_eq_rawNat_of_canonical hcan]
    unfold rawNat; dsimp only; rw [haddN, UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero, ← hmodEq, hu10]
    dsimp only [modulus, fp128Mod]
    omega

theorem canonical_mul (a b : Fp128) : (mul a b).Canonical := (reduce256_spec _ _ _ _).1

theorem toNat_mul (a b : Fp128) : (mul a b).toNat = (a.toNat * b.toNat) % modulus := by
  unfold mul
  dsimp only
  rw [(reduce256_spec _ _ _ _).2]
  have h00 := mulWide_spec a.lo b.lo
  have h01 := mulWide_spec a.lo b.hi
  have h10 := mulWide_spec a.hi b.lo
  have h11 := mulWide_spec a.hi b.hi
  have ha0 := UInt64.toNat_lt a.lo
  have ha1 := UInt64.toNat_lt a.hi
  have hb0 := UInt64.toNat_lt b.lo
  have hb1 := UInt64.toNat_lt b.hi
  have hm1 := addCarry_spec (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0
  rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at hm1
  have hmc1Le := addCarryOut_le_one (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0
  have hmc1Car : carryOf (addCarryOut (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0).toNat =
      (addCarryOut (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0).toNat := by
    unfold carryOf; split <;> omega
  have hr1 := addCarry_spec (addCarryLo (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0)
    (mulWideLo a.hi b.lo) 0
  rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at hr1
  have hmc2Le := addCarryOut_le_one (addCarryLo (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0)
    (mulWideLo a.hi b.lo) 0
  have hmc2Car : carryOf (addCarryOut (addCarryLo (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0)
      (mulWideLo a.hi b.lo) 0).toNat =
      (addCarryOut (addCarryLo (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0)
        (mulWideLo a.hi b.lo) 0).toNat := by
    unfold carryOf; split <;> omega
  have hm2a := addCarry_spec (mulWideHi a.lo b.hi) (mulWideHi a.hi b.lo)
    (addCarryOut (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0)
  rw [hmc1Car] at hm2a
  have hmc3Le := addCarryOut_le_one (mulWideHi a.lo b.hi) (mulWideHi a.hi b.lo)
    (addCarryOut (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0)
  have hr2 := addCarry_spec
    (addCarryLo (mulWideHi a.lo b.hi) (mulWideHi a.hi b.lo)
      (addCarryOut (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0))
    (mulWideLo a.hi b.hi)
    (addCarryOut (addCarryLo (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0) (mulWideLo a.hi b.lo) 0)
  rw [hmc2Car] at hr2
  have hmc4Le := addCarryOut_le_one
    (addCarryLo (mulWideHi a.lo b.hi) (mulWideHi a.hi b.lo)
      (addCarryOut (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0))
    (mulWideLo a.hi b.hi)
    (addCarryOut (addCarryLo (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0) (mulWideLo a.hi b.lo) 0)
  have hprod : a.rawNat * b.rawNat =
      a.lo.toNat * b.lo.toNat +
      (a.lo.toNat * b.hi.toNat + a.hi.toNat * b.lo.toNat) * 2 ^ 64 +
      a.hi.toNat * b.hi.toNat * 2 ^ 128 := by
    unfold rawNat
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul]
    have hm1 : a.lo.toNat * (b.hi.toNat * 2 ^ 64) = a.lo.toNat * b.hi.toNat * 2 ^ 64 :=
      (Nat.mul_assoc _ _ _).symm
    have hm2 : a.hi.toNat * 2 ^ 64 * b.lo.toNat = a.hi.toNat * b.lo.toNat * 2 ^ 64 :=
      Nat.mul_right_comm _ _ _
    have h128 : a.hi.toNat * 2 ^ 64 * (b.hi.toNat * 2 ^ 64) = a.hi.toNat * b.hi.toNat * 2 ^ 128 := by
      calc a.hi.toNat * 2 ^ 64 * (b.hi.toNat * 2 ^ 64)
        _ = a.hi.toNat * b.hi.toNat * (2 ^ 64 * 2 ^ 64) := by
          rw [Nat.mul_assoc a.hi.toNat, Nat.mul_left_comm (2 ^ 64) b.hi.toNat, ← Nat.mul_assoc]
        _ = a.hi.toNat * b.hi.toNat * 2 ^ 128 := by rfl
    rw [hm1, hm2, h128]; omega
  have hprodLt : a.rawNat * b.rawNat < 2 ^ 256 := by
    have := Nat.mul_lt_mul_of_lt_of_lt (rawNat_lt a) (rawNat_lt b)
    exact Nat.lt_of_lt_of_le this (by decide)
  have hr3NoOv : (mulWideHi a.hi b.hi).toNat +
      (addCarryOut (mulWideHi a.lo b.hi) (mulWideHi a.hi b.lo)
        (addCarryOut (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0)).toNat +
      (addCarryOut
        (addCarryLo (mulWideHi a.lo b.hi) (mulWideHi a.hi b.lo)
          (addCarryOut (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0))
        (mulWideLo a.hi b.hi)
        (addCarryOut (addCarryLo (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0) (mulWideLo a.hi b.lo) 0)).toNat < 2 ^ 64 := by
    omega
  have hr3N : (mulWideHi a.hi b.hi +
      addCarryOut (mulWideHi a.lo b.hi) (mulWideHi a.hi b.lo)
        (addCarryOut (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0) +
      addCarryOut
        (addCarryLo (mulWideHi a.lo b.hi) (mulWideHi a.hi b.lo)
          (addCarryOut (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0))
        (mulWideLo a.hi b.hi)
        (addCarryOut (addCarryLo (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0) (mulWideLo a.hi b.lo) 0)).toNat =
      (mulWideHi a.hi b.hi).toNat +
      (addCarryOut (mulWideHi a.lo b.hi) (mulWideHi a.hi b.lo)
        (addCarryOut (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0)).toNat +
      (addCarryOut
        (addCarryLo (mulWideHi a.lo b.hi) (mulWideHi a.hi b.lo)
          (addCarryOut (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0))
        (mulWideLo a.hi b.hi)
        (addCarryOut (addCarryLo (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0) (mulWideLo a.hi b.lo) 0)).toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add]; omega
  have h256 : (mulWideLo a.lo b.lo).toNat +
      (addCarryLo (addCarryLo (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0) (mulWideLo a.hi b.lo) 0).toNat * 2 ^ 64 +
      (addCarryLo (addCarryLo (mulWideHi a.lo b.hi) (mulWideHi a.hi b.lo)
        (addCarryOut (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0)) (mulWideLo a.hi b.hi)
        (addCarryOut (addCarryLo (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0) (mulWideLo a.hi b.lo) 0)).toNat * 2 ^ 128 +
      (mulWideHi a.hi b.hi +
        addCarryOut (mulWideHi a.lo b.hi) (mulWideHi a.hi b.lo)
          (addCarryOut (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0) +
        addCarryOut
          (addCarryLo (mulWideHi a.lo b.hi) (mulWideHi a.hi b.lo)
            (addCarryOut (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0))
          (mulWideLo a.hi b.hi)
          (addCarryOut (addCarryLo (mulWideHi a.lo b.lo) (mulWideLo a.lo b.hi) 0) (mulWideLo a.hi b.lo) 0)).toNat * 2 ^ 192 =
      a.rawNat * b.rawNat := by
    rw [hr3N, hprod]; omega
  rw [h256, toNat, toNat, ← Nat.mul_mod]

theorem canonical_sqr (a : Fp128) : (sqr a).Canonical := by
  unfold sqr; exact (reduce256_spec _ _ _ _).1

private theorem sqr_combine {B p00l p00h p01l p01h p11l p11h d1 dc1 d2 d3 r1 c1 r2 c2 r3 c3
    alo ahi : Nat}
    (h00 : p00l + p00h * B = alo * alo)
    (h01 : p01l + p01h * B = alo * ahi)
    (h11 : p11l + p11h * B = ahi * ahi)
    (hd1 : d1 + dc1 * B = p01l + p01l)
    (hd2 : d2 + d3 * B = p01h + p01h + dc1)
    (hr1 : r1 + c1 * B = p00h + d1)
    (hr2 : r2 + c2 * B = p11l + d2 + c1)
    (hr3 : r3 + c3 * B = p11h + d3 + c2) :
    p00l + r1 * B + r2 * (B * B) + r3 * (B * B * B) + c3 * (B * B * B * B) =
      (alo + ahi * B) * (alo + ahi * B) := by
  have hd : d1 + d2 * B + d3 * (B * B) = 2 * (alo * ahi) := by
    calc d1 + d2 * B + d3 * (B * B)
      _ = d1 + (d2 + d3 * B) * B := by
        rw [← Nat.mul_assoc d3 B B, Nat.add_assoc d1, ← Nat.add_mul]
      _ = (d1 + dc1 * B) + (p01h + p01h) * B := by
        rw [hd2, Nat.add_mul, Nat.add_comm ((p01h + p01h) * B), ← Nat.add_assoc]
      _ = (p01l + p01h * B) + (p01l + p01h * B) := by
        rw [hd1, Nat.add_mul, Nat.add_add_add_comm]
      _ = 2 * (alo * ahi) := by rw [h01, ← Nat.two_mul]
  have hr : r1 + r2 * B + r3 * (B * B) + c3 * (B * B * B) =
      (p00h + d1) + (p11l + d2) * B + (p11h + d3) * (B * B) := by
    have hc3B : c3 * (B * B * B) = c3 * B * (B * B) := by
      rw [Nat.mul_assoc B B B, ← Nat.mul_assoc c3 B (B * B)]
    calc r1 + r2 * B + r3 * (B * B) + c3 * (B * B * B)
      _ = r1 + r2 * B + (r3 + c3 * B) * (B * B) := by
        rw [hc3B, Nat.add_assoc (r1 + r2 * B), ← Nat.add_mul]
      _ = (r1 + (r2 + c2 * B) * B) + (p11h + d3) * (B * B) := by
        rw [hr3, Nat.add_mul, Nat.add_comm ((p11h + d3) * (B * B)), ← Nat.add_assoc,
          ← Nat.mul_assoc c2 B B, Nat.add_assoc r1, ← Nat.add_mul]
      _ = (r1 + c1 * B) + (p11l + d2) * B + (p11h + d3) * (B * B) := by
        rw [hr2, Nat.add_mul, Nat.add_comm ((p11l + d2) * B), ← Nat.add_assoc r1]
      _ = (p00h + d1) + (p11l + d2) * B + (p11h + d3) * (B * B) := by rw [hr1]
  have h1 : p00l + r1 * B + r2 * (B * B) + r3 * (B * B * B) + c3 * (B * B * B * B) =
      p00l + (r1 + r2 * B + r3 * (B * B) + c3 * (B * B * B)) * B := by
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have h2 : p00l + ((p00h + d1) + (p11l + d2) * B + (p11h + d3) * (B * B)) * B =
      (p00l + p00h * B) + (d1 + d2 * B + d3 * (B * B)) * B + (p11l + p11h * B) * (B * B) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
    ac_rfl
  have h3 : alo * alo + 2 * (alo * ahi) * B + ahi * ahi * (B * B) =
      (alo + ahi * B) * (alo + ahi * B) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.two_mul, Nat.add_mul]
    have ha : alo * (ahi * B) = alo * ahi * B := (Nat.mul_assoc _ _ _).symm
    have hb : ahi * B * alo = alo * ahi * B := by
      rw [Nat.mul_right_comm, Nat.mul_comm ahi alo]
    have hc : ahi * B * (ahi * B) = ahi * ahi * (B * B) := by
      rw [Nat.mul_assoc ahi B (ahi * B), Nat.mul_left_comm B ahi B, ← Nat.mul_assoc]
    rw [ha, hb, hc]
    ac_rfl
  rw [h1, hr, h2, h00, hd, h11, h3]

theorem toNat_sqr (a : Fp128) : (sqr a).toNat = (a.toNat * a.toNat) % modulus := by
  unfold sqr
  dsimp only
  rw [(reduce256_spec _ _ _ _).2]
  have h00 := mulWide_spec a.lo a.lo
  have h01 := mulWide_spec a.lo a.hi
  have h11 := mulWide_spec a.hi a.hi
  have hd1 := addCarry_spec (mulWideLo a.lo a.hi) (mulWideLo a.lo a.hi) 0
  rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at hd1
  have hd2 := addCarry_spec (mulWideHi a.lo a.hi) (mulWideHi a.lo a.hi)
    (addCarryOut (mulWideLo a.lo a.hi) (mulWideLo a.lo a.hi) 0)
  rw [carryOf_of_le_one (addCarryOut_le_one _ _ _)] at hd2
  have hr1 := addCarry_spec (mulWideHi a.lo a.lo)
    (addCarryLo (mulWideLo a.lo a.hi) (mulWideLo a.lo a.hi) 0) 0
  rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at hr1
  have hr2 := addCarry_spec (mulWideLo a.hi a.hi)
    (addCarryLo (mulWideHi a.lo a.hi) (mulWideHi a.lo a.hi)
      (addCarryOut (mulWideLo a.lo a.hi) (mulWideLo a.lo a.hi) 0))
    (addCarryOut (mulWideHi a.lo a.lo)
      (addCarryLo (mulWideLo a.lo a.hi) (mulWideLo a.lo a.hi) 0) 0)
  rw [carryOf_of_le_one (addCarryOut_le_one _ _ _)] at hr2
  have hr3 := addCarry_spec (mulWideHi a.hi a.hi)
    (addCarryOut (mulWideHi a.lo a.hi) (mulWideHi a.lo a.hi)
      (addCarryOut (mulWideLo a.lo a.hi) (mulWideLo a.lo a.hi) 0))
    (addCarryOut (mulWideLo a.hi a.hi)
      (addCarryLo (mulWideHi a.lo a.hi) (mulWideHi a.lo a.hi)
        (addCarryOut (mulWideLo a.lo a.hi) (mulWideLo a.lo a.hi) 0))
      (addCarryOut (mulWideHi a.lo a.lo)
        (addCarryLo (mulWideLo a.lo a.hi) (mulWideLo a.lo a.hi) 0) 0))
  rw [carryOf_of_le_one (addCarryOut_le_one _ _ _)] at hr3
  have hfull := sqr_combine h00 h01 h11 hd1 hd2 hr1 hr2 hr3
  have h128 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
  have h192 : (2 : Nat) ^ 64 * 2 ^ 64 * 2 ^ 64 = 2 ^ 192 := by
    rw [← Nat.pow_add, ← Nat.pow_add]
  have h256 : (2 : Nat) ^ 64 * 2 ^ 64 * 2 ^ 64 * 2 ^ 64 = 2 ^ 256 := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  rw [h256, h192, h128] at hfull
  have hprodLt : a.rawNat * a.rawNat < 2 ^ 256 := by
    have h := Nat.mul_lt_mul_of_lt_of_lt (rawNat_lt a) (rawNat_lt a)
    rwa [← Nat.pow_add] at h
  change _ + _ * 2 ^ 256 = a.rawNat * a.rawNat at hfull
  have hc3z : (addCarryOut (mulWideHi a.hi a.hi)
      (addCarryOut (mulWideHi a.lo a.hi) (mulWideHi a.lo a.hi)
        (addCarryOut (mulWideLo a.lo a.hi) (mulWideLo a.lo a.hi) 0))
      (addCarryOut (mulWideLo a.hi a.hi)
        (addCarryLo (mulWideHi a.lo a.hi) (mulWideHi a.lo a.hi)
          (addCarryOut (mulWideLo a.lo a.hi) (mulWideLo a.lo a.hi) 0))
        (addCarryOut (mulWideHi a.lo a.lo)
          (addCarryLo (mulWideLo a.lo a.hi) (mulWideLo a.lo a.hi) 0) 0))).toNat = 0 := by
    cases hq : (addCarryOut (mulWideHi a.hi a.hi)
      (addCarryOut (mulWideHi a.lo a.hi) (mulWideHi a.lo a.hi)
        (addCarryOut (mulWideLo a.lo a.hi) (mulWideLo a.lo a.hi) 0))
      (addCarryOut (mulWideLo a.hi a.hi)
        (addCarryLo (mulWideHi a.lo a.hi) (mulWideHi a.lo a.hi)
          (addCarryOut (mulWideLo a.lo a.hi) (mulWideLo a.lo a.hi) 0))
        (addCarryOut (mulWideHi a.lo a.lo)
          (addCarryLo (mulWideLo a.lo a.hi) (mulWideLo a.lo a.hi) 0) 0))).toNat with
    | zero => rfl
    | succ k =>
      exfalso
      rw [hq, Nat.succ_mul] at hfull
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_add_left (2 ^ 256) (k * 2 ^ 256))
          (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hfull))) hprodLt)
  rw [hc3z, Nat.zero_mul, Nat.add_zero] at hfull
  rw [hfull, toNat, ← Nat.mul_mod]

theorem mul7_spec (a : Fp128) :
    (mul7 a).Canonical ∧ (mul7 a).toNat = (7 * a.toNat) % modulus := by
  unfold mul7
  dsimp only
  have ha0 := UInt64.toNat_lt a.lo
  have ha1 := UInt64.toNat_lt a.hi
  have hp0 := mulWide_spec a.lo 7
  have hp1 := mulWide_spec a.hi 7
  have h7 : (7 : UInt64).toNat = 7 := rfl
  rw [h7] at hp0 hp1
  have hp0hiLt : (mulWideHi a.lo 7).toNat < 7 := by omega
  have hp1hiLt : (mulWideHi a.hi 7).toNat < 7 := by omega
  let s1 := addCarryLo (mulWideHi a.lo 7) (mulWideLo a.hi 7) 0
  let c1 := addCarryOut (mulWideHi a.lo 7) (mulWideLo a.hi 7) 0
  let s2 := mulWideHi a.hi 7 + c1
  have hs1 : s1.toNat + c1.toNat * 2 ^ 64 =
      (mulWideHi a.lo 7).toNat + (mulWideLo a.hi 7).toNat := by
    have h := addCarry_spec (mulWideHi a.lo 7) (mulWideLo a.hi 7) 0
    rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at h
    exact h
  have hc1Le : c1.toNat ≤ 1 := addCarryOut_le_one (mulWideHi a.lo 7) (mulWideLo a.hi 7) 0
  have hs2N : s2.toNat = (mulWideHi a.hi 7).toNat + c1.toNat := by
    dsimp only [s2]; rw [UInt64.toNat_add]; omega
  have hs2Lt : s2.toNat ≤ 7 := by omega
  have hstage1 : (mulWideLo a.lo 7).toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128 =
      7 * a.rawNat := by
    unfold rawNat; omega
  let f := s2 * C_U64
  have hfN : f.toNat = s2.toNat * 1780711455 := by
    dsimp only [f]; rw [UInt64.toNat_mul, c_toNat]; exact Nat.mod_eq_of_lt (by omega)
  have hfLt : f.toNat ≤ 7 * 1780711455 := by omega
  let u0 := addCarryLo (mulWideLo a.lo 7) f 0
  let uc0 := addCarryOut (mulWideLo a.lo 7) f 0
  let u1 := addCarryLo s1 0 uc0
  let uc1 := addCarryOut s1 0 uc0
  have hu0 : u0.toNat + uc0.toNat * 2 ^ 64 = (mulWideLo a.lo 7).toNat + f.toNat := by
    have h := addCarry_spec (mulWideLo a.lo 7) f 0
    rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at h
    exact h
  have huc0Le : uc0.toNat ≤ 1 := addCarryOut_le_one (mulWideLo a.lo 7) f 0
  have hu1 : u1.toNat + uc1.toNat * 2 ^ 64 = s1.toNat + uc0.toNat := by
    have h := addCarry_spec s1 0 uc0
    rw [carryOf_of_le_one huc0Le, UInt64.toNat_zero, Nat.add_zero] at h
    exact h
  have huc1Le : uc1.toNat ≤ 1 := addCarryOut_le_one s1 0 uc0
  have hstage2 : u0.toNat + u1.toNat * 2 ^ 64 + uc1.toNat * 2 ^ 128 =
      (mulWideLo a.lo 7).toNat + s1.toNat * 2 ^ 64 + s2.toNat * 1780711455 := by
    omega
  have hmodEq : (u0.toNat + u1.toNat * 2 ^ 64 + uc1.toNat * 2 ^ 128) % modulus =
      (7 * a.toNat) % modulus := by
    have hC : 2 ^ 128 = 1780711455 + modulus := by decide
    have hstep : ((mulWideLo a.lo 7).toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128) % modulus =
        ((mulWideLo a.lo 7).toNat + s1.toNat * 2 ^ 64 + s2.toNat * 1780711455) % modulus := by
      have heq : (mulWideLo a.lo 7).toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128 =
          ((mulWideLo a.lo 7).toNat + s1.toNat * 2 ^ 64 + s2.toNat * 1780711455) +
          s2.toNat * modulus := by
        rw [hC, Nat.mul_add, ← Nat.add_assoc]
      rw [heq, Nat.add_mul_mod_self_right]
    rw [hstage2, ← hstep, hstage1, toNat, Nat.mul_mod_mod]
  by_cases huc : uc1 < 1
  · rw [ite_eq_left huc]
    have huc0 := (carry_zero_lt_one _).mp huc
    rw [huc0, Nat.zero_mul, Nat.add_zero] at hmodEq
    have hcp := canonicalizePair_spec u0 u1
    exact ⟨hcp.1, by rw [toNat_eq_rawNat_of_canonical hcp.1, hcp.2, hmodEq]⟩
  · rw [ite_eq_right huc]
    have hucNe := mt (carry_zero_lt_one _).mpr huc
    have huc1 : uc1.toNat = 1 := by omega
    rw [huc1, Nat.one_mul] at hmodEq
    have hp0loLt := UInt64.toNat_lt (mulWideLo a.lo 7)
    have hs1Lt := UInt64.toNat_lt s1
    have hu0Lt := UInt64.toNat_lt u0
    have hu1Lt := UInt64.toNat_lt u1
    have hu10 : u1.toNat = 0 := by omega
    have hu0Small : u0.toNat < 7 * 1780711455 := by omega
    have haddN : (u0 + C_U64).toNat = u0.toNat + 1780711455 := by
      rw [UInt64.toNat_add, c_toNat]; exact Nat.mod_eq_of_lt (by omega)
    have hcan : (⟨u0 + C_U64, 0⟩ : Fp128).Canonical := by
      unfold Canonical rawNat; dsimp only; rw [haddN, UInt64.toNat_zero]
      dsimp only [modulus, fp128Mod]; omega
    refine ⟨hcan, ?_⟩
    rw [toNat_eq_rawNat_of_canonical hcan]
    unfold rawNat; dsimp only
    rw [haddN, UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero, ← hmodEq, hu10]
    dsimp only [modulus, fp128Mod]
    omega

theorem canonical_mul7 (a : Fp128) : (mul7 a).Canonical := (mul7_spec a).1

theorem toNat_mul7 (a : Fp128) : (mul7 a).toNat = (7 * a.toNat) % modulus := (mul7_spec a).2

theorem toNat_sqrN : ∀ (k : Nat) (a : Fp128), (sqrN k a).toNat = a.toNat ^ (2 ^ k) % modulus
  | 0, a => by unfold sqrN; rw [Nat.pow_zero, Nat.pow_one, Nat.mod_eq_of_lt (toNat_lt a)]
  | k + 1, a => by
    unfold sqrN
    rw [toNat_sqrN k (sqr a), toNat_sqr, ← Nat.pow_two, ← Nat.pow_mod, ← Nat.pow_mul, Nat.pow_succ']

private theorem toNat_powU64Loop : ∀ (k : Nat) (acc base : Fp128) (e : UInt64),
    (powU64Loop acc base e k).toNat = (acc.toNat * base.toNat ^ (e.toNat % 2 ^ k)) % modulus
  | 0, acc, _, _ => by
    unfold powU64Loop; rw [Nat.pow_zero, Nat.mod_one, Nat.pow_zero, Nat.mul_one,
      Nat.mod_eq_of_lt (toNat_lt acc)]
  | k + 1, acc, base, e => by
    unfold powU64Loop
    rw [toNat_powU64Loop k, toNat_sqr, ← Nat.pow_two, Nat.mul_mod, ← Nat.pow_mod, ← Nat.pow_mul]
    have hshr : (e >>> 1).toNat = e.toNat / 2 := by
      have h := toNat_shr e 1 (by decide); rw [UInt64.toNat_one, Nat.pow_one] at h; exact h
    have hand : (e &&& 1).toNat = e.toNat % 2 := by
      rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod]
    have hsplit : e.toNat % 2 ^ (k + 1) = 2 * ((e.toNat / 2) % 2 ^ k) + e.toNat % 2 := by
      rw [Nat.pow_succ']
      have hdiv : e.toNat % (2 * 2 ^ k) / 2 = e.toNat / 2 % 2 ^ k := Nat.mod_mul_right_div_self e.toNat 2 (2 ^ k)
      have hmod2 : e.toNat % (2 * 2 ^ k) % 2 = e.toNat % 2 := Nat.mod_mod_of_dvd e.toNat (Nat.dvd_mul_right 2 (2 ^ k))
      have hre := Nat.div_add_mod (e.toNat % (2 * 2 ^ k)) 2
      omega
    rw [hshr]
    by_cases h0 : (e &&& 1) < 1
    · rw [ite_eq_left h0]
      have he0 : e.toNat % 2 = 0 := by rw [← hand]; exact (carry_zero_lt_one _).mp h0
      rw [← Nat.mul_mod, hsplit, he0, Nat.add_zero]
    · rw [ite_eq_right h0, toNat_mul, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, ← Nat.pow_succ']
      have he1 : e.toNat % 2 = 1 := by
        have hne := mt (carry_zero_lt_one _).mpr h0; omega
      rw [hsplit, he1]

theorem toNat_powU64 (a : Fp128) (e : UInt64) : (powU64 a e).toNat = a.toNat ^ e.toNat % modulus := by
  unfold powU64
  rw [toNat_powU64Loop, toNat_one, Nat.one_mul, Nat.mod_eq_of_lt (UInt64.toNat_lt e)]

private theorem toNat_powLoop : ∀ (e : Nat) (acc base : Fp128),
    (powLoop acc base e).toNat = (acc.toNat * base.toNat ^ e) % modulus := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro acc base
    match e with
    | 0 => unfold powLoop; rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (toNat_lt acc)]
    | e + 1 =>
      rw [powLoop]
      have hlt : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by decide)
      rw [ih ((e + 1) / 2) hlt, toNat_sqr, ← Nat.pow_two, Nat.mul_mod, ← Nat.pow_mod, ← Nat.pow_mul]
      by_cases hodd : (e + 1) % 2 = 1
      · rw [ite_eq_left hodd, toNat_mul, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
          ← Nat.pow_succ', show (2 * ((e + 1) / 2)).succ = e + 1 by omega]
      · rw [ite_eq_right hodd, ← Nat.mul_mod, show 2 * ((e + 1) / 2) = e + 1 by omega]

theorem toNat_pow (a : Fp128) (e : Nat) : (pow a e).toNat = a.toNat ^ e % modulus := by
  unfold pow; rw [toNat_powLoop, toNat_one, Nat.one_mul]

theorem canonical_inv (a : Fp128) : (inv a).Canonical := canonical_mul _ _

private theorem toNat_sqrN_powU64 (k : Nat) (a : Fp128) (e : UInt64) :
    (sqrN k (powU64 a e)).toNat = a.toNat ^ (e.toNat * 2 ^ k) % modulus := by
  rw [toNat_sqrN, toNat_powU64, ← Nat.pow_mod, ← Nat.pow_mul]

theorem toNat_inv (a : Fp128) : (inv a).toNat = a.toNat ^ (modulus - 2) % modulus := by
  unfold inv
  have hexp : Q_HI.toNat * 2 ^ 64 + (Q_LO - 2).toNat = modulus - 2 := by decide
  rw [toNat_mul, toNat_sqrN_powU64, toNat_powU64, ← Nat.mul_mod, ← Nat.pow_add, hexp]

/-! ## Certified Recursive Pratt Primality Tree for `q = 2^128 - 1780711455` -/

private theorem pratt_cert_ne_one (p g r targetR : Nat) (cert : List (Nat × Nat))
    (hlt : targetR < p) (hne : targetR ≠ 1)
    (h : checkPow16 p g ((p - 1) / r) targetR 0 1 cert = true) :
    g ^ ((p - 1) / r) % p ≠ 1 := by
  rw [pow_mod_eq_of_cert p g ((p - 1) / r) targetR cert hlt h]
  exact hne

private def n107 : Nat := 107
private def n127 : Nat := 127
private def n137 : Nat := 137
private def n199 : Nat := 199
private def n241 : Nat := 241
private def n797 : Nat := 797
private def n1499 : Nat := 1499
private def n1753 : Nat := 1753
private def n7013 : Nat := 7013
private def n15053 : Nat := 15053
private def n5306461 : Nat := 5306461
private def n12373567 : Nat := 12373567
private def n48787559 : Nat := 48787559
private def n3317554013 : Nat := 3317554013
private def n6635108027 : Nat := 6635108027
private def n151955935914427270231 : Nat := 151955935914427270231

private theorem isPrime_107 : IsPrime 107 := by
  change IsPrime n107
  apply isPrime_of_primRoot (g := 2)
  apply hasPrimRoot_of_factors n107 2 [2, 53] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact isPrime_of_checkSmallPrime (by decide)
  · exact pow_mod_eq_of_cert n107 2 (n107 - 1) 1 [(6, 64), (10, 1)] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact pratt_cert_ne_one n107 2 2 106 [(3, 8), (5, 106)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n107 2 53 4 [(2, 4)] (by decide) (by decide) rfl

private theorem isPrime_127 : IsPrime 127 := by
  change IsPrime n127
  apply isPrime_of_primRoot (g := 3)
  apply hasPrimRoot_of_factors n127 3 [2, 3, 3, 7] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact isPrime_of_checkSmallPrime (by decide)
  · exact pow_mod_eq_of_cert n127 3 (n127 - 1) 1 [(7, 28), (14, 1)] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact pratt_cert_ne_one n127 3 2 126 [(3, 27), (15, 126)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n127 3 3 107 [(2, 9), (10, 107)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n127 3 3 107 [(2, 9), (10, 107)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n127 3 7 4 [(1, 3), (2, 4)] (by decide) (by decide) rfl

private theorem isPrime_137 : IsPrime 137 := by
  change IsPrime n137
  apply isPrime_of_primRoot (g := 3)
  apply hasPrimRoot_of_factors n137 3 [2, 2, 2, 17] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact isPrime_of_checkSmallPrime (by decide)
  · exact pow_mod_eq_of_cert n137 3 (n137 - 1) 1 [(8, 122), (8, 1)] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact pratt_cert_ne_one n137 3 2 136 [(4, 81), (4, 136)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n137 3 2 136 [(4, 81), (4, 136)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n137 3 2 136 [(4, 81), (4, 136)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n137 3 17 122 [(8, 122)] (by decide) (by decide) rfl

private theorem isPrime_199 : IsPrime 199 := by
  change IsPrime n199
  apply isPrime_of_primRoot (g := 3)
  apply hasPrimRoot_of_factors n199 3 [2, 3, 3, 11] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact isPrime_of_checkSmallPrime (by decide)
  · exact pow_mod_eq_of_cert n199 3 (n199 - 1) 1 [(12, 111), (6, 1)] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact pratt_cert_ne_one n199 3 2 198 [(6, 132), (3, 198)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n199 3 3 106 [(4, 81), (2, 106)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n199 3 3 106 [(4, 81), (2, 106)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n199 3 11 125 [(1, 3), (2, 125)] (by decide) (by decide) rfl

private theorem isPrime_241 : IsPrime 241 := by
  change IsPrime n241
  apply isPrime_of_primRoot (g := 7)
  apply hasPrimRoot_of_factors n241 7 [2, 2, 2, 2, 3, 5] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact isPrime_of_checkSmallPrime (by decide)
  · exact pow_mod_eq_of_cert n241 7 (n241 - 1) 1 [(15, 111), (0, 1)] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pratt_cert_ne_one n241 7 2 240 [(7, 46), (8, 240)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n241 7 2 240 [(7, 46), (8, 240)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n241 7 2 240 [(7, 46), (8, 240)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n241 7 2 240 [(7, 46), (8, 240)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n241 7 3 15 [(5, 178), (0, 15)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n241 7 5 91 [(3, 102), (0, 91)] (by decide) (by decide) rfl

private theorem isPrime_797 : IsPrime 797 := by
  change IsPrime n797
  apply isPrime_of_primRoot (g := 2)
  apply hasPrimRoot_of_factors n797 2 [2, 2, 199] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_199
  · exact pow_mod_eq_of_cert n797 2 (n797 - 1) 1 [(3, 8), (1, 120), (12, 1)] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact pratt_cert_ne_one n797 2 2 796 [(1, 2), (8, 366), (14, 796)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n797 2 2 796 [(1, 2), (8, 366), (14, 796)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n797 2 199 16 [(4, 16)] (by decide) (by decide) rfl

private theorem isPrime_1499 : IsPrime 1499 := by
  change IsPrime n1499
  apply isPrime_of_primRoot (g := 2)
  apply hasPrimRoot_of_factors n1499 2 [2, 7, 107] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_107
  · exact pow_mod_eq_of_cert n1499 2 (n1499 - 1) 1 [(5, 32), (13, 141), (10, 1)] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact pratt_cert_ne_one n1499 2 2 1498 [(2, 4), (14, 1143), (13, 1498)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n1499 2 7 1247 [(13, 697), (6, 1247)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n1499 2 107 1394 [(14, 1394)] (by decide) (by decide) rfl

private theorem isPrime_1753 : IsPrime 1753 := by
  change IsPrime n1753
  apply isPrime_of_primRoot (g := 7)
  apply hasPrimRoot_of_factors n1753 7 [2, 2, 2, 3, 73] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact isPrime_of_checkSmallPrime (by decide)
  · exact pow_mod_eq_of_cert n1753 7 (n1753 - 1) 1 [(6, 198), (13, 1391), (8, 1)] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact pratt_cert_ne_one n1753 7 2 1752 [(3, 343), (6, 1058), (12, 1752)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n1753 7 2 1752 [(3, 343), (6, 1058), (12, 1752)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n1753 7 2 1752 [(3, 343), (6, 1058), (12, 1752)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n1753 7 3 1570 [(2, 49), (4, 1146), (8, 1570)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n1753 7 73 348 [(1, 7), (8, 348)] (by decide) (by decide) rfl

private theorem isPrime_7013 : IsPrime 7013 := by
  change IsPrime n7013
  apply isPrime_of_primRoot (g := 2)
  apply hasPrimRoot_of_factors n7013 2 [2, 2, 1753] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_1753
  · exact pow_mod_eq_of_cert n7013 2 (n7013 - 1) 1 [(1, 2), (11, 2934), (6, 682), (4, 1)] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact pratt_cert_ne_one n7013 2 2 7012 [(13, 1179), (11, 2385), (2, 7012)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n7013 2 2 7012 [(13, 1179), (11, 2385), (2, 7012)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n7013 2 1753 16 [(4, 16)] (by decide) (by decide) rfl

private theorem isPrime_15053 : IsPrime 15053 := by
  change IsPrime n15053
  apply isPrime_of_primRoot (g := 2)
  apply hasPrimRoot_of_factors n15053 2 [2, 2, 53, 71] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact isPrime_of_checkSmallPrime (by decide)
  · exact pow_mod_eq_of_cert n15053 2 (n15053 - 1) 1 [(3, 8), (10, 6840), (12, 6550), (12, 1)] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact pratt_cert_ne_one n15053 2 2 15052 [(1, 2), (13, 5667), (6, 9394), (6, 15052)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n15053 2 2 15052 [(1, 2), (13, 5667), (6, 9394), (6, 15052)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n15053 2 53 4566 [(1, 2), (1, 10648), (12, 4566)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n15053 2 71 5955 [(13, 8192), (4, 5955)] (by decide) (by decide) rfl

private theorem isPrime_5306461 : IsPrime 5306461 := by
  change IsPrime n5306461
  apply isPrime_of_primRoot (g := 2)
  apply hasPrimRoot_of_factors n5306461 2 [2, 2, 3, 5, 59, 1499] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_1499
  · exact pow_mod_eq_of_cert n5306461 2 (n5306461 - 1) 1
      [(5, 32), (0, 448942), (15, 2478600), (8, 1466407), (5, 3539727), (12, 1)] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pratt_cert_ne_one n5306461 2 2 5306460
        [(2, 4), (8, 2295654), (7, 313796), (12, 5112054), (2, 1605035), (14, 5306460)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n5306461 2 2 5306460
        [(2, 4), (8, 2295654), (7, 313796), (12, 5112054), (2, 1605035), (14, 5306460)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n5306461 2 3 4076556
        [(1, 2), (10, 3431332), (15, 737984), (13, 1634568), (7, 1289420), (4, 4076556)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n5306461 2 5 4730709
        [(1, 2), (0, 65536), (3, 4375542), (1, 1198822), (10, 2678530), (12, 4730709)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n5306461 2 59 4695062
        [(1, 2), (5, 2097152), (15, 844819), (5, 215323), (4, 4695062)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n5306461 2 1499 939363
        [(13, 8192), (13, 4883099), (4, 939363)] (by decide) (by decide) rfl

private theorem isPrime_12373567 : IsPrime 12373567 := by
  change IsPrime n12373567
  apply isPrime_of_primRoot (g := 13)
  apply hasPrimRoot_of_factors n12373567 13 [2, 3, 137, 15053] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_137
    · exact isPrime_15053
  · exact pow_mod_eq_of_cert n12373567 13 (n12373567 - 1) 1
      [(11, 10070458), (12, 12254448), (12, 2390452), (14, 3631745), (3, 10414920), (14, 1)] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact pratt_cert_ne_one n12373567 13 2 12373566
        [(5, 371293), (14, 5902254), (6, 3736548), (7, 1356175), (1, 10765955), (15, 12373566)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n12373567 13 3 4551832
        [(3, 2197), (14, 7607590), (14, 8290402), (15, 2745165), (6, 12116506), (10, 4551832)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n12373567 13 137 7248852
        [(1, 13), (6, 10364321), (0, 9241216), (12, 3873451), (14, 7248852)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n12373567 13 15053 803465
        [(3, 2197), (3, 4964544), (6, 803465)] (by decide) (by decide) rfl

private theorem isPrime_48787559 : IsPrime 48787559 := by
  change IsPrime n48787559
  apply isPrime_of_primRoot (g := 7)
  apply hasPrimRoot_of_factors n48787559 7 [2, 127, 241, 797] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_127
    · exact isPrime_241
    · exact isPrime_797
  · exact pow_mod_eq_of_cert n48787559 7 (n48787559 - 1) 1
      [(2, 49), (14, 9099992), (8, 23468531), (7, 20501983), (0, 42735611), (6, 23697552), (6, 1)] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact pratt_cert_ne_one n48787559 7 2 48787558
        [(1, 7), (7, 3297364), (4, 10183908), (3, 8101482), (8, 48490982), (3, 5040417), (3, 48787558)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n48787559 7 127 2036435
        [(5, 16807), (13, 37629979), (12, 1836732), (9, 42097733), (10, 2036435)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n48787559 7 241 16698690
        [(3, 343), (1, 47681039), (6, 2984208), (12, 29239514), (6, 16698690)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n48787559 7 797 959031
        [(14, 27215190), (15, 29074119), (1, 10761907), (14, 959031)] (by decide) (by decide) rfl

private theorem isPrime_3317554013 : IsPrime 3317554013 := by
  change IsPrime n3317554013
  apply isPrime_of_primRoot (g := 2)
  apply hasPrimRoot_of_factors n3317554013 2 [2, 2, 17, 48787559] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_48787559
  · exact pow_mod_eq_of_cert n3317554013 2 (n3317554013 - 1) 1
      [(12, 4096), (5, 3265241653), (11, 267006336), (13, 680516294), (13, 386371640),
       (11, 3156387992), (5, 2050031856), (12, 1)] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact pratt_cert_ne_one n3317554013 2 2 3317554012
        [(6, 64), (2, 3282517584), (13, 1023401690), (14, 1130312297), (14, 3313622093),
         (13, 2079831312), (10, 1605531344), (14, 3317554012)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n3317554013 2 2 3317554012
        [(6, 64), (2, 3282517584), (13, 1023401690), (14, 1130312297), (14, 3313622093),
         (13, 2079831312), (10, 1605531344), (14, 3317554012)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n3317554013 2 17 1347098873
        [(11, 2048), (10, 1360689970), (1, 952351331), (12, 2996934609), (1, 1105449667),
         (9, 593735966), (12, 1347098873)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n3317554013 2 48787559 905597685 [(4, 16), (4, 905597685)] (by decide) (by decide) rfl

private theorem isPrime_6635108027 : IsPrime 6635108027 := by
  change IsPrime n6635108027
  apply isPrime_of_primRoot (g := 2)
  apply hasPrimRoot_of_factors n6635108027 2 [2, 3317554013] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_3317554013
  · exact pow_mod_eq_of_cert n6635108027 2 (n6635108027 - 1) 1
      [(1, 2), (8, 16777216), (11, 2272686501), (7, 3799020480), (11, 2129259159),
       (11, 1230827584), (6, 5166192180), (11, 3650367506), (10, 1)] (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact pratt_cert_ne_one n6635108027 2 2 6635108026
        [(12, 4096), (5, 1997297833), (11, 6630158409), (13, 897059004), (13, 1179807071),
         (11, 6237677562), (5, 3465360902), (13, 6635108026)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n6635108027 2 3317554013 4 [(2, 4)] (by decide) (by decide) rfl

private theorem isPrime_151955935914427270231 : IsPrime 151955935914427270231 := by
  change IsPrime n151955935914427270231
  apply isPrime_of_primRoot (g := 3)
  apply hasPrimRoot_of_factors n151955935914427270231 3 [2, 3, 5, 11, 7013, 5306461, 12373567]
    (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_7013
    · exact isPrime_5306461
    · exact isPrime_12373567
  · exact pow_mod_eq_of_cert n151955935914427270231 3 (n151955935914427270231 - 1) 1
      [(8, 6561), (3, 36995610080461424670), (12, 148865783259471969936), (12, 39249213859968040038),
       (15, 142625792064296674260), (14, 16390224888181604544), (14, 8779498303504468855),
       (9, 33625085017557920473), (13, 91005490593811488509), (15, 145144937094662483736),
       (11, 50439804098087671802), (7, 73704779459698660006), (5, 104180545056379770342),
       (12, 104379149345251926623), (4, 85056000956195130668), (5, 133214770139309221706), (6, 1)]
      (by decide) rfl
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pratt_cert_ne_one n151955935914427270231 3 2 151955935914427270230
        [(4, 81), (1, 127250143298822046230), (14, 141391045046540788473), (6, 42087119511654175402),
         (7, 14859125471995373687), (15, 138506230631260622142), (7, 31894852080115746742),
         (4, 150897760775689416932), (14, 86869990416454314335), (15, 57065082800458977203),
         (13, 90786223239121755782), (11, 59460934497515184697), (10, 45055815366152320856),
         (14, 58332650712145902043), (2, 66218747396612815751), (2, 19815647837341421473),
         (11, 151955935914427270230)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n151955935914427270231 3 3 118885979061305742051
        [(2, 9), (11, 24345095565682537165), (14, 123688851571842530086), (14, 119159044146465993975),
         (15, 22390477241660613961), (15, 7441598077868249374), (10, 725405408966515341),
         (3, 57455061713819739707), (4, 131550068932305096567), (10, 138983022314421347888),
         (9, 91600163689570315727), (2, 32022619596815333614), (7, 46266403319821493106),
         (4, 105621876074210042922), (1, 91313832352694463924), (7, 87418824471854120642),
         (2, 118885979061305742051)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n151955935914427270231 3 5 15288917551816754384
        [(1, 3), (10, 2541865828329), (5, 76467560253282582908), (12, 26491510749520530797),
         (3, 40292724318076308411), (2, 57639375774865586818), (15, 2037224570687094288),
         (11, 42751377373664138063), (9, 66053918383809717178), (3, 85925272704243255419),
         (2, 128021976263468484120), (4, 42035360039878166107), (10, 52976990659246557587),
         (12, 144075885834050358199), (0, 39918855450354269862), (13, 51184050119298465565),
         (14, 15288917551816754384)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n151955935914427270231 3 11 130851808305731920021
        [(11, 177147), (15, 127663872052433426980), (11, 134995524551951633003),
         (5, 65473390658829525150), (12, 82040674291147815998), (15, 143536312607372573686),
         (13, 34150539564340888717), (15, 89414830614301400702), (13, 57510169201414871758),
         (1, 59091450416474137181), (0, 109698816295069529711), (10, 96465769720559259979),
         (11, 21529036293691556702), (4, 128590459113588943964), (12, 134678031269835007130),
         (2, 130851808305731920021)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n151955935914427270231 3 7013 65631670566448135828
        [(4, 81), (12, 77821730715621088115), (15, 5811050722614419516), (10, 21020807712260536935),
         (11, 66463181665449967729), (4, 72336300132530787108), (5, 74621976128108393514),
         (9, 113116714488616025424), (11, 138648005724507631767), (9, 14727873416064600508),
         (10, 48891084676980247455), (12, 50806078355832439989), (9, 111120399251989941924),
         (14, 65631670566448135828)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n151955935914427270231 3 5306461 46874493712383605717
        [(1, 3), (10, 2541865828329), (0, 57219990652124132403), (11, 22802275503369460158),
         (5, 40852848185503918074), (7, 16895099488419708310), (15, 14017673003509475390),
         (0, 97542676107855361191), (15, 123018322796771345842), (8, 79729983854737044951),
         (4, 38951831553328542686), (14, 46874493712383605717)] (by decide) (by decide) rfl
    · exact pratt_cert_ne_one n151955935914427270231 3 12373567 106382515970641363773
        [(11, 177147), (2, 2477012830158122496), (11, 134339173987584976220),
         (5, 35533371875863009981), (2, 5017045428484828192), (2, 54589206236687121399),
         (4, 45202587759824529562), (9, 140152556650119474016), (2, 120854923011707978482),
         (2, 119990546842247482678), (10, 106382515970641363773)] (by decide) (by decide) rfl

/-- Certificate that `7 ^ ((q - 1) / 2) % q = q - 1 ≠ 1` (Euler's criterion: `7` is a quadratic
non-residue modulo `q`, used for both `fp128_primRoot` and `Fp128Ext2` irreducibility). -/
theorem seven_pow_half_ne_one : 7 ^ ((modulus - 1) / 2) % modulus ≠ 1 :=
  pratt_cert_ne_one modulus 7 2 340282366920938463463374607429987500000
    [(7, 823543), (15, 23309373297404838597376983505795442681),
     (15, 9700146611067828256207439612123927988), (15, 269976261740877737676319498724628959880),
     (15, 181619635896084787213066574455254099103), (15, 148367345619777994084586903876051576781),
     (15, 77630223280737316748100276299295913092), (15, 193369587782626647798981123002321077638),
     (15, 231749447361451366699335673104268968755), (15, 75502488406513774891924925261168324820),
     (15, 241843218820199138490381328100412502965), (15, 196333000943352272936021582135726779776),
     (15, 135250326466908841170676454035077343525), (15, 310426316230523928194881827303159807385),
     (15, 239396448979628775109070173559085180233), (15, 113393839117315995569217533577251787205),
     (15, 177633289701179337051524094540382337721), (15, 121593785443695910568735328751752056820),
     (15, 94598981067568838024704627360515712917), (15, 17547974926918043732250589035236735598),
     (15, 139511988873704863673312754393358753976), (15, 81467404021704042137272596392075087525),
     (15, 127305804182900855726066411134134894252), (15, 154642890714028748697817880837739925933),
     (12, 234521601572165942211106522453430469659), (10, 240573221195972895576518704354801342512),
     (14, 245211166559442378387622001274697825951), (14, 252616688307404909720123937954359556957),
     (3, 151078371776041905831725739980370470054), (15, 153238391969932472198118281791171902045),
     (15, 305301530704785279071708160672949539116), (0, 340282366920938463463374607429987500000)]
    (by decide) (by decide) rfl

/-- `g = 7` is a primitive root of `q = 2^128 - 1780711455`. -/
theorem fp128_primRoot : HasPrimRoot modulus 7 := by
  let fs : List Nat :=
    [2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 6635108027, 151955935914427270231]
  apply hasPrimRoot_of_factors modulus 7 fs (by decide) rfl
  · intro r hr; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_of_checkSmallPrime (by decide)
    · exact isPrime_6635108027
    · exact isPrime_151955935914427270231
  · exact pow_mod_eq_of_cert modulus 7 (modulus - 1) 1
      [(15, 4747561509943), (15, 175269363986879198185838880015676974565),
       (15, 240556058102148915665324495037316128720), (15, 164402468161843135665585514166962648523),
       (15, 63515632539328183051181495178733056271), (15, 87488812205747974416224900949821063930),
       (15, 200812617120516407250353484911386971669), (15, 80674969246068210077897830322824679263),
       (15, 5167957494049590800981173483182153693), (15, 98845474293627228005029000301871074607),
       (15, 325125430443069262200731183874540399809), (15, 301323350665523247903999022248645112471),
       (15, 196382851254654672693209854544550526726), (15, 51164133098484024913161861278474799026),
       (15, 15074669627784848562550238796167018631), (15, 7689523022386857227994240646585491547),
       (15, 202514469000029960389295553717028589229), (15, 182326624598407678772335178384477313089),
       (15, 109102830700684528080039067466403523031), (15, 127076263813656672991997565631720303369),
       (15, 206246024781577474186741372490098827726), (15, 80752297148738095013220278926086422724),
       (15, 120954875938330473977332390421751577157), (15, 52344475834367010491883850226844612468),
       (9, 296312534187866304063708709551848842233), (5, 247155679029886380089846324690823591642),
       (13, 313751218821582331486706284359243607306), (12, 202982465385847406593926140779336693204),
       (7, 66792716873888388649270100924486037823), (15, 165175235988463553026325491316612414520),
       (14, 316258422512919159865778326350060838328), (0, 1)] (by decide) rfl
  · have h3 : 7 ^ ((modulus - 1) / 3) % modulus ≠ 1 :=
      pratt_cert_ne_one modulus 7 3 240779863716335436353291898136404220894
        [(5, 16807), (5, 303073664225565224772241157602827680804),
         (5, 238654125614451561055638934535018782760), (5, 179394283946865065339547033928683614751),
         (5, 96513358478961797598358635394431188926), (5, 2573811846392856411288044387326253657),
         (5, 326192353927436325070617242369500508022), (5, 31923798784314836884101776005695104249),
         (5, 192761295527924662488128037423505562659), (5, 30682844942829650050846768620176252902),
         (5, 298591245421314136978325754317033628911), (5, 52092779421091776171407563845689638900),
         (5, 238108377654800815266264115424473007198), (5, 186365115387706384897064763574780998414),
         (5, 303833875698603173366347998468903426264), (5, 148293118172185606440970982313612312454),
         (5, 283518349682471036430573759074214008616), (5, 87709022503048784419823345713632922531),
         (5, 42752446143017788438022371792846858700), (5, 263124233320768143375190301050819104164),
         (5, 114206543749848021460453702003929396124), (5, 148946287928237643817223911553122242591),
         (5, 19507883391769717147144859580760037763), (5, 111246870393411377579131689106340845420),
         (3, 30488335790010951937255581093694384512), (1, 175440881203907592629466687825251261548),
         (15, 104645088006240585687164263656359679141), (4, 308155258659566787858819618953973624997),
         (2, 301112405819496101811357743320668715868), (10, 101069932256128496800115283195453369351),
         (10, 5101666634372542060718627880505901955), (0, 240779863716335436353291898136404220894)]
        (by decide) (by decide) rfl
    have h5 : 7 ^ ((modulus - 1) / 5) % modulus ≠ 1 :=
      pratt_cert_ne_one modulus 7 5 257204185154582452923690503235161895659
        [(3, 343), (3, 168851924845632050955407507727894721747),
         (3, 13377946632809071567286961192548875636), (3, 57485739561456917253611981010005761591),
         (3, 72862680726825926978822400667439935705), (3, 57190204972627797284549377363539513459),
         (3, 269661491975836885639139240974392621796), (3, 285137337409845474468304433902831982577),
         (3, 60576230724079638610504178903051887569), (3, 294102967876848751970379422788878013100),
         (3, 168563603248212975976783766350175560140), (3, 214220758667553323393601608436876899233),
         (3, 111005665871044974721543183795222107133), (3, 93307872493258426755143494952191133746),
         (3, 273534491888890013904285086561971408806), (3, 54380099749130813090289190773278223037),
         (3, 204636101750119895263700669296759178001), (3, 71589209397055899634679687073823364433),
         (3, 112388552166425166660694336752335785033), (3, 212038886176430140601426219695576356204),
         (3, 194874408708125253750274581828150749685), (3, 240345731104586417708597192634564188939),
         (3, 306509822750668797347718222506371306486), (3, 156480270041848886229246764796538869825),
         (1, 168571223983777928423740648830032995104), (13, 290703638437536286201510483241463781514),
         (15, 81049020404583338768521825131880441082), (8, 103533754294181028636577907780161041721),
         (14, 188897360251545160941484721797030761555), (6, 232723146378429872657187658875649560859),
         (6, 283479972180235084330990999028668537904), (0, 257204185154582452923690503235161895659)]
        (by decide) (by decide) rfl
    have hA : 7 ^ ((modulus - 1) / 6635108027) % modulus ≠ 1 :=
      pratt_cert_ne_one modulus 7 6635108027 136980184307935154313394253046295956354
        [(10, 282475249), (5, 172037655023647822147816747856043225852),
         (11, 137921859267080641608460108947132516714), (6, 249086404575221353225133183666067929886),
         (1, 332349064880303133224130975102181812371), (0, 134528819464517777720867179905362504528),
         (5, 42985560197901184369069187808274492670), (11, 106984397936648415083093829500240041708),
         (12, 119005627866370920399183282035273312825), (14, 335496948934459338601129173838137790812),
         (14, 100048931243728710501305763629561270848), (10, 304894289738065024950583538822734423734),
         (13, 187947592468849516016253025454846490577), (9, 325199482736936599866274817114544970635),
         (1, 149117169221147250409900339234750584760), (12, 42913674621861998141090552174873609099),
         (3, 115147324868363712311233051134936712674), (13, 104340089110950690731236023288840209750),
         (14, 167396011212436765068980307023082031844), (9, 182525165041167582307571421468172919813),
         (11, 58824291925739471412720788619448978500), (1, 79798754582736842930269268029210452040),
         (10, 13761235299567275922662456553692040365), (0, 136980184307935154313394253046295956354)]
        (by decide) (by decide) rfl
    have hB : 7 ^ ((modulus - 1) / 151955935914427270231) % modulus ≠ 1 :=
      pratt_cert_ne_one modulus 7 151955935914427270231 272134136691648783572305813458916105314
        [(1, 7), (15, 157775382034845806615042743), (1, 137635459781463130116133044236687835478),
         (3, 236639640968822941712697837443627448059), (12, 210667235321316617453301355335248283359),
         (4, 209158220865220515821245686411392105368), (0, 179037181674010901516612202045620917899),
         (3, 265611491714629164620499670931605858972), (8, 117899390631092063490916222013356828426),
         (4, 236839555095015822768186227307963030002), (0, 96862895680269613290617528983824021483),
         (10, 229168663836061166156906600166631817463), (9, 336540240293806873445948541073371655213),
         (3, 294487804016897131965449552977787620466), (2, 73101812284518529625462424085509697639),
         (0, 272134136691648783572305813458916105314)] (by decide) (by decide) rfl
    intro r hr; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact seven_pow_half_ne_one
    · exact seven_pow_half_ne_one
    · exact seven_pow_half_ne_one
    · exact seven_pow_half_ne_one
    · exact seven_pow_half_ne_one
    · exact h3
    · exact h3
    · exact h3
    · exact h5
    · exact h5
    · exact h5
    · exact h5
    · exact h5
    · exact h5
    · exact h5
    · exact h5
    · exact hA
    · exact hB

/-- `q = 2^128 - 1780711455` is prime. -/
theorem fp128_prime : IsPrime modulus := isPrime_of_primRoot fp128_primRoot

/-- **Multiplicative inverse cancellation**: `a * inv a = 1` for every nonzero `Fp128` element. -/
theorem mul_inv_cancel {a : Fp128} (ha : a.toNat ≠ 0) : mul a (inv a) = one := by
  apply eq_of_toNat_eq (canonical_mul _ _) canonical_one
  rw [toNat_mul, toNat_inv, toNat_one]
  have hmod : a.toNat % modulus ≠ 0 := by rw [Nat.mod_eq_of_lt (toNat_lt a)]; exact ha
  exact mul_inv_of_primRoot fp128_primRoot hmod

theorem inv_mul_cancel {a : Fp128} (ha : a.toNat ≠ 0) : mul (inv a) a = one := by
  apply eq_of_toNat_eq (canonical_mul _ _) canonical_one
  rw [toNat_mul, Nat.mul_comm, ← toNat_mul, mul_inv_cancel ha]

theorem inv_zero : inv zero = zero := by
  apply eq_of_toNat_eq (canonical_inv zero) canonical_zero
  rw [toNat_inv, toNat_zero, Nat.zero_pow (by decide), Nat.zero_mod]

theorem mul_eq_zero_iff (a b : Fp128) :
    (mul a b).toNat = 0 ↔ a.toNat = 0 ∨ b.toNat = 0 := by
  rw [toNat_mul]
  constructor
  · intro h
    rcases mul_mod_eq_zero_of_primRoot fp128_primRoot h with ha | hb
    · exact Or.inl (by rw [Nat.mod_eq_of_lt (toNat_lt a)] at ha; exact ha)
    · exact Or.inr (by rw [Nat.mod_eq_of_lt (toNat_lt b)] at hb; exact hb)
  · intro h
    rcases h with ha | hb
    · rw [ha, Nat.zero_mul, Nat.zero_mod]
    · rw [hb, Nat.mul_zero, Nat.zero_mod]

/-- `7` has no square root modulo `q` (used to prove `Fp128Ext2` is a field). -/
theorem no_sqrt_seven (r : Nat) : r * r % modulus ≠ 7 := by
  intro hr
  have hrNe : r % modulus ≠ 0 := by
    intro h0
    rw [Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod] at hr
    omega
  have hferm := fermat_of_primRoot fp128_primRoot hrNe
  have h2 : 2 * ((modulus - 1) / 2) = modulus - 1 := by decide
  have h7 : 7 ^ ((modulus - 1) / 2) % modulus = 1 := by
    rw [← hr, ← Nat.pow_two, ← Nat.pow_mod, ← Nat.pow_mul, h2]
    exact hferm
  exact seven_pow_half_ne_one h7

/-! ## Field Ring Laws -/

theorem add_comm (a b : Fp128) : add a b = add b a :=
  eq_of_toNat_eq (canonical_add _ _) (canonical_add _ _) (by rw [toNat_add, toNat_add, Nat.add_comm])

theorem add_assoc (a b c : Fp128) : add (add a b) c = add a (add b c) :=
  eq_of_toNat_eq (canonical_add _ _) (canonical_add _ _) (by
    rw [toNat_add, toNat_add, toNat_add, toNat_add, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod a.toNat, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])

theorem zero_add (a : Fp128) : add zero a = canonicalize a :=
  eq_of_toNat_eq (canonical_add _ _) (canonical_canonicalize a) (by
    rw [toNat_add, toNat_zero, Nat.zero_add, Nat.mod_eq_of_lt (toNat_lt a), toNat_canonicalize])

theorem add_zero (a : Fp128) : add a zero = canonicalize a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Fp128) : add a (neg a) = zero :=
  eq_of_toNat_eq (canonical_add _ _) canonical_zero (by
    rw [toNat_add, toNat_neg, toNat_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have := toNat_lt a
    rw [show a.toNat + (modulus - a.toNat) = modulus by omega, Nat.mod_self])

theorem sub_eq_add_neg (a b : Fp128) : sub a b = add a (neg b) :=
  eq_of_toNat_eq (canonical_sub _ _) (canonical_add _ _) (by
    rw [toNat_sub, toNat_add, toNat_neg, Nat.add_mod a.toNat, Nat.mod_mod, ← Nat.add_mod]
    have := toNat_lt b
    rw [show a.toNat + modulus - b.toNat = a.toNat + (modulus - b.toNat) by omega])

theorem mul_comm (a b : Fp128) : mul a b = mul b a :=
  eq_of_toNat_eq (canonical_mul _ _) (canonical_mul _ _) (by rw [toNat_mul, toNat_mul, Nat.mul_comm])

theorem mul_assoc (a b c : Fp128) : mul (mul a b) c = mul a (mul b c) :=
  eq_of_toNat_eq (canonical_mul _ _) (canonical_mul _ _) (by
    rw [toNat_mul, toNat_mul, toNat_mul, toNat_mul, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_mod a.toNat, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc])

theorem one_mul (a : Fp128) : mul one a = canonicalize a :=
  eq_of_toNat_eq (canonical_mul _ _) (canonical_canonicalize a) (by
    rw [toNat_mul, toNat_one, Nat.one_mul, Nat.mod_eq_of_lt (toNat_lt a), toNat_canonicalize])

theorem mul_one (a : Fp128) : mul a one = canonicalize a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Fp128) : mul zero a = zero :=
  eq_of_toNat_eq (canonical_mul _ _) canonical_zero (by
    rw [toNat_mul, toNat_zero, Nat.zero_mul, Nat.zero_mod])

theorem mul_zero (a : Fp128) : mul a zero = zero := by rw [mul_comm, zero_mul]

theorem mul_add (a b c : Fp128) : mul a (add b c) = add (mul a b) (mul a c) :=
  eq_of_toNat_eq (canonical_mul _ _) (canonical_add _ _) (by
    rw [toNat_mul, toNat_add, toNat_add, toNat_mul, toNat_mul,
      Nat.mul_mod a.toNat, Nat.mod_mod, ← Nat.mul_mod,
      Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_add])

theorem add_mul (a b c : Fp128) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

end Fp128
end IxMP.Field

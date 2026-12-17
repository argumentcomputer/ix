import IxMP.Word
import IxMP.Field.Prime

/-!
# Certified Goldilocks Field (`IxMP.Field.Goldilocks`)

Raw-`UInt64` arithmetic over the Goldilocks prime field
`𝔽_p` where `p = 2^64 - 2^32 + 1 = 0xFFFFFFFF00000001 = 18446744069414584321`.

- `reduce128` implements `ε`-folding (`2^64 ≡ ε = 2^32 - 1`, `2^96 ≡ -1` mod `p`) on any 128-bit
  product `(lo, hi)` using `IxMP.Word.lo32`, `hi32`, `mulWideLo`, `mulWideHi`, and `addCarryOut`.
- `inv` uses the 72-operation addition chain for `a ^ (p - 2)`.
- `goldilocks_primRoot` and `goldilocks_prime` are proved unconditionally via kernel-checked Pratt
  certificates (`p - 1 = 2^32 · 3 · 5 · 17 · 257 · 65537`, generator `g = 7`), yielding Fermat's
  Little Theorem and `mul_inv_cancel` with zero `sorry` and strictly standard axioms.
-/

set_option autoImplicit false

namespace IxMP.Field

/-- The Goldilocks prime `p = 2^64 - 2^32 + 1`. -/
abbrev goldilocksMod : Nat := 18446744069414584321

/-- Raw-`UInt64` element of the Goldilocks field `𝔽_p`. -/
structure Goldilocks where
  val : UInt64
  deriving DecidableEq, Repr, BEq

namespace Goldilocks

open IxMP.Word IxMP.Spec

/-- The Goldilocks prime modulus `p = 2^64 - 2^32 + 1`. -/
abbrev modulus : Nat := goldilocksMod

/-- `ε = 2^32 - 1 = 0xFFFFFFFF`, satisfying `2^64 ≡ ε (mod p)`. -/
@[inline] def EPSILON : UInt64 := 0xFFFFFFFF

/-- `p = 2^64 - ε` represented without any `Nat` literal `≥ 2^63`. -/
@[inline] def MOD_U64 : UInt64 := 0 - EPSILON

theorem epsilon_toNat : EPSILON.toNat = 2 ^ 32 - 1 := rfl

theorem modU64_toNat : MOD_U64.toNat = modulus := rfl

theorem modulus_eq : modulus = 2 ^ 64 - 2 ^ 32 + 1 := rfl

/-- Canonicalize a `UInt64` into `[0, p)`. -/
@[inline] def canonicalizeU64 (x : UInt64) : UInt64 :=
  if MOD_U64 ≤ x then x - MOD_U64 else x

/-- Canonical representative predicate `val < p`. -/
def Canonical (a : Goldilocks) : Prop := a.val.toNat < modulus

/-- Semantic value in `[0, p)` (defined unconditionally for every `UInt64`). -/
def toNat (a : Goldilocks) : Nat := a.val.toNat % modulus

@[inline] def canonicalize (a : Goldilocks) : Goldilocks := ⟨canonicalizeU64 a.val⟩
@[inline] def zero : Goldilocks := ⟨0⟩
@[inline] def one : Goldilocks := ⟨1⟩
@[inline] def ofUInt64 (x : UInt64) : Goldilocks := ⟨canonicalizeU64 x⟩
def ofNat (n : Nat) : Goldilocks := ⟨UInt64.ofNat (n % modulus)⟩

/-- Addition modulo `p`, returning a canonical representative (no input canonicalization). -/
@[inline] def add (a b : Goldilocks) : Goldilocks :=
  let s := a.val + b.val
  let c := addCarryOut a.val b.val 0
  if c < 1 then ⟨canonicalizeU64 s⟩
  else
    let r := s + EPSILON
    let c2 := addCarryOut s EPSILON 0
    if c2 < 1 then ⟨canonicalizeU64 r⟩
    else ⟨r + EPSILON⟩

/-- Subtraction modulo `p`, returning a canonical representative (no input canonicalization). -/
@[inline] def sub (a b : Goldilocks) : Goldilocks :=
  let d := a.val - b.val
  if a.val < b.val then
    let r := d - EPSILON
    ⟨if d < EPSILON then r - EPSILON else r⟩
  else
    ⟨canonicalizeU64 d⟩

/-- Additive inverse modulo `p`, returning a canonical representative. -/
@[inline] def neg (a : Goldilocks) : Goldilocks :=
  let x := canonicalizeU64 a.val
  ⟨if x < 1 then 0 else MOD_U64 - x⟩

/-- Multiply by `3` modulo `p` via a single 64×64 wide product (`hi ∈ {0, 1, 2}`) and one
`ε`-fold (`hi * 2^64 ≡ hi * ε`). Works unconditionally for non-canonical inputs. -/
@[inline] def mul3 (a : Goldilocks) : Goldilocks :=
  let hi := mulWideHi a.val 3
  let lo := mulWideLo a.val 3
  let t := hi * EPSILON
  let s := lo + t
  let c := addCarryOut lo t 0
  if c < 1 then ⟨canonicalizeU64 s⟩
  else ⟨s + EPSILON⟩

/-- Reduce an arbitrary 128-bit integer `lo + hi * 2^64` modulo `p` via `ε`-folding:
`lo + hi_lo * 2^64 + hi_hi * 2^96 ≡ lo - hi_hi + hi_lo * ε (mod p)`. -/
@[inline] def reduce128 (lo hi : UInt64) : Goldilocks :=
  let hiLo := lo32 hi
  let hiHi := hi32 hi
  let d := lo - hiHi
  let d' := if lo < hiHi then d - EPSILON else d
  let t := hiLo * EPSILON
  let s := d' + t
  let c := addCarryOut d' t 0
  let r := if c < 1 then s else s + EPSILON
  ⟨canonicalizeU64 r⟩

/-- Reduce a 160-bit integer `lo + hi * 2^64 + ov * 2^128` (`ov < 2^32 - 1`) modulo `p` via
`ε`-folding: `2^64 ≡ ε`, `2^96 ≡ -1`, `2^128 ≡ -2^32 (mod p)`, so
`lo + hi_lo * 2^64 + hi_hi * 2^96 + ov * 2^128 ≡ lo - (hi_hi + ov * 2^32) + hi_lo * ε`. -/
@[inline] def reduce160 (lo hi ov : UInt64) : Goldilocks :=
  let hiLo := lo32 hi
  let hiHi := hi32 hi
  let subTerm := hiHi ||| (ov <<< 32)
  let d := lo - subTerm
  let d' := if lo < subTerm then d - EPSILON else d
  let t := hiLo * EPSILON
  let s := d' + t
  let c := addCarryOut d' t 0
  let r := if c < 1 then s else s + EPSILON
  ⟨canonicalizeU64 r⟩

/-- Multiplication modulo `p` using 64×64→128 wide product + `ε`-folding. -/
@[inline] def mul (a b : Goldilocks) : Goldilocks :=
  reduce128 (mulWideLo a.val b.val) (mulWideHi a.val b.val)

/-- Squaring modulo `p`. -/
@[inline] def sqr (a : Goldilocks) : Goldilocks := mul a a

/-- Repeated squaring `a ^ (2 ^ k)`. -/
def sqrN : Nat → Goldilocks → Goldilocks
  | 0, a => a
  | k + 1, a => sqrN k (sqr a)

/-- Binary exponentiation `a ^ e (mod p)`. -/
def powLoop (acc base : Goldilocks) : Nat → Goldilocks
  | 0 => acc
  | e + 1 =>
    let e' := e + 1
    let acc' := if e' % 2 = 1 then mul acc base else acc
    powLoop acc' (sqr base) (e' / 2)
termination_by e => e

/-- Exponentiation `a ^ e (mod p)`. -/
def pow (a : Goldilocks) (e : Nat) : Goldilocks :=
  powLoop one a e

/-- Multiplicative inverse via the 72-op Goldilocks addition chain for
`a ^ (p - 2) = a ^ ((2^31 - 1) * 2^33 + (2^32 - 1))`. Returns `0` for `0`. -/
def inv (a : Goldilocks) : Goldilocks :=
  let t2 := mul (sqr a) a             -- a^(2^2 - 1)
  let t3 := mul (sqr t2) a            -- a^(2^3 - 1)
  let t6 := mul (sqrN 3 t3) t3        -- a^(2^6 - 1)
  let t12 := mul (sqrN 6 t6) t6       -- a^(2^12 - 1)
  let t24 := mul (sqrN 12 t12) t12    -- a^(2^24 - 1)
  let t30 := mul (sqrN 6 t24) t6      -- a^(2^30 - 1)
  let t31 := mul (sqr t30) a          -- a^(2^31 - 1)
  let t32 := mul (sqr t31) a          -- a^(2^32 - 1)
  mul (sqrN 33 t31) t32               -- a^((2^31 - 1) * 2^33 + (2^32 - 1)) = a^(p - 2)

instance : Zero Goldilocks := ⟨zero⟩
instance : One Goldilocks := ⟨one⟩
instance : Add Goldilocks := ⟨add⟩
instance : Sub Goldilocks := ⟨sub⟩
instance : Neg Goldilocks := ⟨neg⟩
instance : Mul Goldilocks := ⟨mul⟩
instance : Pow Goldilocks Nat := ⟨pow⟩

/-! ## Canonicalization & Arithmetic Correctness Proofs -/

theorem canonicalizeU64_toNat (x : UInt64) : (canonicalizeU64 x).toNat = x.toNat % modulus := by
  have hx := UInt64.toNat_lt x
  unfold canonicalizeU64
  by_cases h : MOD_U64 ≤ x
  · have h' : modulus ≤ x.toNat := by rw [← modU64_toNat]; exact UInt64.le_iff_toNat_le.mp h
    rw [ite_eq_left h, UInt64.toNat_sub, modU64_toNat]
    dsimp only [modulus, goldilocksMod] at h' ⊢
    omega
  · have h' : x.toNat < modulus := by
      have := mt UInt64.le_iff_toNat_le.mpr h
      rw [modU64_toNat] at this; omega
    rw [ite_eq_right h, Nat.mod_eq_of_lt h']

theorem canonicalizeU64_lt (x : UInt64) : (canonicalizeU64 x).toNat < modulus := by
  rw [canonicalizeU64_toNat]
  exact Nat.mod_lt _ (by decide)

theorem toNat_lt (a : Goldilocks) : a.toNat < modulus :=
  Nat.mod_lt _ (by decide)

theorem toNat_eq_val_of_canonical {a : Goldilocks} (ha : a.Canonical) : a.toNat = a.val.toNat :=
  Nat.mod_eq_of_lt ha

theorem eq_of_toNat_eq {a b : Goldilocks} (ha : a.Canonical) (hb : b.Canonical)
    (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b
  congr 1
  apply UInt64.toNat_inj.mp
  rw [← toNat_eq_val_of_canonical ha, ← toNat_eq_val_of_canonical hb]
  exact h

theorem canonical_canonicalize (a : Goldilocks) : (canonicalize a).Canonical :=
  canonicalizeU64_lt a.val

theorem toNat_canonicalize (a : Goldilocks) : (canonicalize a).toNat = a.toNat := by
  unfold toNat canonicalize
  rw [canonicalizeU64_toNat, Nat.mod_mod]

theorem canonical_zero : zero.Canonical := by unfold Canonical zero; decide
theorem canonical_one : one.Canonical := by unfold Canonical one; decide
theorem canonical_ofUInt64 (x : UInt64) : (ofUInt64 x).Canonical := canonicalizeU64_lt x

theorem canonical_ofNat (n : Nat) : (ofNat n).Canonical := by
  unfold Canonical ofNat
  rw [uint64_toNat_ofNat]
  have hlt : n % modulus < modulus := Nat.mod_lt n (by decide)
  have hlt64 : n % modulus < 2 ^ 64 := Nat.lt_trans hlt (by decide)
  rw [Nat.mod_eq_of_lt hlt64]
  exact hlt

theorem toNat_zero : zero.toNat = 0 := rfl
theorem toNat_one : one.toNat = 1 := rfl

theorem toNat_ofUInt64 (x : UInt64) : (ofUInt64 x).toNat = x.toNat % modulus := by
  unfold toNat ofUInt64
  rw [canonicalizeU64_toNat, Nat.mod_mod]

theorem toNat_ofNat (n : Nat) : (ofNat n).toNat = n % modulus := by
  rw [toNat_eq_val_of_canonical (canonical_ofNat n)]
  unfold ofNat
  rw [uint64_toNat_ofNat]
  have hlt : n % modulus < modulus := Nat.mod_lt n (by decide)
  exact Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))

private theorem carry_zero_lt_one (c : UInt64) : (c < 1) ↔ c.toNat = 0 := by
  constructor
  · intro h; have := UInt64.lt_iff_toNat_lt.mp h; have h1 : (1 : UInt64).toNat = 1 := rfl; omega
  · intro h; apply UInt64.lt_iff_toNat_lt.mpr; have h1 : (1 : UInt64).toNat = 1 := rfl; omega

theorem add_spec (a b : Goldilocks) :
    (add a b).Canonical ∧ (add a b).toNat = (a.toNat + b.toNat) % modulus := by
  unfold add
  dsimp only
  have haLt := UInt64.toNat_lt a.val
  have hbLt := UInt64.toNat_lt b.val
  have hc := addCarryOut_toNat a.val b.val 0
  rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at hc
  by_cases hlt : addCarryOut a.val b.val 0 < 1
  · rw [ite_eq_left hlt]
    have hc0 := (carry_zero_lt_one _).mp hlt
    rw [hc0] at hc
    have hsum : a.val.toNat + b.val.toNat < 2 ^ 64 := by omega
    refine ⟨canonicalizeU64_lt _, ?_⟩
    unfold toNat
    rw [canonicalizeU64_toNat, Nat.mod_mod, UInt64.toNat_add, Nat.mod_eq_of_lt hsum, Nat.add_mod]
  · rw [ite_eq_right hlt]
    have hcNe := mt (carry_zero_lt_one _).mpr hlt
    have hsum : 2 ^ 64 ≤ a.val.toNat + b.val.toNat := by omega
    generalize hs : a.val + b.val = s
    have hsN : s.toNat = a.val.toNat + b.val.toNat - 2 ^ 64 := by
      rw [← hs, UInt64.toNat_add]; omega
    have hsLt := UInt64.toNat_lt s
    have hc2 := addCarryOut_toNat s EPSILON 0
    rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero, epsilon_toNat] at hc2
    by_cases hlt2 : addCarryOut s EPSILON 0 < 1
    · rw [ite_eq_left hlt2]
      have hc2z := (carry_zero_lt_one _).mp hlt2
      rw [hc2z] at hc2
      have hsum2 : s.toNat + (2 ^ 32 - 1) < 2 ^ 64 := by omega
      refine ⟨by unfold Canonical; dsimp only; exact canonicalizeU64_lt (s + EPSILON), ?_⟩
      unfold toNat
      dsimp only
      rw [canonicalizeU64_toNat, Nat.mod_mod, UInt64.toNat_add, epsilon_toNat,
        Nat.mod_eq_of_lt hsum2, ← Nat.add_mod]
      dsimp only [modulus, goldilocksMod]
      omega
    · rw [ite_eq_right hlt2]
      have hc2Ne := mt (carry_zero_lt_one _).mpr hlt2
      have hsum2 : 2 ^ 64 ≤ s.toNat + (2 ^ 32 - 1) := by omega
      have hrN : (s + EPSILON).toNat = s.toNat + (2 ^ 32 - 1) - 2 ^ 64 := by
        rw [UInt64.toNat_add, epsilon_toNat]; omega
      have hfinN : (s + EPSILON + EPSILON).toNat = s.toNat + 2 * (2 ^ 32 - 1) - 2 ^ 64 := by
        rw [UInt64.toNat_add, hrN, epsilon_toNat]; omega
      have hcan : (⟨s + EPSILON + EPSILON⟩ : Goldilocks).Canonical := by
        unfold Canonical; dsimp only; rw [hfinN]
        dsimp only [modulus, goldilocksMod]; omega
      refine ⟨hcan, ?_⟩
      rw [toNat_eq_val_of_canonical hcan]
      dsimp only
      rw [hfinN]
      unfold toNat
      rw [← Nat.add_mod]
      dsimp only [modulus, goldilocksMod]
      omega

theorem canonical_add (a b : Goldilocks) : (add a b).Canonical := (add_spec a b).1

theorem toNat_add (a b : Goldilocks) : (add a b).toNat = (a.toNat + b.toNat) % modulus :=
  (add_spec a b).2

theorem sub_spec (a b : Goldilocks) :
    (sub a b).Canonical ∧ (sub a b).toNat = (a.toNat + modulus - b.toNat) % modulus := by
  unfold sub
  dsimp only
  have haLt := UInt64.toNat_lt a.val
  have hbLt := UInt64.toNat_lt b.val
  have haMod : a.toNat = a.val.toNat % modulus := rfl
  have hbMod : b.toNat = b.val.toNat % modulus := rfl
  by_cases hlt : a.val < b.val
  · rw [ite_eq_left hlt]
    have hlt' := UInt64.lt_iff_toNat_lt.mp hlt
    let d := a.val - b.val
    have hdN : d.toNat = 2 ^ 64 - b.val.toNat + a.val.toNat := by
      dsimp only [d]; rw [UInt64.toNat_sub]; omega
    by_cases hdLt : d < EPSILON
    · rw [ite_eq_left hdLt]
      have hdLt' : d.toNat < 2 ^ 32 - 1 := by
        rw [← epsilon_toNat]; exact UInt64.lt_iff_toNat_lt.mp hdLt
      have hrN : (d - EPSILON - EPSILON).toNat =
          2 ^ 64 + d.toNat - 2 * (2 ^ 32 - 1) := by
        rw [UInt64.toNat_sub, UInt64.toNat_sub, epsilon_toNat]; omega
      have hcan : (⟨d - EPSILON - EPSILON⟩ : Goldilocks).Canonical := by
        unfold Canonical; dsimp only; rw [hrN]
        dsimp only [modulus, goldilocksMod]; omega
      refine ⟨hcan, ?_⟩
      rw [toNat_eq_val_of_canonical hcan]
      dsimp only
      rw [hrN, haMod, hbMod]
      dsimp only [modulus, goldilocksMod]
      omega
    · rw [ite_eq_right hdLt]
      have hdGe' : 2 ^ 32 - 1 ≤ d.toNat := by
        have := mt UInt64.lt_iff_toNat_lt.mpr hdLt; rw [epsilon_toNat] at this; omega
      have hrN : (d - EPSILON).toNat = d.toNat - (2 ^ 32 - 1) := by
        rw [UInt64.toNat_sub, epsilon_toNat]; omega
      have hcan : (⟨d - EPSILON⟩ : Goldilocks).Canonical := by
        unfold Canonical; dsimp only; rw [hrN]
        dsimp only [modulus, goldilocksMod]; omega
      refine ⟨hcan, ?_⟩
      rw [toNat_eq_val_of_canonical hcan]
      dsimp only
      rw [hrN, haMod, hbMod]
      dsimp only [modulus, goldilocksMod]
      omega
  · rw [ite_eq_right hlt]
    have hge' := mt UInt64.lt_iff_toNat_lt.mpr hlt
    refine ⟨canonicalizeU64_lt _, ?_⟩
    unfold toNat
    rw [canonicalizeU64_toNat, Nat.mod_mod, UInt64.toNat_sub]
    dsimp only [modulus, goldilocksMod]
    omega

theorem canonical_sub (a b : Goldilocks) : (sub a b).Canonical := (sub_spec a b).1

theorem toNat_sub (a b : Goldilocks) :
    (sub a b).toNat = (a.toNat + modulus - b.toNat) % modulus :=
  (sub_spec a b).2

theorem mul3_spec (a : Goldilocks) :
    (mul3 a).Canonical ∧ (mul3 a).toNat = (3 * a.toNat) % modulus := by
  unfold mul3
  dsimp only
  have haLt := UInt64.toNat_lt a.val
  let lo := mulWideLo a.val 3
  let hi := mulWideHi a.val 3
  have hp : lo.toNat + hi.toNat * 2 ^ 64 = a.val.toNat * 3 := by
    have h := mulWide_spec a.val 3
    rw [show (3 : UInt64).toNat = 3 from rfl] at h
    exact h
  have hloLt := UInt64.toNat_lt lo
  have hhiLt : hi.toNat ≤ 2 := by omega
  let t := hi * EPSILON
  have htN : t.toNat = hi.toNat * (2 ^ 32 - 1) := by
    dsimp only [t]; rw [UInt64.toNat_mul, epsilon_toNat]; exact Nat.mod_eq_of_lt (by omega)
  have hc := addCarryOut_toNat lo t 0
  rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at hc
  by_cases hlt : addCarryOut lo t 0 < 1
  · rw [ite_eq_left hlt]
    have hc0 := (carry_zero_lt_one _).mp hlt
    rw [hc0] at hc
    have hsum : lo.toNat + t.toNat < 2 ^ 64 := by omega
    refine ⟨canonicalizeU64_lt (lo + t), ?_⟩
    unfold toNat
    dsimp only
    rw [canonicalizeU64_toNat, Nat.mod_mod, UInt64.toNat_add, Nat.mod_eq_of_lt hsum,
      Nat.mul_mod_mod]
    dsimp only [modulus, goldilocksMod]
    omega
  · rw [ite_eq_right hlt]
    have hcNe := mt (carry_zero_lt_one _).mpr hlt
    have hsum : 2 ^ 64 ≤ lo.toNat + t.toNat := by omega
    have hsN : (lo + t).toNat = lo.toNat + t.toNat - 2 ^ 64 := by
      rw [UInt64.toNat_add]; omega
    have hfinN : (lo + t + EPSILON).toNat = lo.toNat + t.toNat + (2 ^ 32 - 1) - 2 ^ 64 := by
      rw [UInt64.toNat_add, hsN, epsilon_toNat]; omega
    have hcan : (⟨lo + t + EPSILON⟩ : Goldilocks).Canonical := by
      unfold Canonical; dsimp only; rw [hfinN]
      dsimp only [modulus, goldilocksMod]; omega
    refine ⟨hcan, ?_⟩
    rw [toNat_eq_val_of_canonical hcan]
    dsimp only
    rw [hfinN]
    unfold toNat
    rw [Nat.mul_mod_mod]
    dsimp only [modulus, goldilocksMod]
    omega

theorem canonical_mul3 (a : Goldilocks) : (mul3 a).Canonical := (mul3_spec a).1

theorem toNat_mul3 (a : Goldilocks) : (mul3 a).toNat = (3 * a.toNat) % modulus :=
  (mul3_spec a).2

theorem canonical_neg (a : Goldilocks) : (neg a).Canonical := by
  unfold Canonical neg
  dsimp only
  have hxLt := canonicalizeU64_lt a.val
  by_cases h0 : canonicalizeU64 a.val < 1
  · rw [ite_eq_left h0]; decide
  · have hpos : 0 < (canonicalizeU64 a.val).toNat := by
      have := mt (carry_zero_lt_one _).mpr h0; omega
    rw [ite_eq_right h0, UInt64.toNat_sub, modU64_toNat]
    dsimp only [modulus, goldilocksMod] at hxLt ⊢
    omega

theorem toNat_neg (a : Goldilocks) : (neg a).toNat = (modulus - a.toNat) % modulus := by
  rw [toNat_eq_val_of_canonical (canonical_neg a)]
  unfold neg toNat
  dsimp only
  have hx := canonicalizeU64_toNat a.val
  have hxLt := canonicalizeU64_lt a.val
  by_cases h0 : canonicalizeU64 a.val < 1
  · have hx0 := (carry_zero_lt_one _).mp h0
    rw [ite_eq_left h0, UInt64.toNat_zero, ← hx, hx0, Nat.sub_zero, Nat.mod_self]
  · have hpos : 0 < (canonicalizeU64 a.val).toNat := by
      have := mt (carry_zero_lt_one _).mpr h0; omega
    rw [ite_eq_right h0, UInt64.toNat_sub, modU64_toNat, hx]
    rw [hx] at hpos hxLt
    dsimp only [modulus, goldilocksMod] at hpos hxLt ⊢
    omega

theorem canonical_reduce128 (lo hi : UInt64) : (reduce128 lo hi).Canonical :=
  canonicalizeU64_lt _

theorem toNat_reduce128 (lo hi : UInt64) :
    (reduce128 lo hi).toNat = (lo.toNat + hi.toNat * 2 ^ 64) % modulus := by
  unfold reduce128 toNat
  dsimp only
  rw [canonicalizeU64_toNat, Nat.mod_mod]
  have hloLt := UInt64.toNat_lt lo
  have hhiLt := UInt64.toNat_lt hi
  have hhiLo := lo32_toNat hi
  have hhiHi := hi32_toNat hi
  have hhiLoLt : (lo32 hi).toNat < 2 ^ 32 := by omega
  have hhiHiLt : (hi32 hi).toNat < 2 ^ 32 := by omega
  have htN : (lo32 hi * EPSILON).toNat = (lo32 hi).toNat * (2 ^ 32 - 1) := by
    rw [UInt64.toNat_mul, epsilon_toNat]
    have hmul : (lo32 hi).toNat * (2 ^ 32 - 1) < 2 ^ 64 := by
      have := Nat.mul_le_mul (Nat.le_of_lt_succ (by omega : (lo32 hi).toNat < 2 ^ 32))
        (Nat.le_refl (2 ^ 32 - 1))
      omega
    exact Nat.mod_eq_of_lt hmul
  have htLt : (lo32 hi * EPSILON).toNat ≤ 2 ^ 64 - 2 ^ 33 + 1 := by
    rw [htN]
    have h1 : (lo32 hi).toNat ≤ 2 ^ 32 - 1 := by omega
    have := Nat.mul_le_mul_right (2 ^ 32 - 1) h1
    omega
  -- `d'` satisfies `d' + hiHi ≡ lo (mod p)` and `d' < 2^64`.
  let d' : UInt64 := if lo < hi32 hi then lo - hi32 hi - EPSILON else lo - hi32 hi
  have hd'Lt := UInt64.toNat_lt d'
  have hd'Eq : (d'.toNat + (hi32 hi).toNat) % modulus = lo.toNat % modulus := by
    dsimp only [d']
    by_cases hlt : lo < hi32 hi
    · have hlt' := UInt64.lt_iff_toNat_lt.mp hlt
      rw [ite_eq_left hlt, UInt64.toNat_sub, UInt64.toNat_sub, epsilon_toNat]
      dsimp only [modulus, goldilocksMod]
      omega
    · have hge' := mt UInt64.lt_iff_toNat_lt.mpr hlt
      rw [ite_eq_right hlt, UInt64.toNat_sub]
      dsimp only [modulus, goldilocksMod]
      omega
  -- `r` satisfies `r ≡ d' + t (mod p)`.
  have hc := addCarryOut_toNat d' (lo32 hi * EPSILON) 0
  rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at hc
  have hrEq : (if addCarryOut d' (lo32 hi * EPSILON) 0 < 1 then d' + lo32 hi * EPSILON
      else d' + lo32 hi * EPSILON + EPSILON).toNat % modulus =
      (d'.toNat + (lo32 hi * EPSILON).toNat) % modulus := by
    by_cases hc0 : addCarryOut d' (lo32 hi * EPSILON) 0 < 1
    · rw [ite_eq_left hc0, UInt64.toNat_add]
      have hcz := (carry_zero_lt_one _).mp hc0
      rw [hcz] at hc
      have hsum : d'.toNat + (lo32 hi * EPSILON).toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hsum]
    · rw [ite_eq_right hc0, UInt64.toNat_add, UInt64.toNat_add, epsilon_toNat]
      have hcNe := mt (carry_zero_lt_one _).mpr hc0
      have hsum : 2 ^ 64 ≤ d'.toNat + (lo32 hi * EPSILON).toNat := by omega
      have hsumHi : d'.toNat + (lo32 hi * EPSILON).toNat ≤ 2 * 2 ^ 64 - 2 ^ 33 := by omega
      have hmod1 : (d'.toNat + (lo32 hi * EPSILON).toNat) % 2 ^ 64 =
          d'.toNat + (lo32 hi * EPSILON).toNat - 2 ^ 64 := by omega
      rw [hmod1]
      dsimp only [modulus, goldilocksMod]
      omega
  change (if addCarryOut d' (lo32 hi * EPSILON) 0 < 1 then d' + lo32 hi * EPSILON
      else d' + lo32 hi * EPSILON + EPSILON).toNat % modulus = _
  rw [hrEq]
  -- Combine `d' + hiHi ≡ lo (mod p)` with `2^64 ≡ 2^32 - 1 (mod p)` and `2^96 + 1 ≡ 0 (mod p)`.
  have hhiSplit : hi.toNat = (lo32 hi).toNat + (hi32 hi).toNat * 2 ^ 32 := by omega
  have h1 : (d'.toNat + (lo32 hi * EPSILON).toNat + (hi32 hi).toNat) % modulus =
      (lo.toNat + (lo32 hi).toNat * (2 ^ 32 - 1)) % modulus := by
    rw [htN, show d'.toNat + (lo32 hi).toNat * (2 ^ 32 - 1) + (hi32 hi).toNat =
      (d'.toNat + (hi32 hi).toNat) + (lo32 hi).toNat * (2 ^ 32 - 1) by omega,
      Nat.add_mod, hd'Eq, ← Nat.add_mod]
  have h2 : (lo.toNat + hi.toNat * 2 ^ 64 + (hi32 hi).toNat) % modulus =
      (lo.toNat + (lo32 hi).toNat * (2 ^ 32 - 1)) % modulus := by
    rw [hhiSplit, Nat.add_mul, Nat.mul_assoc]
    have h64 : 2 ^ 64 = modulus + (2 ^ 32 - 1) := by decide
    have h96 : 2 ^ 32 * 2 ^ 64 + 1 = modulus * (2 ^ 32 + 1) := by decide
    have hrew : lo.toNat + ((lo32 hi).toNat * 2 ^ 64 + (hi32 hi).toNat * (2 ^ 32 * 2 ^ 64)) +
        (hi32 hi).toNat =
        (lo.toNat + (lo32 hi).toNat * (2 ^ 32 - 1)) +
        ((lo32 hi).toNat + (hi32 hi).toNat * (2 ^ 32 + 1)) * modulus := by
      have hm1 : (lo32 hi).toNat * 2 ^ 64 = (lo32 hi).toNat * modulus + (lo32 hi).toNat * (2 ^ 32 - 1) := by
        rw [h64, Nat.mul_add]
      have hm2 : (hi32 hi).toNat * (2 ^ 32 * 2 ^ 64) + (hi32 hi).toNat =
          (hi32 hi).toNat * (2 ^ 32 + 1) * modulus := by
        calc (hi32 hi).toNat * (2 ^ 32 * 2 ^ 64) + (hi32 hi).toNat
          _ = (hi32 hi).toNat * (2 ^ 32 * 2 ^ 64 + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = (hi32 hi).toNat * (modulus * (2 ^ 32 + 1)) := by rw [h96]
          _ = (hi32 hi).toNat * (2 ^ 32 + 1) * modulus := by
            rw [Nat.mul_comm modulus (2 ^ 32 + 1), Nat.mul_assoc]
      rw [Nat.add_mul, hm1]; omega
    rw [hrew, Nat.add_mul_mod_self_right]
  have heq : (d'.toNat + (lo32 hi * EPSILON).toNat + (hi32 hi).toNat) % modulus =
      (lo.toNat + hi.toNat * 2 ^ 64 + (hi32 hi).toNat) % modulus := h1.trans h2.symm
  -- Cancel `(hi32 hi).toNat` modulo `modulus`.
  have hA := Nat.mod_lt (d'.toNat + (lo32 hi * EPSILON).toNat) (by decide : 0 < modulus)
  have hB := Nat.mod_lt (lo.toNat + hi.toNat * 2 ^ 64) (by decide : 0 < modulus)
  rw [Nat.add_mod (d'.toNat + (lo32 hi * EPSILON).toNat),
    Nat.add_mod (lo.toNat + hi.toNat * 2 ^ 64)] at heq
  have hC := Nat.mod_lt (hi32 hi).toNat (by decide : 0 < modulus)
  dsimp only [modulus, goldilocksMod] at hA hB hC heq ⊢
  omega

private theorem lor_shift32_eq_add {x y : Nat} (hx : x < 2 ^ 32) :
    x ||| (y * 2 ^ 32) = x + y * 2 ^ 32 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.mul_comm y (2 ^ 32), Nat.add_comm x, Nat.testBit_or]
  have hx' : x = 2 ^ 32 * 0 + x := by rw [Nat.mul_zero, Nat.zero_add]
  have hy' : 2 ^ 32 * y = 2 ^ 32 * y + 0 := (Nat.add_zero _).symm
  conv => lhs; rw [hx', hy']
  rw [Nat.testBit_two_pow_mul_add 0 hx, Nat.testBit_two_pow_mul_add y (by decide : 0 < 2 ^ 32),
    Nat.testBit_two_pow_mul_add y hx]
  by_cases hj : j < 32
  · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj, Nat.zero_testBit, Bool.or_false]
  · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj, Nat.zero_testBit, Bool.false_or]

theorem reduce160_canonical (lo hi ov : UInt64) : (reduce160 lo hi ov).Canonical :=
  canonicalizeU64_lt _

theorem reduce160_toNat (lo hi ov : UInt64) (hov : ov.toNat < 2 ^ 32 - 1) :
    (reduce160 lo hi ov).toNat =
      (lo.toNat + hi.toNat * 2 ^ 64 + ov.toNat * 2 ^ 128) % modulus := by
  unfold reduce160 toNat
  dsimp only
  rw [canonicalizeU64_toNat, Nat.mod_mod]
  have hloLt := UInt64.toNat_lt lo
  have hhiLt := UInt64.toNat_lt hi
  have hhiLo := lo32_toNat hi
  have hhiHi := hi32_toNat hi
  have hhiLoLt : (lo32 hi).toNat < 2 ^ 32 := by omega
  have hhiHiLt : (hi32 hi).toNat < 2 ^ 32 := by omega
  let subTerm : UInt64 := hi32 hi ||| (ov <<< 32)
  have hovShl : (ov <<< 32).toNat = ov.toNat * 2 ^ 32 := by
    rw [toNat_shl ov 32 (by decide), show (32 : UInt64).toNat = 32 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have hsubN : subTerm.toNat = (hi32 hi).toNat + ov.toNat * 2 ^ 32 := by
    dsimp only [subTerm]
    rw [UInt64.toNat_or, hovShl]
    exact lor_shift32_eq_add hhiHiLt
  have hsubLt : subTerm.toNat ≤ 2 ^ 64 - 2 ^ 32 - 1 := by omega
  have htN : (lo32 hi * EPSILON).toNat = (lo32 hi).toNat * (2 ^ 32 - 1) := by
    rw [UInt64.toNat_mul, epsilon_toNat]
    have hmul : (lo32 hi).toNat * (2 ^ 32 - 1) < 2 ^ 64 := by
      have := Nat.mul_le_mul (Nat.le_of_lt_succ (by omega : (lo32 hi).toNat < 2 ^ 32))
        (Nat.le_refl (2 ^ 32 - 1))
      omega
    exact Nat.mod_eq_of_lt hmul
  have htLt : (lo32 hi * EPSILON).toNat ≤ 2 ^ 64 - 2 ^ 33 + 1 := by
    rw [htN]
    have h1 : (lo32 hi).toNat ≤ 2 ^ 32 - 1 := by omega
    have := Nat.mul_le_mul_right (2 ^ 32 - 1) h1
    omega
  -- `d'` satisfies `d' + subTerm ≡ lo (mod p)` and `d' < 2^64`.
  let d' : UInt64 := if lo < subTerm then lo - subTerm - EPSILON else lo - subTerm
  have hd'Lt := UInt64.toNat_lt d'
  have hd'Eq : (d'.toNat + subTerm.toNat) % modulus = lo.toNat % modulus := by
    dsimp only [d']
    by_cases hlt : lo < subTerm
    · have hlt' := UInt64.lt_iff_toNat_lt.mp hlt
      rw [ite_eq_left hlt, UInt64.toNat_sub, UInt64.toNat_sub, epsilon_toNat]
      dsimp only [modulus, goldilocksMod]
      omega
    · have hge' := mt UInt64.lt_iff_toNat_lt.mpr hlt
      rw [ite_eq_right hlt, UInt64.toNat_sub]
      dsimp only [modulus, goldilocksMod]
      omega
  -- `r` satisfies `r ≡ d' + t (mod p)`.
  have hc := addCarryOut_toNat d' (lo32 hi * EPSILON) 0
  rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at hc
  have hrEq : (if addCarryOut d' (lo32 hi * EPSILON) 0 < 1 then d' + lo32 hi * EPSILON
      else d' + lo32 hi * EPSILON + EPSILON).toNat % modulus =
      (d'.toNat + (lo32 hi * EPSILON).toNat) % modulus := by
    by_cases hc0 : addCarryOut d' (lo32 hi * EPSILON) 0 < 1
    · rw [ite_eq_left hc0, UInt64.toNat_add]
      have hcz := (carry_zero_lt_one _).mp hc0
      rw [hcz] at hc
      have hsum : d'.toNat + (lo32 hi * EPSILON).toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hsum]
    · rw [ite_eq_right hc0, UInt64.toNat_add, UInt64.toNat_add, epsilon_toNat]
      have hcNe := mt (carry_zero_lt_one _).mpr hc0
      have hsum : 2 ^ 64 ≤ d'.toNat + (lo32 hi * EPSILON).toNat := by omega
      have hsumHi : d'.toNat + (lo32 hi * EPSILON).toNat ≤ 2 * 2 ^ 64 - 2 ^ 33 := by omega
      have hmod1 : (d'.toNat + (lo32 hi * EPSILON).toNat) % 2 ^ 64 =
          d'.toNat + (lo32 hi * EPSILON).toNat - 2 ^ 64 := by omega
      rw [hmod1]
      dsimp only [modulus, goldilocksMod]
      omega
  change (if addCarryOut d' (lo32 hi * EPSILON) 0 < 1 then d' + lo32 hi * EPSILON
      else d' + lo32 hi * EPSILON + EPSILON).toNat % modulus = _
  rw [hrEq]
  -- Combine `d' + subTerm ≡ lo (mod p)` with `2^64 ≡ ε`, `2^96 + 1 ≡ 0`, `2^128 + 2^32 ≡ 0`.
  have hhiSplit : hi.toNat = (lo32 hi).toNat + (hi32 hi).toNat * 2 ^ 32 := by omega
  have h1 : (d'.toNat + (lo32 hi * EPSILON).toNat + subTerm.toNat) % modulus =
      (lo.toNat + (lo32 hi).toNat * (2 ^ 32 - 1)) % modulus := by
    rw [htN, show d'.toNat + (lo32 hi).toNat * (2 ^ 32 - 1) + subTerm.toNat =
      (d'.toNat + subTerm.toNat) + (lo32 hi).toNat * (2 ^ 32 - 1) by omega,
      Nat.add_mod, hd'Eq, ← Nat.add_mod]
  have h2 : (lo.toNat + hi.toNat * 2 ^ 64 + ov.toNat * 2 ^ 128 + subTerm.toNat) % modulus =
      (lo.toNat + (lo32 hi).toNat * (2 ^ 32 - 1)) % modulus := by
    rw [hhiSplit, hsubN, Nat.add_mul, Nat.mul_assoc]
    have h64 : 2 ^ 64 = modulus + (2 ^ 32 - 1) := by decide
    have h96 : 2 ^ 32 * 2 ^ 64 + 1 = modulus * (2 ^ 32 + 1) := by decide
    have h128 : 2 ^ 128 + 2 ^ 32 = modulus * (2 ^ 64 + 2 ^ 32) := by decide
    have hrew : lo.toNat +
        ((lo32 hi).toNat * 2 ^ 64 + (hi32 hi).toNat * (2 ^ 32 * 2 ^ 64)) +
        ov.toNat * 2 ^ 128 + ((hi32 hi).toNat + ov.toNat * 2 ^ 32) =
        (lo.toNat + (lo32 hi).toNat * (2 ^ 32 - 1)) +
        ((lo32 hi).toNat + (hi32 hi).toNat * (2 ^ 32 + 1) +
          ov.toNat * (2 ^ 64 + 2 ^ 32)) * modulus := by
      have hm1 : (lo32 hi).toNat * 2 ^ 64 =
          (lo32 hi).toNat * modulus + (lo32 hi).toNat * (2 ^ 32 - 1) := by
        rw [h64, Nat.mul_add]
      have hm2 : (hi32 hi).toNat * (2 ^ 32 * 2 ^ 64) + (hi32 hi).toNat =
          (hi32 hi).toNat * (2 ^ 32 + 1) * modulus := by
        calc (hi32 hi).toNat * (2 ^ 32 * 2 ^ 64) + (hi32 hi).toNat
          _ = (hi32 hi).toNat * (2 ^ 32 * 2 ^ 64 + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = (hi32 hi).toNat * (modulus * (2 ^ 32 + 1)) := by rw [h96]
          _ = (hi32 hi).toNat * (2 ^ 32 + 1) * modulus := by
            rw [Nat.mul_comm modulus (2 ^ 32 + 1), Nat.mul_assoc]
      have hm3 : ov.toNat * 2 ^ 128 + ov.toNat * 2 ^ 32 =
          ov.toNat * (2 ^ 64 + 2 ^ 32) * modulus := by
        calc ov.toNat * 2 ^ 128 + ov.toNat * 2 ^ 32
          _ = ov.toNat * (2 ^ 128 + 2 ^ 32) := (Nat.mul_add _ _ _).symm
          _ = ov.toNat * (modulus * (2 ^ 64 + 2 ^ 32)) := by rw [h128]
          _ = ov.toNat * (2 ^ 64 + 2 ^ 32) * modulus := by
            rw [Nat.mul_comm modulus (2 ^ 64 + 2 ^ 32), Nat.mul_assoc]
      have hgroup : ∀ a b1 b2 c d e : Nat,
          a + (b1 + b2) + c + (d + e) = a + b1 + (b2 + d) + (c + e) := fun _ _ _ _ _ _ => by
        omega
      rw [hgroup, hm1, hm2, hm3, Nat.add_mul, Nat.add_mul]
      omega
    rw [hrew, Nat.add_mul_mod_self_right]
  have heq : (d'.toNat + (lo32 hi * EPSILON).toNat + subTerm.toNat) % modulus =
      (lo.toNat + hi.toNat * 2 ^ 64 + ov.toNat * 2 ^ 128 + subTerm.toNat) % modulus :=
    h1.trans h2.symm
  -- Cancel `subTerm.toNat` modulo `modulus`.
  have hA := Nat.mod_lt (d'.toNat + (lo32 hi * EPSILON).toNat) (by decide : 0 < modulus)
  have hB := Nat.mod_lt (lo.toNat + hi.toNat * 2 ^ 64 + ov.toNat * 2 ^ 128)
    (by decide : 0 < modulus)
  rw [Nat.add_mod (d'.toNat + (lo32 hi * EPSILON).toNat),
    Nat.add_mod (lo.toNat + hi.toNat * 2 ^ 64 + ov.toNat * 2 ^ 128)] at heq
  have hC := Nat.mod_lt subTerm.toNat (by decide : 0 < modulus)
  dsimp only [modulus, goldilocksMod] at hA hB hC heq ⊢
  omega

theorem canonical_mul (a b : Goldilocks) : (mul a b).Canonical := canonical_reduce128 _ _

theorem toNat_mul (a b : Goldilocks) : (mul a b).toNat = (a.toNat * b.toNat) % modulus := by
  unfold mul
  rw [toNat_reduce128, mulWide_spec, toNat, toNat, ← Nat.mul_mod]

theorem canonical_sqr (a : Goldilocks) : (sqr a).Canonical := canonical_mul a a

theorem toNat_sqr (a : Goldilocks) : (sqr a).toNat = (a.toNat * a.toNat) % modulus :=
  toNat_mul a a

theorem toNat_sqrN : ∀ (k : Nat) (a : Goldilocks),
    (sqrN k a).toNat = a.toNat ^ (2 ^ k) % modulus
  | 0, a => by
    unfold sqrN
    rw [Nat.pow_zero, Nat.pow_one, Nat.mod_eq_of_lt (toNat_lt a)]
  | k + 1, a => by
    unfold sqrN
    rw [toNat_sqrN k (sqr a), toNat_sqr, ← Nat.pow_two, ← Nat.pow_mod, ← Nat.pow_mul,
      Nat.pow_succ']

private theorem toNat_powLoop : ∀ (e : Nat) (acc base : Goldilocks),
    (powLoop acc base e).toNat = (acc.toNat * base.toNat ^ e) % modulus := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro acc base
    match e with
    | 0 =>
      unfold powLoop
      rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (toNat_lt acc)]
    | e + 1 =>
      rw [powLoop]
      have hlt : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by decide)
      rw [ih ((e + 1) / 2) hlt, toNat_sqr, ← Nat.pow_two, Nat.mul_mod, ← Nat.pow_mod,
        ← Nat.pow_mul]
      by_cases hodd : (e + 1) % 2 = 1
      · rw [ite_eq_left hodd, toNat_mul, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
          ← Nat.pow_succ', show (2 * ((e + 1) / 2)).succ = e + 1 by omega]
      · rw [ite_eq_right hodd, ← Nat.mul_mod, show 2 * ((e + 1) / 2) = e + 1 by omega]

theorem toNat_pow (a : Goldilocks) (e : Nat) : (pow a e).toNat = a.toNat ^ e % modulus := by
  unfold pow
  rw [toNat_powLoop, toNat_one, Nat.one_mul]

theorem canonical_inv (a : Goldilocks) : (inv a).Canonical := canonical_mul _ _

theorem toNat_inv (a : Goldilocks) : (inv a).toNat = a.toNat ^ (modulus - 2) % modulus := by
  have step : ∀ (x y : Goldilocks) (e1 e2 e3 : Nat),
      x.toNat = a.toNat ^ e1 % modulus → y.toNat = a.toNat ^ e2 % modulus → e1 + e2 = e3 →
      (mul x y).toNat = a.toNat ^ e3 % modulus := by
    intro x y e1 e2 e3 hx hy he
    rw [toNat_mul, hx, hy, ← Nat.mul_mod, ← Nat.pow_add, he]
  have sqStep : ∀ (x : Goldilocks) (k e1 e2 : Nat),
      x.toNat = a.toNat ^ e1 % modulus → e1 * 2 ^ k = e2 →
      (sqrN k x).toNat = a.toNat ^ e2 % modulus := by
    intro x k e1 e2 hx he
    rw [toNat_sqrN, hx, ← Nat.pow_mod, ← Nat.pow_mul, he]
  have ha : a.toNat = a.toNat ^ 1 % modulus := by
    rw [Nat.pow_one, Nat.mod_eq_of_lt (toNat_lt a)]
  have hsq : ∀ (x : Goldilocks) (e1 e2 : Nat),
      x.toNat = a.toNat ^ e1 % modulus → e1 + e1 = e2 →
      (sqr x).toNat = a.toNat ^ e2 % modulus :=
    fun x e1 e2 hx he => step x x e1 e1 e2 hx hx he
  unfold inv
  dsimp only
  have h2 := step _ _ 2 1 3 (hsq a 1 2 ha rfl) ha rfl
  have h3 := step _ _ 6 1 7 (hsq _ 3 6 h2 rfl) ha rfl
  have h6 := step _ _ 56 7 63 (sqStep _ 3 7 56 h3 rfl) h3 rfl
  have h12 := step _ _ 4032 63 4095 (sqStep _ 6 63 4032 h6 rfl) h6 rfl
  have h24 := step _ _ 16773120 4095 16777215 (sqStep _ 12 4095 16773120 h12 rfl) h12 rfl
  have h30 := step _ _ 1073741760 63 1073741823 (sqStep _ 6 16777215 1073741760 h24 rfl) h6 rfl
  have h31 := step _ _ 2147483646 1 2147483647 (hsq _ 1073741823 2147483646 h30 rfl) ha rfl
  have h32 := step _ _ 4294967294 1 4294967295 (hsq _ 2147483647 4294967294 h31 rfl) ha rfl
  exact step _ _ 18446744065119617024 4294967295 (modulus - 2)
    (sqStep _ 33 2147483647 18446744065119617024 h31 rfl) h32 rfl

/-! ## Certified Primality & Fermat Inverse (`g = 7`) -/

private theorem isPrime_257 : IsPrime 257 := by
  have hpr : HasPrimRoot 257 3 := by
    apply hasPrimRoot_of_factors 257 3 (List.replicate 8 2) (by decide) rfl
    · intro r hr
      rw [List.eq_of_mem_replicate hr]
      exact isPrime_of_checkSmallPrime (by decide)
    · exact pow_mod_eq_of_cert 257 3 (257 - 1) 1 [(1, 3), (0, 249), (0, 1)] (by decide) rfl
    · intro r hr
      rw [List.eq_of_mem_replicate hr]
      have h := pow_mod_eq_of_cert 257 3 ((257 - 1) / 2) 256 [(8, 136), (0, 256)] (by decide) rfl
      rw [h]; decide
  exact isPrime_of_primRoot hpr

private def p65537 : Nat := 65537

private theorem isPrime_65537 : IsPrime 65537 := by
  change IsPrime p65537
  have hpr : HasPrimRoot p65537 3 := by
    apply hasPrimRoot_of_factors p65537 3 (List.replicate 16 2) (by decide) rfl
    · intro r hr
      rw [List.eq_of_mem_replicate hr]
      exact isPrime_of_checkSmallPrime (by decide)
    · exact pow_mod_eq_of_cert p65537 3 (p65537 - 1) 1
        [(1, 3), (0, 54449), (0, 282), (0, 64), (0, 1)] (by decide) rfl
    · intro r hr
      rw [List.eq_of_mem_replicate hr]
      have h := pow_mod_eq_of_cert p65537 3 ((p65537 - 1) / 2) 65536
        [(8, 6561), (0, 15028), (0, 65529), (0, 65536)] (by decide) rfl
      rw [h]; decide
  exact isPrime_of_primRoot hpr

/-- `g = 7` is a primitive root of the Goldilocks prime `p = 2^64 - 2^32 + 1`. -/
theorem goldilocks_primRoot : HasPrimRoot modulus 7 := by
  let fs : List Nat := List.replicate 32 2 ++ [3, 5, 17, 257, 65537]
  apply hasPrimRoot_of_factors modulus 7 fs (by decide) rfl
  · intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · rw [List.eq_of_mem_replicate h1]; exact isPrime_of_checkSmallPrime (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl
      · exact isPrime_of_checkSmallPrime (by decide)
      · exact isPrime_of_checkSmallPrime (by decide)
      · exact isPrime_of_checkSmallPrime (by decide)
      · exact isPrime_257
      · exact isPrime_65537
  · exact pow_mod_eq_of_cert modulus 7 (modulus - 1) 1
      [(15, 4747561509943), (15, 8125271997680889877), (15, 11981551684735969599),
       (15, 12134830135347446949), (15, 1855730417186139594), (15, 8935258787870022506),
       (15, 13064848991504552222), (15, 1753635133440165772), (0, 6414415596519834757),
       (0, 9713644485405565297), (0, 3511170319078647661), (0, 6115771955107415310),
       (0, 17492915097719143606), (0, 13797081185216407910), (0, 17293822564807737345), (0, 1)]
      (by decide) rfl
  · intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · rw [List.eq_of_mem_replicate h1]
      have h := pow_mod_eq_of_cert modulus 7 ((modulus - 1) / 2) 18446744069414584320
        [(7, 823543), (15, 7007601668316978083), (15, 3543566522599720475),
         (15, 4139485063330164956), (15, 10086585273483141421), (15, 5901922255895126089),
         (15, 2063617152444052883), (15, 15659105665374529263), (8, 16116352524544190054),
         (0, 5456943929260765144), (0, 17654865857378133588), (0, 12380578893860276750),
         (0, 1532612707718625687), (0, 1803076106186727246), (0, 70368744161280),
         (0, 18446744069414584320)] (by decide) rfl
      rw [h]; decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl
      · have h := pow_mod_eq_of_cert modulus 7 ((modulus - 1) / 3) 18446744065119617025
          [(5, 16807), (5, 12800950874161730379), (5, 15061306595140985043),
           (5, 11834541208736377360), (5, 3239519442280833256), (5, 5017700972839514350),
           (5, 11751894947584113056), (5, 14159254819154955796), (0, 8418656202527058970),
           (0, 14519574879452399500), (0, 18046908317468628738), (0, 4201997653601256896),
           (0, 3734230229149707555), (0, 11373273867503537004), (0, 18446744069413535745),
           (0, 18446744065119617025)] (by decide) rfl
        rw [h]; decide
      · have h := pow_mod_eq_of_cert modulus 7 ((modulus - 1) / 5) 1373043270956696022
          [(3, 343), (3, 11221315429317299127), (3, 13185163832710852318),
           (3, 15895862450598400473), (3, 11968414678554910634), (3, 5959305040220178296),
           (3, 6156600053163182347), (3, 3662027161463226824), (0, 5123117391711505057),
           (0, 1436240010618898855), (0, 11469785989846425790), (0, 5148563552100513047),
           (0, 12701195747762323519), (0, 12143967077249500439), (0, 2271703332821311793),
           (0, 1373043270956696022)] (by decide) rfl
        rw [h]; decide
      · have h := pow_mod_eq_of_cert modulus 7 ((modulus - 1) / 17) 16301593560560007290
          [(15, 4747561509943), (0, 8329639379454877396), (15, 18391788000542569559),
           (0, 13847347385863248794), (15, 16325541388042428380), (0, 14075661776324224620),
           (15, 16357725396938484569), (0, 5359388630104522475), (0, 3046446182183887513),
           (0, 2140736107784648890), (0, 4185523320037657098), (0, 16945016486212160087),
           (0, 7794706010606133772), (0, 10254463118692560346), (0, 16301593560560007290)]
          (by decide) rfl
        rw [h]; decide
      · have h := pow_mod_eq_of_cert modulus 7 ((modulus - 1) / 257) 995085315851368103
          [(15, 4747561509943), (15, 8125271997680889877), (0, 3615243740316660512),
           (0, 8929377406043347353), (15, 9849600182067894019), (15, 3277408507376532532),
           (0, 1236027695563809108), (0, 80652374890911913), (0, 16359729400225625612),
           (0, 17307879323250707139), (0, 12317229062629230801), (0, 14925891398157497804),
           (0, 5984943436188102888), (0, 995085315851368103)] (by decide) rfl
        rw [h]; decide
      · have h := pow_mod_eq_of_cert modulus 7 ((modulus - 1) / 65537) 8478886009461009681
          [(15, 4747561509943), (15, 8125271997680889877), (15, 11981551684735969599),
           (15, 12134830135347446949), (0, 2460531272136303351), (0, 4380238239217790048),
           (0, 9569002298025400893), (0, 5214785644524920463), (0, 12324653451830581392),
           (0, 7628844061018354094), (0, 8233486007872169718), (0, 8478886009461009681)]
          (by decide) rfl
        rw [h]; decide

/-- The Goldilocks modulus `2^64 - 2^32 + 1` is prime. -/
theorem goldilocks_prime : IsPrime modulus :=
  isPrime_of_primRoot goldilocks_primRoot

/-- **Multiplicative inverse cancellation**: `a * inv a = 1` for every nonzero Goldilocks element. -/
theorem mul_inv_cancel {a : Goldilocks} (ha : a.toNat ≠ 0) : mul a (inv a) = one := by
  apply eq_of_toNat_eq (canonical_mul a (inv a)) canonical_one
  rw [toNat_mul, toNat_inv, toNat_one]
  have hmod : a.toNat % modulus ≠ 0 := by rw [Nat.mod_eq_of_lt (toNat_lt a)]; exact ha
  exact mul_inv_of_primRoot goldilocks_primRoot hmod

theorem inv_mul_cancel {a : Goldilocks} (ha : a.toNat ≠ 0) : mul (inv a) a = one := by
  apply eq_of_toNat_eq (canonical_mul (inv a) a) canonical_one
  rw [toNat_mul, Nat.mul_comm, ← toNat_mul, mul_inv_cancel ha]

theorem inv_zero : inv zero = zero := by
  apply eq_of_toNat_eq (canonical_inv zero) canonical_zero
  rw [toNat_inv, toNat_zero, Nat.zero_pow (by decide), Nat.zero_mod]

theorem mul_eq_zero_iff (a b : Goldilocks) :
    (mul a b).toNat = 0 ↔ a.toNat = 0 ∨ b.toNat = 0 := by
  rw [toNat_mul]
  constructor
  · intro h
    rcases mul_mod_eq_zero_of_primRoot goldilocks_primRoot h with ha | hb
    · exact Or.inl (by rw [Nat.mod_eq_of_lt (toNat_lt a)] at ha; exact ha)
    · exact Or.inr (by rw [Nat.mod_eq_of_lt (toNat_lt b)] at hb; exact hb)
  · intro h
    rcases h with ha | hb
    · rw [ha, Nat.zero_mul, Nat.zero_mod]
    · rw [hb, Nat.mul_zero, Nat.zero_mod]

/-! ## Field Ring Laws -/

theorem add_comm (a b : Goldilocks) : add a b = add b a :=
  eq_of_toNat_eq (canonical_add a b) (canonical_add b a) (by rw [toNat_add, toNat_add, Nat.add_comm])

theorem add_assoc (a b c : Goldilocks) : add (add a b) c = add a (add b c) :=
  eq_of_toNat_eq (canonical_add _ _) (canonical_add _ _) (by
    rw [toNat_add, toNat_add, toNat_add, toNat_add, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod a.toNat, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])

theorem zero_add (a : Goldilocks) : add zero a = canonicalize a :=
  eq_of_toNat_eq (canonical_add _ _) (canonical_canonicalize a) (by
    rw [toNat_add, toNat_zero, Nat.zero_add, Nat.mod_eq_of_lt (toNat_lt a), toNat_canonicalize])

theorem add_zero (a : Goldilocks) : add a zero = canonicalize a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : Goldilocks) : add a (neg a) = zero :=
  eq_of_toNat_eq (canonical_add _ _) canonical_zero (by
    rw [toNat_add, toNat_neg, toNat_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have := toNat_lt a
    rw [show a.toNat + (modulus - a.toNat) = modulus by omega, Nat.mod_self])

theorem sub_eq_add_neg (a b : Goldilocks) : sub a b = add a (neg b) :=
  eq_of_toNat_eq (canonical_sub _ _) (canonical_add _ _) (by
    rw [toNat_sub, toNat_add, toNat_neg, Nat.add_mod a.toNat, Nat.mod_mod, ← Nat.add_mod]
    have := toNat_lt b
    rw [show a.toNat + modulus - b.toNat = a.toNat + (modulus - b.toNat) by omega])

theorem mul_comm (a b : Goldilocks) : mul a b = mul b a :=
  eq_of_toNat_eq (canonical_mul _ _) (canonical_mul _ _) (by rw [toNat_mul, toNat_mul, Nat.mul_comm])

theorem mul_assoc (a b c : Goldilocks) : mul (mul a b) c = mul a (mul b c) :=
  eq_of_toNat_eq (canonical_mul _ _) (canonical_mul _ _) (by
    rw [toNat_mul, toNat_mul, toNat_mul, toNat_mul, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_mod a.toNat, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc])

theorem one_mul (a : Goldilocks) : mul one a = canonicalize a :=
  eq_of_toNat_eq (canonical_mul _ _) (canonical_canonicalize a) (by
    rw [toNat_mul, toNat_one, Nat.one_mul, Nat.mod_eq_of_lt (toNat_lt a), toNat_canonicalize])

theorem mul_one (a : Goldilocks) : mul a one = canonicalize a := by
  rw [mul_comm, one_mul]

theorem zero_mul (a : Goldilocks) : mul zero a = zero :=
  eq_of_toNat_eq (canonical_mul _ _) canonical_zero (by
    rw [toNat_mul, toNat_zero, Nat.zero_mul, Nat.zero_mod])

theorem mul_zero (a : Goldilocks) : mul a zero = zero := by
  rw [mul_comm, zero_mul]

theorem mul_add (a b c : Goldilocks) : mul a (add b c) = add (mul a b) (mul a c) :=
  eq_of_toNat_eq (canonical_mul _ _) (canonical_add _ _) (by
    rw [toNat_mul, toNat_add, toNat_add, toNat_mul, toNat_mul,
      Nat.mul_mod a.toNat, Nat.mod_mod, ← Nat.mul_mod,
      Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_add])

theorem add_mul (a b c : Goldilocks) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

end Goldilocks
end IxMP.Field

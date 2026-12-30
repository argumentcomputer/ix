import IxCCAiurZkml.Common
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Pure Mathematical IEEE-754 Binary32 RNE Specification (`IxCCAiurZkml.Float.Fp32Spec`)

Exact rational specification of IEEE-754-2019 binary32 (`FP32`) decoding and
round-to-nearest-ties-to-even (`RNE`) for `add`, `mul`, and single-rounding `fma`
on all finite non-NaN inputs, together with:
- Exact unsigned bit-unpacking / packing lemmas (`fp32Sign`, `fp32ExpField`, `fp32Frac`, `fp32Pack`).
- Exact 1-limb RNE rounding characterization theorems (right-shift, left-shift, deep underflow,
  huge overflow, normal/subnormal carry-out, and tie-to-even).
- The **Exact Sticky Collapse Theorem** proving that sticky-bit reduction in `fma` preserves
  `fp32RoundRneRat` bit-for-bit across all normal, subnormal, and overflow boundaries.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`; standard axioms only.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Float.Fp32Spec

/-! ## Section 1: Binary32 Bit Format & Exact Rational Decoding -/

/-- Sign bit (`0` or `1`) of a binary32 word. -/
def fp32Sign (w : UInt32) : Nat := (w.toNat / 2 ^ 31) % 2

/-- Biased 8-bit exponent field (`0..255`) of a binary32 word. -/
def fp32ExpField (w : UInt32) : Nat := (w.toNat / 2 ^ 23) % 256

/-- 23-bit trailing significand field (`0..2^23 - 1`) of a binary32 word. -/
def fp32Frac (w : UInt32) : Nat := w.toNat % 2 ^ 23

/-- Pack `(s, e, f)` (`s < 2, e < 256, f < 2^23`) into a `UInt32` binary32 word. -/
def fp32Pack (s e f : Nat) : UInt32 :=
  UInt32.ofNat (s * 2 ^ 31 + e * 2 ^ 23 + f)

/-- A binary32 word is finite iff its biased exponent is `< 255`. -/
def isFinite32 (w : UInt32) : Prop := fp32ExpField w < 255

/-- A binary32 word is non-NaN iff `e = 255 → f = 0` (finite or `±Inf`). -/
def isNonNaN32 (w : UInt32) : Prop := fp32ExpField w = 255 → fp32Frac w = 0

/-- A binary32 word is `±0` iff `e = 0 ∧ f = 0`. -/
def isZero32 (w : UInt32) : Prop := fp32ExpField w = 0 ∧ fp32Frac w = 0

/-- Exact integer significand `M ∈ [0, 2^24 - 1]` of a finite binary32 word. -/
def fp32Sig (w : UInt32) : Nat :=
  if fp32ExpField w = 0 then fp32Frac w else 2 ^ 23 + fp32Frac w

/-- Exact integer base-2 exponent `E ∈ [-149, 104]` of a finite binary32 word. -/
def fp32Exp (w : UInt32) : Int :=
  if fp32ExpField w = 0 then -149 else (fp32ExpField w : Int) - 150

/-- Exact rational value of a finite binary32 word: `(-1)^s * M * 2^E`. -/
def fp32ToRat (w : UInt32) : ℚ :=
  (if fp32Sign w = 1 then (-1 : ℚ) else 1) * (fp32Sig w : ℚ) * (2 : ℚ) ^ (fp32Exp w)

theorem fp32Sign_lt (w : UInt32) : fp32Sign w < 2 := Nat.mod_lt _ (by omega)
theorem fp32ExpField_lt (w : UInt32) : fp32ExpField w < 256 := Nat.mod_lt _ (by omega)
theorem fp32Frac_lt (w : UInt32) : fp32Frac w < 2 ^ 23 := Nat.mod_lt _ (by omega)

theorem fp32Pack_fields {s e f : Nat} (hs : s < 2) (he : e < 256) (hf : f < 2 ^ 23) :
    fp32Sign (fp32Pack s e f) = s ∧
    fp32ExpField (fp32Pack s e f) = e ∧
    fp32Frac (fp32Pack s e f) = f := by
  have hnat : (fp32Pack s e f).toNat = s * 2 ^ 31 + e * 2 ^ 23 + f := by
    unfold fp32Pack
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  unfold fp32Sign fp32ExpField fp32Frac
  rw [hnat]
  refine ⟨by omega, by omega, by omega⟩

theorem fp32_ext {a b : UInt32}
    (hs : fp32Sign a = fp32Sign b) (he : fp32ExpField a = fp32ExpField b)
    (hf : fp32Frac a = fp32Frac b) : a = b := by
  apply UInt32.toNat_inj.mp
  have ha := a.toNat_lt; have hb := b.toNat_lt
  unfold fp32Sign at hs
  unfold fp32ExpField at he
  unfold fp32Frac at hf
  omega

theorem ite_true_of {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_false_of {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

instance (w : UInt32) : Decidable (isZero32 w) := by
  unfold isZero32; infer_instance

instance (w : UInt32) : Decidable (isFinite32 w) := by
  unfold isFinite32; infer_instance

theorem fp32_eq_pack {w : UInt32} {s e f : Nat}
    (hs : fp32Sign w = s) (he : fp32ExpField w = e) (hf : fp32Frac w = f) :
    w = fp32Pack s e f := by
  have hs' : s < 2 := hs ▸ fp32Sign_lt w
  have he' : e < 256 := he ▸ fp32ExpField_lt w
  have hf' : f < 2 ^ 23 := hf ▸ fp32Frac_lt w
  have hp := fp32Pack_fields hs' he' hf'
  exact fp32_ext (hs.trans hp.1.symm) (he.trans hp.2.1.symm) (hf.trans hp.2.2.symm)

theorem fp32Sig_eq_zero_iff (w : UInt32) : fp32Sig w = 0 ↔ isZero32 w := by
  unfold fp32Sig isZero32
  split <;> omega

theorem fp32Sig_lt (w : UInt32) : fp32Sig w < 2 ^ 24 := by
  unfold fp32Sig
  have := fp32Frac_lt w
  split <;> omega

theorem fp32ToRat_eq_zero_iff (w : UInt32) : fp32ToRat w = 0 ↔ isZero32 w := by
  unfold fp32ToRat
  have hpow : (2 : ℚ) ^ (fp32Exp w) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hsign : (if fp32Sign w = 1 then (-1 : ℚ) else 1) ≠ 0 := by split <;> norm_num
  simp only [mul_eq_zero, hpow, or_false, hsign, false_or, Nat.cast_eq_zero, fp32Sig_eq_zero_iff]

theorem fp32Exp_bounds {w : UInt32} (hf : isFinite32 w) :
    -149 ≤ fp32Exp w ∧ fp32Exp w ≤ 104 := by
  unfold isFinite32 at hf
  unfold fp32Exp
  split <;> omega

theorem fp32ToRat_abs (w : UInt32) :
    |fp32ToRat w| = (fp32Sig w : ℚ) * (2 : ℚ) ^ (fp32Exp w) := by
  unfold fp32ToRat
  rw [abs_mul, abs_mul]
  have hs : |if fp32Sign w = 1 then (-1 : ℚ) else 1| = 1 := by split <;> norm_num
  have hm : |(fp32Sig w : ℚ)| = (fp32Sig w : ℚ) := abs_of_nonneg (Nat.cast_nonneg _)
  have hp : |(2 : ℚ) ^ (fp32Exp w)| = (2 : ℚ) ^ (fp32Exp w) := abs_of_pos (zpow_pos (by norm_num) _)
  rw [hs, hm, hp, one_mul]

/-! ## Section 2: Canonical IEEE-754 Binary32 RNE Rounding of Any Rational -/

/-- IEEE-754 RNE overflow threshold: `(2^24 - 1/2) * 2^104 = (2^25 - 1) * 2^103`. -/
def fp32OvfThreshold : ℚ := ((2 ^ 25 - 1 : Nat) : ℚ) * (2 : ℚ) ^ (103 : Int)

/-- Round a nonnegative rational `u : ℚ` to its nearest-even integer (`Nat`). -/
def roundNearestEvenNat (u : ℚ) : Nat :=
  let q := Int.toNat ⌊u⌋
  let rem := u - (q : ℚ)
  if rem > (1 : ℚ) / 2 then q + 1
  else if rem = (1 : ℚ) / 2 ∧ q % 2 = 1 then q + 1
  else q

/-- Find the unique biased normal exponent `e ∈ [1, 254]` such that `2^(e - 127) ≤ ax < 2^(e - 126)`,
scanning downward from `254`. -/
def findNormalExpAux (ax : ℚ) : Nat → Nat
  | 0 => 1
  | e + 1 =>
    if (2 : ℚ) ^ ((e + 1 : Int) - 127) ≤ ax then e + 1
    else findNormalExpAux ax e

/-- Canonical IEEE-754-2019 binary32 round-to-nearest-ties-to-even (`RNE`) of any rational `x : ℚ`,
using `zeroSign : Bool` strictly when `x = 0`. -/
def fp32RoundRneRat (x : ℚ) (zeroSign : Bool) : UInt32 :=
  if x = 0 then
    fp32Pack (if zeroSign then 1 else 0) 0 0
  else
    let sr := if x < 0 then 1 else 0
    let ax := |x|
    if fp32OvfThreshold ≤ ax then
      fp32Pack sr 255 0
    else if ax < (2 : ℚ) ^ (-126 : Int) then
      let q' := roundNearestEvenNat (ax * (2 : ℚ) ^ (149 : Int))
      if q' = 2 ^ 23 then fp32Pack sr 1 0
      else fp32Pack sr 0 q'
    else
      let e := findNormalExpAux ax 254
      let q' := roundNearestEvenNat (ax * (2 : ℚ) ^ (150 - (e : Int)))
      if q' = 2 ^ 24 then
        if e = 254 then fp32Pack sr 255 0 else fp32Pack sr (e + 1) 0
      else
        fp32Pack sr e (q' - 2 ^ 23)

/-- Exact IEEE-754 binary32 RNE multiplication specification on finite inputs. -/
def fp32MulRneSpec (a b : UInt32) : UInt32 :=
  fp32RoundRneRat (fp32ToRat a * fp32ToRat b) (fp32Sign a != fp32Sign b)

/-- Exact IEEE-754 binary32 RNE addition specification on finite inputs. -/
def fp32AddRneSpec (a b : UInt32) : UInt32 :=
  let zeroSign := decide (isZero32 a ∧ isZero32 b ∧ fp32Sign a = 1 ∧ fp32Sign b = 1)
  fp32RoundRneRat (fp32ToRat a + fp32ToRat b) zeroSign

/-- Exact IEEE-754 binary32 RNE fused multiply-add specification on finite inputs. -/
def fp32FmaRneSpec (a b c : UInt32) : UInt32 :=
  let zeroSign := decide ((isZero32 a ∨ isZero32 b) ∧ isZero32 c ∧
    (fp32Sign a != fp32Sign b) = true ∧ fp32Sign c = 1)
  fp32RoundRneRat (fp32ToRat a * fp32ToRat b + fp32ToRat c) zeroSign

/-! ## Section 3: Exact Characterization Lemmas for `findNormalExpAux` & `roundNearestEvenNat` -/

theorem findNormalExpAux_unique {ax : ℚ} {e : Nat} (he1 : 1 ≤ e) (he2 : e ≤ 254)
    (hlo : (2 : ℚ) ^ ((e : Int) - 127) ≤ ax) (hhi : ax < (2 : ℚ) ^ ((e : Int) - 126)) :
    findNormalExpAux ax 254 = e := by
  have haux : ∀ n : Nat, e ≤ n → n ≤ 254 → findNormalExpAux ax n = e := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ k ih =>
      intro hle h254
      unfold findNormalExpAux
      by_cases heq : k + 1 = e
      · subst heq
        simp only [Nat.cast_add, Nat.cast_one] at hlo
        exact ite_true_of hlo
      · have hgt : e < k + 1 := by omega
        have hnot : ¬ ((2 : ℚ) ^ (((k + 1 : Nat) : Int) - 127) ≤ ax) := by
          intro hge
          have hpow : (2 : ℚ) ^ ((e : Int) - 126) ≤ (2 : ℚ) ^ (((k + 1 : Nat) : Int) - 127) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          linarith
        simp only [Nat.cast_add, Nat.cast_one] at hnot ⊢
        rw [ite_false_of hnot]
        exact ih (by omega) (by omega)
  exact haux 254 he2 (le_refl _)

theorem findNormalExpAux_bounds {ax : ℚ} (hlo : (2 : ℚ) ^ (-126 : Int) ≤ ax)
    (hhi : ax < (2 : ℚ) ^ (128 : Int)) :
    let e := findNormalExpAux ax 254
    1 ≤ e ∧ e ≤ 254 ∧ (2 : ℚ) ^ ((e : Int) - 127) ≤ ax ∧ ax < (2 : ℚ) ^ ((e : Int) - 126) := by
  have haux : ∀ n : Nat, 1 ≤ n → ax < (2 : ℚ) ^ ((n : Int) - 126) →
      let e := findNormalExpAux ax n
      1 ≤ e ∧ e ≤ n ∧ (2 : ℚ) ^ ((e : Int) - 127) ≤ ax ∧ ax < (2 : ℚ) ^ ((e : Int) - 126) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ k ih =>
      intro h1 hlt
      unfold findNormalExpAux
      by_cases hge : (2 : ℚ) ^ ((k + 1 : Int) - 127) ≤ ax
      · simp only [hge, ↓reduceIte]
        refine ⟨by omega, le_refl _, by simpa using hge, by simpa using hlt⟩
      · simp only [hge, ↓reduceIte]
        by_cases hk0 : k = 0
        · subst hk0
          exfalso; apply hge; simpa using hlo
        · obtain ⟨a, b, c, d⟩ := ih (by omega) (by
            have : ax < (2 : ℚ) ^ ((k + 1 : Int) - 127) := lt_of_not_ge hge
            simpa [show ((k + 1 : Int) - 127) = (k : Int) - 126 by omega] using this)
          exact ⟨a, by omega, c, d⟩
  exact haux 254 (by omega) (by simpa using hhi)

theorem roundNearestEvenNat_of_nat (q : Nat) : roundNearestEvenNat (q : ℚ) = q := by
  unfold roundNearestEvenNat
  have hfl : ⌊(q : ℚ)⌋ = (q : Int) := Int.floor_natCast q
  dsimp only
  rw [hfl, Int.toNat_natCast, sub_self]
  norm_num

theorem roundNearestEvenNat_of_div {N P q rem g rBit sTail : Nat}
    (hP : 0 < P) (hdiv : N = q * P + rem) (hremLt : rem < P)
    (hg : g = 0 ∨ g = 1) (hr : rBit = 0 ∨ rBit = 1) (hs : sTail = 0 ∨ sTail = 1)
    (hbits : (P = 1 ∧ rem = 0 ∧ g = 0 ∧ rBit = 0 ∧ sTail = 0) ∨
             (P = 2 ∧ rem = g ∧ rBit = 0 ∧ sTail = 0) ∨
             (4 ∣ P ∧ ∃ tail : Nat, tail < P / 4 ∧
               rem = g * (P / 2) + rBit * (P / 4) + tail ∧
               (sTail = 1 ↔ tail ≠ 0))) :
    let belowHalf := rBit + sTail - rBit * sTail
    let lsb := q % 2
    let inc := g * (belowHalf + lsb - belowHalf * lsb)
    roundNearestEvenNat ((N : ℚ) / (P : ℚ)) = q + inc := by
  have hPpos : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr hP
  have hPne : (P : ℚ) ≠ 0 := ne_of_gt hPpos
  have hu : (N : ℚ) / (P : ℚ) = (q : ℚ) + (rem : ℚ) / (P : ℚ) := by
    rw [hdiv, Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_right₀ _ hPne]
  have hrem_nn : (0 : ℚ) ≤ (rem : ℚ) / (P : ℚ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hPpos)
  have hrem_lt1 : (rem : ℚ) / (P : ℚ) < 1 := (div_lt_one hPpos).mpr (Nat.cast_lt.mpr hremLt)
  have hfl : ⌊(N : ℚ) / (P : ℚ)⌋ = (q : Int) := by
    rw [Int.floor_eq_iff, hu]
    push_cast
    constructor <;> linarith
  dsimp only
  unfold roundNearestEvenNat
  dsimp only
  rw [hfl, Int.toNat_natCast, hu, add_sub_cancel_left]
  rcases hbits with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨hdvd, tail, htailLt, hremEq, hsIff⟩
  · -- P = 1, rem = 0
    norm_num
  · -- P = 2, rem = g
    rcases hg with rfl | rfl
    · norm_num
    · have h1 : ¬ ((1 : ℚ) / 2 > 1 / 2) := by norm_num
      simp only [Nat.cast_one, Nat.cast_ofNat, h1, ↓reduceIte, true_and, Nat.add_zero,
        Nat.mul_zero, Nat.sub_zero, Nat.zero_add, Nat.one_mul]
      rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
      · simp [hq0]
      · simp [hq1]
  · -- 4 ∣ P
    obtain ⟨Q, hPQ⟩ := hdvd
    have hQpos : 0 < Q := by omega
    have hP4 : P / 4 = Q := by omega
    have hP2 : P / 2 = 2 * Q := by omega
    rw [hP4] at htailLt
    rw [hP4, hP2] at hremEq
    have hrem_cmp : (rem : ℚ) / (P : ℚ) = (2 * g * Q + rBit * Q + tail : ℚ) / (4 * Q : ℚ) := by
      rw [hremEq, hPQ]; push_cast; ring
    have hQposQ : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQpos
    have htail_ltQ : (tail : ℚ) < (Q : ℚ) := Nat.cast_lt.mpr htailLt
    have htail_nn : (0 : ℚ) ≤ (tail : ℚ) := Nat.cast_nonneg _
    rcases hg with rfl | rfl
    · -- g = 0 => rem < P/2
      have hlt : (rem : ℚ) / (P : ℚ) < 1 / 2 := by
        rw [hrem_cmp, div_lt_div_iff₀ (by linarith) (by norm_num)]
        rcases hr with rfl | rfl <;> push_cast <;> linarith
      have h1 : ¬ ((rem : ℚ) / (P : ℚ) > 1 / 2) := not_lt.mpr (le_of_lt hlt)
      have h2 : ¬ ((rem : ℚ) / (P : ℚ) = 1 / 2) := ne_of_lt hlt
      rw [ite_false_of h1, ite_false_of (fun hc => h2 hc.1)]
      simp
    · -- g = 1
      rcases hr with rfl | rfl
      · rcases hs with rfl | rfl
        · -- g=1, rBit=0, sTail=0 => tail=0 => exact tie 1/2
          have ht0 : tail = 0 := by
            by_contra hne; exact absurd (hsIff.mpr hne) (by decide)
          subst ht0
          have heq : (rem : ℚ) / (P : ℚ) = 1 / 2 := by
            rw [hrem_cmp]; field_simp; ring
          rw [heq]
          have h1 : ¬ ((1 : ℚ) / 2 > 1 / 2) := by norm_num
          simp only [h1, ↓reduceIte, true_and, Nat.add_zero, Nat.mul_zero, Nat.sub_zero,
            Nat.zero_add, Nat.one_mul]
          rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
          · simp [hq0]
          · simp [hq1]
        · -- g=1, rBit=0, sTail=1 => tail > 0 => strictly > 1/2
          have htpos : (0 : ℚ) < (tail : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hsIff.mp rfl))
          have hgt : (rem : ℚ) / (P : ℚ) > 1 / 2 := by
            rw [hrem_cmp, gt_iff_lt, div_lt_div_iff₀ (by norm_num) (by linarith)]
            push_cast; linarith
          rw [ite_true_of hgt]; simp
      · -- g=1, rBit=1 => strictly > 1/2
        have hgt : (rem : ℚ) / (P : ℚ) > 1 / 2 := by
          rw [hrem_cmp, gt_iff_lt, div_lt_div_iff₀ (by norm_num) (by linarith)]
          push_cast; linarith
        rw [ite_true_of hgt]
        rcases hs with rfl | rfl <;> simp

/-! ## Section 4: Master 1-Limb RNE Rounding Soundness Theorems -/

/-- Right-shift (`0 ≤ sh ≤ 54`, `e_trunc < 255`) rounding soundness into `fp32RoundRneRat`. -/
theorem fp32RoundRneRat_rightShift {sr N E_trunc e_trunc sh q rem g rBit sTail : Nat}
    {E : Int} {zeroSign : Bool}
    (hsr : sr < 2) (hNpos : 0 < N) (het : e_trunc < 255)
    (hE_trunc : (E_trunc : Int) = if e_trunc = 0 then 1 else e_trunc)
    (hsh : (E_trunc : Int) - 150 = E + (sh : Int))
    (hnorm : if e_trunc = 0 then q < 2 ^ 23 else 2 ^ 23 ≤ q ∧ q < 2 ^ 24)
    (hdiv : N = q * 2 ^ sh + rem) (hremLt : rem < 2 ^ sh)
    (hg : g = 0 ∨ g = 1) (hr : rBit = 0 ∨ rBit = 1) (hs : sTail = 0 ∨ sTail = 1)
    (hbits : (sh = 0 ∧ rem = 0 ∧ g = 0 ∧ rBit = 0 ∧ sTail = 0) ∨
             (sh = 1 ∧ rem = g ∧ rBit = 0 ∧ sTail = 0) ∨
             (2 ≤ sh ∧ ∃ tail : Nat, tail < 2 ^ (sh - 2) ∧
               rem = g * 2 ^ (sh - 1) + rBit * 2 ^ (sh - 2) + tail ∧
               (sTail = 1 ↔ tail ≠ 0))) :
    let belowHalf := rBit + sTail - rBit * sTail
    let inc := g * (belowHalf + (q % 2) - belowHalf * (q % 2))
    let qRnd := q + inc
    let carry := if e_trunc = 0 then (if qRnd = 2 ^ 23 then 1 else 0)
                 else (if qRnd = 2 ^ 24 then 1 else 0)
    let eo := e_trunc + carry
    let fo := if carry = 1 then 0 else (if e_trunc = 0 then qRnd else qRnd - 2 ^ 23)
    fp32RoundRneRat ((if sr = 1 then (-1 : ℚ) else 1) * (N : ℚ) * (2 : ℚ) ^ E) zeroSign =
      fp32Pack sr eo fo := by
  dsimp only
  set x : ℚ := (if sr = 1 then (-1 : ℚ) else 1) * (N : ℚ) * (2 : ℚ) ^ E
  have hNposQ : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hNpos
  have hpowPos : (0 : ℚ) < (2 : ℚ) ^ E := zpow_pos (by norm_num) _
  have hax_pos : (0 : ℚ) < (N : ℚ) * (2 : ℚ) ^ E := mul_pos hNposQ hpowPos
  have hx_ne : x ≠ 0 := by
    unfold x
    have hsign : (if sr = 1 then (-1 : ℚ) else 1) ≠ 0 := by split <;> norm_num
    exact mul_ne_zero (mul_ne_zero hsign (ne_of_gt hNposQ)) (ne_of_gt hpowPos)
  have hsr_lt : (if x < 0 then 1 else 0) = sr := by
    unfold x
    rcases (by omega : sr = 0 ∨ sr = 1) with rfl | rfl
    · simp only [show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte, one_mul]
      exact ite_false_of (not_lt.mpr (le_of_lt hax_pos))
    · simp only [↓reduceIte, neg_mul, one_mul]
      exact ite_true_of (neg_lt_zero.mpr hax_pos)
  have hax_eq : |x| = (N : ℚ) * (2 : ℚ) ^ E := by
    unfold x
    rw [abs_mul, abs_mul, abs_of_pos hNposQ, abs_of_pos hpowPos]
    have : |if sr = 1 then (-1 : ℚ) else 1| = 1 := by split <;> norm_num
    rw [this, one_mul]
  -- Prepare `roundNearestEvenNat_of_div`
  have hbits' : (2 ^ sh = 1 ∧ rem = 0 ∧ g = 0 ∧ rBit = 0 ∧ sTail = 0) ∨
      (2 ^ sh = 2 ∧ rem = g ∧ rBit = 0 ∧ sTail = 0) ∨
      (4 ∣ 2 ^ sh ∧ ∃ tail : Nat, tail < 2 ^ sh / 4 ∧
        rem = g * (2 ^ sh / 2) + rBit * (2 ^ sh / 4) + tail ∧ (sTail = 1 ↔ tail ≠ 0)) := by
    rcases hbits with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hge2, tail, htl, hre, hsi⟩
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · right; right
      have hdvd : 4 ∣ 2 ^ sh := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge2
        exact ⟨2 ^ k, by rw [Nat.pow_add]; ring⟩
      have hdiv4 : 2 ^ sh / 4 = 2 ^ (sh - 2) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge2
        simp [Nat.pow_add]
      have hdiv2 : 2 ^ sh / 2 = 2 ^ (sh - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge2
        have h1 : k + 2 - 1 = k + 1 := by omega
        rw [h1, show k + 2 = (k + 1) + 1 from rfl, Nat.pow_succ]
        omega
      exact ⟨hdvd, tail, by rwa [hdiv4], by rwa [hdiv2, hdiv4], hsi⟩
  have hrnd := roundNearestEvenNat_of_div (Nat.two_pow_pos sh) hdiv hremLt hg hr hs hbits'
  dsimp only at hrnd
  have hscale : |x| * (2 : ℚ) ^ (150 - (E_trunc : Int)) = (N : ℚ) / ((2 ^ sh : Nat) : ℚ) := by
    rw [hax_eq, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    have hexp : E + (150 - (E_trunc : Int)) = -(sh : Int) := by omega
    rw [hexp, zpow_neg, zpow_natCast, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
  -- Now split on subnormal (`e_trunc = 0`) vs normal (`1 ≤ e_trunc ≤ 254`)
  unfold fp32RoundRneRat
  rw [ite_false_of hx_ne]
  dsimp only
  rw [hsr_lt]
  by_cases he0 : e_trunc = 0
  · subst he0
    simp only [↓reduceIte] at hE_trunc hnorm ⊢
    have hEt1 : E_trunc = 1 := by omega
    have hax_lt_sub : |x| < (2 : ℚ) ^ (-126 : Int) := by
      have h1 : |x| * (2 : ℚ) ^ (149 : Int) < (2 ^ 23 : ℚ) := by
        have hs1 := hscale
        rw [hEt1, Nat.cast_one, show (150 - (1 : Int)) = (149 : Int) from rfl] at hs1
        rw [hs1, div_lt_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos sh))]
        have hNlt : N < 2 ^ 23 * 2 ^ sh := by
          have h1 : q + 1 ≤ 2 ^ 23 := by omega
          calc N = q * 2 ^ sh + rem := hdiv
            _ < q * 2 ^ sh + 2 ^ sh := Nat.add_lt_add_left hremLt _
            _ = (q + 1) * 2 ^ sh := by ring
            _ ≤ 2 ^ 23 * 2 ^ sh := Nat.mul_le_mul_right _ h1
        exact_mod_cast hNlt
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (149 : Int) := zpow_pos (by norm_num) _
      have h2 : (2 : ℚ) ^ (-126 : Int) * (2 : ℚ) ^ (149 : Int) = (2 ^ 23 : ℚ) := by
        rw [← zpow_add₀ (by norm_num)]; norm_num
      nlinarith
    have hnotOvf : ¬ (fp32OvfThreshold ≤ |x|) := by
      unfold fp32OvfThreshold
      have : (2 : ℚ) ^ (-126 : Int) < ((2 ^ 25 - 1 : Nat) : ℚ) * (2 : ℚ) ^ (103 : Int) := by norm_num
      linarith
    rw [ite_false_of hnotOvf, ite_true_of hax_lt_sub]
    have hs1 := hscale
    rw [hEt1, Nat.cast_one, show (150 - (1 : Int)) = (149 : Int) from rfl] at hs1
    rw [hs1, hrnd]
    split <;> simp_all
  · -- Normal: `1 ≤ e_trunc ≤ 254`
    simp only [he0, ↓reduceIte] at hE_trunc hnorm ⊢
    have hEt : E_trunc = e_trunc := by omega
    have hax_lo : (2 : ℚ) ^ ((e_trunc : Int) - 127) ≤ |x| := by
      have h1 : (2 ^ 23 : ℚ) ≤ |x| * (2 : ℚ) ^ (150 - (e_trunc : Int)) := by
        rw [← hEt, hscale, le_div_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos sh))]
        have hNge : 2 ^ 23 * 2 ^ sh ≤ N := by
          calc 2 ^ 23 * 2 ^ sh ≤ q * 2 ^ sh := Nat.mul_le_mul_right _ hnorm.1
            _ ≤ q * 2 ^ sh + rem := Nat.le_add_right _ _
            _ = N := hdiv.symm
        exact_mod_cast hNge
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (150 - (e_trunc : Int)) := zpow_pos (by norm_num) _
      have h2 : (2 : ℚ) ^ ((e_trunc : Int) - 127) * (2 : ℚ) ^ (150 - (e_trunc : Int)) = (2 ^ 23 : ℚ) := by
        rw [← zpow_add₀ (by norm_num), show (e_trunc : Int) - 127 + (150 - (e_trunc : Int)) = 23 by omega]
        norm_num
      nlinarith
    have hax_hi : |x| < (2 : ℚ) ^ ((e_trunc : Int) - 126) := by
      have h1 : |x| * (2 : ℚ) ^ (150 - (e_trunc : Int)) < (2 ^ 24 : ℚ) := by
        rw [← hEt, hscale, div_lt_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos sh))]
        have hNlt : N < 2 ^ 24 * 2 ^ sh := by
          have h1 : q + 1 ≤ 2 ^ 24 := by omega
          calc N = q * 2 ^ sh + rem := hdiv
            _ < q * 2 ^ sh + 2 ^ sh := Nat.add_lt_add_left hremLt _
            _ = (q + 1) * 2 ^ sh := by ring
            _ ≤ 2 ^ 24 * 2 ^ sh := Nat.mul_le_mul_right _ h1
        exact_mod_cast hNlt
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (150 - (e_trunc : Int)) := zpow_pos (by norm_num) _
      have h2 : (2 : ℚ) ^ ((e_trunc : Int) - 126) * (2 : ℚ) ^ (150 - (e_trunc : Int)) = (2 ^ 24 : ℚ) := by
        rw [← zpow_add₀ (by norm_num), show (e_trunc : Int) - 126 + (150 - (e_trunc : Int)) = 24 by omega]
        norm_num
      nlinarith
    have hnotSub : ¬ (|x| < (2 : ℚ) ^ (-126 : Int)) := by
      have hpow : (2 : ℚ) ^ (-126 : Int) ≤ (2 : ℚ) ^ ((e_trunc : Int) - 127) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    have hfind : findNormalExpAux |x| 254 = e_trunc :=
      findNormalExpAux_unique (by omega) (by omega) hax_lo hax_hi
    -- Check overflow threshold `(2^25 - 1) * 2^103`
    by_cases hovf : fp32OvfThreshold ≤ |x|
    · rw [ite_true_of hovf]
      -- When `ax ≥ (2^25 - 1) * 2^103` and `ax < 2^(e_trunc - 126)`, we MUST have `e_trunc = 254` and `qRnd = 2^24`!
      have he254 : e_trunc = 254 := by
        by_contra hne
        have hle253 : e_trunc ≤ 253 := by omega
        have hpow : (2 : ℚ) ^ ((e_trunc : Int) - 126) ≤ (2 : ℚ) ^ (127 : Int) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hlt_ovf : (2 : ℚ) ^ (127 : Int) < fp32OvfThreshold := by
          unfold fp32OvfThreshold; norm_num
        linarith
      subst he254
      have hu_ge : ((2 ^ 24 - 1 : Nat) : ℚ) + 1 / 2 ≤ (N : ℚ) / ((2 ^ sh : Nat) : ℚ) := by
        rw [← hscale, hEt]
        have hpos : (0 : ℚ) < (2 : ℚ) ^ (150 - (254 : Int)) := zpow_pos (by norm_num) _
        have hthresh : fp32OvfThreshold * (2 : ℚ) ^ (150 - (254 : Int)) = ((2 ^ 24 - 1 : Nat) : ℚ) + 1 / 2 := by
          unfold fp32OvfThreshold; norm_num
        nlinarith
      have hqRnd24 : roundNearestEvenNat ((N : ℚ) / ((2 ^ sh : Nat) : ℚ)) = 2 ^ 24 := by
        have hfl_ge : ((2 ^ 24 - 1 : Nat) : Int) ≤ ⌊(N : ℚ) / ((2 ^ sh : Nat) : ℚ)⌋ := by
          rw [Int.le_floor, Int.cast_natCast]; linarith
        have hfl_lt : ⌊(N : ℚ) / ((2 ^ sh : Nat) : ℚ)⌋ < (2 ^ 24 : Int) := by
          rw [Int.floor_lt]
          have hax_hi' : |x| < (2 : ℚ) ^ ((254 : Int) - 126) := by simpa using hax_hi
          have : |x| * (2 : ℚ) ^ (150 - (254 : Int)) < (2 ^ 24 : ℚ) := by
            have hpos : (0 : ℚ) < (2 : ℚ) ^ (150 - (254 : Int)) := zpow_pos (by norm_num) _
            have h2 : (2 : ℚ) ^ ((254 : Int) - 126) * (2 : ℚ) ^ (150 - (254 : Int)) = (2 ^ 24 : ℚ) := by norm_num
            nlinarith
          have hsc254 : |x| * (2 : ℚ) ^ (150 - (254 : Int)) = (N : ℚ) / ((2 ^ sh : Nat) : ℚ) := by
            simpa [hEt] using hscale
          rw [← hsc254]; exact_mod_cast this
        have hflEq : ⌊(N : ℚ) / ((2 ^ sh : Nat) : ℚ)⌋ = ((2 ^ 24 - 1 : Nat) : Int) := by omega
        unfold roundNearestEvenNat
        dsimp only
        rw [hflEq, Int.toNat_natCast]
        by_cases hgt : (N : ℚ) / ((2 ^ sh : Nat) : ℚ) - ((2 ^ 24 - 1 : Nat) : ℚ) > 1 / 2
        · rw [ite_true_of hgt]; omega
        · have heq : (N : ℚ) / ((2 ^ sh : Nat) : ℚ) - ((2 ^ 24 - 1 : Nat) : ℚ) = 1 / 2 := by linarith
          have hodd : (2 ^ 24 - 1 : Nat) % 2 = 1 := by norm_num
          rw [ite_false_of hgt, ite_true_of ⟨heq, hodd⟩]; omega
      rw [hrnd] at hqRnd24
      simp [hqRnd24]
    · rw [ite_false_of hovf, ite_false_of hnotSub, hfind, ← hEt, hscale, hrnd]
      by_cases hq24 : q + g * (rBit + sTail - rBit * sTail + q % 2 - (rBit + sTail - rBit * sTail) * (q % 2)) = 2 ^ 24
      · -- Check `e_trunc = 254` is impossible here because `qRnd = 2^24` implies `ax ≥ fp32OvfThreshold`!
        by_cases he254 : e_trunc = 254
        · subst he254
          exfalso; apply hovf
          have hqMax : q = 2 ^ 24 - 1 := by
            have hinc_le : g * (rBit + sTail - rBit * sTail + q % 2 - (rBit + sTail - rBit * sTail) * (q % 2)) ≤ 1 := by
              rcases hg with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
                rcases Nat.mod_two_eq_zero_or_one q with h0 | h1 <;> simp_all
            omega
          have hg1 : g = 1 := by
            rcases hg with rfl | rfl
            · simp at hq24; omega
            · rfl
          have hrem_ge : 2 * rem ≥ 2 ^ sh := by
            rcases hbits with ⟨rfl, _, hg0, _, _⟩ | ⟨rfl, hrg, _, _⟩ | ⟨hge2, tail, _, hre, _⟩
            · omega
            · omega
            · have h2p : 2 * 2 ^ (sh - 1) = 2 ^ sh := by
                obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge2
                have h1 : k + 2 - 1 = k + 1 := by omega
                rw [h1, show k + 2 = (k + 1) + 1 from rfl, Nat.pow_succ]; ring
              rw [hre, hg1, Nat.one_mul]
              omega
          have hN_ge : 2 * N ≥ (2 ^ 25 - 1) * 2 ^ sh := by
            have h2N : 2 * N = 2 * q * 2 ^ sh + 2 * rem := by rw [hdiv]; ring
            have hq2 : 2 * (2 ^ 24 - 1) * 2 ^ sh + 2 ^ sh = (2 ^ 25 - 1) * 2 ^ sh := by
              have : 2 * (2 ^ 24 - 1) + 1 = 2 ^ 25 - 1 := by norm_num
              calc 2 * (2 ^ 24 - 1) * 2 ^ sh + 2 ^ sh
                  = (2 * (2 ^ 24 - 1) + 1) * 2 ^ sh := by ring
                _ = (2 ^ 25 - 1) * 2 ^ sh := by rw [this]
            rw [h2N, hqMax]
            omega
          have hpos : (0 : ℚ) < (2 : ℚ) ^ (150 - (254 : Int)) := zpow_pos (by norm_num) _
          have hthresh : fp32OvfThreshold * (2 : ℚ) ^ (150 - (254 : Int)) = ((2 ^ 25 - 1 : Nat) : ℚ) / 2 := by
            unfold fp32OvfThreshold; norm_num
          have hax_ge : ((2 ^ 25 - 1 : Nat) : ℚ) / 2 ≤ |x| * (2 : ℚ) ^ (150 - (254 : Int)) := by
            have hsc254 : |x| * (2 : ℚ) ^ (150 - (254 : Int)) = (N : ℚ) / ((2 ^ sh : Nat) : ℚ) := by
              simpa [hEt] using hscale
            rw [hsc254, div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr (Nat.two_pow_pos sh))]
            exact_mod_cast (by linarith : (2 ^ 25 - 1) * 2 ^ sh ≤ N * 2)
          nlinarith
        · have hEtNe : E_trunc ≠ 254 := by omega
          rw [ite_true_of hq24, ite_false_of hEtNe]
          simp only [hq24, ↓reduceIte]
      · rw [ite_false_of hq24]
        simp only [hq24, ↓reduceIte, Nat.add_zero, show ¬ ((0 : Nat) = 1) by omega]

/-- Exact left-shift (`1 ≤ lsh ≤ 23`) rounding soundness into `fp32RoundRneRat`. -/
theorem fp32RoundRneRat_leftShift {sr N E_trunc e_trunc lsh q : Nat}
    {E : Int} {zeroSign : Bool}
    (hsr : sr < 2) (hNpos : 0 < N) (het : e_trunc < 255)
    (hE_trunc : (E_trunc : Int) = if e_trunc = 0 then 1 else e_trunc)
    (hlsh : E = (E_trunc : Int) - 150 + (lsh : Int))
    (hqEq : q = N * 2 ^ lsh)
    (hnorm : if e_trunc = 0 then q < 2 ^ 23 else 2 ^ 23 ≤ q ∧ q < 2 ^ 24) :
    let fo := if e_trunc = 0 then q else q - 2 ^ 23
    fp32RoundRneRat ((if sr = 1 then (-1 : ℚ) else 1) * (N : ℚ) * (2 : ℚ) ^ E) zeroSign =
      fp32Pack sr e_trunc fo := by
  have hrew : (if sr = 1 then (-1 : ℚ) else 1) * (N : ℚ) * (2 : ℚ) ^ E =
      (if sr = 1 then (-1 : ℚ) else 1) * (q : ℚ) * (2 : ℚ) ^ ((E_trunc : Int) - 150) := by
    rw [hqEq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, mul_assoc, mul_assoc,
      ← zpow_natCast (2 : ℚ) lsh, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
      show (lsh : Int) + ((E_trunc : Int) - 150) = E by omega]
  rw [hrew]
  have hqpos : 0 < q := by rw [hqEq]; exact Nat.mul_pos hNpos (Nat.two_pow_pos lsh)
  have h := fp32RoundRneRat_rightShift (sr := sr) (N := q) (E_trunc := E_trunc) (e_trunc := e_trunc)
    (sh := 0) (q := q) (rem := 0) (g := 0) (rBit := 0) (sTail := 0) (E := (E_trunc : Int) - 150)
    (zeroSign := zeroSign) hsr hqpos het hE_trunc (by omega) hnorm (by simp) (by norm_num)
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
  dsimp only at h ⊢
  by_cases he0 : e_trunc = 0
  · simp only [he0, ↓reduceIte, Nat.zero_mul, Nat.add_zero] at h hnorm ⊢
    have hqne : q ≠ 2 ^ 23 := by omega
    rw [ite_false_of hqne] at h
    simpa using h
  · simp only [he0, ↓reduceIte, Nat.zero_mul, Nat.add_zero] at h hnorm ⊢
    have hqne : q ≠ 2 ^ 24 := by omega
    rw [ite_false_of hqne] at h
    simpa using h

/-- Deep underflow (`E ≤ -204`, `1 ≤ N < 2^54`) always rounds to `±0` with sign `sr`. -/
theorem fp32RoundRneRat_deepUnderflow {sr N : Nat} {E : Int} {zeroSign : Bool}
    (hsr : sr < 2) (hNpos : 0 < N) (hNlt : N < 2 ^ 54) (hE : E ≤ -204) :
    fp32RoundRneRat ((if sr = 1 then (-1 : ℚ) else 1) * (N : ℚ) * (2 : ℚ) ^ E) zeroSign =
      fp32Pack sr 0 0 := by
  set x : ℚ := (if sr = 1 then (-1 : ℚ) else 1) * (N : ℚ) * (2 : ℚ) ^ E
  have hNposQ : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hNpos
  have hpowPos : (0 : ℚ) < (2 : ℚ) ^ E := zpow_pos (by norm_num) _
  have hax_pos : (0 : ℚ) < (N : ℚ) * (2 : ℚ) ^ E := mul_pos hNposQ hpowPos
  have hx_ne : x ≠ 0 := by
    unfold x
    have hsign : (if sr = 1 then (-1 : ℚ) else 1) ≠ 0 := by split <;> norm_num
    exact mul_ne_zero (mul_ne_zero hsign (ne_of_gt hNposQ)) (ne_of_gt hpowPos)
  have hsr_lt : (if x < 0 then 1 else 0) = sr := by
    unfold x
    rcases (by omega : sr = 0 ∨ sr = 1) with rfl | rfl
    · simp only [show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte, one_mul]
      exact ite_false_of (not_lt.mpr (le_of_lt hax_pos))
    · simp only [↓reduceIte, neg_mul, one_mul]
      exact ite_true_of (neg_lt_zero.mpr hax_pos)
  have hax_eq : |x| = (N : ℚ) * (2 : ℚ) ^ E := by
    unfold x
    rw [abs_mul, abs_mul, abs_of_pos hNposQ, abs_of_pos hpowPos]
    have : |if sr = 1 then (-1 : ℚ) else 1| = 1 := by split <;> norm_num
    rw [this, one_mul]
  have hu_lt_half : |x| * (2 : ℚ) ^ (149 : Int) < 1 / 2 := by
    rw [hax_eq, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    have hpow : (2 : ℚ) ^ (E + 149) ≤ (2 : ℚ) ^ (-55 : Int) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hNltQ : (N : ℚ) < ((2 ^ 54 : Nat) : ℚ) := by exact_mod_cast hNlt
    have h1 : (N : ℚ) * (2 : ℚ) ^ (E + 149) < ((2 ^ 54 : Nat) : ℚ) * (2 : ℚ) ^ (-55 : Int) := by
      have h55pos : (0 : ℚ) < (2 : ℚ) ^ (-55 : Int) := zpow_pos (by norm_num) _
      calc (N : ℚ) * (2 : ℚ) ^ (E + 149)
          ≤ (N : ℚ) * (2 : ℚ) ^ (-55 : Int) := mul_le_mul_of_nonneg_left hpow (le_of_lt hNposQ)
        _ < ((2 ^ 54 : Nat) : ℚ) * (2 : ℚ) ^ (-55 : Int) := mul_lt_mul_of_pos_right hNltQ h55pos
    have h2 : ((2 ^ 54 : Nat) : ℚ) * (2 : ℚ) ^ (-55 : Int) = 1 / 2 := by norm_num
    exact lt_of_lt_of_eq h1 h2
  have hax_lt_sub : |x| < (2 : ℚ) ^ (-126 : Int) := by
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (149 : Int) := zpow_pos (by norm_num) _
    have h2 : (2 : ℚ) ^ (-126 : Int) * (2 : ℚ) ^ (149 : Int) = (2 ^ 23 : ℚ) := by norm_num
    nlinarith
  have hnotOvf : ¬ (fp32OvfThreshold ≤ |x|) := by
    unfold fp32OvfThreshold
    have : (2 : ℚ) ^ (-126 : Int) < ((2 ^ 25 - 1 : Nat) : ℚ) * (2 : ℚ) ^ (103 : Int) := by norm_num
    linarith
  have hrnd0 : roundNearestEvenNat (|x| * (2 : ℚ) ^ (149 : Int)) = 0 := by
    unfold roundNearestEvenNat
    dsimp only
    have hu_nn : 0 ≤ |x| * (2 : ℚ) ^ (149 : Int) := mul_nonneg (abs_nonneg _) (le_of_lt (zpow_pos (by norm_num) _))
    have hfl0 : ⌊|x| * (2 : ℚ) ^ (149 : Int)⌋ = 0 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hfl0]
    simp only [Int.toNat_zero, Nat.cast_zero, sub_zero]
    have h1 : ¬ (|x| * (2 : ℚ) ^ (149 : Int) > 1 / 2) := by linarith
    have h2 : ¬ (|x| * (2 : ℚ) ^ (149 : Int) = 1 / 2) := by linarith
    rw [ite_false_of h1, ite_false_of (fun hc => h2 hc.1)]
  unfold fp32RoundRneRat
  rw [ite_false_of hx_ne]
  dsimp only
  rw [hsr_lt, ite_false_of hnotOvf, ite_true_of hax_lt_sub, hrnd0]
  simp

/-- Huge overflow (`N * 2^E ≥ 2^128`) always rounds to `±Inf` with sign `sr`. -/
theorem fp32RoundRneRat_hugeOverflow {sr N : Nat} {E : Int} {zeroSign : Bool}
    (hsr : sr < 2) (hge : (2 : ℚ) ^ (128 : Int) ≤ (N : ℚ) * (2 : ℚ) ^ E) :
    fp32RoundRneRat ((if sr = 1 then (-1 : ℚ) else 1) * (N : ℚ) * (2 : ℚ) ^ E) zeroSign =
      fp32Pack sr 255 0 := by
  set x : ℚ := (if sr = 1 then (-1 : ℚ) else 1) * (N : ℚ) * (2 : ℚ) ^ E
  have hax_pos : (0 : ℚ) < (N : ℚ) * (2 : ℚ) ^ E := lt_of_lt_of_le (zpow_pos (by norm_num) _) hge
  have hx_ne : x ≠ 0 := by
    unfold x
    have hsign : (if sr = 1 then (-1 : ℚ) else 1) ≠ 0 := by split <;> norm_num
    rw [mul_assoc]
    exact mul_ne_zero hsign (ne_of_gt hax_pos)
  have hsr_lt : (if x < 0 then 1 else 0) = sr := by
    unfold x
    rcases (by omega : sr = 0 ∨ sr = 1) with rfl | rfl
    · simp only [show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte, one_mul]
      exact ite_false_of (not_lt.mpr (le_of_lt hax_pos))
    · simp only [↓reduceIte, neg_mul, one_mul]
      exact ite_true_of (neg_lt_zero.mpr hax_pos)
  have hax_eq : |x| = (N : ℚ) * (2 : ℚ) ^ E := by
    unfold x
    rw [mul_assoc, abs_mul, abs_of_pos hax_pos]
    have : |if sr = 1 then (-1 : ℚ) else 1| = 1 := by split <;> norm_num
    rw [this, one_mul]
  have hovf : fp32OvfThreshold ≤ |x| := by
    rw [hax_eq]; unfold fp32OvfThreshold
    have : ((2 ^ 25 - 1 : Nat) : ℚ) * (2 : ℚ) ^ (103 : Int) ≤ (2 : ℚ) ^ (128 : Int) := by norm_num
    linarith
  unfold fp32RoundRneRat
  rw [ite_false_of hx_ne]
  dsimp only
  rw [hsr_lt, ite_true_of hovf]

/-! ## Section 5: Far-Exponent Absorption & Exact Sticky Collapse Theorems (`add` / `fma`) -/

/-- When `y` is a finite binary32 value (`M ≥ 1` at exponent `E_y`) and `|δ| < (1/4) * 2^E_y`,
`fp32RoundRneRat (fp32ToRat y + δ) zs = y` unconditionally!
Covers both `add` (`d ≥ 27`, `|lo| < (1/8) * 2^E_hi`) and `fma` Far-C (`Ec - Ep ≥ 52`, `|p| < (1/16) * 2^Ec`). -/
theorem fp32RoundRneRat_absorb {y : UInt32} {δ : ℚ} {zs : Bool}
    (hyFin : isFinite32 y) (hyNz : ¬ isZero32 y)
    (hδ : |δ| < (2 : ℚ) ^ (fp32Exp y - 2)) :
    fp32RoundRneRat (fp32ToRat y + δ) zs = y := by
  have hySigPos : 0 < fp32Sig y := Nat.pos_of_ne_zero (fun h => hyNz ((fp32Sig_eq_zero_iff y).mp h))
  have hySigGe1 : (1 : ℚ) ≤ (fp32Sig y : ℚ) := by exact_mod_cast hySigPos
  have hEyPos : (0 : ℚ) < (2 : ℚ) ^ (fp32Exp y) := zpow_pos (by norm_num) _
  have hδ_lt_q : |δ| < (1 / 4 : ℚ) * (2 : ℚ) ^ (fp32Exp y) := by
    have : (2 : ℚ) ^ (fp32Exp y - 2) = (1 / 4 : ℚ) * (2 : ℚ) ^ (fp32Exp y) := by
      rw [zpow_sub₀ (by norm_num)]; ring
    linarith
  have habs_y : |fp32ToRat y| = (fp32Sig y : ℚ) * (2 : ℚ) ^ (fp32Exp y) := fp32ToRat_abs y
  have hδ_lt_y : |δ| < |fp32ToRat y| := by nlinarith
  -- Therefore `fp32ToRat y + δ` has the EXACT SAME SIGN as `y` and is nonzero!
  have hxy_ne : fp32ToRat y + δ ≠ 0 := by
    intro h0
    have : |fp32ToRat y| = |δ| := by
      have : fp32ToRat y = -δ := eq_neg_of_add_eq_zero_left h0
      rw [this, abs_neg]
    linarith
  have hs_lt : fp32Sign y < 2 := fp32Sign_lt y
  have hsign_eq : (if fp32ToRat y + δ < 0 then 1 else 0) = fp32Sign y := by
    unfold fp32ToRat
    rw [habs_y] at hδ_lt_y
    rcases (by omega : fp32Sign y = 0 ∨ fp32Sign y = 1) with hs0 | hs1
    · simp only [hs0, show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte, one_mul]
      have hpos : 0 < (fp32Sig y : ℚ) * (2 : ℚ) ^ (fp32Exp y) + δ := by
        have := neg_abs_le δ; linarith
      exact ite_false_of (not_lt.mpr (le_of_lt hpos))
    · simp only [hs1, ↓reduceIte, neg_mul, one_mul]
      have hneg : -((fp32Sig y : ℚ) * (2 : ℚ) ^ (fp32Exp y)) + δ < 0 := by
        have := le_abs_self δ; linarith
      exact ite_true_of hneg
  have habs_sum : |fp32ToRat y + δ| =
      (fp32Sig y : ℚ) * (2 : ℚ) ^ (fp32Exp y) + (if fp32Sign y = 1 then -δ else δ) := by
    rw [habs_y] at hδ_lt_y
    rcases (by omega : fp32Sign y = 0 ∨ fp32Sign y = 1) with hs0 | hs1
    · have hy_eq : fp32ToRat y = (fp32Sig y : ℚ) * (2 : ℚ) ^ (fp32Exp y) := by
        unfold fp32ToRat; simp [hs0]
      have hpos : 0 < fp32ToRat y + δ := by
        have := neg_abs_le δ; rw [hy_eq]; linarith
      rw [abs_of_pos hpos, hy_eq]; simp [hs0]
    · have hy_eq : fp32ToRat y = -((fp32Sig y : ℚ) * (2 : ℚ) ^ (fp32Exp y)) := by
        unfold fp32ToRat; simp [hs1]
      have hneg : fp32ToRat y + δ < 0 := by
        have := le_abs_self δ; rw [hy_eq]; linarith
      rw [abs_of_neg hneg, hy_eq]; simp [hs1]; ring
  set dS : ℚ := if fp32Sign y = 1 then -δ else δ
  have hdS_abs : |dS| < (1 / 4 : ℚ) * (2 : ℚ) ^ (fp32Exp y) := by
    unfold dS; split <;> simpa [abs_neg] using hδ_lt_q
  have hdS_lo : -(1 / 4 : ℚ) * (2 : ℚ) ^ (fp32Exp y) < dS := by
    have := (abs_lt.mp hdS_abs).1; linarith
  have hdS_hi : dS < (1 / 4 : ℚ) * (2 : ℚ) ^ (fp32Exp y) := (abs_lt.mp hdS_abs).2
  -- Check `|y + δ| < fp32OvfThreshold`:
  have hnotOvf : ¬ (fp32OvfThreshold ≤ |fp32ToRat y + δ|) := by
    rw [habs_sum]; unfold fp32OvfThreshold
    have hE_le : fp32Exp y ≤ 104 := (fp32Exp_bounds hyFin).2
    have hSig_le : (fp32Sig y : ℚ) ≤ (16777215 : ℚ) := by
      have := fp32Sig_lt y; exact_mod_cast (by omega : fp32Sig y ≤ 16777215)
    have hpow_le : (2 : ℚ) ^ (fp32Exp y) ≤ (2 : ℚ) ^ (104 : Int) := zpow_le_zpow_right₀ (by norm_num) hE_le
    have h1 : ((fp32Sig y : ℚ) + 1 / 4) * (2 : ℚ) ^ (fp32Exp y) ≤
        ((16777215 : ℚ) + 1 / 4) * (2 : ℚ) ^ (104 : Int) := by
      apply mul_le_mul (by linarith) hpow_le (le_of_lt hEyPos) (by norm_num)
    have h2 : ((16777215 : ℚ) + 1 / 4) * (2 : ℚ) ^ (104 : Int) <
        ((2 ^ 25 - 1 : Nat) : ℚ) * (2 : ℚ) ^ (103 : Int) := by norm_num
    have h0 : (fp32Sig y : ℚ) * (2 : ℚ) ^ (fp32Exp y) + dS <
        ((fp32Sig y : ℚ) + 1 / 4) * (2 : ℚ) ^ (fp32Exp y) := by linarith
    exact not_le_of_gt (lt_trans (lt_of_lt_of_le h0 h1) h2)
  unfold fp32RoundRneRat
  rw [ite_false_of hxy_ne]; dsimp only; rw [hsign_eq, ite_false_of hnotOvf]
  -- Helper: if `|u - m| < 1/2` for a positive Nat `m`, then `roundNearestEvenNat u = m`!
  have hrnd_near : ∀ (m : Nat) (u : ℚ), 0 < m → (m : ℚ) - 1 / 2 < u → u < (m : ℚ) + 1 / 2 →
      roundNearestEvenNat u = m := by
    intro m u hmpos hlo hhi
    unfold roundNearestEvenNat
    dsimp only
    by_cases hge : (m : ℚ) ≤ u
    · have hfl : ⌊u⌋ = (m : Int) := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      rw [hfl, Int.toNat_natCast]
      have h1 : ¬ (u - (m : ℚ) > 1 / 2) := by linarith
      have h2 : ¬ (u - (m : ℚ) = 1 / 2) := by linarith
      rw [ite_false_of h1, ite_false_of (fun hc => h2 hc.1)]
    · have hlt : u < (m : ℚ) := lt_of_not_ge hge
      have hm1 : ((m - 1 : Nat) : ℚ) = (m : ℚ) - 1 := by
        rw [Nat.cast_sub hmpos, Nat.cast_one]
      have hfl : ⌊u⌋ = ((m - 1 : Nat) : Int) := by
        rw [Int.floor_eq_iff, Int.cast_natCast, hm1]
        constructor <;> linarith
      rw [hfl, Int.toNat_natCast]
      have hgt : u - ((m - 1 : Nat) : ℚ) > 1 / 2 := by rw [hm1]; linarith
      rw [ite_true_of hgt]; omega
  -- Split into subnormal `e_y = 0` vs normal `e_y ≥ 1`
  by_cases hey0 : fp32ExpField y = 0
  · -- Subnormal `y`: `fp32Exp y = -149`, `1 ≤ fp32Frac y ≤ 2^23 - 1`
    have hEy : fp32Exp y = -149 := by unfold fp32Exp; simp [hey0]
    have hSig : fp32Sig y = fp32Frac y := by unfold fp32Sig; simp [hey0]
    have hFracPos : 1 ≤ fp32Frac y := by
      unfold isZero32 at hyNz; omega
    have hFracLt : fp32Frac y < 2 ^ 23 := fp32Frac_lt y
    have hax_lt_sub : |fp32ToRat y + δ| < (2 : ℚ) ^ (-126 : Int) := by
      rw [habs_sum, hEy, hSig]
      have hfLe : (fp32Frac y : ℚ) ≤ (8388607 : ℚ) := by exact_mod_cast (by omega : fp32Frac y ≤ 8388607)
      have h149 : (0 : ℚ) < (2 : ℚ) ^ (-149 : Int) := zpow_pos (by norm_num) _
      have hmul : (fp32Frac y : ℚ) * (2 : ℚ) ^ (-149 : Int) ≤ (8388607 : ℚ) * (2 : ℚ) ^ (-149 : Int) :=
        mul_le_mul_of_nonneg_right hfLe (le_of_lt h149)
      have hpow : (8388608 : ℚ) * (2 : ℚ) ^ (-149 : Int) = (2 : ℚ) ^ (-126 : Int) := by norm_num
      have hd_hi : dS < (1 / 4 : ℚ) * (2 : ℚ) ^ (-149 : Int) := by rwa [← hEy]
      have hsum : (fp32Frac y : ℚ) * (2 : ℚ) ^ (-149 : Int) + dS <
          (8388607 + 1 / 4 : ℚ) * (2 : ℚ) ^ (-149 : Int) := by linarith
      have hlt8 : (8388607 + 1 / 4 : ℚ) * (2 : ℚ) ^ (-149 : Int) <
          (8388608 : ℚ) * (2 : ℚ) ^ (-149 : Int) := mul_lt_mul_of_pos_right (by norm_num) h149
      exact lt_of_lt_of_eq (lt_trans hsum hlt8) hpow
    rw [ite_true_of hax_lt_sub]
    have hu_eq : |fp32ToRat y + δ| * (2 : ℚ) ^ (149 : Int) =
        (fp32Frac y : ℚ) + dS * (2 : ℚ) ^ (149 : Int) := by
      rw [habs_sum, hEy, hSig, add_mul, mul_assoc, ← zpow_add₀ (by norm_num)]
      norm_num
    have hd_bnd : -(1 / 4 : ℚ) < dS * (2 : ℚ) ^ (149 : Int) ∧ dS * (2 : ℚ) ^ (149 : Int) < 1 / 4 := by
      rw [hEy] at hdS_lo hdS_hi
      have h149 : (0 : ℚ) < (2 : ℚ) ^ (149 : Int) := zpow_pos (by norm_num) _
      have h1 : (2 : ℚ) ^ (-149 : Int) * (2 : ℚ) ^ (149 : Int) = 1 := by norm_num
      constructor <;> nlinarith
    have hrndEq : roundNearestEvenNat (|fp32ToRat y + δ| * (2 : ℚ) ^ (149 : Int)) = fp32Frac y := by
      rw [hu_eq]
      exact hrnd_near (fp32Frac y) _ hFracPos (by linarith) (by linarith)
    rw [hrndEq, ite_false_of (by omega : fp32Frac y ≠ 2 ^ 23)]
    exact (fp32_eq_pack rfl hey0 rfl).symm
  · -- Normal `y`: `1 ≤ e_y ≤ 254`, `fp32Exp y = e_y - 150`, `fp32Sig y = 2^23 + f_y`
    have he1 : 1 ≤ fp32ExpField y := by omega
    have he254 : fp32ExpField y ≤ 254 := by unfold isFinite32 at hyFin; omega
    have hEy : fp32Exp y = (fp32ExpField y : Int) - 150 := by unfold fp32Exp; simp [hey0]
    have hSig : fp32Sig y = 2 ^ 23 + fp32Frac y := by unfold fp32Sig; simp [hey0]
    have hFracLt : fp32Frac y < 2 ^ 23 := fp32Frac_lt y
    -- Notice: if `f_y = 0` and `dS < 0`, `|y + δ|` crosses BELOW `2^(e_y - 127)`!
    by_cases hcross : fp32Frac y = 0 ∧ dS < 0
    · -- `|y + δ| = 2^(e_y - 127) + dS` with `-(1/4)*2^(e_y - 150) < dS < 0`!
      rcases hcross with ⟨hf0, hdNeg⟩
      by_cases he1eq : fp32ExpField y = 1
      · -- Crosses into subnormal `[2^-126 - (1/4)*2^-149, 2^-126)`, rounds BACK up to `2^23` -> `(s, 1, 0)`!
        have hEy1 : fp32Exp y = -149 := by omega
        have hax_lt_sub : |fp32ToRat y + δ| < (2 : ℚ) ^ (-126 : Int) := by
          rw [habs_sum, hEy1, hSig, hf0]
          have : ((2 ^ 23 + 0 : Nat) : ℚ) * (2 : ℚ) ^ (-149 : Int) = (2 : ℚ) ^ (-126 : Int) := by norm_num
          linarith
        rw [ite_true_of hax_lt_sub]
        have hu_eq : |fp32ToRat y + δ| * (2 : ℚ) ^ (149 : Int) = (2 ^ 23 : ℚ) + dS * (2 : ℚ) ^ (149 : Int) := by
          rw [habs_sum, hEy1, hSig, hf0, add_mul, mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num
        have hd_bnd : -(1 / 4 : ℚ) < dS * (2 : ℚ) ^ (149 : Int) := by
          rw [hEy1] at hdS_lo
          have h149 : (0 : ℚ) < (2 : ℚ) ^ (149 : Int) := zpow_pos (by norm_num) _
          have h1 : (2 : ℚ) ^ (-149 : Int) * (2 : ℚ) ^ (149 : Int) = 1 := by norm_num
          nlinarith
        have hd_neg' : dS * (2 : ℚ) ^ (149 : Int) < 0 := mul_neg_of_neg_of_pos hdNeg (zpow_pos (by norm_num) _)
        have hrndEq : roundNearestEvenNat (|fp32ToRat y + δ| * (2 : ℚ) ^ (149 : Int)) = 2 ^ 23 := by
          rw [hu_eq]
          exact hrnd_near (2 ^ 23) _ (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
        rw [hrndEq, ite_true_of rfl]
        exact (fp32_eq_pack rfl he1eq hf0).symm
      · -- Crosses into exponent `e_y - 1` (`1 ≤ e_y - 1 ≤ 253`), rounds BACK up to `2^24` -> `(s, e_y, 0)`!
        have he2 : 2 ≤ fp32ExpField y := by omega
        have hnotSub : ¬ (|fp32ToRat y + δ| < (2 : ℚ) ^ (-126 : Int)) := by
          rw [habs_sum, hEy, hSig, hf0]
          have h23 : ((2 ^ 23 + 0 : Nat) : ℚ) = (2 ^ 23 : ℚ) := by norm_num
          have hlo : (2 : ℚ) ^ (-126 : Int) ≤ (2 ^ 23 - 1 : ℚ) * (2 : ℚ) ^ ((fp32ExpField y : Int) - 150) := by
            have hpow : (2 : ℚ) ^ (-148 : Int) ≤ (2 : ℚ) ^ ((fp32ExpField y : Int) - 150) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            have h1 : (2 : ℚ) ^ (-126 : Int) ≤ (2 ^ 23 - 1 : ℚ) * (2 : ℚ) ^ (-148 : Int) := by norm_num
            nlinarith
          have : -(1 / 4 : ℚ) * (2 : ℚ) ^ ((fp32ExpField y : Int) - 150) < dS := by rwa [← hEy]
          rw [h23]; nlinarith
        rw [ite_false_of hnotSub]
        have hlo_prev : (2 : ℚ) ^ (((fp32ExpField y - 1 : Nat) : Int) - 127) ≤ |fp32ToRat y + δ| := by
          rw [habs_sum, hEy, hSig, hf0]
          have h1 : (2 : ℚ) ^ (((fp32ExpField y - 1 : Nat) : Int) - 127) =
              (2 ^ 22 : ℚ) * (2 : ℚ) ^ ((fp32ExpField y : Int) - 150) := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
            have : (2 ^ 22 : ℚ) = (2 : ℚ) ^ (22 : Int) := by norm_num
            rw [this, ← zpow_add₀ (by norm_num)]; congr 1; omega
          have : -(1 / 4 : ℚ) * (2 : ℚ) ^ ((fp32ExpField y : Int) - 150) < dS := by rwa [← hEy]
          have h23 : ((2 ^ 23 + 0 : Nat) : ℚ) = (2 ^ 23 : ℚ) := by norm_num
          rw [h1, h23]; nlinarith
        have hhi_prev : |fp32ToRat y + δ| < (2 : ℚ) ^ (((fp32ExpField y - 1 : Nat) : Int) - 126) := by
          rw [habs_sum, hEy, hSig, hf0]
          have h1 : (2 : ℚ) ^ (((fp32ExpField y - 1 : Nat) : Int) - 126) =
              ((2 ^ 23 + 0 : Nat) : ℚ) * (2 : ℚ) ^ ((fp32ExpField y : Int) - 150) := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
            have : ((2 ^ 23 + 0 : Nat) : ℚ) = (2 : ℚ) ^ (23 : Int) := by norm_num
            rw [this, ← zpow_add₀ (by norm_num)]; congr 1; omega
          rw [h1]; linarith
        have hfind := findNormalExpAux_unique (e := fp32ExpField y - 1) (by omega) (by omega) hlo_prev hhi_prev
        rw [hfind]
        have hu_eq : |fp32ToRat y + δ| * (2 : ℚ) ^ (150 - ((fp32ExpField y - 1 : Nat) : Int)) =
            (2 ^ 24 : ℚ) + dS * (2 : ℚ) ^ (151 - (fp32ExpField y : Int)) := by
          rw [habs_sum, hEy, hSig, hf0, Nat.cast_sub (by omega), Nat.cast_one, add_mul, mul_assoc,
            ← zpow_add₀ (by norm_num)]
          have hex1 : (fp32ExpField y : Int) - 150 + (150 - ((fp32ExpField y : Int) - 1)) = 1 := by omega
          have hex2 : 150 - ((fp32ExpField y : Int) - 1) = 151 - (fp32ExpField y : Int) := by omega
          rw [hex1, hex2]; norm_num
        have hd_bnd : -(1 / 2 : ℚ) < dS * (2 : ℚ) ^ (151 - (fp32ExpField y : Int)) := by
          rw [hEy] at hdS_lo
          have hpos : (0 : ℚ) < (2 : ℚ) ^ (151 - (fp32ExpField y : Int)) := zpow_pos (by norm_num) _
          have h1 : (2 : ℚ) ^ ((fp32ExpField y : Int) - 150) * (2 : ℚ) ^ (151 - (fp32ExpField y : Int)) = 2 := by
            rw [← zpow_add₀ (by norm_num), show (fp32ExpField y : Int) - 150 + (151 - (fp32ExpField y : Int)) = 1 by omega]
            norm_num
          nlinarith
        have hd_neg' : dS * (2 : ℚ) ^ (151 - (fp32ExpField y : Int)) < 0 :=
          mul_neg_of_neg_of_pos hdNeg (zpow_pos (by norm_num) _)
        have hrndEq : roundNearestEvenNat (|fp32ToRat y + δ| * (2 : ℚ) ^ (150 - ((fp32ExpField y - 1 : Nat) : Int))) = 2 ^ 24 := by
          rw [hu_eq]
          exact hrnd_near (2 ^ 24) _ (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
        rw [hrndEq, ite_true_of rfl, ite_false_of (by omega : fp32ExpField y - 1 ≠ 254)]
        exact (fp32_eq_pack rfl (by omega) hf0).symm
    · -- Does NOT cross below `2^(e_y - 127)`: stays in exponent `e_y` and rounds back to `2^23 + f_y`!
      have hge_y : (2 : ℚ) ^ ((fp32ExpField y : Int) - 127) ≤ |fp32ToRat y + δ| := by
        rw [habs_sum, hEy, hSig]
        have h1 : (2 : ℚ) ^ ((fp32ExpField y : Int) - 127) =
            (2 ^ 23 : ℚ) * (2 : ℚ) ^ ((fp32ExpField y : Int) - 150) := by
          have : (2 ^ 23 : ℚ) = (2 : ℚ) ^ (23 : Int) := by norm_num
          rw [this, ← zpow_add₀ (by norm_num)]; congr 1; omega
        rw [h1]
        by_cases hf0 : fp32Frac y = 0
        · have hdnn : 0 ≤ dS := not_lt.mp (fun hn => hcross ⟨hf0, hn⟩)
          simp [hf0]; linarith
        · have hf1 : (1 : ℚ) ≤ (fp32Frac y : ℚ) := by exact_mod_cast (by omega : 1 ≤ fp32Frac y)
          have : -(1 / 4 : ℚ) * (2 : ℚ) ^ ((fp32ExpField y : Int) - 150) < dS := by rwa [← hEy]
          have hpos : (0 : ℚ) < (2 : ℚ) ^ ((fp32ExpField y : Int) - 150) := zpow_pos (by norm_num) _
          push_cast; nlinarith
      have hlt_y : |fp32ToRat y + δ| < (2 : ℚ) ^ ((fp32ExpField y : Int) - 126) := by
        rw [habs_sum, hEy, hSig]
        have h1 : (2 : ℚ) ^ ((fp32ExpField y : Int) - 126) =
            (16777216 : ℚ) * (2 : ℚ) ^ ((fp32ExpField y : Int) - 150) := by
          have : (16777216 : ℚ) = (2 : ℚ) ^ (24 : Int) := by norm_num
          rw [this, ← zpow_add₀ (by norm_num)]; congr 1; omega
        rw [h1]
        have hfLe : (fp32Frac y : ℚ) ≤ (8388607 : ℚ) := by exact_mod_cast (by omega : fp32Frac y ≤ 8388607)
        have : dS < (1 / 4 : ℚ) * (2 : ℚ) ^ ((fp32ExpField y : Int) - 150) := by rwa [← hEy]
        have hpos : (0 : ℚ) < (2 : ℚ) ^ ((fp32ExpField y : Int) - 150) := zpow_pos (by norm_num) _
        push_cast; nlinarith
      have hnotSub : ¬ (|fp32ToRat y + δ| < (2 : ℚ) ^ (-126 : Int)) := by
        have hpow : (2 : ℚ) ^ (-126 : Int) ≤ (2 : ℚ) ^ ((fp32ExpField y : Int) - 127) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith
      rw [ite_false_of hnotSub, findNormalExpAux_unique he1 he254 hge_y hlt_y]
      have hu_eq : |fp32ToRat y + δ| * (2 : ℚ) ^ (150 - (fp32ExpField y : Int)) =
          ((2 ^ 23 + fp32Frac y : Nat) : ℚ) + dS * (2 : ℚ) ^ (150 - (fp32ExpField y : Int)) := by
        rw [habs_sum, hEy, hSig, add_mul, mul_assoc, ← zpow_add₀ (by norm_num)]
        have : (fp32ExpField y : Int) - 150 + (150 - (fp32ExpField y : Int)) = 0 := by omega
        rw [this]; norm_num
      have hd_bnd : -(1 / 4 : ℚ) < dS * (2 : ℚ) ^ (150 - (fp32ExpField y : Int)) ∧
          dS * (2 : ℚ) ^ (150 - (fp32ExpField y : Int)) < 1 / 4 := by
        rw [hEy] at hdS_lo hdS_hi
        have hpos : (0 : ℚ) < (2 : ℚ) ^ (150 - (fp32ExpField y : Int)) := zpow_pos (by norm_num) _
        have h1 : (2 : ℚ) ^ ((fp32ExpField y : Int) - 150) * (2 : ℚ) ^ (150 - (fp32ExpField y : Int)) = 1 := by
          rw [← zpow_add₀ (by norm_num), show (fp32ExpField y : Int) - 150 + (150 - (fp32ExpField y : Int)) = 0 by omega]
          norm_num
        constructor <;> nlinarith
      have hrndEq : roundNearestEvenNat (|fp32ToRat y + δ| * (2 : ℚ) ^ (150 - (fp32ExpField y : Int))) =
          2 ^ 23 + fp32Frac y := by
        rw [hu_eq]
        exact hrnd_near (2 ^ 23 + fp32Frac y) _ (by omega) (by linarith) (by linarith)
      rw [hrndEq, ite_false_of (by omega : 2 ^ 23 + fp32Frac y ≠ 2 ^ 24)]
      exact (fp32_eq_pack rfl rfl (by omega)).symm

/-- **Exact Sticky Collapse Lemma**: Replacing any strict fractional perturbation `0 < δ < 2^eBase`
around an integer multiple `m * 2^eBase` by the sticky midpoint `2^(eBase - 1)` preserves
`fp32RoundRneRat` **bit-for-bit**, provided `eBase ≤ 103` and either `eBase ≤ -150` (deep subnormal
resolution) or `2^(eBase + 25) ≤ |m * 2^eBase + s * δ|` (so `2^eBase ≤ (1/4) * ULP`!). -/
theorem fp32RoundRneRat_stickyCollapse {m : Int} {eBase : Int} {s : Int} {δ : ℚ} {zs : Bool}
    (hs : s = 1 ∨ s = -1) (hδ0 : 0 < δ) (hδ1 : δ < (2 : ℚ) ^ eBase)
    (heOvf : eBase ≤ 103)
    (hres : eBase ≤ -150 ∨ (2 : ℚ) ^ (eBase + 25) ≤ |(m : ℚ) * (2 : ℚ) ^ eBase + (s : ℚ) * δ|) :
    fp32RoundRneRat ((m : ℚ) * (2 : ℚ) ^ eBase + (s : ℚ) * δ) zs =
      fp32RoundRneRat ((2 * m + s : Int) * (2 : ℚ) ^ (eBase - 1)) zs := by
  set P : ℚ := (2 : ℚ) ^ eBase
  have hPpos : 0 < P := zpow_pos (by norm_num) _
  set x1 : ℚ := (m : ℚ) * P + (s : ℚ) * δ
  set x2 : ℚ := ((2 * m + s : Int) : ℚ) * (2 : ℚ) ^ (eBase - 1)
  have hx2_eq : x2 = (m : ℚ) * P + (s : ℚ) * (P / 2) := by
    unfold x2 P
    rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, zpow_sub₀ (by norm_num), zpow_one]
    ring
  -- Core grid-invariance property: for ANY integer `M : Int`, `x1` and `x2` have the EXACT SAME
  -- order relation (`<`, `=`, `>`) with `M * P`!
  have hgrid_lt : ∀ M : Int, x1 < (M : ℚ) * P ↔ x2 < (M : ℚ) * P := by
    intro M
    rw [hx2_eq]; unfold x1
    rcases hs with rfl | rfl
    · simp only [Int.cast_one, one_mul]
      constructor <;> intro h
      · have hle : m + 1 ≤ M := by
          have : (m : ℚ) < (M : ℚ) := by nlinarith
          have : m < M := by exact_mod_cast this
          omega
        have hleQ : (m : ℚ) + 1 ≤ (M : ℚ) := by exact_mod_cast hle
        nlinarith
      · have hle : m + 1 ≤ M := by
          have : (m : ℚ) < (M : ℚ) := by nlinarith
          have : m < M := by exact_mod_cast this
          omega
        have hleQ : (m : ℚ) + 1 ≤ (M : ℚ) := by exact_mod_cast hle
        nlinarith
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      constructor <;> intro h
      · have hle : m ≤ M := by
          have : (m : ℚ) - 1 < (M : ℚ) := by nlinarith
          have : m - 1 < M := by exact_mod_cast this
          omega
        have hleQ : (m : ℚ) ≤ (M : ℚ) := by exact_mod_cast hle
        nlinarith
      · have hle : m ≤ M := by
          have : (m : ℚ) - 1 < (M : ℚ) := by nlinarith
          have : m - 1 < M := by exact_mod_cast this
          omega
        have hleQ : (m : ℚ) ≤ (M : ℚ) := by exact_mod_cast hle
        nlinarith
  have hgrid_ne : ∀ M : Int, x1 ≠ (M : ℚ) * P ∧ x2 ≠ (M : ℚ) * P := by
    intro M
    rw [hx2_eq]; unfold x1
    rcases hs with rfl | rfl
    · simp only [Int.cast_one, one_mul]
      constructor <;> intro heq
      · have h1 : (m : ℚ) < (M : ℚ) := by nlinarith
        have h2 : (M : ℚ) < (m : ℚ) + 1 := by nlinarith
        have : m < M := by exact_mod_cast h1
        have : M < m + 1 := by exact_mod_cast h2
        omega
      · have h1 : (m : ℚ) < (M : ℚ) := by nlinarith
        have h2 : (M : ℚ) < (m : ℚ) + 1 := by nlinarith
        have : m < M := by exact_mod_cast h1
        have : M < m + 1 := by exact_mod_cast h2
        omega
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      constructor <;> intro heq
      · have h1 : (m : ℚ) - 1 < (M : ℚ) := by nlinarith
        have h2 : (M : ℚ) < (m : ℚ) := by nlinarith
        have : m - 1 < M := by exact_mod_cast h1
        have : M < m := by exact_mod_cast h2
        omega
      · have h1 : (m : ℚ) - 1 < (M : ℚ) := by nlinarith
        have h2 : (M : ℚ) < (m : ℚ) := by nlinarith
        have : m - 1 < M := by exact_mod_cast h1
        have : M < m := by exact_mod_cast h2
        omega
  -- Consequence 1: `x1 ≠ 0`, `x2 ≠ 0`, and `x1 < 0 ↔ x2 < 0`!
  have hx1_ne : x1 ≠ 0 := by simpa using (hgrid_ne 0).1
  have hx2_ne : x2 ≠ 0 := by simpa using (hgrid_ne 0).2
  have hsign_iff : x1 < 0 ↔ x2 < 0 := by simpa using hgrid_lt 0
  -- Consequence 2: `|x1|` and `|x2|` have identical strict order with EVERY `K * P` (`K : Int`)!
  have habs_lt : ∀ K : Int, |x1| < (K : ℚ) * P ↔ |x2| < (K : ℚ) * P := by
    intro K
    by_cases hneg : x1 < 0
    · have hneg2 : x2 < 0 := hsign_iff.mp hneg
      rw [abs_of_neg hneg, abs_of_neg hneg2]
      have h1 : -x1 < (K : ℚ) * P ↔ (-K : Int) * P < x1 := by push_cast; constructor <;> intro h <;> linarith
      have h2 : -x2 < (K : ℚ) * P ↔ (-K : Int) * P < x2 := by push_cast; constructor <;> intro h <;> linarith
      rw [h1, h2]
      have hne1 := (hgrid_ne (-K)).1; have hne2 := (hgrid_ne (-K)).2
      constructor <;> intro h
      · exact lt_of_le_of_ne (not_lt.mp (fun hlt => not_lt.mpr (le_of_lt h) ((hgrid_lt (-K)).mpr hlt))) hne2.symm
      · exact lt_of_le_of_ne (not_lt.mp (fun hlt => not_lt.mpr (le_of_lt h) ((hgrid_lt (-K)).mp hlt))) hne1.symm
    · have hpos1 : 0 < x1 := lt_of_le_of_ne (not_lt.mp hneg) hx1_ne.symm
      have hpos2 : 0 < x2 := lt_of_le_of_ne (not_lt.mp (fun h => hneg (hsign_iff.mpr h))) hx2_ne.symm
      rw [abs_of_pos hpos1, abs_of_pos hpos2]
      exact hgrid_lt K
  have habs_ne : ∀ K : Int, |x1| ≠ (K : ℚ) * P ∧ |x2| ≠ (K : ℚ) * P := by
    intro K
    by_cases hneg : x1 < 0
    · have hneg2 : x2 < 0 := hsign_iff.mp hneg
      rw [abs_of_neg hneg, abs_of_neg hneg2]
      constructor
      · intro h; exact (hgrid_ne (-K)).1 (by push_cast; linarith)
      · intro h; exact (hgrid_ne (-K)).2 (by push_cast; linarith)
    · have hpos1 : 0 < x1 := lt_of_le_of_ne (not_lt.mp hneg) hx1_ne.symm
      have hpos2 : 0 < x2 := lt_of_le_of_ne (not_lt.mp (fun h => hneg (hsign_iff.mpr h))) hx2_ne.symm
      rw [abs_of_pos hpos1, abs_of_pos hpos2]
      exact hgrid_ne K
  -- Helper: any power of 2 `2^k` with `eBase ≤ k` is an integer multiple of `P = 2^eBase`!
  have pow_mult : ∀ (k : Int), eBase ≤ k → (2 : ℚ) ^ k = ((2 ^ (k - eBase).toNat : Nat) : ℚ) * P := by
    intro k hk
    unfold P
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1; omega
  -- Consequence 3: `fp32OvfThreshold ≤ |x1| ↔ fp32OvfThreshold ≤ |x2|`!
  have hovf_iff : fp32OvfThreshold ≤ |x1| ↔ fp32OvfThreshold ≤ |x2| := by
    have hK : fp32OvfThreshold = (((2 ^ 25 - 1) * 2 ^ (103 - eBase).toNat : Nat) : Int) * P := by
      unfold fp32OvfThreshold
      rw [pow_mult 103 heOvf]
      push_cast; ring
    rw [hK]
    constructor <;> intro h
    · exact le_of_lt (lt_of_le_of_ne (not_lt.mp (fun hlt => not_lt.mpr h ((habs_lt _).mpr hlt))) (habs_ne _).2.symm)
    · exact le_of_lt (lt_of_le_of_ne (not_lt.mp (fun hlt => not_lt.mpr h ((habs_lt _).mp hlt))) (habs_ne _).1.symm)
  -- Helper: for any scaling exponent `sc : Int` with `eBase ≤ -(sc + 1)`, `roundNearestEvenNat (|x1| * 2^sc) = roundNearestEvenNat (|x2| * 2^sc)`!
  have hrnd_eq : ∀ (sc : Int), eBase ≤ -(sc + 1) →
      roundNearestEvenNat (|x1| * (2 : ℚ) ^ sc) = roundNearestEvenNat (|x2| * (2 : ℚ) ^ sc) := by
    intro sc hsc
    -- Every half-integer `(2*n + 1) / 2` scaled back by `2^(-sc)` is `(2*n + 1) * 2^(-(sc + 1))`, an integer multiple of `P`!
    -- And every integer `n` scaled back by `2^(-sc)` is `n * 2^(-sc)`, ALSO an integer multiple of `P`!
    have hpos_sc : (0 : ℚ) < (2 : ℚ) ^ sc := zpow_pos (by norm_num) _
    have hint_lt : ∀ n : Int, |x1| * (2 : ℚ) ^ sc < (n : ℚ) ↔ |x2| * (2 : ℚ) ^ sc < (n : ℚ) := by
      intro n
      have h1 : ∀ a : ℚ, a * (2 : ℚ) ^ sc < (n : ℚ) ↔ a < (n : ℚ) * (2 : ℚ) ^ (-sc) := by
        intro a
        constructor <;> intro h
        · have := mul_lt_mul_of_pos_right h (zpow_pos (by norm_num : (0 : ℚ) < 2) (-sc))
          rwa [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one] at this
        · have := mul_lt_mul_of_pos_right h hpos_sc
          rwa [mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one] at this
      rw [h1, h1, pow_mult (-sc) (by omega)]
      have : (n : ℚ) * (((2 ^ (-sc - eBase).toNat : Nat) : ℚ) * P) =
          ((n * (2 ^ (-sc - eBase).toNat : Nat) : Int) : ℚ) * P := by push_cast; ring
      rw [this]; exact habs_lt _
    have hhalf_lt : ∀ n : Int, |x1| * (2 : ℚ) ^ sc < (n : ℚ) + 1 / 2 ↔ |x2| * (2 : ℚ) ^ sc < (n : ℚ) + 1 / 2 := by
      intro n
      have h1 : ∀ a : ℚ, a * (2 : ℚ) ^ sc < (n : ℚ) + 1 / 2 ↔ a < ((2 * n + 1 : Int) : ℚ) * (2 : ℚ) ^ (-(sc + 1)) := by
        intro a
        have hrhs : ((2 * n + 1 : Int) : ℚ) * (2 : ℚ) ^ (-(sc + 1)) * (2 : ℚ) ^ sc = (n : ℚ) + 1 / 2 := by
          rw [mul_assoc, ← zpow_add₀ (by norm_num), show -(sc + 1) + sc = -1 by omega]
          push_cast; norm_num; ring
        constructor <;> intro h <;> nlinarith
      rw [h1, h1, pow_mult (-(sc + 1)) hsc]
      have : ((2 * n + 1 : Int) : ℚ) * (((2 ^ (-(sc + 1) - eBase).toNat : Nat) : ℚ) * P) =
          (((2 * n + 1) * (2 ^ (-(sc + 1) - eBase).toNat : Nat) : Int) : ℚ) * P := by push_cast; ring
      rw [this]; exact habs_lt _
    have hhalf_ne : ∀ n : Int, |x1| * (2 : ℚ) ^ sc ≠ (n : ℚ) + 1 / 2 ∧ |x2| * (2 : ℚ) ^ sc ≠ (n : ℚ) + 1 / 2 := by
      intro n
      have h1 : ∀ a : ℚ, a * (2 : ℚ) ^ sc = (n : ℚ) + 1 / 2 ↔ a = ((2 * n + 1 : Int) : ℚ) * (2 : ℚ) ^ (-(sc + 1)) := by
        intro a
        have hrhs : ((2 * n + 1 : Int) : ℚ) * (2 : ℚ) ^ (-(sc + 1)) * (2 : ℚ) ^ sc = (n : ℚ) + 1 / 2 := by
          rw [mul_assoc, ← zpow_add₀ (by norm_num), show -(sc + 1) + sc = -1 by omega]
          push_cast; norm_num; ring
        constructor <;> intro h
        · have : (a - ((2 * n + 1 : Int) : ℚ) * (2 : ℚ) ^ (-(sc + 1))) * (2 : ℚ) ^ sc = 0 := by linarith
          rcases mul_eq_zero.mp this with h0 | h0
          · linarith
          · linarith
        · rw [h, hrhs]
      rw [ne_eq, ne_eq, h1, h1, pow_mult (-(sc + 1)) hsc]
      have : ((2 * n + 1 : Int) : ℚ) * (((2 ^ (-(sc + 1) - eBase).toNat : Nat) : ℚ) * P) =
          (((2 * n + 1) * (2 ^ (-(sc + 1) - eBase).toNat : Nat) : Int) : ℚ) * P := by push_cast; ring
      rw [this]; exact habs_ne _
    have hfl_eq : ⌊|x1| * (2 : ℚ) ^ sc⌋ = ⌊|x2| * (2 : ℚ) ^ sc⌋ := by
      set f1 := ⌊|x1| * (2 : ℚ) ^ sc⌋
      symm; rw [Int.floor_eq_iff]
      have hf1 := Int.floor_eq_iff.mp (rfl : ⌊|x1| * (2 : ℚ) ^ sc⌋ = f1)
      constructor
      · exact not_lt.mp (fun hlt => not_lt.mpr hf1.1 ((hint_lt f1).mpr hlt))
      · simpa [Int.cast_add, Int.cast_one] using (hint_lt (f1 + 1)).mp (by push_cast; exact hf1.2)
    unfold roundNearestEvenNat
    dsimp only
    rw [hfl_eq]
    set q := (⌊|x2| * (2 : ℚ) ^ sc⌋).toNat
    have hne1 : |x1| * (2 : ℚ) ^ sc - (q : ℚ) ≠ 1 / 2 := fun h => (hhalf_ne q).1 (by push_cast; linarith)
    have hne2 : |x2| * (2 : ℚ) ^ sc - (q : ℚ) ≠ 1 / 2 := fun h => (hhalf_ne q).2 (by push_cast; linarith)
    have hgt_iff : |x1| * (2 : ℚ) ^ sc - (q : ℚ) > 1 / 2 ↔ |x2| * (2 : ℚ) ^ sc - (q : ℚ) > 1 / 2 := by
      constructor <;> intro h
      · have hnot : ¬ (|x2| * (2 : ℚ) ^ sc < (q : ℚ) + 1 / 2) := fun hlt => by
          have := (hhalf_lt q).mpr (by push_cast; exact hlt); push_cast at this; linarith
        exact lt_of_le_of_ne (by linarith [not_lt.mp hnot]) (fun he => hne2 he.symm)
      · have hnot : ¬ (|x1| * (2 : ℚ) ^ sc < (q : ℚ) + 1 / 2) := fun hlt => by
          have := (hhalf_lt q).mp (by push_cast; exact hlt); push_cast at this; linarith
        exact lt_of_le_of_ne (by linarith [not_lt.mp hnot]) (fun he => hne1 he.symm)
    simp only [hne1, hne2, false_and, ↓reduceIte]
    by_cases hg : |x1| * (2 : ℚ) ^ sc - (q : ℚ) > 1 / 2
    · rw [ite_true_of hg, ite_true_of (hgt_iff.mp hg)]
    · rw [ite_false_of hg, ite_false_of (fun h => hg (hgt_iff.mpr h))]
  -- Now finish `fp32RoundRneRat x1 zs = fp32RoundRneRat x2 zs`!
  unfold fp32RoundRneRat
  rw [ite_false_of hx1_ne, ite_false_of hx2_ne]
  dsimp only
  have hs_ite : (if x1 < 0 then 1 else 0) = (if x2 < 0 then 1 else 0) := by
    by_cases h : x1 < 0
    · rw [ite_true_of h, ite_true_of (hsign_iff.mp h)]
    · rw [ite_false_of h, ite_false_of (fun h2 => h (hsign_iff.mpr h2))]
  rw [hs_ite]
  by_cases hovf : fp32OvfThreshold ≤ |x1|
  · rw [ite_true_of hovf, ite_true_of (hovf_iff.mp hovf)]
  · rw [ite_false_of hovf, ite_false_of (fun h => hovf (hovf_iff.mpr h))]
    -- Compare subnormal threshold `2^(-126)`
    rcases hres with hsub_res | hnorm_res
    · -- `eBase ≤ -150`: EVERY power `2^k` (`k ≥ -150`, incl. `2^(-126)` and all `2^(e - 127)`) is a multiple of `P`!
      have hsub_iff : |x1| < (2 : ℚ) ^ (-126 : Int) ↔ |x2| < (2 : ℚ) ^ (-126 : Int) := by
        rw [pow_mult (-126) (by omega)]
        simpa using habs_lt (2 ^ ((-126 : Int) - eBase).toNat : Nat)
      by_cases hsub : |x1| < (2 : ℚ) ^ (-126 : Int)
      · rw [ite_true_of hsub, ite_true_of (hsub_iff.mp hsub), hrnd_eq 149 (by omega)]
      · rw [ite_false_of hsub, ite_false_of (fun h => hsub (hsub_iff.mpr h))]
        have hlt128_1 : |x1| < (2 : ℚ) ^ (128 : Int) := by
          have : fp32OvfThreshold < (2 : ℚ) ^ (128 : Int) := by unfold fp32OvfThreshold; norm_num
          linarith [not_le.mp hovf]
        obtain ⟨he1, he254, hlo1, hhi1⟩ := findNormalExpAux_bounds (not_lt.mp hsub) hlt128_1
        set e := findNormalExpAux |x1| 254
        have hlo2 : (2 : ℚ) ^ ((e : Int) - 127) ≤ |x2| := by
          rw [pow_mult ((e : Int) - 127) (by omega)] at hlo1 ⊢
          have hne := (habs_ne (2 ^ (((e : Int) - 127) - eBase).toNat : Nat)).2
          exact le_of_lt (lt_of_le_of_ne (not_lt.mp (fun hlt => not_lt.mpr hlo1 ((habs_lt _).mpr hlt))) hne.symm)
        have hhi2 : |x2| < (2 : ℚ) ^ ((e : Int) - 126) := by
          rw [pow_mult ((e : Int) - 126) (by omega)] at hhi1 ⊢
          exact (habs_lt _).mp hhi1
        have hfind2 : findNormalExpAux |x2| 254 = e := findNormalExpAux_unique he1 he254 hlo2 hhi2
        rw [hfind2, hrnd_eq (150 - (e : Int)) (by omega)]
    · -- `2^(eBase + 25) ≤ |x1|`: check both `eBase ≤ -150` vs `eBase ≥ -149`
      by_cases heSub : eBase ≤ -150
      · have hsub_iff : |x1| < (2 : ℚ) ^ (-126 : Int) ↔ |x2| < (2 : ℚ) ^ (-126 : Int) := by
          rw [pow_mult (-126) (by omega)]
          simpa using habs_lt (2 ^ ((-126 : Int) - eBase).toNat : Nat)
        by_cases hsub : |x1| < (2 : ℚ) ^ (-126 : Int)
        · rw [ite_true_of hsub, ite_true_of (hsub_iff.mp hsub), hrnd_eq 149 (by omega)]
        · rw [ite_false_of hsub, ite_false_of (fun h => hsub (hsub_iff.mpr h))]
          have hlt128_1 : |x1| < (2 : ℚ) ^ (128 : Int) := by
            have : fp32OvfThreshold < (2 : ℚ) ^ (128 : Int) := by unfold fp32OvfThreshold; norm_num
            linarith [not_le.mp hovf]
          obtain ⟨he1, he254, hlo1, hhi1⟩ := findNormalExpAux_bounds (not_lt.mp hsub) hlt128_1
          set e := findNormalExpAux |x1| 254
          have hlo2 : (2 : ℚ) ^ ((e : Int) - 127) ≤ |x2| := by
            rw [pow_mult ((e : Int) - 127) (by omega)] at hlo1 ⊢
            have hne := (habs_ne (2 ^ (((e : Int) - 127) - eBase).toNat : Nat)).2
            exact le_of_lt (lt_of_le_of_ne (not_lt.mp (fun hlt => not_lt.mpr hlo1 ((habs_lt _).mpr hlt))) hne.symm)
          have hhi2 : |x2| < (2 : ℚ) ^ ((e : Int) - 126) := by
            rw [pow_mult ((e : Int) - 126) (by omega)] at hhi1 ⊢
            exact (habs_lt _).mp hhi1
          have hfind2 : findNormalExpAux |x2| 254 = e := findNormalExpAux_unique he1 he254 hlo2 hhi2
          rw [hfind2, hrnd_eq (150 - (e : Int)) (by omega)]
      · -- `eBase ≥ -149`, so `|x1| ≥ 2^(eBase + 25) ≥ 2^(-124) > 2^(-126)` => BOTH normal with `e - 127 ≥ eBase + 25`!
        have hnotSub1 : ¬ (|x1| < (2 : ℚ) ^ (-126 : Int)) := by
          have hpow : (2 : ℚ) ^ (-126 : Int) ≤ (2 : ℚ) ^ (eBase + 25) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          linarith
        have hge25_2 : (2 : ℚ) ^ (eBase + 25) ≤ |x2| := by
          rw [pow_mult (eBase + 25) (by omega)] at hnorm_res ⊢
          have hne := (habs_ne (2 ^ (eBase + 25 - eBase).toNat : Nat)).2
          exact le_of_lt (lt_of_le_of_ne (not_lt.mp (fun hlt => not_lt.mpr hnorm_res ((habs_lt _).mpr hlt))) hne.symm)
        have hnotSub2 : ¬ (|x2| < (2 : ℚ) ^ (-126 : Int)) := by
          have hpow : (2 : ℚ) ^ (-126 : Int) ≤ (2 : ℚ) ^ (eBase + 25) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          linarith
        rw [ite_false_of hnotSub1, ite_false_of hnotSub2]
        have hlt128_1 : |x1| < (2 : ℚ) ^ (128 : Int) := by
          have : fp32OvfThreshold < (2 : ℚ) ^ (128 : Int) := by unfold fp32OvfThreshold; norm_num
          linarith [not_le.mp hovf]
        obtain ⟨he1, he254, hlo1, hhi1⟩ := findNormalExpAux_bounds (not_lt.mp hnotSub1) hlt128_1
        set e := findNormalExpAux |x1| 254
        have he_ge : eBase + 25 ≤ (e : Int) - 127 := by
          by_contra hlt
          have hle : (e : Int) - 126 ≤ eBase + 25 := by omega
          have hpow : (2 : ℚ) ^ ((e : Int) - 126) ≤ (2 : ℚ) ^ (eBase + 25) :=
            zpow_le_zpow_right₀ (by norm_num) hle
          linarith
        have hlo2 : (2 : ℚ) ^ ((e : Int) - 127) ≤ |x2| := by
          rw [pow_mult ((e : Int) - 127) (by omega)] at hlo1 ⊢
          have hne := (habs_ne (2 ^ (((e : Int) - 127) - eBase).toNat : Nat)).2
          exact le_of_lt (lt_of_le_of_ne (not_lt.mp (fun hlt => not_lt.mpr hlo1 ((habs_lt _).mpr hlt))) hne.symm)
        have hhi2 : |x2| < (2 : ℚ) ^ ((e : Int) - 126) := by
          rw [pow_mult ((e : Int) - 126) (by omega)] at hhi1 ⊢
          exact (habs_lt _).mp hhi1
        have hfind2 : findNormalExpAux |x2| 254 = e := findNormalExpAux_unique he1 he254 hlo2 hhi2
        rw [hfind2, hrnd_eq (150 - (e : Int)) (by omega)]

end IxCCAiurZkml.Float.Fp32Spec

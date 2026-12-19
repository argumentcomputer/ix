import IxMP.Mpn.Karatsuba
import IxMP.Mpn.Proof.Work

/-!
# Karatsuba multiplication multiplies (`IxMP.Mpn.Proof.Karatsuba`)

`mulKW_spec`: for every threshold `thr`, `mulKW thr w d a b n m s` leaves
`w[a, n) * w[b, m)` in `w'[d, n + m)`, keeps the size of `w`, and changes no limb below `s` outside
the destination, given only that the destination and the operands lie below the scratch start `s`,
inside `w`, and that the destination is disjoint from both operands (`MulPre`). No hypothesis on
the threshold, on the operands' order, or on the scratch size.

The proof is a strong induction on `n + m`, the measure of the definition. A Karatsuba node chains
the specifications of its sub-products, `karaDiffs` and `karaCombine`; the arithmetic of the node is
`kara_ident` (the subtractive Karatsuba identity over `Nat`, by the signs of `a₀ - a₁` and
`b₀ - b₁`).
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

set_option hygiene false in
local macro "somega" : tactic =>
  `(tactic| first
    | rfl
    | assumption
    | exact Nat.le_refl _
    | exact Nat.zero_le _
    | (try clear hda; try clear hdb; try clear hj1; try clear hj2; try clear hol; try clear hj
       try clear hh; try clear hl; try clear hc2
       try clear hz0; try clear hz2; try clear hM; try clear hT
       try clear hA0; try clear hA1; try clear hB0; try clear hB1; try clear hMw
       try clear hxA0; try clear hxA1; try clear hxB0; try clear hxB1
       try clear hA0l; try clear hA1l; try clear hB0l; try clear hB1l
       try clear h3; try clear hid; try clear hZ1'; try clear hZ1; try clear hdiff
       try clear hdst; try clear hAsplit; try clear hBsplit; try clear hdsplit
       try clear hP2; try clear hlow; try clear hAB; try clear hX
       try clear v1; try clear v2; try clear v3; try clear v4
       try clear s1; try clear s2; try clear s3; try clear s4
       try clear f1; try clear f2; try clear f3; try clear f4
       try clear c1; try clear c2; try clear hf12; try clear hagree
       try clear hl1; try clear hl2; try clear hsg; try clear hk
       try clear e1; try clear e2; try clear e3; try clear e4; try clear e5
       try clear e6; try clear e7; try clear e8; try clear e9
       try clear p1; try clear p2; try clear p3; try clear p4
       try clear w3; try clear w2; try clear w1
       first | omega -splitDisjunctions -splitNatSub -splitNatAbs -splitMinMax | omega -splitDisjunctions | omega)
    | (try clear hz0; try clear hz2; try clear hM; try clear hT
       try clear hA0; try clear hA1; try clear hB0; try clear hB1; try clear hMw
       try clear hxA0; try clear hxA1; try clear hxB0; try clear hxB1
       try clear hA0l; try clear hA1l; try clear hB0l; try clear hB1l
       try clear h3; try clear hid; try clear hZ1'; try clear hZ1
       try clear hdst; try clear hAsplit; try clear hBsplit; try clear hdsplit
       try clear hP2; try clear hlow; try clear hAB; try clear hX
       try clear v1; try clear v2; try clear v3; try clear v4
       try clear s1; try clear s2; try clear s3; try clear s4
       try clear f1; try clear f2; try clear f3; try clear f4
       try clear c1; try clear c2; try clear hf12; try clear hagree
       try clear hl1; try clear hl2; try clear hsg; try clear hk
       try clear w3; try clear w2; try clear w1
       first | omega -splitDisjunctions -splitNatSub -splitNatAbs -splitMinMax | omega -splitDisjunctions | omega)
    | (try clear hh; try clear hl
       try clear f1; try clear f2; try clear f3; try clear f4
       try clear s1; try clear s2; try clear s3; try clear s4
       try clear v1; try clear v2; try clear v3; try clear v4
       try clear hf12; try clear hagree; try clear hl1; try clear hl2; try clear hsg
       try clear h3; try clear c1; try clear c2
       first | omega -splitDisjunctions -splitNatSub | omega -splitDisjunctions | omega)
    | omega)

/-! ## Arithmetic -/

/-- The absolute difference of two naturals. -/
def adiff (x y : Nat) : Nat := if x < y then y - x else x - y

/-- **The subtractive Karatsuba identity**, by the signs of `x₀ - x₁` and `y₀ - y₁`. -/
theorem kara_ident (x0 x1 y0 y1 : Nat) :
    ((x0 < x1 ↔ y0 < y1) → x0 * y0 + x1 * y1 = x0 * y1 + x1 * y0 + adiff x0 x1 * adiff y0 y1) ∧
    (¬ (x0 < x1 ↔ y0 < y1) → x0 * y0 + x1 * y1 + adiff x0 x1 * adiff y0 y1 = x0 * y1 + x1 * y0) := by
  unfold adiff
  by_cases hx : x0 < x1 <;> by_cases hy : y0 < y1
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hx
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt hy
    rw [ite_eq_left hx, ite_eq_left hy]
    refine ⟨fun _ => ?_, fun h => absurd ⟨fun _ => hy, fun _ => hx⟩ h⟩
    have e1 : x0 + u + 1 - x0 = u + 1 := by somega
    have e2 : y0 + v + 1 - y0 = v + 1 := by somega
    rw [e1, e2]
    simp only [Nat.add_mul, Nat.mul_add]
    somega
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hx
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hy)
    rw [ite_eq_left hx, ite_eq_right hy]
    refine ⟨fun h => absurd (h.mp hx) hy, fun _ => ?_⟩
    have e1 : x0 + u + 1 - x0 = u + 1 := by somega
    have e2 : y1 + v - y1 = v := by somega
    rw [e1, e2]
    simp only [Nat.add_mul, Nat.mul_add]
    somega
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hx)
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt hy
    rw [ite_eq_right hx, ite_eq_left hy]
    refine ⟨fun h => absurd (h.mpr hy) hx, fun _ => ?_⟩
    have e1 : x1 + u - x1 = u := by somega
    have e2 : y0 + v + 1 - y0 = v + 1 := by somega
    rw [e1, e2]
    simp only [Nat.add_mul, Nat.mul_add]
    somega
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hx)
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hy)
    rw [ite_eq_right hx, ite_eq_right hy]
    refine ⟨fun _ => ?_, fun h => absurd ⟨fun h1 => absurd h1 hx, fun h1 => absurd h1 hy⟩ h⟩
    have e1 : x1 + u - x1 = u := by somega
    have e2 : y1 + v - y1 = v := by somega
    rw [e1, e2]
    simp only [Nat.add_mul, Nat.mul_add]
    somega

/-- `(x₀ + P x₁)(y₀ + P y₁) = x₀ y₀ + P (x₀ y₁ + x₁ y₀) + P (P (x₁ y₁))`. -/
theorem kara_expand (x0 x1 y0 y1 P : Nat) :
    (x0 + P * x1) * (y0 + P * y1) = x0 * y0 + P * (x0 * y1 + x1 * y0) + P * (P * (x1 * y1)) := by
  simp only [Nat.add_mul, Nat.mul_add]
  rw [Nat.mul_left_comm x0 P y1, Nat.mul_assoc P x1 y0, Nat.mul_assoc P x1 (P * y1),
    Nat.mul_left_comm x1 P y1]
  all_goals somega

/-- Two parts of a sum with a carry between them. -/
theorem add_two_parts (W1 c1 N2 c2 z0lo z0hi z2 P Q : Nat) (h1 : W1 + c1 * P = z0lo + z2)
    (h2 : N2 + c2 * Q = z0hi + c1) : W1 + P * (N2 + Q * c2) = z0lo + P * z0hi + z2 := by
  have h3 : P * (N2 + c2 * Q) = P * (z0hi + c1) := by rw [h2]
  rw [Nat.mul_add, Nat.mul_add] at h3
  rw [Nat.mul_add, Nat.mul_comm Q c2]
  rw [Nat.mul_comm c1 P] at h1
  somega

/-- A product of windows is below the product of their bounds. -/
theorem mul_lt_pow (x y p q : Nat) (hx : x < (2 ^ 64) ^ p) (hy : y < (2 ^ 64) ^ q) :
    x * y < (2 ^ 64) ^ (p + q) := by
  rw [Nat.pow_add]
  have hq : 0 < (2 ^ 64) ^ q := Nat.lt_of_le_of_lt (Nat.zero_le y) hy
  calc x * y ≤ x * (2 ^ 64) ^ q := Nat.mul_le_mul_left x (Nat.le_of_lt hy)
    _ < (2 ^ 64) ^ p * (2 ^ 64) ^ q := Nat.mul_lt_mul_of_pos_right hx hq

/-- A window whose value is below `(2^64)^k` has only zero limbs from `k` on, so its low `k` limbs
are the whole value. -/
theorem natOfWindow_low_of_lt (w : Array UInt64) (off k len : Nat) (hk : k ≤ len)
    (h : natOfWindow w off len < (2 ^ 64) ^ k) :
    natOfWindow w off k = natOfWindow w off len := by
  have hs := natOfWindow_add w off k (len - k)
  have e1 : k + (len - k) = len := by somega
  rw [e1] at hs
  by_cases hz : natOfWindow w (off + k) (len - k) = 0
  · rw [hz, Nat.mul_zero, Nat.add_zero] at hs
    exact hs.symm
  · have hP : (2 ^ 64) ^ k ≤ (2 ^ 64) ^ k * natOfWindow w (off + k) (len - k) :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)
    somega

/-! ## The specification -/

/-- The hypotheses of a product `w[d, n + m) := w[a, n) * w[b, m)` with scratch from `s`. -/
def MulPre (w : Array UInt64) (d a b n m s : Nat) : Prop :=
  0 < m ∧ d + (n + m) ≤ s ∧ a + n ≤ s ∧ b + m ≤ s ∧ s ≤ w.size ∧
  (d + (n + m) ≤ a ∨ a + n ≤ d) ∧ (d + (n + m) ≤ b ∨ b + m ≤ d)

/-- What a product in a work buffer establishes: the size, no limb below `s` changed outside the
destination, and the product in the destination. -/
def MulPost (w r : Array UInt64) (d a b n m s : Nat) : Prop :=
  r.size = w.size ∧
  (∀ j, j < s → (j < d ∨ d + (n + m) ≤ j) → limbAt r j = limbAt w j) ∧
  natOfWindow r d (n + m) = natOfWindow w a n * natOfWindow w b m

theorem mulBaseW_post (w : Array UInt64) (d a b n m s : Nat) (hp : MulPre w d a b n m s) :
    MulPost w (mulBaseW w d a n b m) d a b n m s := by
  obtain ⟨hm, hd, ha, hb, hs, hda, hdb⟩ := hp
  obtain ⟨s1, f1, v1⟩ := mulBaseW_spec w d a n b m hm (by somega) (by somega) (by somega) (by somega)
    (by somega)
  exact ⟨s1, fun j _ hj => f1 j (by somega), v1⟩

/-! ## The differences -/

/-- **`karaDiffs`** leaves `|a₀ - a₁|` in `w[s, h)` and `|b₀ - b₁|` in `w[s + h, h)`, writing only
`w[s, s + 2h]`. -/
theorem karaDiffs_spec (w : Array UInt64) (a b h la lb s : Nat) (hla : la ≤ h) (hlb : lb ≤ h)
    (ha : a + h + la ≤ s) (hb : b + h + lb ≤ s) (hs : s + 2 * h < w.size) :
    (karaDiffs w a b h la lb s).size = w.size ∧
    (∀ j, j < s ∨ s + 2 * h < j → limbAt (karaDiffs w a b h la lb s) j = limbAt w j) ∧
    natOfWindow (karaDiffs w a b h la lb s) s h =
      adiff (natOfWindow w a h) (natOfWindow w (a + h) la) ∧
    natOfWindow (karaDiffs w a b h la lb s) (s + h) h =
      adiff (natOfWindow w b h) (natOfWindow w (b + h) lb) := by
  unfold karaDiffs
  dsimp only
  have hl1 := ltUnW_iff w a h (a + h) la hla (by somega) (by somega)
  obtain ⟨s1, f1, v1⟩ := absDiffW_spec w s a h (a + h) la (ltUnW w a h (a + h) la) hla (by somega)
    (by somega) (by somega) hl1
  generalize absDiffW w s a h (a + h) la (ltUnW w a h (a + h) la) = w1 at s1 f1 v1
  have hB0 : natOfWindow w1 b h = natOfWindow w b h :=
    natOfWindow_eq_of_agree (fun j _ _ => f1 j (by somega))
  have hB1 : natOfWindow w1 (b + h) lb = natOfWindow w (b + h) lb :=
    natOfWindow_eq_of_agree (fun j _ _ => f1 j (by somega))
  have hl2 := ltUnW_iff w1 b h (b + h) lb hlb (by rw [s1]; somega) (by rw [s1]; somega)
  obtain ⟨s2, f2, v2⟩ := absDiffW_spec w1 (s + h) b h (b + h) lb (ltUnW w1 b h (b + h) lb) hlb
    (by rw [s1]; somega) (by somega) (by somega) hl2
  generalize hr : absDiffW w1 (s + h) b h (b + h) lb (ltUnW w1 b h (b + h) lb) = r at s2 f2 v2
  refine ⟨by rw [s2, s1], ?_, ?_, ?_⟩
  · intro j hj
    rw [f2 j (by somega), f1 j (by somega)]
  · have hlo : natOfWindow r s h = natOfWindow w1 s h :=
      natOfWindow_eq_of_agree (fun j _ _ => f2 j (by somega))
    rw [hlo, v1]
    unfold adiff
    by_cases hc : natOfWindow w a h < natOfWindow w (a + h) la
    · rw [ite_eq_left hc, ite_eq_left (hl1.mpr hc)]
    · have hf : ltUnW w a h (a + h) la = false := by
        cases hq : ltUnW w a h (a + h) la
        · rfl
        · exact absurd (hl1.mp hq) hc
      rw [ite_eq_right hc, hf]
      rfl
  · rw [v2, hB0, hB1]
    unfold adiff
    rw [hB0, hB1] at hl2
    by_cases hc : natOfWindow w b h < natOfWindow w (b + h) lb
    · rw [ite_eq_left hc, ite_eq_left (hl2.mpr hc)]
    · have hf : ltUnW w1 b h (b + h) lb = false := by
        cases hq : ltUnW w1 b h (b + h) lb
        · rfl
        · exact absurd (hl2.mp hq) hc
      rw [ite_eq_right hc, hf]
      rfl

/-! ## The middle term -/

/-- The last step of a Karatsuba node: with the middle term `Z₁` in `w[s, 2h + 1)` and
`w[d, n + m) + B^h Z₁ = a b`, adding the low `n + 1` limbs of `Z₁` at `d + h` leaves `a b`. -/
theorem kara_tail (w : Array UInt64) (d n m s h Z1 AB : Nat) (hhm : h < m) (hn2 : n ≤ 2 * h)
    (hd : d + (n + m) ≤ s) (hs : s + 2 * h + 1 ≤ w.size)
    (hT : natOfWindow w s (2 * h + 1) = Z1) (hZ : Z1 < (2 ^ 64) ^ (n + 1))
    (hlow : natOfWindow w d (n + m) + (2 ^ 64) ^ h * Z1 = AB) (hAB : AB < (2 ^ 64) ^ (n + m)) :
    (addInW w (d + h) s (s + n + 1) (d + n + m) 0).size = w.size ∧
    (∀ j, j < d + h ∨ d + n + m ≤ j → limbAt (addInW w (d + h) s (s + n + 1) (d + n + m) 0) j =
      limbAt w j) ∧
    natOfWindow (addInW w (d + h) s (s + n + 1) (d + n + m) 0) d (n + m) = AB := by
  have hlowZ : natOfWindow w s (n + 1) = Z1 := by
    rw [natOfWindow_low_of_lt w s (n + 1) (2 * h + 1) (by somega) (by rw [hT]; exact hZ), hT]
  have hsplit := natOfWindow_add w d h (n + m - h)
  have e1 : h + (n + m - h) = n + m := by somega
  rw [e1] at hsplit
  have hpow : (2 ^ 64) ^ (n + m) = (2 ^ 64) ^ h * (2 ^ 64) ^ (n + m - h) := by
    rw [← Nat.pow_add, e1]
  have hfit : natOfWindow w (d + h) (n + m - h) + natOfWindow w s (n + 1) + (0 : UInt64).toNat <
      (2 ^ 64) ^ (n + m - h) := by
    rw [hlowZ, UInt64.toNat_zero, Nat.add_zero]
    apply Nat.lt_of_mul_lt_mul_left (a := (2 ^ 64) ^ h)
    rw [← hpow, Nat.mul_add]
    somega
  obtain ⟨s1, f1, _⟩ := addInW_spec (n + 1) w (d + h) s (s + n + 1) (d + n + m) (n + m - h) 0
    (by somega) (by somega) (by somega) (by decide) (by somega) (by somega) (by somega)
  have v1 := natOfWindow_addInW (n + 1) w (d + h) s (s + n + 1) (d + n + m) (n + m - h) 0
    (by somega) (by somega) (by somega) (by decide) (by somega) (by somega) (by somega) hfit
  generalize hr : addInW w (d + h) s (s + n + 1) (d + n + m) 0 = r at s1 f1 v1 ⊢
  refine ⟨s1, fun j hj => f1 j (by somega), ?_⟩
  have hsr := natOfWindow_add r d h (n + m - h)
  rw [e1] at hsr
  have hlo : natOfWindow r d h = natOfWindow w d h :=
    natOfWindow_eq_of_agree (fun j _ _ => f1 j (by somega))
  rw [hsr, hlo, v1, hlowZ, UInt64.toNat_zero, Nat.add_zero, ← hlow, hsplit, Nat.mul_add]
  somega

/-- **`karaCombine` finishes a Karatsuba node**: with `z₀ = a₀ b₀` in `w[d, 2h)`, `z₂ = a₁ b₁` in
`w[d + 2h, n + m - 2h)` and `M = |a₀ - a₁| |b₀ - b₁|` in `w[s + 2h + 1, 2h)`, it leaves `a b` in
`w[d, n + m)`; below `s` it writes only there. -/
theorem karaCombine_spec (w : Array UInt64) (d a b n m s h : Nat) (hh : (n + 1) / 2 = h)
    (hnm : m ≤ n) (hm : h < m) (hd : d + (n + m) ≤ s) (ha : a + n ≤ s) (hb : b + m ≤ s)
    (hs : s + 4 * h + 1 ≤ w.size)
    (hz0 : natOfWindow w d (2 * h) = natOfWindow w a h * natOfWindow w b h)
    (hz2 : natOfWindow w (d + 2 * h) (n - h + (m - h)) =
      natOfWindow w (a + h) (n - h) * natOfWindow w (b + h) (m - h))
    (hM : natOfWindow w (s + 2 * h + 1) (2 * h) =
      adiff (natOfWindow w a h) (natOfWindow w (a + h) (n - h)) *
        adiff (natOfWindow w b h) (natOfWindow w (b + h) (m - h))) :
    (karaCombine w d a b n m s).size = w.size ∧
    (∀ j, j < s → (j < d ∨ d + (n + m) ≤ j) → limbAt (karaCombine w d a b n m s) j = limbAt w j) ∧
    natOfWindow (karaCombine w d a b n m s) d (n + m) = natOfWindow w a n * natOfWindow w b m := by
  unfold karaCombine
  dsimp only
  rw [hh]
  have hn2 : n ≤ 2 * h := by somega
  have hhn : h ≤ n := by somega
  generalize hl : n - h + (m - h) = l at hz2 ⊢
  -- t := z₀ + z₂, low `l` limbs
  obtain ⟨s1, f1, c1, v1⟩ := addW_spec l w s d (d + 2 * h) (d + l) 0 rfl (by decide) (by somega)
    (by somega) (by somega) (by somega) (by somega)
  generalize addW w s d (d + 2 * h) (d + l) 0 = w1 at s1 f1 c1 v1 ⊢
  have hc2 : s + l < w1.size := by rw [s1]; somega
  rw [dite_eq_left hc2, ← limbAt_of_lt hc2]
  -- the rest of `z₀`, with the carry
  obtain ⟨s2, f2, c2, v2⟩ := addCW_spec (2 * h - l) w1 (s + l) (d + l) (d + 2 * h)
    (limbAt w1 (s + l)) (by somega) c1 (by rw [s1]; somega) (by rw [s1]; somega) (by somega)
  generalize addCW w1 (s + l) (d + l) (d + 2 * h) (limbAt w1 (s + l)) = w2 at s2 f2 c2 v2 ⊢
  rw [s1] at s2
  -- every limb below `s` is unchanged so far; so are the limbs of `M`
  have hf12 : ∀ j, (j < s ∨ s + 2 * h < j) → limbAt w2 j = limbAt w j := by
    intro j hj
    rw [f2 j (by somega), f1 j (by somega)]
  have hagree : ∀ (off len : Nat), (off + len ≤ s ∨ s + 2 * h < off) →
      natOfWindow w2 off len = natOfWindow w off len := fun off len hol =>
    natOfWindow_eq_of_agree (fun j h1 h2 => hf12 j (by somega))
  -- `t = z₀ + z₂` in `w2[s, 2h + 1)`
  have hT : natOfWindow w2 s (2 * h + 1) = natOfWindow w d (2 * h) + natOfWindow w (d + 2 * h) l := by
    have hs1 := natOfWindow_add w2 s l (2 * h + 1 - l)
    have e1 : l + (2 * h + 1 - l) = 2 * h + 1 := by somega
    rw [e1] at hs1
    have e2 : 2 * h + 1 - l = (2 * h - l) + 1 := by somega
    rw [hs1, e2, natOfWindow_succ_high w2 (s + l) (2 * h - l)]
    have e3 : s + l + (2 * h - l) = s + 2 * h := by somega
    rw [e3] at v2 ⊢
    have hlo : natOfWindow w2 s l = natOfWindow w1 s l :=
      natOfWindow_eq_of_agree (fun j _ _ => f2 j (by somega))
    have hz0hi : natOfWindow w1 (d + l) (2 * h - l) = natOfWindow w (d + l) (2 * h - l) :=
      natOfWindow_eq_of_agree (fun j _ _ => f1 j (by somega))
    rw [hz0hi] at v2
    rw [UInt64.toNat_zero, Nat.add_zero] at v1
    have hz0s := natOfWindow_add w d l (2 * h - l)
    have e4 : l + (2 * h - l) = 2 * h := by somega
    rw [e4] at hz0s
    rw [hlo, hz0s]
    exact add_two_parts _ _ _ _ _ _ _ _ _ v1 v2
  -- the operands and `M` in `w2`
  have hA0 := hagree a h (by somega)
  have hA1 := hagree (a + h) (n - h) (by somega)
  have hB0 := hagree b h (by somega)
  have hB1 := hagree (b + h) (m - h) (by somega)
  have hMw := hagree (s + 2 * h + 1) (2 * h) (by somega)
  generalize hxA0 : natOfWindow w a h = A0 at hz0 hM hA0
  generalize hxA1 : natOfWindow w (a + h) (n - h) = A1 at hz2 hM hA1
  generalize hxB0 : natOfWindow w b h = B0 at hz0 hM hB0
  generalize hxB1 : natOfWindow w (b + h) (m - h) = B1 at hz2 hM hB1
  -- the middle term and its bound
  have hid := kara_ident A0 A1 B0 B1
  have hA0l : A0 < (2 ^ 64) ^ h := by rw [← hxA0]; exact natOfWindow_lt w a h
  have hA1l : A1 < (2 ^ 64) ^ (n - h) := by rw [← hxA1]; exact natOfWindow_lt w (a + h) (n - h)
  have hB0l : B0 < (2 ^ 64) ^ h := by rw [← hxB0]; exact natOfWindow_lt w b h
  have hB1l : B1 < (2 ^ 64) ^ (m - h) := by rw [← hxB1]; exact natOfWindow_lt w (b + h) (m - h)
  have hZ1 : A0 * B1 + A1 * B0 < (2 ^ 64) ^ (n + 1) := by
    have p1 := mul_lt_pow A0 B1 h (m - h) hA0l hB1l
    have p2 := mul_lt_pow A1 B0 (n - h) h hA1l hB0l
    have e5 : h + (m - h) = m := by somega
    have e6 : n - h + h = n := by somega
    rw [e5] at p1
    rw [e6] at p2
    have p3 : (2 ^ 64) ^ m ≤ (2 ^ 64) ^ n := Nat.pow_le_pow_right (Nat.two_pow_pos 64) hnm
    have p4 : (2 ^ 64) ^ (n + 1) = (2 ^ 64) ^ n * 2 ^ 64 := Nat.pow_succ (2 ^ 64) n
    somega
  -- `t ∓ M`
  have h3 : ∀ sg : Bool, (sg = true ↔ (A0 < A1 ↔ B0 < B1)) →
      (if sg = true then subInW w2 s (s + 2 * h + 1) (s + 4 * h + 1) (s + 2 * h + 1) 0
        else addInW w2 s (s + 2 * h + 1) (s + 4 * h + 1) (s + 2 * h + 1) 0).size = w2.size ∧
      (∀ j, j < s ∨ s + (2 * h + 1) ≤ j →
        limbAt (if sg = true then subInW w2 s (s + 2 * h + 1) (s + 4 * h + 1) (s + 2 * h + 1) 0
          else addInW w2 s (s + 2 * h + 1) (s + 4 * h + 1) (s + 2 * h + 1) 0) j = limbAt w2 j) ∧
      natOfWindow (if sg = true then subInW w2 s (s + 2 * h + 1) (s + 4 * h + 1) (s + 2 * h + 1) 0
          else addInW w2 s (s + 2 * h + 1) (s + 4 * h + 1) (s + 2 * h + 1) 0) s (2 * h + 1) =
        A0 * B1 + A1 * B0 := by
    intro sg hsg
    have hZ1' : A0 * B1 + A1 * B0 < (2 ^ 64) ^ (2 * h + 1) :=
      Nat.lt_of_lt_of_le hZ1 (Nat.pow_le_pow_right (Nat.two_pow_pos 64) (by somega))
    cases sg with
    | true =>
      rw [ite_eq_left rfl]
      have hk := hid.1 (hsg.mp rfl)
      obtain ⟨s3, f3, _⟩ := subInW_spec (2 * h) w2 s (s + 2 * h + 1) (s + 4 * h + 1) (s + 2 * h + 1)
        (2 * h + 1) 0 (by somega) (by somega) (by somega) (by decide) (by rw [s2]; somega)
        (by rw [s2]; somega) (by somega)
      have v3 := natOfWindow_subInW (2 * h) w2 s (s + 2 * h + 1) (s + 4 * h + 1) (s + 2 * h + 1)
        (2 * h + 1) 0 (by somega) (by somega) (by somega) (by decide) (by rw [s2]; somega)
        (by rw [s2]; somega) (by somega)
        (by rw [hMw, hM, hT, hz0, hz2, UInt64.toNat_zero, Nat.add_zero]; somega)
      refine ⟨s3, f3, ?_⟩
      rw [v3, hMw, hM, hT, hz0, hz2, UInt64.toNat_zero, Nat.sub_zero]
      somega
    | false =>
      rw [ite_eq_right (by decide)]
      have hdiff : ¬ (A0 < A1 ↔ B0 < B1) := fun h' => absurd (hsg.mpr h') (by decide)
      have hk := hid.2 hdiff
      obtain ⟨s3, f3, _⟩ := addInW_spec (2 * h) w2 s (s + 2 * h + 1) (s + 4 * h + 1) (s + 2 * h + 1)
        (2 * h + 1) 0 (by somega) (by somega) (by somega) (by decide) (by rw [s2]; somega)
        (by rw [s2]; somega) (by somega)
      have v3 := natOfWindow_addInW (2 * h) w2 s (s + 2 * h + 1) (s + 4 * h + 1) (s + 2 * h + 1)
        (2 * h + 1) 0 (by somega) (by somega) (by somega) (by decide) (by rw [s2]; somega)
        (by rw [s2]; somega) (by somega)
        (by rw [hMw, hM, hT, hz0, hz2, UInt64.toNat_zero, Nat.add_zero]; somega)
      refine ⟨s3, f3, ?_⟩
      rw [v3, hMw, hM, hT, hz0, hz2, UInt64.toNat_zero, Nat.add_zero]
      somega
  clear hid hA0l hA1l hB0l hB1l hT hM hMw
  -- the sign test reads the operands of `w2`
  have hl1 := ltUnW_iff w2 a h (a + h) (n - h) (by somega) (by rw [s2]; somega)
    (by rw [s2]; somega)
  have hl2 := ltUnW_iff w2 b h (b + h) (m - h) (by somega) (by rw [s2]; somega)
    (by rw [s2]; somega)
  rw [hA0, hA1] at hl1
  rw [hB0, hB1] at hl2
  clear hA0 hA1 hB0 hB1
  have hsg : ((ltUnW w2 a h (a + h) (n - h) == ltUnW w2 b h (b + h) (m - h)) = true ↔
      (A0 < A1 ↔ B0 < B1)) := by
    rw [beq_iff_eq, ← hl1, ← hl2]
    constructor
    · intro he; rw [he]
    · intro he
      cases hx : ltUnW w2 a h (a + h) (n - h) <;> cases hy : ltUnW w2 b h (b + h) (m - h) <;>
        simp_all
  obtain ⟨s3, f3, v3⟩ := h3 _ hsg
  clear h3 hsg hl1 hl2
  generalize (if (ltUnW w2 a h (a + h) (n - h) == ltUnW w2 b h (b + h) (m - h)) = true then
      subInW w2 s (s + 2 * h + 1) (s + 4 * h + 1) (s + 2 * h + 1) 0
    else addInW w2 s (s + 2 * h + 1) (s + 4 * h + 1) (s + 2 * h + 1) 0) = w3 at s3 f3 v3 ⊢
  rw [s2] at s3
  -- the destination holds `z₀ + B^{2h} z₂`, so it plus `B^h Z₁` is `a b`
  have hdst : natOfWindow w3 d (n + m) = natOfWindow w d (n + m) :=
    natOfWindow_eq_of_agree (fun j _ _ => by rw [f3 j (by somega), hf12 j (by somega)])
  have hAsplit := natOfWindow_add w a h (n - h)
  have hBsplit := natOfWindow_add w b h (m - h)
  have e7 : h + (n - h) = n := by somega
  have e8 : h + (m - h) = m := by somega
  rw [e7, hxA0, hxA1] at hAsplit
  rw [e8, hxB0, hxB1] at hBsplit
  have hdsplit := natOfWindow_add w d (2 * h) l
  have e9 : 2 * h + l = n + m := by somega
  rw [e9, hz0, hz2] at hdsplit
  have hP2 : (2 ^ 64) ^ (2 * h) = (2 ^ 64) ^ h * (2 ^ 64) ^ h := by
    rw [← Nat.pow_add]; congr 1; somega
  have hlow : natOfWindow w3 d (n + m) + (2 ^ 64) ^ h * (A0 * B1 + A1 * B0) =
      natOfWindow w a n * natOfWindow w b m := by
    rw [hdst, hdsplit, hAsplit, hBsplit, kara_expand, hP2, Nat.mul_assoc]
    somega
  have hAB : natOfWindow w a n * natOfWindow w b m < (2 ^ 64) ^ (n + m) :=
    mul_lt_pow _ _ n m (natOfWindow_lt w a n) (natOfWindow_lt w b m)
  obtain ⟨s4, f4, v4⟩ := kara_tail w3 d n m s h (A0 * B1 + A1 * B0)
    (natOfWindow w a n * natOfWindow w b m) hm hn2 hd (by rw [s3]; somega) v3 hZ1 hlow hAB
  refine ⟨by rw [s4, s3], ?_, v4⟩
  intro j hj1 hj2
  rw [f4 j (by somega), f3 j (by somega), hf12 j (by somega)]

/-! ## The unbalanced split -/

/-- **`blockCombine` finishes an unbalanced split**: with `X = a_hi b` in `w[d + m, n)` and
`Y = a_lo b` in `w[s, 2m)`, it leaves `Y + B^m X` in `w[d, n + m)`, writing only there. -/
theorem blockCombine_spec (w : Array UInt64) (d n m s : Nat) (hmn : m ≤ n) (hd : d + (n + m) ≤ s)
    (hs : s + 2 * m ≤ w.size) (hAB : natOfWindow w s (2 * m) + (2 ^ 64) ^ m * natOfWindow w (d + m) n <
      (2 ^ 64) ^ (n + m)) :
    (blockCombine w d n m s).size = w.size ∧
    (∀ j, j < d ∨ d + (n + m) ≤ j → limbAt (blockCombine w d n m s) j = limbAt w j) ∧
    natOfWindow (blockCombine w d n m s) d (n + m) =
      natOfWindow w s (2 * m) + (2 ^ 64) ^ m * natOfWindow w (d + m) n := by
  unfold blockCombine
  obtain ⟨s1, f1, v1⟩ := copyW_spec m w d s (s + m) rfl (by somega) (by somega) (by somega)
  generalize copyW w d s (s + m) = w1 at s1 f1 v1 ⊢
  have hX : natOfWindow w1 (d + m) n = natOfWindow w (d + m) n :=
    natOfWindow_eq_of_agree (fun j _ _ => f1 j (by somega))
  have hhi : natOfWindow w1 (s + m) m = natOfWindow w (s + m) m :=
    natOfWindow_eq_of_agree (fun j _ _ => f1 j (by somega))
  have hY := natOfWindow_add w s m m
  have e1 : m + m = 2 * m := by somega
  rw [e1] at hY
  have hpow : (2 ^ 64) ^ (n + m) = (2 ^ 64) ^ m * (2 ^ 64) ^ n := by
    rw [← Nat.pow_add]; congr 1; somega
  have hfit : natOfWindow w1 (d + m) n + natOfWindow w1 (s + m) m + (0 : UInt64).toNat <
      (2 ^ 64) ^ n := by
    rw [hX, hhi, UInt64.toNat_zero, Nat.add_zero]
    apply Nat.lt_of_mul_lt_mul_left (a := (2 ^ 64) ^ m)
    rw [← hpow, Nat.mul_add]
    rw [hY] at hAB
    somega
  obtain ⟨s2, f2, _⟩ := addInW_spec m w1 (d + m) (s + m) (s + 2 * m) (d + n + m) n 0 (by somega)
    (by somega) hmn (by decide) (by rw [s1]; somega) (by rw [s1]; somega) (by somega)
  have v2 := natOfWindow_addInW m w1 (d + m) (s + m) (s + 2 * m) (d + n + m) n 0 (by somega)
    (by somega) hmn (by decide) (by rw [s1]; somega) (by rw [s1]; somega) (by somega) hfit
  generalize hr : addInW w1 (d + m) (s + m) (s + 2 * m) (d + n + m) 0 = r at s2 f2 v2 ⊢
  refine ⟨by rw [s2, s1], ?_, ?_⟩
  · intro j hj
    rw [f2 j (by somega), f1 j (by somega)]
  · have hsr := natOfWindow_add r d m n
    have hlo : natOfWindow r d m = natOfWindow w1 d m :=
      natOfWindow_eq_of_agree (fun j _ _ => f2 j (by somega))
    rw [Nat.add_comm n m, hsr, hlo, v1, v2, hX, hhi, UInt64.toNat_zero, Nat.add_zero, hY,
      Nat.mul_add]
    somega

/-! ## The product -/

/-- **Karatsuba multiplies**, for every threshold: under `MulPre`, `mulKW thr w d a b n m s`
satisfies `MulPost` (the product in `w'[d, n + m)`, the size kept, no limb below `s` changed outside
the destination). -/
theorem mulKW_post (thr : Nat) : ∀ (K : Nat) (w : Array UInt64) (d a b n m s : Nat), n + m < K →
    MulPre w d a b n m s → MulPost w (mulKW thr w d a b n m s) d a b n m s := by
  intro K
  induction K with
  | zero => intro w d a b n m s hK; exact absurd hK (Nat.not_lt_zero _)
  | succ K ih =>
    intro w d a b n m s hK hp
    have hp0 := hp
    obtain ⟨hm0, hd, ha, hb, hs, hda, hdb⟩ := hp0
    rw [mulKW]
    by_cases c1 : n < m ∨ m < 2 ∨ m < thr
    · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; somega)]
      exact mulBaseW_post w d a b n m s hp
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; somega)]
    have hnm : m ≤ n := by somega
    have hm2 : 2 ≤ m := by somega
    by_cases c2 : (n + 1) / 2 < m
    · rw [ite_eq_left c2]
      by_cases c3 : s + 4 * ((n + 1) / 2) + 1 ≤ w.size
      · rw [ite_eq_left c3]
        dsimp only
        generalize hh : (n + 1) / 2 = h at c2 c3 ⊢
        have hh1 : 1 ≤ h := by somega
        have hn2 : n ≤ 2 * h := by somega
        have hhn : h ≤ n := by somega
        -- `z₀`
        obtain ⟨s1, f1, v1⟩ := ih w d a b h h s (by somega)
          ⟨by somega, by somega, by somega, by somega, hs, by somega, by somega⟩
        generalize mulKW thr w d a b h h s = w1 at s1 f1 v1 ⊢
        -- `z₂`
        obtain ⟨s2, f2, v2⟩ := ih w1 (d + 2 * h) (a + h) (b + h) (n - h) (m - h) s (by somega)
          ⟨by somega, by somega, by somega, by somega, by rw [s1]; exact hs, by somega, by somega⟩
        generalize mulKW thr w1 (d + 2 * h) (a + h) (b + h) (n - h) (m - h) s = w2
          at s2 f2 v2 ⊢
        -- the differences
        obtain ⟨s3, f3, v3a, v3b⟩ := karaDiffs_spec w2 a b h (n - h) (m - h) s (by somega) (by somega)
          (by somega) (by somega) (by rw [s2, s1]; somega)
        generalize karaDiffs w2 a b h (n - h) (m - h) s = w3 at s3 f3 v3a v3b ⊢
        -- `M`
        obtain ⟨s4, f4, v4⟩ := ih w3 (s + 2 * h + 1) s (s + h) h h (s + 4 * h + 1) (by somega)
          ⟨by somega, by somega, by somega, by somega, by rw [s3, s2, s1]; somega, by somega, by somega⟩
        generalize mulKW thr w3 (s + 2 * h + 1) s (s + h) h h (s + 4 * h + 1) = w4
          at s4 f4 v4 ⊢
        -- frames: below `s` and outside the destination, nothing changed
        have hfr : ∀ j, j < s → (j < d ∨ d + (n + m) ≤ j) → limbAt w4 j = limbAt w j := by
          intro j hj1 hj2
          rw [f4 j (by somega) (by somega), f3 j (by somega), f2 j hj1 (by somega), f1 j hj1 (by somega)]
        have hop : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
            natOfWindow w4 off len = natOfWindow w off len := fun off len h1 h2 =>
          natOfWindow_eq_of_agree (fun j _ _ => hfr j (by somega) (by somega))
        have hw1w : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
            natOfWindow w1 off len = natOfWindow w off len := fun off len h1 h2 =>
          natOfWindow_eq_of_agree (fun j _ _ => f1 j (by somega) (by somega))
        have hw2w : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
            natOfWindow w2 off len = natOfWindow w off len := fun off len h1 h2 =>
          natOfWindow_eq_of_agree (fun j _ _ => by
            rw [f2 j (by somega) (by somega), f1 j (by somega) (by somega)])
        have hz0 : natOfWindow w4 d (2 * h) = natOfWindow w4 a h * natOfWindow w4 b h := by
          have e1 : natOfWindow w4 d (2 * h) = natOfWindow w1 d (2 * h) :=
            natOfWindow_eq_of_agree (fun j _ _ => by
              rw [f4 j (by somega) (by somega), f3 j (by somega), f2 j (by somega) (by somega)])
          have e2 : h + h = 2 * h := by somega
          rw [e1, ← e2, v1, hop a h (by somega) (by somega), hop b h (by somega) (by somega)]
        have hz2 : natOfWindow w4 (d + 2 * h) (n - h + (m - h)) =
            natOfWindow w4 (a + h) (n - h) * natOfWindow w4 (b + h) (m - h) := by
          have e1 : natOfWindow w4 (d + 2 * h) (n - h + (m - h)) =
              natOfWindow w2 (d + 2 * h) (n - h + (m - h)) :=
            natOfWindow_eq_of_agree (fun j _ _ => by
              rw [f4 j (by somega) (by somega), f3 j (by somega)])
          rw [e1, v2, hw1w (a + h) (n - h) (by somega) (by somega),
            hw1w (b + h) (m - h) (by somega) (by somega), hop (a + h) (n - h) (by somega) (by somega),
            hop (b + h) (m - h) (by somega) (by somega)]
        have hM : natOfWindow w4 (s + 2 * h + 1) (2 * h) =
            adiff (natOfWindow w4 a h) (natOfWindow w4 (a + h) (n - h)) *
              adiff (natOfWindow w4 b h) (natOfWindow w4 (b + h) (m - h)) := by
          have e2 : h + h = 2 * h := by somega
          rw [e2] at v4
          rw [v4, v3a, v3b, hw2w a h (by somega) (by somega),
            hw2w (a + h) (n - h) (by somega) (by somega), hw2w b h (by somega) (by somega),
            hw2w (b + h) (m - h) (by somega) (by somega), hop a h (by somega) (by somega),
            hop (a + h) (n - h) (by somega) (by somega), hop b h (by somega) (by somega),
            hop (b + h) (m - h) (by somega) (by somega)]
        obtain ⟨s5, f5, v5⟩ := karaCombine_spec w4 d a b n m s h hh hnm c2 hd (by somega) (by somega)
          (by rw [s4, s3, s2, s1]; exact c3) hz0 hz2 hM
        refine ⟨by rw [s5, s4, s3, s2, s1], ?_, ?_⟩
        · intro j hj1 hj2
          rw [f5 j hj1 hj2, hfr j hj1 hj2]
        · rw [v5, hop a n (by somega) (by somega), hop b m (by somega) (by somega)]
      · rw [ite_eq_right c3]
        exact mulBaseW_post w d a b n m s hp
    · rw [ite_eq_right c2]
      by_cases c3 : s + 2 * m ≤ w.size
      · rw [ite_eq_left c3]
        dsimp only
        have hmn : m < n := by somega
        -- `a_hi b` into `w[d + m, n)`
        have h1 : MulPost w (if m ≤ n - m then mulKW thr w (d + m) (a + m) b (n - m) m s
            else mulKW thr w (d + m) b (a + m) m (n - m) s) (d + m) (a + m) b (n - m) m s := by
          by_cases c4 : m ≤ n - m
          · rw [ite_eq_left c4]
            exact ih w (d + m) (a + m) b (n - m) m s (by somega)
              ⟨by somega, by somega, by somega, by somega, hs, by somega, by somega⟩
          · rw [ite_eq_right c4]
            obtain ⟨t1, t2, t3⟩ := ih w (d + m) b (a + m) m (n - m) s (by somega)
              ⟨by somega, by somega, by somega, by somega, hs, by somega, by somega⟩
            refine ⟨t1, fun j hj1 hj2 => t2 j hj1 (by somega), ?_⟩
            rw [Nat.add_comm (n - m) m, t3, Nat.mul_comm]
        obtain ⟨s1, f1, v1⟩ := h1
        generalize (if m ≤ n - m then mulKW thr w (d + m) (a + m) b (n - m) m s
            else mulKW thr w (d + m) b (a + m) m (n - m) s) = w1 at s1 f1 v1 ⊢
        -- `a_lo b` into `w[s, 2m)`
        obtain ⟨s2, f2, v2⟩ := ih w1 s a b m m (s + 2 * m) (by somega)
          ⟨by somega, by somega, by somega, by somega, by rw [s1]; somega, by somega, by somega⟩
        generalize mulKW thr w1 s a b m m (s + 2 * m) = w2 at s2 f2 v2 ⊢
        have hw1w : ∀ (off len : Nat), off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
            natOfWindow w1 off len = natOfWindow w off len := fun off len h1 h2 =>
          natOfWindow_eq_of_agree (fun j _ _ => f1 j (by somega) (by somega))
        have hX : natOfWindow w2 (d + m) n = natOfWindow w (a + m) (n - m) * natOfWindow w b m := by
          have e1 : natOfWindow w2 (d + m) n = natOfWindow w1 (d + m) n :=
            natOfWindow_eq_of_agree (fun j _ _ => f2 j (by somega) (by somega))
          have e2 : n - m + m = n := by somega
          rw [e2] at v1
          rw [e1, v1]
        have hY : natOfWindow w2 s (2 * m) = natOfWindow w a m * natOfWindow w b m := by
          have e2 : m + m = 2 * m := by somega
          rw [← e2, v2, hw1w a m (by somega) (by somega), hw1w b m (by somega) (by somega)]
        have hAsplit := natOfWindow_add w a m (n - m)
        have e3 : m + (n - m) = n := by somega
        rw [e3] at hAsplit
        have hAB : natOfWindow w a n * natOfWindow w b m < (2 ^ 64) ^ (n + m) :=
          mul_lt_pow _ _ n m (natOfWindow_lt w a n) (natOfWindow_lt w b m)
        have hval : natOfWindow w2 s (2 * m) + (2 ^ 64) ^ m * natOfWindow w2 (d + m) n =
            natOfWindow w a n * natOfWindow w b m := by
          rw [hX, hY, hAsplit, Nat.add_mul, Nat.mul_assoc]
        obtain ⟨s3, f3, v3⟩ := blockCombine_spec w2 d n m s (by somega) hd
          (by rw [s2, s1]; somega) (by rw [hval]; exact hAB)
        refine ⟨by rw [s3, s2, s1], ?_, ?_⟩
        · intro j hj1 hj2
          rw [f3 j hj2, f2 j (by somega) (by somega), f1 j hj1 (by somega)]
        · rw [v3, hval]
      · rw [ite_eq_right c3]
        exact mulBaseW_post w d a b n m s hp

/-- **Karatsuba multiplies** (`mulKW_post` at the measure of its arguments). -/
theorem mulKW_spec (thr : Nat) (w : Array UInt64) (d a b n m s : Nat) (hp : MulPre w d a b n m s) :
    MulPost w (mulKW thr w d a b n m s) d a b n m s :=
  mulKW_post thr (n + m + 1) w d a b n m s (Nat.lt_succ_self _) hp

end IxMP.Mpn

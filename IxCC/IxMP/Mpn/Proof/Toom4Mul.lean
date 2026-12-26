import IxMP.Mpn.Proof.Toom4Eval
import IxMP.Mpn.Proof.Toom4Finish
import IxMP.Mpn.Proof.Toom3

/-!
# Toom-4 multiplication specification (`IxMP.Mpn.Proof.Toom4Mul`)

Proves `mulT4WFuel_post` and `mulT4W_spec`: for all thresholds `t2, t3, t4`,
`mulT4W t2 t3 t4 w d a b n m s` satisfies `MulPost` under `MulPre`.
Does NOT import `IxMP.Mpn.Proof.Sqr`, so it builds in parallel with `Toom4Sqr`.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

set_option hygiene false in
local macro "t4omega" : tactic =>
  `(tactic| first
    | rfl
    | assumption
    | exact Nat.le_refl _
    | exact Nat.zero_le _
    | omega -splitDisjunctions -splitNatSub -splitNatAbs -splitMinMax
    | omega -splitDisjunctions
    | omega)

set_option maxHeartbeats 2500000 in
/-- **A Toom-4 multiplication node computes the product.** -/
private theorem toom4Node_post
    (step : Array UInt64 → Nat → Nat → Nat → Nat → Nat → Nat → Array UInt64)
    (w : Array UInt64) (d a b n m s k : Nat)
    (hsub : ∀ (w : Array UInt64) (d a b n' m' s : Nat),
      MulPre w d a b n' m' s → MulPost w (step w d a b n' m' s) d a b n' m' s)
    (hp : MulPre w d a b n m s) (hnm : m ≤ n) (hk : (n + 3) / 4 = k) (ck : 3 * k < m)
    (cs : s + 20 * k + 24 ≤ w.size) :
    let K := k + 1
    let p := 2 * K
    let fA1 := s + 10 * K
    let fA2 := fA1 + 1
    let fB1 := fA1 + 2
    let fB2 := fA1 + 3
    let r := s + 10 * K + 4
    let subS := r + 5 * p
    let w1 := step w d a b k k s
    let w2 := step w1 (d + 6 * k) (a + 3 * k) (b + 3 * k) (n - 3 * k) (m - 3 * k) s
    let w3 := toom4Eval w2 a k (n - 3 * k) s (s + 2 * K) (s + 4 * K) (s + 6 * K) (s + 8 * K)
      r (r + K + 1) (r + 2 * K + 2) fA1 fA2
    let w4 := toom4Eval w3 b k (m - 3 * k) (s + K) (s + 3 * K) (s + 5 * K) (s + 7 * K) (s + 9 * K)
      r (r + K + 1) (r + 2 * K + 2) fB1 fB2
    let w5 := step w4 r s (s + K) K K subS
    let w6 := step w5 (r + p) (s + 2 * K) (s + 3 * K) K K subS
    let w7 := step w6 (r + 2 * p) (s + 4 * K) (s + 5 * K) K K subS
    let w8 := step w7 (r + 3 * p) (s + 6 * K) (s + 7 * K) K K subS
    let w9 := step w8 (r + 4 * p) (s + 8 * K) (s + 9 * K) K K subS
    let same1 := (getFlagW w9 fA1).toNat == (getFlagW w9 fB1).toNat
    let same2 := (getFlagW w9 fA2).toNat == (getFlagW w9 fB2).toNat
    MulPost w (toom4Combine (toom4Interp w9 d k (n - 3 * k + (m - 3 * k)) r s (s + p + 1) same1 same2)
      d n m k r) d a b n m s := by
  dsimp only
  obtain ⟨hm0, hd, ha, hb, hs, hda, hdb⟩ := hp
  have hk1 : 1 ≤ k := by t4omega
  have hn4 : n ≤ 4 * k := by t4omega
  generalize hK : k + 1 = K at *
  generalize hp' : 2 * K = p at *
  generalize hfA1 : s + 10 * K = fA1 at *
  generalize hfA2 : fA1 + 1 = fA2 at *
  generalize hfB1 : fA1 + 2 = fB1 at *
  generalize hfB2 : fA1 + 3 = fB2 at *
  generalize hr : fA1 + 4 = r at *
  generalize hsubS : r + 5 * p = subS at *
  have hpos : 0 < (2 ^ 64) ^ k := Nat.pow_pos (Nat.two_pow_pos 64)
  have hlk : (2 ^ 64) ^ (n - 3 * k) ≤ (2 ^ 64) ^ k := Nat.pow_le_pow_right (Nat.two_pow_pos 64) (by t4omega)
  have hlb : (2 ^ 64) ^ (m - 3 * k) ≤ (2 ^ 64) ^ k := Nat.pow_le_pow_right (Nat.two_pow_pos 64) (by t4omega)
  have hA0 := natOfWindow_lt w a k
  have hA1 := natOfWindow_lt w (a + k) k
  have hA2 := natOfWindow_lt w (a + 2 * k) k
  have hA3 := Nat.lt_of_lt_of_le (natOfWindow_lt w (a + 3 * k) (n - 3 * k)) hlk
  have hB0 := natOfWindow_lt w b k
  have hB1 := natOfWindow_lt w (b + k) k
  have hB2 := natOfWindow_lt w (b + 2 * k) k
  have hB3 := Nat.lt_of_lt_of_le (natOfWindow_lt w (b + 3 * k) (m - 3 * k)) hlb
  have hAval := natOfWindow_four w a k (n - 3 * k)
  rw [show 3 * k + (n - 3 * k) = n by t4omega] at hAval
  have hBval := natOfWindow_four w b k (m - 3 * k)
  rw [show 3 * k + (m - 3 * k) = m by t4omega] at hBval
  clear hlk hlb
  generalize hxA0 : natOfWindow w a k = A0 at hA0 hAval
  generalize hxA1 : natOfWindow w (a + k) k = A1 at hA1 hAval
  generalize hxA2 : natOfWindow w (a + 2 * k) k = A2 at hA2 hAval
  generalize hxA3 : natOfWindow w (a + 3 * k) (n - 3 * k) = A3 at hA3 hAval
  generalize hxB0 : natOfWindow w b k = B0 at hB0 hBval
  generalize hxB1 : natOfWindow w (b + k) k = B1 at hB1 hBval
  generalize hxB2 : natOfWindow w (b + 2 * k) k = B2 at hB2 hBval
  generalize hxB3 : natOfWindow w (b + 3 * k) (m - 3 * k) = B3 at hB3 hBval
  -- c0, c6
  obtain ⟨s1, f1, v1⟩ := hsub w d a b k k s
    ⟨by t4omega, by t4omega, by t4omega, by t4omega, hs, by t4omega, by t4omega⟩
  generalize step w d a b k k s = w1 at s1 f1 v1 ⊢
  rw [hxA0, hxB0] at v1
  obtain ⟨s2, f2, v2⟩ := hsub w1 (d + 6 * k) (a + 3 * k) (b + 3 * k) (n - 3 * k) (m - 3 * k) s
    ⟨by t4omega, by t4omega, by t4omega, by t4omega, by rw [s1]; exact hs, by t4omega, by t4omega⟩
  generalize step w1 (d + 6 * k) (a + 3 * k) (b + 3 * k) (n - 3 * k) (m - 3 * k) s = w2 at s2 f2 v2 ⊢
  rw [s1] at s2
  have hop1 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
      natOfWindow w1 off len = natOfWindow w off len := fun off len h1 h2 =>
    natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega) (by t4omega))
  rw [hop1 _ _ (by t4omega) (by t4omega), hop1 _ _ (by t4omega) (by t4omega), hxA3, hxB3] at v2
  have hc0w2 : natOfWindow w2 d (2 * k) = A0 * B0 := by
    rw [← v1, show k + k = 2 * k by t4omega]
    exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by t4omega) (by t4omega))
  have hf12 : ∀ j, j < s → (j < d ∨ d + (n + m) ≤ j) → limbAt w2 j = limbAt w j := fun j hj1 hj2 => by
    rw [f2 j hj1 (by t4omega), f1 j hj1 (by t4omega)]
  have hop2 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
      natOfWindow w2 off len = natOfWindow w off len := fun off len h1 h2 =>
    natOfWindow_eq_of_agree (fun j _ _ => hf12 j (by t4omega) (by t4omega))
  clear s1 f1 v1 f2 hop1
  -- Evaluate a and b
  obtain ⟨s3, f3, ea1, ea2, efa1, ea3, ea4, efa2, eah⟩ :=
    toom4Eval_spec_ordered w2 a k (n - 3 * k) s (s + p) (s + 4 * K) (s + 6 * K) (s + 8 * K)
      r (r + K + 1) (r + p + 2) fA1 fA2
      (by t4omega) hk1
      ⟨by t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega⟩
      ⟨by t4omega, by t4omega, by rw [s2]; t4omega⟩
      ⟨by t4omega, by rw [s2]; t4omega, Or.inl (by t4omega)⟩
      ⟨by t4omega, by rw [s2]; t4omega, Or.inl (by t4omega)⟩
      (by t4omega)
  generalize toom4Eval w2 a k (n - 3 * k) s (s + p) (s + 4 * K) (s + 6 * K) (s + 8 * K)
    r (r + K + 1) (r + p + 2) fA1 fA2 = w3 at s3 f3 ea1 ea2 efa1 ea3 ea4 efa2 eah ⊢
  rw [s2] at s3
  rw [hop2 a k (by t4omega) (by t4omega), hop2 (a + k) k (by t4omega) (by t4omega),
      hop2 (a + 2 * k) k (by t4omega) (by t4omega), hop2 (a + 3 * k) (n - 3 * k) (by t4omega) (by t4omega),
      hxA0, hxA1, hxA2, hxA3] at ea1 ea2 efa1 ea3 ea4 efa2 eah
  have hop3 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + (n + m) ≤ off) →
      natOfWindow w3 off len = natOfWindow w off len := fun off len h1 h2 => by
    rw [← hop2 off len h1 h2]
    exact natOfWindow_eq_of_agree (fun j _ _ => f3 j (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega))
  obtain ⟨s4, f4, eb1, eb2, efb1, eb3, eb4, efb2, ebh⟩ :=
    toom4Eval_spec_ordered w3 b k (m - 3 * k) (s + K) (s + 3 * K) (s + 5 * K) (s + 7 * K) (s + 9 * K)
      r (r + K + 1) (r + p + 2) fB1 fB2
      (by t4omega) hk1
      ⟨by t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega⟩
      ⟨by t4omega, by t4omega, by rw [s3]; t4omega⟩
      ⟨by t4omega, by rw [s3]; t4omega, Or.inl (by t4omega)⟩
      ⟨by t4omega, by rw [s3]; t4omega, Or.inl (by t4omega)⟩
      (by t4omega)
  generalize toom4Eval w3 b k (m - 3 * k) (s + K) (s + 3 * K) (s + 5 * K) (s + 7 * K) (s + 9 * K)
    r (r + K + 1) (r + p + 2) fB1 fB2 = w4 at s4 f4 eb1 eb2 efb1 eb3 eb4 efb2 ebh ⊢
  rw [s3] at s4
  rw [hop3 b k (by t4omega) (by t4omega), hop3 (b + k) k (by t4omega) (by t4omega),
      hop3 (b + 2 * k) k (by t4omega) (by t4omega), hop3 (b + 3 * k) (m - 3 * k) (by t4omega) (by t4omega),
      hxB0, hxB1, hxB2, hxB3] at eb1 eb2 efb1 eb3 eb4 efb2 ebh
  have keepA : ∀ off, (off = s ∨ off = s + p ∨ off = s + 4 * K ∨ off = s + 6 * K ∨ off = s + 8 * K) →
      natOfWindow w4 off K = natOfWindow w3 off K := fun off h =>
    natOfWindow_eq_of_agree (fun j _ _ => f4 j (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega))
  rw [hK] at ea1 ea2 ea3 ea4 eah eb1 eb2 eb3 eb4 ebh
  rw [← keepA s (by t4omega)] at ea1
  rw [← keepA (s + p) (by t4omega)] at ea2
  rw [← keepA (s + 4 * K) (by t4omega)] at ea3
  rw [← keepA (s + 6 * K) (by t4omega)] at ea4
  rw [← keepA (s + 8 * K) (by t4omega)] at eah
  have hkeep24 : ∀ j, j < s → limbAt w4 j = limbAt w2 j := fun j hj => by
    rw [f4 j (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega),
        f3 j (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega)]
  have efa1_4 : limbAt w4 fA1 = if A0 + A2 < A1 + A3 then 1 else 0 := by
    rw [f4 fA1 (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega), efa1]
  have efa2_4 : limbAt w4 fA2 = if A0 + 4 * A2 < 2 * A1 + 8 * A3 then 1 else 0 := by
    rw [f4 fA2 (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega), efa2]
  clear s2 s3 f3 f4 hop2 hop3 keepA efa1 efa2
  -- Five recursive products
  obtain ⟨s5, f5, v5⟩ := hsub w4 r s (s + K) K K subS
    ⟨by t4omega, by t4omega, by t4omega, by t4omega, by rw [s4]; t4omega, by t4omega, by t4omega⟩
  generalize step w4 r s (s + K) K K subS = w5 at s5 f5 v5 ⊢
  rw [s4] at s5; rw [ea1, eb1, show K + K = p by t4omega] at v5
  have k5 : ∀ off len, off + len ≤ r → natOfWindow w5 off len = natOfWindow w4 off len :=
    fun off len h => natOfWindow_eq_of_agree (fun j _ _ => f5 j (by t4omega) (by t4omega))
  obtain ⟨s6, f6, v6⟩ := hsub w5 (r + p) (s + p) (s + 3 * K) K K subS
    ⟨by t4omega, by t4omega, by t4omega, by t4omega, by rw [s5]; t4omega, by t4omega, by t4omega⟩
  generalize step w5 (r + p) (s + p) (s + 3 * K) K K subS = w6 at s6 f6 v6 ⊢
  rw [s5] at s6; rw [k5 _ _ (by t4omega), k5 _ _ (by t4omega), ea2, eb2, show K + K = p by t4omega] at v6
  have k6 : ∀ off len, off + len ≤ r → natOfWindow w6 off len = natOfWindow w4 off len :=
    fun off len h => by rw [← k5 off len h]; exact natOfWindow_eq_of_agree (fun j _ _ => f6 j (by t4omega) (by t4omega))
  obtain ⟨s7, f7, v7⟩ := hsub w6 (r + 2 * p) (s + 4 * K) (s + 5 * K) K K subS
    ⟨by t4omega, by t4omega, by t4omega, by t4omega, by rw [s6]; t4omega, by t4omega, by t4omega⟩
  generalize step w6 (r + 2 * p) (s + 4 * K) (s + 5 * K) K K subS = w7 at s7 f7 v7 ⊢
  rw [s6] at s7; rw [k6 _ _ (by t4omega), k6 _ _ (by t4omega), ea3, eb3, show K + K = p by t4omega] at v7
  have k7 : ∀ off len, off + len ≤ r → natOfWindow w7 off len = natOfWindow w4 off len :=
    fun off len h => by rw [← k6 off len h]; exact natOfWindow_eq_of_agree (fun j _ _ => f7 j (by t4omega) (by t4omega))
  obtain ⟨s8, f8, v8⟩ := hsub w7 (r + 3 * p) (s + 6 * K) (s + 7 * K) K K subS
    ⟨by t4omega, by t4omega, by t4omega, by t4omega, by rw [s7]; t4omega, by t4omega, by t4omega⟩
  generalize step w7 (r + 3 * p) (s + 6 * K) (s + 7 * K) K K subS = w8 at s8 f8 v8 ⊢
  rw [s7] at s8; rw [k7 _ _ (by t4omega), k7 _ _ (by t4omega), ea4, eb4, show K + K = p by t4omega] at v8
  have k8 : ∀ off len, off + len ≤ r → natOfWindow w8 off len = natOfWindow w4 off len :=
    fun off len h => by rw [← k7 off len h]; exact natOfWindow_eq_of_agree (fun j _ _ => f8 j (by t4omega) (by t4omega))
  obtain ⟨s9, f9, v9⟩ := hsub w8 (r + 4 * p) (s + 8 * K) (s + 9 * K) K K subS
    ⟨by t4omega, by t4omega, by t4omega, by t4omega, by rw [s8]; t4omega, by t4omega, by t4omega⟩
  generalize step w8 (r + 4 * p) (s + 8 * K) (s + 9 * K) K K subS = w9 at s9 f9 v9 ⊢
  rw [s8] at s9; rw [k8 _ _ (by t4omega), k8 _ _ (by t4omega), eah, ebh, show K + K = p by t4omega] at v9
  clear s4 s5 s6 s7 s8 k5 k6 k7 k8 ea1 ea2 ea3 ea4 eah eb1 eb2 eb3 eb4 ebh
  have hkeep9 : ∀ j, j < r → limbAt w9 j = limbAt w4 j := fun j hj => by
    rw [f9 j (by t4omega) (by t4omega), f8 j (by t4omega) (by t4omega),
        f7 j (by t4omega) (by t4omega), f6 j (by t4omega) (by t4omega),
        f5 j (by t4omega) (by t4omega)]
  have hfl_eq : ∀ (x y : Prop) [Decidable x] [Decidable y],
      ((if x then (1 : UInt64) else 0).toNat == (if y then (1 : UInt64) else 0).toNat) =
      (decide x == decide y) := by
    intro x y _ _
    by_cases hx : x <;> by_cases hy : y <;> simp only [hx, hy, ite_true, ite_false, decide_true, decide_false] <;> decide
  have hsame1 : ((getFlagW w9 fA1).toNat == (getFlagW w9 fB1).toNat) =
      (decide (A0 + A2 < A1 + A3) == decide (B0 + B2 < B1 + B3)) := by
    rw [getFlagW_eq, getFlagW_eq, hkeep9 fA1 (by t4omega), hkeep9 fB1 (by t4omega), efa1_4, efb1]
    exact hfl_eq _ _
  have hsame2 : ((getFlagW w9 fA2).toNat == (getFlagW w9 fB2).toNat) =
      (decide (A0 + 4 * A2 < 2 * A1 + 8 * A3) == decide (B0 + 4 * B2 < 2 * B1 + 8 * B3)) := by
    rw [getFlagW_eq, getFlagW_eq, hkeep9 fA2 (by t4omega), hkeep9 fB2 (by t4omega), efa2_4, efb2]
    exact hfl_eq _ _
  have hc0w9 : natOfWindow w9 d (2 * k) = A0 * B0 := by
    rw [← hc0w2]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [hkeep9 j (by t4omega), hkeep24 j (by t4omega)])
  have hc6w9 : natOfWindow w9 (d + 6 * k) (n - 3 * k + (m - 3 * k)) = A3 * B3 := by
    rw [← v2]; exact natOfWindow_eq_of_agree (fun j _ _ => by rw [hkeep9 j (by t4omega), hkeep24 j (by t4omega)])
  have hp1w9 : natOfWindow w9 r p = ((A0 + A2) + (A1 + A3)) * ((B0 + B2) + (B1 + B3)) := by
    rw [← v5]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f9 j (by t4omega) (by t4omega), f8 j (by t4omega) (by t4omega),
          f7 j (by t4omega) (by t4omega), f6 j (by t4omega) (by t4omega)])
  have hm1w9 : natOfWindow w9 (r + p) p = adiff (A0 + A2) (A1 + A3) * adiff (B0 + B2) (B1 + B3) := by
    rw [← v6]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f9 j (by t4omega) (by t4omega), f8 j (by t4omega) (by t4omega),
          f7 j (by t4omega) (by t4omega)])
  have hp2w9 : natOfWindow w9 (r + 2 * p) p = ((A0 + 4 * A2) + (2 * A1 + 8 * A3)) * ((B0 + 4 * B2) + (2 * B1 + 8 * B3)) := by
    rw [← v7]; exact natOfWindow_eq_of_agree (fun j _ _ => by
      rw [f9 j (by t4omega) (by t4omega), f8 j (by t4omega) (by t4omega)])
  have hm2w9 : natOfWindow w9 (r + 3 * p) p = adiff (A0 + 4 * A2) (2 * A1 + 8 * A3) * adiff (B0 + 4 * B2) (2 * B1 + 8 * B3) := by
    rw [← v8]; exact natOfWindow_eq_of_agree (fun j _ _ => f9 j (by t4omega) (by t4omega))
  have hp2k2 : p = 2 * k + 2 := by t4omega
  have hfin := toom4Node_finish w w9 d a b n m s k r
    ((getFlagW w9 fA1).toNat == (getFlagW w9 fB1).toNat)
    ((getFlagW w9 fA2).toNat == (getFlagW w9 fB2).toNat)
    A0 A1 A2 A3 B0 B1 B2 B3 s9
    (fun j hj1 hj2 => by
      rw [hkeep9 j (by t4omega), hkeep24 j hj1, hf12 j hj1 hj2])
    hpos hk1 hnm ck hn4 hd (Or.inl (by t4omega)) (by t4omega)
    hA0 hA1 hA2 hA3 hB0 hB1 hB2 hB3 hAval hBval hc0w9 hc6w9
    (by rw [hp2k2] at hp1w9; exact hp1w9)
    (by rw [hp2k2] at hm1w9; exact hm1w9)
    hsame1
    (by rw [hp2k2] at hp2w9; exact hp2w9)
    (by rw [hp2k2] at hm2w9; exact hm2w9)
    hsame2
    (by rw [hp2k2] at v9; exact v9)
  simpa only [hp2k2] using hfin

/-- **`mulT4WFuel` satisfies `MulPost` for all thresholds and fuel.** -/
theorem mulT4WFuel_post (t2 t3 t4 : Nat) : ∀ (fuel : Nat) (w : Array UInt64) (d a b n m s : Nat),
    MulPre w d a b n m s → MulPost w (mulT4WFuel t2 t3 t4 fuel w d a b n m s) d a b n m s := by
  intro fuel
  induction fuel with
  | zero => intro w d a b n m s hp; exact mulBaseW_post w d a b n m s hp
  | succ fuel ih =>
    intro w d a b n m s hp
    have hp0 := hp
    obtain ⟨hm0, hd, ha, hb, hs, hda, hdb⟩ := hp0
    rw [mulT4WFuel]
    by_cases c1 : n < m ∨ m < 2 ∨ m < t2
    · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; t4omega)]
      exact mulBaseW_post w d a b n m s hp
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; t4omega)]
    have hnm : m ≤ n := by t4omega
    by_cases cT4 : t4 ≤ m ∧ 3 * ((n + 3) / 4) < m ∧ s + 20 * ((n + 3) / 4) + 24 ≤ w.size
    · rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; t4omega)]
      dsimp only
      obtain ⟨_, ck, cs⟩ := cT4
      exact toom4Node_post (mulT4WFuel t2 t3 t4 fuel) w d a b n m s ((n + 3) / 4) ih hp hnm rfl ck cs
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; t4omega)]
    exact mulTWFuel_post t2 t3 fuel w d a b n m s hp

/-- **Toom-4 (with Toom-3, Karatsuba, schoolbook) multiplies**, unconditionally for all thresholds. -/
theorem mulT4W_spec (t2 t3 t4 : Nat) (w : Array UInt64) (d a b n m s : Nat)
    (hp : MulPre w d a b n m s) : MulPost w (mulT4W t2 t3 t4 w d a b n m s) d a b n m s :=
  mulT4WFuel_post t2 t3 t4 (n + m) w d a b n m s hp

end IxMP.Mpn

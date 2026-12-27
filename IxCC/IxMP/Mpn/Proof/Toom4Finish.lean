import IxMP.Mpn.Proof.Toom4InterpEven
import IxMP.Mpn.Proof.Toom4InterpOdd
import IxMP.Mpn.Proof.Toom4Combine
import IxMP.Mpn.Proof.Karatsuba

/-!
# Toom-4 node interpolation + recombination finish (`IxMP.Mpn.Proof.Toom4Finish`)

Proves `toom4Node_finish`: shared by `Toom4Mul` (`toom4Node_post`) and `Toom4Sqr` (`sqrT4W_post`).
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

set_option maxHeartbeats 2000000 in
theorem toom4Node_finish (w wEnd : Array UInt64) (d a b n m s k r : Nat)
    (same1 same2 : Bool) (A0 A1 A2 A3 B0 B1 B2 B3 : Nat)
    (hsEnd : wEnd.size = w.size)
    (hfEnd : ∀ j, j < s → (j < d ∨ d + (n + m) ≤ j) → limbAt wEnd j = limbAt w j)
    (_hpos : 0 < (2 ^ 64) ^ k) (hk1 : 1 ≤ k) (hnm : m ≤ n) (ck : 3 * k < m) (hn4 : n ≤ 4 * k)
    (hd : d + (n + m) ≤ s) (hr : s + 10 * (k + 1) + 4 ≤ r ∨ (n = m ∧ r = s + 5 * (k + 1)))
    (cs : r + 5 * (2 * k + 2) ≤ w.size)
    (hA0 : A0 < (2 ^ 64) ^ k) (hA1 : A1 < (2 ^ 64) ^ k) (hA2 : A2 < (2 ^ 64) ^ k)
    (hA3 : A3 < (2 ^ 64) ^ k)
    (hB0 : B0 < (2 ^ 64) ^ k) (hB1 : B1 < (2 ^ 64) ^ k) (hB2 : B2 < (2 ^ 64) ^ k)
    (hB3 : B3 < (2 ^ 64) ^ k)
    (hAval : natOfWindow w a n = A0 + (2 ^ 64) ^ k * A1 + (2 ^ 64) ^ k * (2 ^ 64) ^ k * A2 +
      (2 ^ 64) ^ k * (2 ^ 64) ^ k * (2 ^ 64) ^ k * A3)
    (hBval : natOfWindow w b m = B0 + (2 ^ 64) ^ k * B1 + (2 ^ 64) ^ k * (2 ^ 64) ^ k * B2 +
      (2 ^ 64) ^ k * (2 ^ 64) ^ k * (2 ^ 64) ^ k * B3)
    (hc0w : natOfWindow wEnd d (2 * k) = A0 * B0)
    (hc6w : natOfWindow wEnd (d + 6 * k) (n - 3 * k + (m - 3 * k)) = A3 * B3)
    (hp1 : natOfWindow wEnd r (2 * k + 2) = ((A0 + A2) + (A1 + A3)) * ((B0 + B2) + (B1 + B3)))
    (hm1 : natOfWindow wEnd (r + (2 * k + 2)) (2 * k + 2) = adiff (A0 + A2) (A1 + A3) * adiff (B0 + B2) (B1 + B3))
    (hsame1 : same1 = (decide (A0 + A2 < A1 + A3) == decide (B0 + B2 < B1 + B3)))
    (hp2 : natOfWindow wEnd (r + 2 * (2 * k + 2)) (2 * k + 2) =
      ((A0 + 4 * A2) + (2 * A1 + 8 * A3)) * ((B0 + 4 * B2) + (2 * B1 + 8 * B3)))
    (hm2 : natOfWindow wEnd (r + 3 * (2 * k + 2)) (2 * k + 2) =
      adiff (A0 + 4 * A2) (2 * A1 + 8 * A3) * adiff (B0 + 4 * B2) (2 * B1 + 8 * B3))
    (hsame2 : same2 = (decide (A0 + 4 * A2 < 2 * A1 + 8 * A3) == decide (B0 + 4 * B2 < 2 * B1 + 8 * B3)))
    (hrh : natOfWindow wEnd (r + 4 * (2 * k + 2)) (2 * k + 2) =
      (8 * A0 + 4 * A1 + 2 * A2 + A3) * (8 * B0 + 4 * B1 + 2 * B2 + B3)) :
    MulPost w (toom4Combine (toom4Interp wEnd d k (n - 3 * k + (m - 3 * k)) r s
      (s + (2 * k + 2) + 1) same1 same2) d n m k r) d a b n m s := by
  generalize hX : (2 ^ 64) ^ k = X at _hpos hA0 hA1 hA2 hA3 hB0 hB1 hB2 hB3 hAval hBval ⊢
  generalize hp : 2 * k + 2 = p at *
  have hB : 1000 < (2 : Nat) ^ 64 := two_pow_64_gt_1000
  have hP : (2 ^ 64) ^ p = X * X * (2 ^ 64 * 2 ^ 64) := by
    rw [← hp, show 2 * k + 2 = k + k + 2 by t4omega, Nat.pow_add, Nat.pow_add, hX, Nat.pow_succ, Nat.pow_one]
  let c0 := A0 * B0
  let c1 := A0 * B1 + A1 * B0
  let c2 := A0 * B2 + A1 * B1 + A2 * B0
  let c3 := A0 * B3 + A1 * B2 + A2 * B1 + A3 * B0
  let c4 := A1 * B3 + A2 * B2 + A3 * B1
  let c5 := A2 * B3 + A3 * B2
  let c6 := A3 * B3
  have he1 := toom4_evenodd_1 A0 A1 A2 A3 B0 B1 B2 B3
  have he2 := toom4_evenodd_2 A0 A1 A2 A3 B0 B1 B2 B3
  have hs1 := toom4_eval_signed (A0 + A2) (A1 + A3) (B0 + B2) (B1 + B3)
  have hs2 := toom4_eval_signed (A0 + 4 * A2) (2 * A1 + 8 * A3) (B0 + 4 * B2) (2 * B1 + 8 * B3)
  have hp1_eq : ((A0 + A2) + (A1 + A3)) * ((B0 + B2) + (B1 + B3)) =
      c0 + c1 + c2 + c3 + c4 + c5 + c6 := by
    have h := toom4_poly_ident A0 A1 A2 A3 B0 B1 B2 B3 1
    rw [show A0 + 1 * A1 + 1 * 1 * A2 + 1 * 1 * 1 * A3 = (A0 + A2) + (A1 + A3) by t4omega,
        show B0 + 1 * B1 + 1 * 1 * B2 + 1 * 1 * 1 * B3 = (B0 + B2) + (B1 + B3) by t4omega] at h
    dsimp only [c0, c1, c2, c3, c4, c5, c6]
    simpa only [Nat.one_mul] using h
  have hp2_eq : ((A0 + 4 * A2) + (2 * A1 + 8 * A3)) * ((B0 + 4 * B2) + (2 * B1 + 8 * B3)) =
      c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6 := by
    have h := toom4_poly_ident A0 A1 A2 A3 B0 B1 B2 B3 2
    rw [show A0 + 2 * A1 + 2 * 2 * A2 + 2 * 2 * 2 * A3 = (A0 + 4 * A2) + (2 * A1 + 8 * A3) by t4omega,
        show B0 + 2 * B1 + 2 * 2 * B2 + 2 * 2 * 2 * B3 = (B0 + 4 * B2) + (2 * B1 + 8 * B3) by t4omega] at h
    dsimp only [c0, c1, c2, c3, c4, c5, c6]
    rw [h]
  have hrh_eq : (8 * A0 + 4 * A1 + 2 * A2 + A3) * (8 * B0 + 4 * B1 + 2 * B2 + B3) =
      64 * c0 + 32 * c1 + 16 * c2 + 8 * c3 + 4 * c4 + 2 * c5 + c6 :=
    toom4_half_ident A0 A1 A2 A3 B0 B1 B2 B3
  rw [hp1_eq] at hp1 hs1
  rw [hp2_eq] at hp2 hs2
  rw [hrh_eq] at hrh
  have hb1 : 256 * (c0 + c1 + c2 + c3 + c4 + c5 + c6) < (2 ^ 64) ^ p := by
    have hm := mul_lt_factor ((A0 + A2) + (A1 + A3)) ((B0 + B2) + (B1 + B3)) X 4 4
      (by t4omega) (by t4omega)
    rw [← hp1_eq, hP]; t4omega
  have hb2 : 256 * (c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6) < (2 ^ 64) ^ p := by
    have hm := mul_lt_factor ((A0 + 4 * A2) + (2 * A1 + 8 * A3)) ((B0 + 4 * B2) + (2 * B1 + 8 * B3)) X 15 15
      (by t4omega) (by t4omega)
    rw [← hp2_eq, hP]; t4omega
  unfold toom4Interp
  obtain ⟨se, fe, ie2, ie1, ie4, ie5, ierh⟩ := toom4InterpEven_spec wEnd d k (n - 3 * k + (m - 3 * k))
    r s (s + p + 1) same1 same2 c0 c1 c2 c3 c4 c5 c6
    (adiff (A0 + A2) (A1 + A3) * adiff (B0 + B2) (B1 + B3))
    (adiff (A0 + 4 * A2) (2 * A1 + 8 * A3) * adiff (B0 + 4 * B2) (2 * B1 + 8 * B3))
    (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by rw [hsEnd]; t4omega)
    hc0w hc6w
    (by rw [hp]; exact hp1) (by rw [hp]; exact hm1)
    (by rw [hsame1]; exact hs1.1.trans (congrArg (2 * ·) he1.1))
    (by rw [hsame1]; exact hs1.2.1.trans (congrArg (2 * ·) he1.2))
    hs1.2.2
    (by rw [hp]; exact hp2) (by rw [hp]; exact hm2)
    (by rw [hsame2]; exact hs2.1.trans (congrArg (2 * ·) he2.1))
    (by rw [hsame2]; exact hs2.2.1.trans (by rw [he2.2]; t4omega))
    hs2.2.2
    ⟨by rw [hp]; exact hb1, by rw [hp]; exact hb2⟩
  generalize toom4InterpEven wEnd d k (n - 3 * k + (m - 3 * k)) r s (s + p + 1) same1 same2 = wE
    at se fe ie2 ie1 ie4 ie5 ierh ⊢
  rw [hsEnd] at se
  rw [hp] at ierh; rw [hrh] at ierh
  have hec0 : natOfWindow wE d (2 * k) = c0 := by
    change natOfWindow wE d (2 * k) = A0 * B0
    rw [← hc0w]; exact natOfWindow_eq_of_agree (fun j _ _ => fe j (by t4omega))
  have hec6 : natOfWindow wE (d + 6 * k) (n - 3 * k + (m - 3 * k)) = c6 := by
    change natOfWindow wE (d + 6 * k) (n - 3 * k + (m - 3 * k)) = A3 * B3
    rw [← hc6w]; exact natOfWindow_eq_of_agree (fun j _ _ => fe j (by t4omega))
  clear hp1 hm1 hp2 hm2 hrh he1 he2 hs1 hs2 hp1_eq hp2_eq hrh_eq hb2 hB hP hsame1 hsame2 hc0w hc6w
  obtain ⟨so, fo, io2, io1, io4, io5, io3⟩ := toom4InterpOdd_spec wE d k (n - 3 * k + (m - 3 * k))
    r s c0 c1 c2 c3 c4 c5 c6 (by t4omega) (by t4omega) (by t4omega) (by rw [se]; t4omega)
    hec0 hec6 ie2 ie1 ie4 ie5 (by rw [hp]; exact ierh) (by rw [hp]; exact hb1)
  generalize toom4InterpOdd wE d k (n - 3 * k + (m - 3 * k)) r s = wO
    at so fo io2 io1 io4 io5 io3 ⊢
  rw [se] at so
  have hoc0 : natOfWindow wO d (2 * k) = c0 := by
    rw [← hec0]; exact natOfWindow_eq_of_agree (fun j _ _ => fo j (by t4omega))
  have hoc6 : natOfWindow wO (d + 6 * k) (n + m - 6 * k) = c6 := by
    rw [show n + m - 6 * k = n - 3 * k + (m - 3 * k) by t4omega, ← hec6]
    exact natOfWindow_eq_of_agree (fun j _ _ => fo j (by t4omega))
  have hABlt : natOfWindow w a n * natOfWindow w b m < (2 ^ 64) ^ (n + m) :=
    mul_lt_pow _ _ n m (natOfWindow_lt w a n) (natOfWindow_lt w b m)
  rw [hAval, hBval, toom4_poly_ident, ← hX] at hABlt
  obtain ⟨sc, fc, vc⟩ := toom4Combine_spec wO d n m k r c0 c1 c2 c3 c4 c5 c6
    hk1 (by t4omega) (by t4omega) (by rw [so]; t4omega) hoc0 hoc6 io2 io1 io4 io5 io3 hABlt
  refine ⟨by rw [sc, so], ?_, ?_⟩
  · intro j hj1 hj2
    rw [fc j hj2, fo j (by t4omega), fe j (by t4omega), hfEnd j hj1 hj2]
  · rw [vc, hX, ← toom4_poly_ident, ← hAval, ← hBval]

end IxMP.Mpn

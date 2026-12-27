import IxMP.Nat.Bits
import IxMP.Nat.Proof.Mul
import IxMP.Mpn.Proof.Shift
import IxMP.Mpn.Proof.Sub

/-!
# Shifts, predecessor and `log2` are Lean's (`IxMP.Nat.Proof.Bits`)

`toNat_shiftLeft` (`x * 2^k`), `toNat_shiftRight` (`x / 2^k`), `toNat_pred` (`x - 1`), `toNat_ofNat`,
`toNat_log2` (`Nat.log2`), with no side condition.
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

theorem toList_zeroPush (z : UInt64) : ∀ (q : Nat) (dst : Array UInt64),
    (zeroPush dst z q).toList = dst.toList ++ List.replicate q z
  | 0, dst => by rw [zeroPush, List.replicate_zero, List.append_nil]
  | 1, dst => by simp only [zeroPush, Array.toList_push, List.replicate_one]
  | 2, dst => by simp only [zeroPush, Array.toList_push, List.replicate_succ, List.replicate_zero, List.append_assoc, List.cons_append, List.nil_append]
  | 3, dst => by simp only [zeroPush, Array.toList_push, List.replicate_succ, List.replicate_zero, List.append_assoc, List.cons_append, List.nil_append]
  | q + 4, dst => by
    rw [zeroPush, toList_zeroPush z q]
    simp only [Array.toList_push, List.replicate_succ, List.append_assoc, List.cons_append, List.nil_append]

theorem zeroPush_succ (dst : Array UInt64) (z : UInt64) (q : Nat) :
    zeroPush dst z (q + 1) = zeroPush (dst.push z) z q := by
  apply Array.ext'
  rw [toList_zeroPush, toList_zeroPush, Array.toList_push, List.replicate_succ, List.append_assoc]
  rfl

theorem toList_appendFrom (b : Array UInt64) : ∀ (k : Nat) (acc : Array UInt64) (i : Nat),
    b.size - i = k → (appendFrom acc b i).toList = acc.toList ++ b.toList.drop i := by
  intro k
  induction k with
  | zero =>
    intro acc i hk
    rw [appendFrom_unfold, dite_eq_right (show ¬ i < b.size by omega),
      List.drop_of_length_le (by rw [Array.length_toList]; omega), List.append_nil]
  | succ k ih =>
    intro acc i hk
    have hi : i < b.size := by omega
    rw [appendFrom_unfold, dite_eq_left hi, ih _ (i + 1) (by omega), Array.toList_push, List.append_assoc]
    congr 1
    conv => rhs; rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hi)]
    rw [Array.getElem_toList]
    rfl

theorem natOfLimbs_replicate_zero (z : UInt64) (hz : z.toNat = 0) :
    ∀ q : Nat, natOfLimbs (List.replicate q z) = 0
  | 0 => rfl
  | q + 1 => by
    rw [List.replicate_succ, natOfLimbs_cons, natOfLimbs_replicate_zero z hz q, hz]

theorem natOfLimbs_drop (l : List UInt64) (q : Nat) :
    natOfLimbs (l.drop q) = natOfLimbs l / (2 ^ 64) ^ q := by
  have happ := natOfLimbs_append (l.take q) (l.drop q)
  rw [List.take_append_drop] at happ
  have hP : 0 < (2 ^ 64) ^ q := Nat.pow_pos (by decide)
  by_cases hq : q ≤ l.length
  · have hlen : (l.take q).length = q := List.length_take_of_le hq
    have hT := natOfLimbs_lt (l.take q)
    rw [hlen] at hT happ
    rw [happ, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hT, Nat.zero_add]
  · rw [List.drop_of_length_le (by omega), natOfLimbs_nil]
    have hl := natOfLimbs_lt l
    have hpow : (2 ^ 64) ^ l.length ≤ (2 ^ 64) ^ q :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (by omega)]

theorem pow_split_k (k : Nat) : 2 ^ k = (2 ^ 64) ^ (k / 64) * 2 ^ (k % 64) := by
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]

theorem toNat_ofNat_mod (k : Nat) : (UInt64.ofNat (k % 64)).toNat = k % 64 := by
  rw [uint64_toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.mod_lt k (show 0 < 64 by decide); omega)]

/-- **`shiftLeft` multiplies by `2^k`.** -/
theorem toNat_shiftLeft (x : Natural) (k : Nat) : (shiftLeft x k).toNat = x.toNat * 2 ^ k := by
  unfold shiftLeft
  dsimp only
  by_cases hr : k % 64 = 0
  · rw [ite_eq_left hr]
    by_cases hq : k / 64 = 0
    · rw [ite_eq_left hq]
      have hk0 : k = 0 := by omega
      rw [hk0, Nat.pow_zero, Nat.mul_one]
    · rw [ite_eq_right hq]
      have hz : (UInt64.ofNat (k % 64) - UInt64.ofNat (k % 64)).toNat = 0 := by
        rw [UInt64.sub_self, UInt64.toNat_zero]
      rw [toNat_ofLimbs, toList_appendFrom _ _ _ 0 rfl, toList_zeroPush, List.drop_zero,
        show (Array.emptyWithCapacity (k / 64 + x.limbs.size) : Array UInt64).toList = [] from rfl,
        List.nil_append, natOfLimbs_append, natOfLimbs_replicate_zero _ hz, List.length_replicate,
        Nat.zero_add, pow_split_k k, hr, Nat.pow_zero, Nat.mul_one, Nat.mul_comm]
      rfl
  · rw [ite_eq_right hr]
    have hs := toNat_ofNat_mod k
    have hs64 : (UInt64.ofNat (k % 64)).toNat < 64 := by
      rw [hs]; exact Nat.mod_lt k (by decide)
    obtain ⟨hsz, hv⟩ := Mpn.lshiftPush_spec x.limbs (UInt64.ofNat (k % 64)) hs64
    have hz : (UInt64.ofNat (k % 64) - UInt64.ofNat (k % 64)).toNat = 0 := by
      rw [Mpn.u64_toNat_sub]
      have := UInt64.toNat_lt (UInt64.ofNat (k % 64))
      omega
    rw [toNat_ofLimbs, toList_appendFrom _ _ _ 0 rfl, toList_zeroPush, List.drop_zero,
      show (Array.emptyWithCapacity (k / 64 + (Mpn.lshiftPush x.limbs (UInt64.ofNat (k % 64))).size) :
        Array UInt64).toList = [] from rfl, List.nil_append, natOfLimbs_append,
      natOfLimbs_replicate_zero _ hz, List.length_replicate, Nat.zero_add, natOfLimbs_toList, hsz, hv,
      hs, toNat, natOfLimbs_toList x.limbs, pow_split_k k]
    rw [Nat.mul_comm ((2 ^ 64) ^ (k / 64)), Nat.mul_assoc, Nat.mul_comm (2 ^ (k % 64))]

/-- **`shiftRight` divides by `2^k`.** -/
theorem toNat_shiftRight (x : Natural) (k : Nat) : (shiftRight x k).toNat = x.toNat / 2 ^ k := by
  unfold shiftRight
  dsimp only
  have hdl : (x.limbs.extract (k / 64) x.limbs.size).toList = x.limbs.toList.drop (k / 64) := by
    rw [Array.toList_extract, List.extract_eq_take_drop,
      List.take_of_length_le (by rw [List.length_drop, Array.length_toList]; omega)]
  by_cases hr : k % 64 = 0
  · rw [ite_eq_left hr, toNat_ofLimbs, hdl, natOfLimbs_drop, pow_split_k k, hr, Nat.pow_zero,
      Nat.mul_one]
    rfl
  · rw [ite_eq_right hr]
    have hs := toNat_ofNat_mod k
    have hs64 : (UInt64.ofNat (k % 64)).toNat < 64 := by
      rw [hs]; exact Nat.mod_lt k (by decide)
    generalize hd : x.limbs.extract (k / 64) x.limbs.size = d at hdl ⊢
    obtain ⟨hsz, hv⟩ := Mpn.rshiftPush_spec d (UInt64.ofNat (k % 64)) hs64
    rw [toNat_ofLimbs, natOfLimbs_toList, hsz, hv, ← natOfLimbs_toList, hdl, natOfLimbs_drop, hs,
      Nat.div_div_eq_div_mul, ← pow_split_k k]
    rfl

/-- **`pred` is `x - 1`.** -/
theorem toNat_pred (x : Natural) : (pred x).toNat = x.toNat - 1 := by
  unfold pred
  by_cases h : x.limbs.size = 0
  · rw [dite_eq_left h]
    have : x.toNat = 0 := by
      rw [toNat, natOfLimbs_toList, h]
      rfl
    omega
  · rw [dite_eq_right h]
    have hA : 1 ≤ natOfWindow x.limbs 0 x.limbs.size := by
      have := natOfLimbs_pos x.limbs.toList (by
        intro he
        apply h
        rw [← Array.length_toList, he]
        rfl) x.canonical
      rw [natOfLimbs_toList] at this
      omega
    obtain ⟨hsz, -, -⟩ := Mpn.subNIn_spec x.limbs 0 x.limbs 0 0 x.limbs.size true (Nat.zero_le _)
      (by omega) (Nat.zero_le _)
    have hv := Mpn.natOfWindow_subNIn x.limbs 0 x.limbs 0 0 x.limbs.size true (Nat.zero_le _)
      (by omega) (Nat.zero_le _) (by rw [natOfWindow_zero]; exact hA)
    rw [toNat_ofLimbs, natOfLimbs_toList, hsz, hv, natOfWindow_zero, toNat, natOfLimbs_toList]
    rfl

theorem toNat_limbOf (v : Nat) :
    ((UInt64.ofNat (v / 4294967296 % 4294967296) <<< 32) + UInt64.ofNat (v % 4294967296)).toNat =
      v % 2 ^ 64 := by
  rw [UInt64.toNat_add, IxMP.Word.toNat_shl _ _ (by decide), uint64_toNat_ofNat, uint64_toNat_ofNat,
    show (32 : UInt64).toNat = 32 from rfl]
  omega

private theorem natOfLimbs_natLimbsPushFuel : ∀ (f v : Nat) (acc : Array UInt64), v ≤ f →
    natOfLimbs (natLimbsPushFuel acc v f).toList = natOfLimbs acc.toList + (2 ^ 64) ^ acc.size * v
  | 0, v, acc, hv => by
    rw [natLimbsPushFuel, show v = 0 by omega, Nat.mul_zero, Nat.add_zero]
  | f + 1, v, acc, hv => by
    rw [natLimbsPushFuel]
    by_cases h : v = 0
    · rw [ite_eq_left h, h, Nat.mul_zero, Nat.add_zero]
    · have hlt : v >>> 64 ≤ f := by
        rw [Nat.shiftRight_eq_div_pow]
        have := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide : 1 < 2 ^ 64)
        omega
      rw [ite_eq_right h, natOfLimbs_natLimbsPushFuel f (v >>> 64) _ hlt, Array.toList_push,
        natOfLimbs_append, Array.size_push, natOfLimbs_cons, natOfLimbs_nil, Nat.mul_zero,
        Nat.add_zero, uint64_toNat_ofNat, Nat.shiftRight_eq_div_pow, Array.length_toList,
        Nat.pow_succ (2 ^ 64) acc.size, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
      congr 2
      omega

theorem natOfLimbs_natLimbsPush (v : Nat) (acc : Array UInt64) :
    natOfLimbs (natLimbsPush acc v).toList = natOfLimbs acc.toList + (2 ^ 64) ^ acc.size * v :=
  natOfLimbs_natLimbsPushFuel v v acc (Nat.le_refl v)

/-- **`ofNat v` is `v`.** -/
theorem toNat_ofNat (v : Nat) : (ofNat v).toNat = v := by
  unfold ofNat
  rw [toNat_ofLimbs, natOfLimbs_natLimbsPush]
  show 0 + 1 * v = v
  omega

/-- **`log2Nat` is `Nat.log2`.** -/
theorem log2Nat_eq (x : Natural) : log2Nat x = Nat.log2 x.toNat := by
  unfold log2Nat
  by_cases h : 0 < x.limbs.size
  · rw [dite_eq_left h]
    dsimp only
    have hc := (canonical_toList_iff x.limbs).mp x.canonical
    have ht : limbAt x.limbs (x.limbs.size - 1) ≠ 0 := by
      rcases hc with hc | hc
      · omega
      · exact hc
    have htv : (limbAt x.limbs (x.limbs.size - 1)).toNat ≠ 0 :=
      fun e => ht (UInt64.toNat_inj.mp (e.trans UInt64.toNat_zero.symm))
    have hlow := natOfWindow_lt x.limbs 0 (x.limbs.size - 1)
    have hsplit := natOfWindow_succ_high x.limbs 0 (x.limbs.size - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ x.limbs.size), Nat.zero_add] at hsplit
    have hA : x.toNat = natOfWindow x.limbs 0 (x.limbs.size - 1) +
        (2 ^ 64) ^ (x.limbs.size - 1) * (limbAt x.limbs (x.limbs.size - 1)).toNat := by
      rw [toNat, natOfLimbs_toList, hsplit]
    rw [limbAt_of_lt (show x.limbs.size - 1 < x.limbs.size by omega)] at htv hA
    have hclz := IxMP.Word.clz_toNat (x.limbs[x.limbs.size - 1]'(by omega))
    rw [ite_eq_right htv] at hclz
    have hTl := UInt64.toNat_lt (x.limbs[x.limbs.size - 1]'(by omega))
    have hu8 : (IxMP.Word.clz (x.limbs[x.limbs.size - 1]'(by omega))).toUInt8.toNat =
        (IxMP.Word.clz (x.limbs[x.limbs.size - 1]'(by omega))).toNat := by
      rw [UInt64.toNat_toUInt8, hclz, Nat.mod_eq_of_lt (by omega)]
    rw [hu8, hclz, hA]
    generalize (x.limbs[x.limbs.size - 1]'(by omega)).toNat = T at htv hclz hTl ⊢
    generalize natOfWindow x.limbs 0 (x.limbs.size - 1) = low at hlow ⊢
    generalize x.limbs.size - 1 = m at hlow ⊢
    have hL : Nat.log2 T < 64 := (Nat.log2_lt htv).mpr (by omega)
    have h1 := Nat.log2_self_le htv
    have h2 := Nat.lt_log2_self (n := T)
    generalize Nat.log2 T = L at hL h1 h2 ⊢
    have hB : 2 ^ (64 * m) = (2 ^ 64) ^ m := Nat.pow_mul 2 64 m
    generalize (2 ^ 64) ^ m = B at hlow hB ⊢
    have hlo : B * 2 ^ L ≤ B * T := Nat.mul_le_mul_left B h1
    have hhi : B * (T + 1) ≤ B * 2 ^ (L + 1) := Nat.mul_le_mul_left B h2
    have hBpos : 0 < B := by rw [← hB]; exact Nat.pow_pos (by decide)
    have hT1 : B ≤ B * T := Nat.le_mul_of_pos_right B (by omega)
    rw [Nat.mul_succ] at hhi
    rw [show 63 - (63 - L) = L by omega]
    symm
    apply (Nat.log2_eq_iff (by omega)).mpr
    rw [Nat.pow_add, hB, Nat.pow_succ, Nat.pow_add, hB]
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hhi
    constructor <;> omega
  · rw [dite_eq_right h]
    have : x.toNat = 0 := by
      rw [toNat, natOfLimbs_toList, show x.limbs.size = 0 by omega]
      rfl
    rw [this]
    rfl

/-- **`log2` is `Nat.log2`.** -/
theorem toNat_log2 (x : Natural) : (log2 x).toNat = Nat.log2 x.toNat := by
  unfold log2
  by_cases h : 0 < x.limbs.size
  · rw [ite_eq_left h, toNat_ofNat, log2Nat_eq]
  · rw [ite_eq_right h]
    have : x.toNat = 0 := by
      rw [toNat, natOfLimbs_toList, show x.limbs.size = 0 by omega]
      rfl
    rw [this]
    rfl

end IxMP.Natural

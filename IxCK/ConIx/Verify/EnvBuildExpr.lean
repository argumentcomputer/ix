module

public import IxCK.ConIx.Verify.EnvBuildExt

public section

/-!
# Phase-A Expression Constructors, `setConstKey`, & `installConstWithMasks` Soundness

1. `EnvExprSoA.pushNode_spec`, `envSoAInv_with_exprs_aux`, and `envSoAInv_extend_one_expr`.
2. `ConIxEnv.{pushEnvExtra, pushEnvLvlSlice, internEnvExpr2}` and all 12 Phase-A smart
   constructors (`mkBVar`, `mkSort`, `mkConst0`, `mkConst1`, `mkConst`, `mkApp`, `mkLam`,
   `mkForallE`, `mkLetE`, `mkNatLit`, `mkStrLit`, `mkProj`).
3. `ConIxEnv.setConstKey_spec`, `ConstSoA.setEntry_spec`, `isTypeSortPropEnv_spec`,
   `computePropFlagsForConst_spec`, and `installConstWithMasks_spec`.
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (Env Expr Key Level LevelParam Literal BinderMeta ConstantInfo ConstantVal PropWhen)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## Section 1: Small Bitwise Helpers & `EnvExprSoA.pushNode_spec` -/

private theorem u32_and_mask_lt_eb (w mask : UInt32) (k : Nat) (hm : mask.toNat = 2 ^ k - 1)
    (hw : w.toNat < 2 ^ k) : w &&& mask = w := by
  apply u32_eq_of_toNat_eq
  rw [UInt32.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hw]

private theorem envEmptyU32_size_eb (cap : Nat) : (envEmptyU32 cap).size = 0 := by
  unfold envEmptyU32; simp

private theorem ite_true_eb {α : Sort _} (t e : α) : (if true = true then t else e) = t := rfl
private theorem ite_false_eb {α : Sort _} (t e : α) : (if false = true then t else e) = e := rfl
private theorem ite_eq_left_eb {α : Sort _} {p : Prop} [Decidable p] {t e : α} (h : p) :
    (if p then t else e) = t := by
  split
  · rfl
  · contradiction
private theorem ite_eq_right_eb {α : Sort _} {p : Prop} [Decidable p] {t e : α} (h : ¬ p) :
    (if p then t else e) = e := by
  split
  · contradiction
  · rfl

private theorem keyOfCid_of_constKeys_eq {a b : ConIxEnv} (h : a.constKeys = b.constKeys)
    (cid : ConstId) : a.keyOfCid cid = b.keyOfCid cid := by
  unfold ConIxEnv.keyOfCid; generalize a.constKeys = ka at h ⊢; subst h; rfl

private theorem infoBVarBound_lt_2_16 (w : UInt32) : (infoBVarBound w).toNat < 2 ^ 16 := by
  unfold infoBVarBound
  rw [UInt32.toNat_shiftRight]
  have hlt := UInt32.toNat_lt w
  change w.toNat >>> 16 < 2 ^ 16
  rw [Nat.shiftRight_eq_div_pow]; omega

private theorem u32Max_lt_2_16_eb {x y : UInt32} (hx : x.toNat < 2 ^ 16) (hy : y.toNat < 2 ^ 16) :
    (u32Max x y).toNat < 2 ^ 16 := by
  unfold u32Max; split <;> assumption

private theorem satSucc16_lt_2_16_eb (n : Nat) : (satSucc16 n).toNat < 2 ^ 16 := by
  unfold satSucc16 bvarSat16
  cases hb : Nat.ble 65535 (n + 1) with
  | true => simp only [↓reduceIte]; decide
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : n + 1 < 65535 := by
      by_cases h : n + 1 < 65535
      · exact h
      · exfalso; have := Nat.ble_eq_true_of_le (by omega : 65535 ≤ n + 1); rw [this] at hb; exact Bool.noConfusion hb
    rw [u32_ofNat_toNat (by omega)]; omega

private theorem satSucc16_ge_eb (n : Nat) (h : satSucc16 n ≠ bvarSat16) :
    n + 1 ≤ (satSucc16 n).toNat := by
  unfold satSucc16 at h ⊢
  cases hb : Nat.ble 65535 (n + 1) with
  | true => simp only [hb, ↓reduceIte] at h; exact absurd rfl h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : n + 1 < 65535 := by
      by_cases h0 : n + 1 < 65535
      · exact h0
      · exfalso; have := Nat.ble_eq_true_of_le (by omega : 65535 ≤ n + 1); rw [this] at hb; exact Bool.noConfusion hb
    rw [u32_ofNat_toNat (by omega)]; omega

private theorem satPred16_lt_2_16_eb {b : UInt32} (hb : b.toNat < 2 ^ 16) :
    (satPred16 b).toNat < 2 ^ 16 := by
  unfold satPred16
  split
  · decide
  · split
    · decide
    · rename_i hne0
      have hpos : 0 < b.toNat := by
        by_cases h0 : b.toNat = 0
        · exfalso; exact hne0 ((beqU32_eq_true _ _).mpr (u32_eq_of_toNat_eq h0))
        · omega
      rw [u32_sub_toNat (by change 1 ≤ b.toNat; omega)]; change b.toNat - 1 < 2 ^ 16; omega

private theorem satPred16_sound_eb {b : UInt32} {n : Nat}
    (h : b ≠ bvarSat16 → n ≤ b.toNat) (hne : satPred16 b ≠ bvarSat16) :
    n - 1 ≤ (satPred16 b).toNat := by
  unfold satPred16 at hne ⊢
  by_cases hsat : (b == bvarSat16) = true
  · simp only [hsat, ↓reduceIte] at hne; exact absurd rfl hne
  · simp only [hsat, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    have hnsat : b ≠ bvarSat16 := fun heq => hsat ((beqU32_eq_true _ _).mpr heq)
    have hle := h hnsat
    by_cases hz : (b == (0 : UInt32)) = true
    · simp only [hz, ↓reduceIte]
      have hb0 : b = (0 : UInt32) := (beqU32_eq_true _ _).mp hz
      subst hb0; change n - 1 ≤ 0; change n ≤ 0 at hle; omega
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < b.toNat := by
        by_cases h0 : b.toNat = 0
        · exfalso; exact hz ((beqU32_eq_true _ _).mpr (u32_eq_of_toNat_eq h0))
        · omega
      rw [u32_sub_toNat (by change 1 ≤ b.toNat; omega)]; change n - 1 ≤ b.toNat - 1; omega

private theorem u32Max_ne_sat_eb {x y : UInt32} (h : u32Max x y ≠ bvarSat16)
    (hx : x.toNat < 2 ^ 16) (hy : y.toNat < 2 ^ 16) :
    x ≠ bvarSat16 ∧ y ≠ bvarSat16 ∧ x.toNat ≤ (u32Max x y).toNat ∧ y.toNat ≤ (u32Max x y).toNat := by
  have hsat : bvarSat16.toNat = 65535 := by decide
  unfold u32Max at h ⊢
  cases hle : u32Le x y with
  | true =>
    simp only [hle, ↓reduceIte] at h
    simp only [↓reduceIte]
    have hxy := (u32Le_eq_true _ _).mp hle
    have hny : y.toNat ≠ 65535 := fun heq => h (u32_eq_of_toNat_eq (heq.trans hsat.symm))
    exact ⟨fun heq => by subst heq; omega, h, hxy, Nat.le_refl _⟩
  | false =>
    simp only [hle, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnx : x.toNat ≠ 65535 := fun heq => h (u32_eq_of_toNat_eq (heq.trans hsat.symm))
    have hyx : y.toNat ≤ x.toNat := by
      by_cases h0 : x.toNat ≤ y.toNat
      · exfalso; have := (u32Le_eq_true x y).mpr h0; rw [this] at hle; exact Bool.noConfusion hle
      · omega
    exact ⟨h, fun heq => by subst heq; omega, Nat.le_refl _, hyx⟩

private theorem decodePwCode8_lt_oneBase_eb {pw : UInt32} (h : u32Le pwCodeOneBase pw = false) :
    decodePwCode8 pw = .never ∨ decodePwCode8 pw = .ifAllZero [] := by
  have hlt : pw.toNat < 3 := by
    by_cases h0 : pw.toNat < 3
    · exact h0
    · exfalso; have := (u32Le_eq_true pwCodeOneBase pw).mpr (by change 3 ≤ pw.toNat; omega)
      rw [this] at h; exact Bool.noConfusion h
  unfold decodePwCode8
  by_cases h1 : (pw == pwCodeNever) = true
  · simp only [h1, ↓reduceIte, true_or]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (pw == pwCodeAlways) = true
    · simp only [h2, ↓reduceIte, or_true]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, h, Bool.false_and]
      have h3 : u32Le pwCodeTwoBase pw = false := by
        cases hb : u32Le pwCodeTwoBase pw with
        | false => rfl
        | true => have := (u32Le_eq_true _ _).mp hb; change 131 ≤ pw.toNat at this; omega
      simp only [h3, Bool.false_and, Bool.false_eq_true, ↓reduceIte, true_or]

private theorem packInfo_ne_zero_of_tag_eb (etag : UInt32) (hf hl hlp hp : Bool) (pw bvb : UInt32)
    (ht : etag.toNat < 16) (hne : etag ≠ (0 : UInt32)) :
    packInfo etag hf hl hlp hp pw bvb ≠ (0 : UInt32) := fun heq => by
  have h := infoTag_packInfo etag hf hl hlp hp pw bvb ht
  rw [heq] at h; exact hne (h.symm.trans (by decide))

private theorem packInfo_ne_zero_of_bvb_eb (etag : UInt32) (hf hl hlp hp : Bool) (pw bvb : UInt32)
    (hb : bvb.toNat < 2 ^ 16) (hne : bvb ≠ (0 : UInt32)) :
    packInfo etag hf hl hlp hp pw bvb ≠ (0 : UInt32) := fun heq => by
  have h := infoBVarBound_packInfo etag hf hl hlp hp pw bvb
  rw [heq, u32_and_mask_lt_eb bvb 0xFFFF 16 (by decide) hb] at h
  exact hne (h.symm.trans (by decide))

private theorem nat_testBit_add_mul_two_pow (a b s k : Nat) (ha : a < 2 ^ s) :
    Nat.testBit (b * 2 ^ s + a) k = if k < s then Nat.testBit a k else Nat.testBit b (k - s) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hk : k < s
  · simp only [hk, ↓reduceIte]
    have hpow : 2 ^ s = 2 ^ k * 2 ^ (s - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have h1 : (b * 2 ^ s + a) / 2 ^ k = b * 2 ^ (s - k) + a / 2 ^ k := by
      have hmul : b * 2 ^ s = 2 ^ k * (b * 2 ^ (s - k)) := by
        rw [hpow, Nat.mul_left_comm]
      rw [hmul, Nat.mul_add_div (Nat.two_pow_pos k)]
    have heven : 2 ∣ 2 ^ (s - k) := by
      have hpos : 1 ≤ s - k := by omega
      have : 2 ^ (s - k) = 2 * 2 ^ (s - k - 1) := by
        conv => lhs; rw [show s - k = (s - k - 1) + 1 by omega]
        rw [Nat.pow_succ, Nat.mul_comm]
      exact ⟨2 ^ (s - k - 1), this⟩
    rw [h1]
    obtain ⟨m, hm⟩ := heven
    have h2 : b * 2 ^ (s - k) = 2 * (b * m) := by rw [hm, Nat.mul_left_comm]
    rw [h2]
    simp only [Nat.and_comm 1, Nat.and_one_is_mod, Nat.mul_add_mod]
  · simp only [hk, ↓reduceIte]
    have hpow : 2 ^ k = 2 ^ s * 2 ^ (k - s) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have h1 : (b * 2 ^ s + a) / 2 ^ k = b / 2 ^ (k - s) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm b (2 ^ s),
          Nat.mul_add_div (Nat.two_pow_pos s), Nat.div_eq_of_lt ha, Nat.add_zero]
    rw [h1]

private theorem packLvlSlice_decode_eb {start len : Nat} (hs : start < 0x02000000) (hl : len < 64) :
    isSentinel32 (packLvlSlice start len) = false ∧
    lvlSliceStart (packLvlSlice start len) = start ∧
    lvlSliceLen (packLvlSlice start len) = len := by
  have hs' : start < 0x03FFFFFF := by omega
  have h1 : Nat.blt start 0x03FFFFFF = true := Nat.ble_eq_true_of_le hs'
  have h2 : Nat.blt len 64 = true := Nat.ble_eq_true_of_le hl
  have hpk : packLvlSlice start len = ((UInt32.ofNat len) <<< (26 : UInt32)) ||| UInt32.ofNat start := by
    unfold packLvlSlice; simp [h1, h2]
  have hstartLt : start < 2 ^ 26 := by omega
  have hlenLt : len < 2 ^ 6 := by omega
  have hval : (packLvlSlice start len).toNat = len * 2 ^ 26 + start := by
    rw [hpk, UInt32.toNat_or, UInt32.toNat_shiftLeft, show (26 : UInt32).toNat % 32 = 26 by decide,
        u32_ofNat_toNat (by omega), u32_ofNat_toNat (by omega), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega)]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_or, nat_testBit_add_mul_two_pow start len 26 k hstartLt]
    by_cases hk : k < 26
    · have h0 : Nat.testBit (len * 2 ^ 26) k = false := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [show ¬ (26 ≤ k) by omega]
      simp [hk, h0]
    · have h0 : Nat.testBit start k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hstartLt (Nat.pow_le_pow_right (by omega) (by omega)))
      have h1' : Nat.testBit (len * 2 ^ 26) k = Nat.testBit len (k - 26) := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [show 26 ≤ k by omega]
      simp [hk, h0, h1']
  have hns : isSentinel32 (packLvlSlice start len) = false := by
    unfold isSentinel32
    have hlt : (packLvlSlice start len).toNat < falseSentinel32.toNat := by
      have hf : falseSentinel32.toNat = 0xFFFFFFFC := by decide
      rw [hval]; omega
    cases hb : u32Le falseSentinel32 (packLvlSlice start len) with
    | false => rfl
    | true => have := (u32Le_eq_true _ _).mp hb; omega
  refine ⟨hns, ?_, ?_⟩
  · unfold lvlSliceStart
    rw [UInt32.toNat_and, show (0x03FFFFFF : UInt32).toNat = 2 ^ 26 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, hval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hstartLt]
  · unfold lvlSliceLen
    rw [UInt32.toNat_shiftRight, show (26 : UInt32).toNat % 32 = 26 by decide,
        Nat.shiftRight_eq_div_pow, hval, Nat.mul_comm len (2 ^ 26),
        Nat.mul_add_div (by decide : 0 < 2 ^ 26), Nat.div_eq_of_lt hstartLt, Nat.add_zero]

private theorem array_getD_setIfInBounds_self {α : Type _} [Inhabited α] (a : Array α) (i : Nat)
    (v d : α) (hi : i < a.size) : (a.setIfInBounds i v).getD i d = v := by
  unfold Array.setIfInBounds; simp [Array.getD, hi]

private theorem array_getD_setIfInBounds_ne {α : Type _} [Inhabited α] (a : Array α) (i j : Nat)
    (v d : α) (hj : j < a.size) (hne : j ≠ i) : (a.setIfInBounds i v).getD j d = a.getD j d := by
  unfold Array.setIfInBounds
  by_cases hi : i < a.size
  · simp [Array.getD, hi, hj, hne.symm]
  · simp [Array.getD, hi, hj]

/-- Exact specification of `EnvExprSoA.pushNode`: preserves `EnvExprPagesInv`, appends 1 node
at `id = ea.totalSize`, preserves all `< ea.totalSize` slots, and leaves all auxiliary pools untouched. -/
theorem EnvExprSoA.pushNode_spec (ea : EnvExprSoA) (info a0 a1 h mLo mHi : UInt32)
    (hp : EnvExprPagesInv ea) :
    let (ea', id) := ea.pushNode info a0 a1 h mLo mHi
    (ea' = ea ∧ id = fallbackSentinel32) ∨
    (id = ea.totalSize ∧ isScratchHandle id = false ∧
      ea'.totalSize.toNat = ea.totalSize.toNat + 1 ∧
      EnvExprPagesInv ea' ∧
      ea'.lvlSlices = ea.lvlSlices ∧ ea'.extra0 = ea.extra0 ∧ ea'.extra1 = ea.extra1 ∧
      ea'.natPool = ea.natPool ∧ ea'.strOff = ea.strOff ∧ ea'.strBytes = ea.strBytes ∧
      (∀ e : ExprId, e.toNat < ea.totalSize.toNat →
        ea'.infoAt e = ea.infoAt e ∧ ea'.arg0At e = ea.arg0At e ∧ ea'.arg1At e = ea.arg1At e ∧
        ea'.maskLoAt e = ea.maskLoAt e ∧ ea'.maskHiAt e = ea.maskHiAt e) ∧
      ea'.infoAt id = info ∧ ea'.arg0At id = a0 ∧ ea'.arg1At id = a1 ∧
      ea'.maskLoAt id = mLo ∧ ea'.maskHiAt id = mHi) := by
  rcases ea with ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩
  unfold EnvExprSoA.pushNode
  dsimp only
  cases hMax : Nat.blt (totalSize.toNat + 1) maxPhaseAHandles with
  | false =>
    rw [ite_eq_left_eb (by simp)]
    exact Or.inl ⟨rfl, rfl⟩
  | true =>
    rw [ite_eq_right_eb (by simp)]
    right
    have hltMax : totalSize.toNat + 1 < maxPhaseAHandles := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hMax)
    have hmaxVal : maxPhaseAHandles = 2 ^ 29 := by decide
    have hns : isScratchHandle totalSize = false := isScratchHandle_false_of_lt_maxPhaseA (by omega)
    have hadd1 : (totalSize + (1 : UInt32)).toNat = totalSize.toNat + 1 :=
      u32_add_toNat_fs (by show totalSize.toNat + 1 < 2 ^ 32; omega)
    have hpos : 0 < pages.size := hp.pagesPos
    have hTotGe2 : 2 ≤ totalSize.toNat := hp.totalGe2
    have hTotEq : totalSize.toNat = (pages.size - 1) * exprPageSize + pages[pages.size - 1]!.info.size := hp.totalEq
    have hposB : Nat.blt 0 pages.size = true := Nat.ble_eq_true_of_le hpos
    let lastIdx := pages.size - 1
    have hlastLt : lastIdx < pages.size := by dsimp [lastIdx]; omega
    have hpgEq : pages.getD lastIdx emptyPg = pages[lastIdx]! := by
      simp only [Array.getD, hlastLt, ↓reduceDIte, getElem!_pos pages lastIdx hlastLt]; rfl
    have hcols : pages[lastIdx]!.arg0.size = pages[lastIdx]!.info.size ∧
        pages[lastIdx]!.arg1.size = pages[lastIdx]!.info.size ∧
        pages[lastIdx]!.hash32.size = pages[lastIdx]!.info.size ∧
        pages[lastIdx]!.bvarMaskLo.size = pages[lastIdx]!.info.size ∧
        pages[lastIdx]!.bvarMaskHi.size = pages[lastIdx]!.info.size ∧
        pages[lastIdx]!.info.size ≤ exprPageSize := hp.pageColsEq lastIdx hlastLt
    have hshTot : (totalSize >>> exprPageShift).toNat = totalSize.toNat / exprPageSize := by
      rw [UInt32.toNat_shiftRight, show exprPageShift.toNat % 32 = 22 by decide,
          show exprPageSize = 2 ^ 22 by decide, Nat.shiftRight_eq_div_pow]
    have hoffTot : EnvExprSoA.offOf totalSize = totalSize.toNat % exprPageSize := by
      unfold EnvExprSoA.offOf; rw [UInt32.toNat_and, show exprPageMask.toNat = 2 ^ 22 - 1 by decide,
        show exprPageSize = 2 ^ 22 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have hpsPos : exprPageSize > 0 := by decide
    have hreadBody : ∀ (pg : EnvExprPage) (off : Nat) (fld : UInt32),
        (if fld == (0 : UInt32) then pg.info.getD off 0 ||| 0
         else if fld == (1 : UInt32) then pg.arg0.getD off 0 ||| 0
         else if fld == (2 : UInt32) then pg.arg1.getD off 0 ||| 0
         else if fld == (3 : UInt32) then pg.hash32.getD off 1 ||| 0
         else if fld == (4 : UInt32) then pg.bvarMaskLo.getD off 0 ||| 0
         else pg.bvarMaskHi.getD off 0 ||| 0) =
        (if fld == (0 : UInt32) then pg.info.getD off 0
         else if fld == (1 : UInt32) then pg.arg0.getD off 0
         else if fld == (2 : UInt32) then pg.arg1.getD off 0
         else if fld == (3 : UInt32) then pg.hash32.getD off 1
         else if fld == (4 : UInt32) then pg.bvarMaskLo.getD off 0
         else pg.bvarMaskHi.getD off 0) := by
      intro pg off fld; simp only [u32_or_zero]
    have hPushOld32 : ∀ (arr : Array UInt32) (v d : UInt32) (i : Nat), i < arr.size →
        (arr.push v).getD i d = arr.getD i d := fun arr v d i hi => by
      rw [array_getD_eq_getElem! _ i _ (by simp; omega), getElem!_pos (arr.push v) i (by simp; omega),
          Array.getElem_push_lt hi, ← getElem!_pos arr i hi, ← array_getD_eq_getElem! arr i _ hi]
    have hPushEnd32 : ∀ (arr : Array UInt32) (v d : UInt32) (k : Nat), arr.size = k →
        (arr.push v).getD k d = v := fun arr v d k hk => by
      subst k
      rw [array_getD_eq_getElem! _ arr.size _ (by simp), getElem!_pos (arr.push v) arr.size (by simp),
          Array.getElem_push_eq]
    cases hRoom : Nat.blt (pages.getD lastIdx emptyPg).info.size exprPageSize with
    | true =>
      rw [ite_eq_left_eb (by simp [hposB])]
      have hInfoLt : pages[lastIdx]!.info.size < exprPageSize := by
        rw [← hpgEq]; exact Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hRoom)
      let pg0 := pages.getD lastIdx emptyPg
      let pg' := pg0.pushNode info a0 a1 h mLo mHi
      let pages' := (pages.setIfInBounds lastIdx emptyPg).setIfInBounds lastIdx pg'
      let ea' : EnvExprSoA := ⟨pages', emptyPg, totalSize + 1, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩
      have hszP : pages'.size = pages.size := by simp [pages']
      have hGetP : ∀ p, p < pages.size → pages'[p]! = if p = lastIdx then pg' else pages[p]! := by
        intro p hp'
        dsimp only [pages']
        rw [array_setIfInBounds_getElem! _ lastIdx p pg' (by simp; exact hp')]
        by_cases heq : p = lastIdx
        · simp [heq]
        · simp only [heq, ↓reduceIte]
          rw [array_setIfInBounds_getElem! pages lastIdx p emptyPg hp']
          simp [heq]
      have hGetDP : ∀ p, p < pages.size → pages'.getD p emptyPg = if p = lastIdx then pg' else pages.getD p emptyPg := by
        intro p hp'
        rw [Array.getD, Array.getD]
        have hp1 : p < pages'.size := hszP.symm ▸ hp'
        simp only [hp1, hp', ↓reduceDIte]
        change pages'[p]'hp1 = if p = lastIdx then pg' else pages[p]'hp'
        rw [← getElem!_pos pages' p hp1, ← getElem!_pos pages p hp', hGetP p hp']
      have hDivTot : totalSize.toNat / exprPageSize = lastIdx := by
        have : lastIdx * exprPageSize + pages[lastIdx]!.info.size = totalSize.toNat := hTotEq.symm
        rw [← this, Nat.mul_comm, Nat.mul_add_div hpsPos, Nat.div_eq_of_lt hInfoLt, Nat.add_zero]
      have hModTot : totalSize.toNat % exprPageSize = pages[lastIdx]!.info.size := by
        have : lastIdx * exprPageSize + pages[lastIdx]!.info.size = totalSize.toNat := hTotEq.symm
        rw [← this, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hInfoLt]
      have hAgree : ∀ e : ExprId, e.toNat < totalSize.toNat →
          ea'.infoAt e = EnvExprSoA.infoAt ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ e ∧
          ea'.arg0At e = EnvExprSoA.arg0At ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ e ∧
          ea'.arg1At e = EnvExprSoA.arg1At ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ e ∧
          ea'.maskLoAt e = EnvExprSoA.maskLoAt ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ e ∧
          ea'.maskHiAt e = EnvExprSoA.maskHiAt ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ e := by
        intro e he
        have ⟨hpe, hoe, _, _⟩ := EnvExprSoA.page_off_lt hp he
        have hpgRead : ea'.pageOf e = if (e >>> exprPageShift).toNat = lastIdx then pg' else
            EnvExprSoA.pageOf ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ e := by
          unfold EnvExprSoA.pageOf; exact hGetDP _ hpe
        have hEach : ∀ fld, (fld = 0 ∨ fld = 1 ∨ fld = 2 ∨ fld = 4 ∨ fld = 5) →
            ea'.readPageFieldBody e fld =
            EnvExprSoA.readPageFieldBody ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ e fld := by
          intro fld _
          unfold EnvExprSoA.readPageFieldBody
          dsimp only; rw [hpgRead]
          by_cases hlast : (e >>> exprPageShift).toNat = lastIdx
          · simp only [hlast, ↓reduceIte, u32_or_zero]
            have hoLt : EnvExprSoA.offOf e < pg0.info.size := by dsimp [pg0]; rw [hpgEq]; rw [hlast] at hoe; exact hoe
            have hc0 : pg0.arg0.size = pg0.info.size := by dsimp [pg0]; rw [hpgEq]; exact hcols.1
            have hc1 : pg0.arg1.size = pg0.info.size := by dsimp [pg0]; rw [hpgEq]; exact hcols.2.1
            have hc4 : pg0.bvarMaskLo.size = pg0.info.size := by dsimp [pg0]; rw [hpgEq]; exact hcols.2.2.2.1
            have hc5 : pg0.bvarMaskHi.size = pg0.info.size := by dsimp [pg0]; rw [hpgEq]; exact hcols.2.2.2.2.1
            have hpageOld : EnvExprSoA.pageOf ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ e = pg0 := by
              unfold EnvExprSoA.pageOf; dsimp [pg0]; rw [hlast]
            rw [hpageOld]
            dsimp only [pg', EnvExprPage.pushNode]
            simp only [u32_or_zero]
            rw [hPushOld32 pg0.info _ _ _ hoLt, hPushOld32 pg0.arg0 _ _ _ (by omega),
                hPushOld32 pg0.arg1 _ _ _ (by omega), hPushOld32 pg0.bvarMaskLo _ _ _ (by omega),
                hPushOld32 pg0.bvarMaskHi _ _ _ (by omega), hPushOld32 pg0.hash32 _ _ _ (by
                  have hc3 : pg0.hash32.size = pg0.info.size := by dsimp [pg0]; rw [hpgEq]; exact hcols.2.2.1
                  omega)]
          · simp only [hlast, ↓reduceIte]
        exact ⟨hEach 0 (Or.inl rfl), hEach 1 (Or.inr (Or.inl rfl)), hEach 2 (Or.inr (Or.inr (Or.inl rfl))),
               hEach 4 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hEach 5 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
      have hInv' : EnvExprPagesInv ea' := by
        have h0lt : (0 : UInt32).toNat < totalSize.toNat := by change 0 < totalSize.toNat; omega
        have h1lt : blankHandle.toNat < totalSize.toNat := by change 1 < totalSize.toNat; omega
        refine ⟨by dsimp [ea']; rw [hszP]; exact hpos, by dsimp [ea']; omega, by dsimp [ea']; rw [hadd1]; exact hltMax,
                ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp.extraEq⟩
        · intro p hp'
          dsimp only [ea'] at hp' ⊢; rw [hszP] at hp'
          rw [hGetP p hp']
          by_cases hlast : p = lastIdx
          · simp only [hlast, ↓reduceIte, pg', EnvExprPage.pushNode, Array.size_push]
            have hc' : pg0.arg0.size = pg0.info.size ∧ pg0.arg1.size = pg0.info.size ∧
                pg0.hash32.size = pg0.info.size ∧ pg0.bvarMaskLo.size = pg0.info.size ∧
                pg0.bvarMaskHi.size = pg0.info.size ∧ pg0.info.size < exprPageSize := by
              dsimp [pg0]; rw [hpgEq]; exact ⟨hcols.1, hcols.2.1, hcols.2.2.1, hcols.2.2.2.1, hcols.2.2.2.2.1, hInfoLt⟩
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          · simp only [hlast, ↓reduceIte]; exact hp.pageColsEq p hp'
        · intro p hp'
          dsimp only [ea'] at hp' ⊢; rw [hszP] at hp'
          have hne : p ≠ lastIdx := by dsimp [lastIdx]; omega
          rw [hGetP p (by omega)]; simp only [hne, ↓reduceIte]; exact hp.fullPages p hp'
        · dsimp only [ea']; rw [hszP, hadd1, hGetP lastIdx hlastLt]
          simp only [↓reduceIte, pg', EnvExprPage.pushNode, Array.size_push, pg0, hpgEq]
          dsimp only [lastIdx]; omega
        · exact (hAgree 0 h0lt).1.trans hp.nullZero
        · exact (hAgree blankHandle h1lt).1.trans hp.blankInfo
        · exact (hAgree blankHandle h1lt).2.1.trans hp.blankArg0
        · exact (hAgree blankHandle h1lt).2.2.2.1.trans hp.blankMaskLo
        · exact (hAgree blankHandle h1lt).2.2.2.2.trans hp.blankMaskHi
      have hPageNew : ea'.pageOf totalSize = pg' := by
        unfold EnvExprSoA.pageOf; dsimp only [ea']
        rw [hshTot, hDivTot, hGetDP lastIdx hlastLt]; simp
      have hReadNew : ∀ fld, ea'.readPageFieldBody totalSize fld =
          (if fld == (0 : UInt32) then info
           else if fld == (1 : UInt32) then a0
           else if fld == (2 : UInt32) then a1
           else if fld == (3 : UInt32) then nonZeroHash32 h
           else if fld == (4 : UInt32) then mLo
           else mHi) := by
        intro fld; unfold EnvExprSoA.readPageFieldBody; rw [hPageNew, hoffTot, hModTot]
        have hEqSz : pg0.info.size = pages[lastIdx]!.info.size := by dsimp [pg0]; rw [hpgEq]
        have hc0 : pg0.arg0.size = pages[lastIdx]!.info.size := by dsimp [pg0]; rw [hpgEq]; exact hcols.1
        have hc1 : pg0.arg1.size = pages[lastIdx]!.info.size := by dsimp [pg0]; rw [hpgEq]; exact hcols.2.1
        have hc3 : pg0.hash32.size = pages[lastIdx]!.info.size := by dsimp [pg0]; rw [hpgEq]; exact hcols.2.2.1
        have hc4 : pg0.bvarMaskLo.size = pages[lastIdx]!.info.size := by dsimp [pg0]; rw [hpgEq]; exact hcols.2.2.2.1
        have hc5 : pg0.bvarMaskHi.size = pages[lastIdx]!.info.size := by dsimp [pg0]; rw [hpgEq]; exact hcols.2.2.2.2.1
        dsimp only [pg', EnvExprPage.pushNode]
        simp only [u32_or_zero]
        rw [hPushEnd32 pg0.info _ _ _ hEqSz, hPushEnd32 pg0.arg0 _ _ _ hc0, hPushEnd32 pg0.arg1 _ _ _ hc1,
            hPushEnd32 pg0.hash32 _ _ _ hc3, hPushEnd32 pg0.bvarMaskLo _ _ _ hc4, hPushEnd32 pg0.bvarMaskHi _ _ _ hc5]
      refine ⟨rfl, hns, hadd1, hInv', rfl, rfl, rfl, rfl, rfl, rfl, hAgree,
              by change ea'.readPageFieldBody totalSize 0 = info; rw [hReadNew 0]; rfl,
              by change ea'.readPageFieldBody totalSize 1 = a0; rw [hReadNew 1]; rfl,
              by change ea'.readPageFieldBody totalSize 2 = a1; rw [hReadNew 2]; rfl,
              by change ea'.readPageFieldBody totalSize 4 = mLo; rw [hReadNew 4]; rfl,
              by change ea'.readPageFieldBody totalSize 5 = mHi; rw [hReadNew 5]; rfl⟩
    | false =>
      rw [ite_eq_right_eb (by simp [hposB])]
      have hInfoGe : exprPageSize ≤ pages[lastIdx]!.info.size := by
        by_cases h0 : pages[lastIdx]!.info.size < exprPageSize
        · exfalso; have : Nat.blt (pages.getD lastIdx emptyPg).info.size exprPageSize = true := by
            rw [hpgEq]; exact Nat.ble_eq_true_of_le h0
          rw [this] at hRoom; exact Bool.noConfusion hRoom
        · omega
      have hInfoEq : pages[lastIdx]!.info.size = exprPageSize := by have := hcols.2.2.2.2.2; omega
      let pgNew := (EnvExprPage.empty 1024).pushNode info a0 a1 h mLo mHi
      let ea' : EnvExprSoA := ⟨pages.push pgNew, emptyPg, totalSize + 1, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩
      have hTotFull : totalSize.toNat = pages.size * exprPageSize := by
        have h1 := hTotEq
        rw [hInfoEq] at h1
        cases hps : pages.size with
        | zero => omega
        | succ k => rw [hps] at h1; rw [Nat.add_sub_cancel] at h1; rw [Nat.succ_mul]; exact h1
      have hDivTot : totalSize.toNat / exprPageSize = pages.size := by
        rw [hTotFull, Nat.mul_div_cancel _ hpsPos]
      have hModTot : totalSize.toNat % exprPageSize = 0 := by
        rw [hTotFull, Nat.mul_mod_left]
      have hAgree : ∀ e : ExprId, e.toNat < totalSize.toNat →
          ea'.infoAt e = EnvExprSoA.infoAt ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ e ∧
          ea'.arg0At e = EnvExprSoA.arg0At ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ e ∧
          ea'.arg1At e = EnvExprSoA.arg1At ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ e ∧
          ea'.maskLoAt e = EnvExprSoA.maskLoAt ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ e ∧
          ea'.maskHiAt e = EnvExprSoA.maskHiAt ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ e := by
        intro e he
        have ⟨hpe, _, hpe3, _⟩ := EnvExprSoA.page_off_lt hp he
        dsimp only at hpe
        have hpgEqE : ea'.pageOf e = EnvExprSoA.pageOf ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ e := by
          unfold EnvExprSoA.pageOf; dsimp only [ea']
          have hp1 : (e >>> exprPageShift).toNat < (pages.push pgNew).size :=
            Nat.lt_of_lt_of_le hpe (by simp)
          have hp0 : (e >>> exprPageShift).toNat < pages.size := hpe
          simp only [Array.getD, hp1, hp0, ↓reduceDIte]
          change (pages.push pgNew)[(e >>> exprPageShift).toNat]'hp1 = pages[(e >>> exprPageShift).toNat]'hp0
          exact Array.getElem_push_lt hp0
        have hEach : ∀ fld, ea'.readPageFieldBody e fld =
            EnvExprSoA.readPageFieldBody ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩ e fld := by
          intro fld; unfold EnvExprSoA.readPageFieldBody; rw [hpgEqE]
        exact ⟨hEach 0, hEach 1, hEach 2, hEach 4, hEach 5⟩
      have hInv' : EnvExprPagesInv ea' := by
        have h0lt : (0 : UInt32).toNat < totalSize.toNat := by change 0 < totalSize.toNat; omega
        have h1lt : blankHandle.toNat < totalSize.toNat := by change 1 < totalSize.toNat; omega
        refine ⟨by dsimp [ea']; simp, by dsimp [ea']; omega, by dsimp [ea']; rw [hadd1]; exact hltMax,
                ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp.extraEq⟩
        · intro p hp'
          dsimp only [ea'] at hp' ⊢; rw [Array.size_push] at hp'
          by_cases hlt : p < pages.size
          · rw [getElem!_pos (pages.push pgNew) p (by simp; omega), Array.getElem_push_lt hlt, ← getElem!_pos pages p hlt]
            exact hp.pageColsEq p hlt
          · have heq : p = pages.size := by omega
            subst p
            rw [getElem!_pos (pages.push pgNew) pages.size (by simp), Array.getElem_push_eq]
            dsimp only [pgNew, EnvExprPage.pushNode, EnvExprPage.empty]
            exact ⟨by simp [envEmptyU32_size_eb], by simp [envEmptyU32_size_eb], by simp [envEmptyU32_size_eb],
                   by simp [envEmptyU32_size_eb], by simp [envEmptyU32_size_eb],
                   by simp only [Array.size_push, envEmptyU32_size_eb]; decide⟩
        · intro p hp'
          dsimp only [ea'] at hp' ⊢; rw [Array.size_push] at hp'
          have hlt : p < pages.size := by omega
          rw [getElem!_pos (pages.push pgNew) p (by simp; omega), Array.getElem_push_lt hlt, ← getElem!_pos pages p hlt]
          by_cases hlast : p = lastIdx
          · subst p; exact hInfoEq
          · have hpFull := hp.fullPages p (by change p + 1 < pages.size; dsimp [lastIdx] at hlast; omega)
            dsimp only at hpFull; exact hpFull
        · dsimp only [ea']; rw [Array.size_push, Nat.add_sub_cancel, hadd1,
            getElem!_pos (pages.push pgNew) pages.size (by simp), Array.getElem_push_eq]
          dsimp only [pgNew, EnvExprPage.pushNode, EnvExprPage.empty]
          simp only [Array.size_push, envEmptyU32_size_eb, hTotFull]
        · exact (hAgree 0 h0lt).1.trans hp.nullZero
        · exact (hAgree blankHandle h1lt).1.trans hp.blankInfo
        · exact (hAgree blankHandle h1lt).2.1.trans hp.blankArg0
        · exact (hAgree blankHandle h1lt).2.2.2.1.trans hp.blankMaskLo
        · exact (hAgree blankHandle h1lt).2.2.2.2.trans hp.blankMaskHi
      have hPageNew : ea'.pageOf totalSize = pgNew := by
        unfold EnvExprSoA.pageOf; dsimp only [ea']
        rw [hshTot, hDivTot]
        have hp1 : pages.size < (pages.push pgNew).size := by simp
        simp only [Array.getD, hp1, ↓reduceDIte]
        change (pages.push pgNew)[pages.size]'hp1 = pgNew
        exact Array.getElem_push_eq
      have hReadNew : ∀ fld, ea'.readPageFieldBody totalSize fld =
          (if fld == (0 : UInt32) then info
           else if fld == (1 : UInt32) then a0
           else if fld == (2 : UInt32) then a1
           else if fld == (3 : UInt32) then nonZeroHash32 h
           else if fld == (4 : UInt32) then mLo
           else mHi) := by
        intro fld; unfold EnvExprSoA.readPageFieldBody; rw [hPageNew, hoffTot, hModTot]
        dsimp only [pgNew, EnvExprPage.pushNode, EnvExprPage.empty]
        simp only [u32_or_zero]
        rw [hPushEnd32 _ _ _ 0 (envEmptyU32_size_eb _), hPushEnd32 _ _ _ 0 (envEmptyU32_size_eb _),
            hPushEnd32 _ _ _ 0 (envEmptyU32_size_eb _), hPushEnd32 _ _ _ 0 (envEmptyU32_size_eb _),
            hPushEnd32 _ _ _ 0 (envEmptyU32_size_eb _), hPushEnd32 _ _ _ 0 (envEmptyU32_size_eb _)]
      refine ⟨rfl, hns, hadd1, hInv', rfl, rfl, rfl, rfl, rfl, rfl, hAgree,
              by change ea'.readPageFieldBody totalSize 0 = info; rw [hReadNew 0]; rfl,
              by change ea'.readPageFieldBody totalSize 1 = a0; rw [hReadNew 1]; rfl,
              by change ea'.readPageFieldBody totalSize 2 = a1; rw [hReadNew 2]; rfl,
              by change ea'.readPageFieldBody totalSize 4 = mLo; rw [hReadNew 4]; rfl,
              by change ea'.readPageFieldBody totalSize 5 = mHi; rw [hReadNew 5]; rfl⟩

/-- Master lemma: extending `ce.exprs` with auxiliary pool appends (same `pages`/`totalSize`)
preserves `EnvSoAInv` and yields `ConIxEnvExt`. -/
theorem envSoAInv_with_exprs_aux {ce : ConIxEnv} {ea' : EnvExprSoA}
    (hce : EnvSoAInv ce)
    (hext : ConIxEnvExt ce { ce with exprs := ea' })
    (hp' : EnvExprPagesInv ea')
    (htot : ea'.totalSize = ce.exprs.totalSize) :
    EnvSoAInv { ce with exprs := ea' } := by
  let ce' : ConIxEnv := { ce with exprs := ea' }
  have hScrL : (ConIxArena.ofEnv ce' 64 64).scratchLvls = (ConIxArena.ofEnv ce 64 64).scratchLvls := rfl
  have hScrE : (ConIxArena.ofEnv ce' 64 64).scratchExprs = (ConIxArena.ofEnv ce 64 64).scratchExprs := rfl
  have hwf' : ce'.wellFormed :=
    ⟨hce.wf.1, hce.wf.2.1, hce.wf.2.2.1, hce.wf.2.2.2.1, hp'.totalGe2, hp'.totalLtMax,
     by change infoIsProofFast (ea'.infoAt blankHandle) = true; rw [hp'.blankInfo]; decide,
     hce.wf.2.2.2.2.2.2.2⟩
  have hliveL : ∀ u, LiveLvlHandle (ConIxArena.ofEnv ce' 64 64) u ↔ LiveLvlHandle (ConIxArena.ofEnv ce 64 64) u := by
    intro u; unfold LiveLvlHandle; simp only [env_ofEnv, hScrL, ce']
  have hrealE : ∀ e, RealExprHandle (ConIxArena.ofEnv ce' 64 64) e ↔ RealExprHandle (ConIxArena.ofEnv ce 64 64) e := by
    intro e; unfold RealExprHandle; simp only [env_ofEnv, hScrE, ce', htot]
  have hlEq : ∀ u, (ConIxArena.ofEnv ce' 64 64).lvlInfo u = (ConIxArena.ofEnv ce 64 64).lvlInfo u ∧
      (ConIxArena.ofEnv ce' 64 64).lvlArg0 u = (ConIxArena.ofEnv ce 64 64).lvlArg0 u ∧
      (ConIxArena.ofEnv ce' 64 64).lvlArg1 u = (ConIxArena.ofEnv ce 64 64).lvlArg1 u := by
    intro u; unfold ConIxArena.lvlInfo ConIxArena.lvlArg0 ConIxArena.lvlArg1
    simp only [env_ofEnv, hScrL, ce', and_self]
  have hLC : ArenaLvlClosed (ConIxArena.ofEnv ce' 64 64) := by
    intro u hu
    have hcl := hce.lvlClosed u ((hliveL u).mp hu)
    have ag := hlEq u
    refine ⟨fun h => (hliveL _).mpr (by rw [ag.2.1]; exact hcl.1 (by unfold ConIxArena.lvlTag at h ⊢; rw [← ag.1]; exact h)),
            fun h => let ⟨c0, c1⟩ := hcl.2 (by unfold ConIxArena.lvlTag at h ⊢; rw [← ag.1]; exact h)
              ⟨(hliveL _).mpr (by rw [ag.2.1]; exact c0), (hliveL _).mpr (by rw [ag.2.2]; exact c1)⟩⟩
  have hlBack : ∀ u L, LvlDenotes (ConIxArena.ofEnv ce' 64 64) u L → LvlDenotes (ConIxArena.ofEnv ce 64 64) u L := by
    intro u L hd; induction hd with
    | @zero u hl ht => exact .zero ((hliveL u).mp hl) (by unfold ConIxArena.lvlTag at ht ⊢; rw [← (hlEq u).1]; exact ht)
    | @succ u x L' hl ht ha0 _ ih =>
      exact .succ ((hliveL u).mp hl) (by unfold ConIxArena.lvlTag at ht ⊢; rw [← (hlEq u).1]; exact ht) ((hlEq u).2.1.symm.trans ha0) ih
    | @max u x y Lx Ly hl ht ha0 ha1 _ _ ih0 ih1 =>
      exact .max ((hliveL u).mp hl) (by unfold ConIxArena.lvlTag at ht ⊢; rw [← (hlEq u).1]; exact ht)
        ((hlEq u).2.1.symm.trans ha0) ((hlEq u).2.2.symm.trans ha1) ih0 ih1
    | @imax u x y Lx Ly hl ht ha0 ha1 _ _ ih0 ih1 =>
      exact .imax ((hliveL u).mp hl) (by unfold ConIxArena.lvlTag at ht ⊢; rw [← (hlEq u).1]; exact ht)
        ((hlEq u).2.1.symm.trans ha0) ((hlEq u).2.2.symm.trans ha1) ih0 ih1
    | @param u p hl ht ha0 =>
      exact .param ((hliveL u).mp hl) (by unfold ConIxArena.lvlTag at ht ⊢; rw [← (hlEq u).1]; exact ht) ((hlEq u).2.1.symm.trans ha0)
  have hLF : LvlFlagsSound (ConIxArena.ofEnv ce' 64 64) := by
    intro u L hd
    have hf := hce.lvlFlags (hlBack u L hd)
    unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlIsNeverZero ConIxArena.lvlHasParam ConIxArena.lvlFlags at hf ⊢
    rw [(hlEq u).1]; exact hf
  have hEC : ArenaExprClosed (ConIxArena.ofEnv ce' 64 64) := by
    intro e hr
    have hr0 := (hrealE e).mp hr
    have hcl := hce.exprClosed e hr0
    have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
      (by simpa [env_ofEnv] using hext) hScrE hr0
    have ht : (ConIxArena.ofEnv ce' 64 64).exprTag e = (ConIxArena.ofEnv ce 64 64).exprTag e := by
      unfold ConIxArena.exprTag; rw [ag.1]
    rw [ht, ag.2.1, ag.2.2.1]
    refine ⟨fun h => (hrealE _).mpr (hcl.1 h),
            fun h => (hliveL _).mpr (hcl.2.1 h),
            fun h => (hliveL _).mpr (hcl.2.2.1 h),
            fun h => let ⟨hsl, hel⟩ := hcl.2.2.2.1 h
              ⟨liveLvlSlice_of_envExt (by simpa [env_ofEnv] using hext) hScrE hsl, fun i hi => by
                have hEl : (ConIxArena.ofEnv ce' 64 64).lvlSliceElemAt ((ConIxArena.ofEnv ce 64 64).exprArg1 e) i =
                    (ConIxArena.ofEnv ce 64 64).lvlSliceElemAt ((ConIxArena.ofEnv ce 64 64).exprArg1 e) i := by
                  unfold ConIxArena.lvlSliceElemAt; unfold LiveLvlSlice at hsl; dsimp only at hsl ⊢
                  cases hb : Nat.ble 0x02000000 (lvlSliceStart ((ConIxArena.ofEnv ce 64 64).exprArg1 e)) with
                  | true => simp [hScrE]
                  | false =>
                    simp only [hb, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hsl ⊢
                    exact congrArg (· ||| 0) (hext.lvlSlicesAgree _ (by omega))
                rw [hEl]; exact (hliveL _).mpr (hel i hi)⟩,
            fun h => let ⟨c0, c1⟩ := hcl.2.2.2.2.1 h; ⟨(hrealE _).mpr c0, (hrealE _).mpr c1⟩,
            fun h => let ⟨c0, cx, cx0, cx1⟩ := hcl.2.2.2.2.2.1 h
              have hxEq : (ConIxArena.ofEnv ce' 64 64).extra0At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) =
                  (ConIxArena.ofEnv ce 64 64).extra0At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) ∧
                  (ConIxArena.ofEnv ce' 64 64).extra1At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) =
                  (ConIxArena.ofEnv ce 64 64).extra1At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) := by
                unfold LiveExtraHandle at cx; unfold ConIxArena.extra0At ConIxArena.extra1At
                cases hs : isScratchHandle ((ConIxArena.ofEnv ce 64 64).exprArg1 e) with
                | true => simp [hScrE]
                | false =>
                  simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at cx ⊢
                  have ax := hext.extraAgree _ cx.1
                  exact ⟨congrArg (· ||| 0) ax.1, congrArg (· ||| 0) ax.2⟩
              ⟨(hrealE _).mpr c0, liveExtra_of_envExt (by simpa [env_ofEnv] using hext) hScrE cx,
               by rw [hxEq.1]; exact (hrealE _).mpr cx0, by rw [hxEq.2]; exact (hrealE _).mpr cx1⟩,
            fun h => liveNat_of_envExt (by simpa [env_ofEnv] using hext) hScrE (hcl.2.2.2.2.2.2.1 h),
            fun h => liveStr_of_envExt (by simpa [env_ofEnv] using hext) hScrE (hcl.2.2.2.2.2.2.2.1 h),
            fun h => let ⟨cx, cx1⟩ := hcl.2.2.2.2.2.2.2.2 h
              have hx1 : (ConIxArena.ofEnv ce' 64 64).extra1At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) =
                  (ConIxArena.ofEnv ce 64 64).extra1At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) := by
                unfold LiveExtraHandle at cx; unfold ConIxArena.extra1At
                cases hs : isScratchHandle ((ConIxArena.ofEnv ce 64 64).exprArg1 e) with
                | true => simp [hScrE]
                | false =>
                  simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at cx ⊢
                  exact congrArg (· ||| 0) (hext.extraAgree _ cx.1).2
              ⟨liveExtra_of_envExt (by simpa [env_ofEnv] using hext) hScrE cx,
               by rw [hx1]; exact (hrealE _).mpr cx1⟩⟩
  have heBack : ∀ e E, ExprDenotes (ConIxArena.ofEnv ce' 64 64) e E → ExprDenotes (ConIxArena.ofEnv ce 64 64) e E := by
    intro e E hd
    induction hd with
    | @bvar e idx hr ht ha0 =>
      have hr0 := (hrealE e).mp hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      exact .bvar hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht) (ag.2.1.symm.trans ha0)
    | @fvar e fid ty Ty hr ht ha0 ha1 _ ih =>
      have hr0 := (hrealE e).mp hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      exact .fvar hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht) (ag.2.1.symm.trans ha0) (ag.2.2.1.symm.trans ha1) ih
    | @sort e u L hr ht ha0 hu =>
      have hr0 := (hrealE e).mp hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      exact .sort hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht) (ag.2.1.symm.trans ha0) (hlBack u L hu)
    | @const0 e cid hr ht ha0 =>
      have hr0 := (hrealE e).mp hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have hk : (ConIxArena.ofEnv ce' 64 64).env.keyOfCid cid = (ConIxArena.ofEnv ce 64 64).env.keyOfCid cid := by
        simp only [env_ofEnv, ce', ConIxEnv.keyOfCid]
      rw [hk]
      exact .const0 hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht) (ag.2.1.symm.trans ha0)
    | @const1 e cid u L hr ht ha0 ha1 hu =>
      have hr0 := (hrealE e).mp hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have hk : (ConIxArena.ofEnv ce' 64 64).env.keyOfCid cid = (ConIxArena.ofEnv ce 64 64).env.keyOfCid cid := by
        simp only [env_ofEnv, ce', ConIxEnv.keyOfCid]
      rw [hk]
      exact .const1 hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht)
        (ag.2.1.symm.trans ha0) (ag.2.2.1.symm.trans ha1) (hlBack u L hu)
    | @const e cid p us hr ht ha0 ha1 _ hlen hus =>
      have hr0 := (hrealE e).mp hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht0 : (ConIxArena.ofEnv ce 64 64).exprTag e = etagConst := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
      have ha1' : (ConIxArena.ofEnv ce 64 64).exprArg1 e = p := ag.2.2.1.symm.trans ha1
      obtain ⟨hsl0, _⟩ := (hce.exprClosed e hr0).2.2.2.1 ht0
      rw [ha1'] at hsl0
      have hk : (ConIxArena.ofEnv ce' 64 64).env.keyOfCid cid = (ConIxArena.ofEnv ce 64 64).env.keyOfCid cid := by
        simp only [env_ofEnv, ce', ConIxEnv.keyOfCid]
      rw [hk]
      refine .const hr0 ht0 (ag.2.1.symm.trans ha0) ha1' hsl0 hlen (fun i hi => ?_)
      have hEl : (ConIxArena.ofEnv ce' 64 64).lvlSliceElemAt p i = (ConIxArena.ofEnv ce 64 64).lvlSliceElemAt p i := by
        unfold ConIxArena.lvlSliceElemAt; unfold LiveLvlSlice at hsl0; dsimp only at hsl0 ⊢
        cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
        | true => simp [hScrE]
        | false =>
          simp only [hb, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hsl0 ⊢
          exact congrArg (· ||| 0) (hext.lvlSlicesAgree _ (by omega))
      exact hlBack _ _ (hEl ▸ hus i hi)
    | @app e f x F X hr ht ha0 ha1 _ _ ih0 ih1 =>
      have hr0 := (hrealE e).mp hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      exact .app hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht) (ag.2.1.symm.trans ha0) (ag.2.2.1.symm.trans ha1) ih0 ih1
    | @lam e dom bd Dom Bd hr ht ha0 ha1 _ _ ih0 ih1 =>
      have hr0 := (hrealE e).mp hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have hpw : (ConIxArena.ofEnv ce' 64 64).exprPwCode e = (ConIxArena.ofEnv ce 64 64).exprPwCode e := by
        unfold ConIxArena.exprPwCode; rw [ag.1]
      rw [hpw]
      exact .lam hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht) (ag.2.1.symm.trans ha0) (ag.2.2.1.symm.trans ha1) ih0 ih1
    | @forallE e dom bd Dom Bd hr ht ha0 ha1 _ _ ih0 ih1 =>
      have hr0 := (hrealE e).mp hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have hpw : (ConIxArena.ofEnv ce' 64 64).exprPwCode e = (ConIxArena.ofEnv ce 64 64).exprPwCode e := by
        unfold ConIxArena.exprPwCode; rw [ag.1]
      rw [hpw]
      exact .forallE hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht) (ag.2.1.symm.trans ha0) (ag.2.2.1.symm.trans ha1) ih0 ih1
    | @letE e ty ex v b Ty V B hr ht ha0 ha1 _ hx0 hx1 _ _ _ iht ihv ihb =>
      have hr0 := (hrealE e).mp hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht0 : (ConIxArena.ofEnv ce 64 64).exprTag e = etagLetE := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
      have ha1' : (ConIxArena.ofEnv ce 64 64).exprArg1 e = ex := ag.2.2.1.symm.trans ha1
      have hcx := ha1' ▸ (hce.exprClosed e hr0).2.2.2.2.2.1 ht0 |>.2.1
      have hxEq : (ConIxArena.ofEnv ce' 64 64).extra0At ex = (ConIxArena.ofEnv ce 64 64).extra0At ex ∧
          (ConIxArena.ofEnv ce' 64 64).extra1At ex = (ConIxArena.ofEnv ce 64 64).extra1At ex := by
        unfold LiveExtraHandle at hcx; unfold ConIxArena.extra0At ConIxArena.extra1At
        cases hs : isScratchHandle ex with
        | true => simp [hScrE]
        | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hcx ⊢
          have ax := hext.extraAgree ex.toNat hcx.1
          exact ⟨congrArg (· ||| 0) ax.1, congrArg (· ||| 0) ax.2⟩
      exact .letE hr0 ht0 (ag.2.1.symm.trans ha0) ha1' hcx (hxEq.1.symm.trans hx0) (hxEq.2.symm.trans hx1) iht ihv ihb
    | @natImm e lo hi hr ht ha0 ha1 =>
      have hr0 := (hrealE e).mp hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      exact .natImm hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht) (ag.2.1.symm.trans ha0) (ag.2.2.1.symm.trans ha1)
    | @natBig e nh hr ht ha0 _ =>
      have hr0 := (hrealE e).mp hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht0 : (ConIxArena.ofEnv ce 64 64).exprTag e = etagNatBig := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
      have ha0' : (ConIxArena.ofEnv ce 64 64).exprArg0 e = nh := ag.2.1.symm.trans ha0
      have hnat0 := ha0' ▸ (hce.exprClosed e hr0).2.2.2.2.2.2.1 ht0
      have hne : (ConIxArena.ofEnv ce' 64 64).natPoolAt nh = (ConIxArena.ofEnv ce 64 64).natPoolAt nh := by
        unfold LiveNatHandle at hnat0; unfold ConIxArena.natPoolAt
        cases hs : isScratchHandle nh with
        | true => simp [hScrE]
        | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hnat0 ⊢
          exact hext.natAgree nh.toNat hnat0
      rw [hne]
      exact .natBig hr0 ht0 ha0' hnat0
    | @strLit e sh len hr ht ha0 ha1 _ =>
      have hr0 := (hrealE e).mp hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht0 : (ConIxArena.ofEnv ce 64 64).exprTag e = etagStrLit := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
      have ha0' : (ConIxArena.ofEnv ce 64 64).exprArg0 e = sh := ag.2.1.symm.trans ha0
      have ha1' : (ConIxArena.ofEnv ce 64 64).exprArg1 e = len := ag.2.2.1.symm.trans ha1
      have hstr0 := ha0' ▸ ha1' ▸ (hce.exprClosed e hr0).2.2.2.2.2.2.2.1 ht0
      have hstreq : (ConIxArena.ofEnv ce' 64 64).strLitToString e = (ConIxArena.ofEnv ce 64 64).strLitToString e := by
        unfold ConIxArena.strLitToString; dsimp only
        rw [ag.2.1, ag.2.2.1, ha0', ha1']
        have hoff : (ConIxArena.ofEnv ce' 64 64).strOffAt sh = (ConIxArena.ofEnv ce 64 64).strOffAt sh := by
          unfold LiveStrHandle at hstr0; unfold ConIxArena.strOffAt
          cases hs : isScratchHandle sh with
          | true => simp [hScrE]
          | false =>
            simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hstr0 ⊢
            exact congrArg (· ||| 0) (hext.strOffAgree sh.toNat hstr0.1)
        rw [hoff]
        have hloop : ∀ r k acc, k + r = len.toNat →
            ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce' 64 64) (isScratchHandle sh) ((ConIxArena.ofEnv ce 64 64).strOffAt sh).toNat len.toNat r k acc =
            ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce 64 64) (isScratchHandle sh) ((ConIxArena.ofEnv ce 64 64).strOffAt sh).toNat len.toNat r k acc := by
          intro r; induction r with
          | zero => intro _ _ _; rfl
          | succ r ih =>
            intro k acc hkr; unfold ConIxArena.strLitBytesLoop
            have hnb : Nat.ble len.toNat k = false := by
              cases hb : Nat.ble len.toNat k with
              | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega
            simp only [hnb, Bool.false_eq_true, ↓reduceIte]
            have hb : (ConIxArena.ofEnv ce' 64 64).strByteAt (isScratchHandle sh) (((ConIxArena.ofEnv ce 64 64).strOffAt sh).toNat + k) =
                (ConIxArena.ofEnv ce 64 64).strByteAt (isScratchHandle sh) (((ConIxArena.ofEnv ce 64 64).strOffAt sh).toNat + k) := by
              unfold ConIxArena.strByteAt; unfold LiveStrHandle at hstr0
              cases hs : isScratchHandle sh with
              | true => simp [hScrE]
              | false =>
                simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hstr0 ⊢
                exact congrArg (· ||| (0 : UInt8)) (hext.strBytesAgree (((ConIxArena.ofEnv ce 64 64).strOffAt sh).toNat + k) (by omega))
            rw [hb]; exact ih (k + 1) _ (by omega)
        rw [hloop len.toNat 0 ByteArray.empty (Nat.zero_add _)]
      rw [hstreq]
      exact .strLit hr0 ht0 ha0' ha1' hstr0
    | @proj e scid ex fidx sub Sub hr ht ha0 ha1 _ hx0 hx1 _ ih =>
      have hr0 := (hrealE e).mp hr
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht0 : (ConIxArena.ofEnv ce 64 64).exprTag e = etagProj := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
      have ha1' : (ConIxArena.ofEnv ce 64 64).exprArg1 e = ex := ag.2.2.1.symm.trans ha1
      have hcx := ha1' ▸ (hce.exprClosed e hr0).2.2.2.2.2.2.2.2 ht0 |>.1
      have hxEq : (ConIxArena.ofEnv ce' 64 64).extra0At ex = (ConIxArena.ofEnv ce 64 64).extra0At ex ∧
          (ConIxArena.ofEnv ce' 64 64).extra1At ex = (ConIxArena.ofEnv ce 64 64).extra1At ex := by
        unfold LiveExtraHandle at hcx; unfold ConIxArena.extra0At ConIxArena.extra1At
        cases hs : isScratchHandle ex with
        | true => simp [hScrE]
        | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hcx ⊢
          have ax := hext.extraAgree ex.toNat hcx.1
          exact ⟨congrArg (· ||| 0) ax.1, congrArg (· ||| 0) ax.2⟩
      have hk : (ConIxArena.ofEnv ce' 64 64).env.keyOfCid scid = (ConIxArena.ofEnv ce 64 64).env.keyOfCid scid := by
        simp only [env_ofEnv, ce', ConIxEnv.keyOfCid]
      rw [hk]
      exact .proj hr0 ht0 (ag.2.1.symm.trans ha0) ha1' hcx (hxEq.1.symm.trans hx0) (hxEq.2.symm.trans hx1) ih
  refine ⟨hwf', hce.lvlsMax, hp', hLC, hLF, hEC, fun {e E} hd => ?_⟩
  have hd0 := heBack e E hd
  have hm := hce.metaOk hd0
  have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
    (by simpa [env_ofEnv] using hext) hScrE hd0.real
  exact ⟨by rw [ag.2.2.2.1, ag.2.2.2.2]; exact hm.mask,
         by unfold ConIxArena.exprBVarBound; rw [ag.1]; exact hm.bvb,
         by unfold ConIxArena.exprHasFVar; rw [ag.1]; exact hm.noFVar,
         by unfold ConIxArena.exprHasLP; rw [ag.1]; exact hm.noLP,
         fun hpf => by
           rw [env_ofEnv]
           have hpf0 : (ConIxArena.ofEnv ce 64 64).exprIsProofFast e = true := by
             unfold ConIxArena.exprIsProofFast at hpf ⊢; rw [← ag.1]; exact hpf
           have hp0 := hm.proofFast hpf0; rw [env_ofEnv] at hp0
           exact proofFastSpec_of_same_consts_keys (ce₂ := ce') rfl rfl hp0⟩

/-- Master lemma: appending ONE new Phase-A expression node at `id = ce.exprs.totalSize`
preserves `EnvSoAInv` and yields `ConIxEnvExt`. -/
theorem envSoAInv_extend_one_expr {ce : ConIxEnv} {ea' : EnvExprSoA} {Enew : Expr .anon}
    (hce : EnvSoAInv ce) (hp' : EnvExprPagesInv ea')
    (htot : ea'.totalSize.toNat = ce.exprs.totalSize.toNat + 1)
    (hext : ConIxEnvExt ce { ce with exprs := ea' })
    (hden : ExprDenotes (ConIxArena.ofEnv { ce with exprs := ea' } 64 64) ce.exprs.totalSize Enew)
    (hmeta : ExprMetaOk (ConIxArena.ofEnv { ce with exprs := ea' } 64 64) ce.exprs.totalSize Enew)
    (hnewCl :
      let a' := ConIxArena.ofEnv { ce with exprs := ea' } 64 64
      let id := ce.exprs.totalSize
      (a'.exprTag id = etagFVar → RealExprHandle a' (a'.exprArg1 id)) ∧
      (a'.exprTag id = etagSort → LiveLvlHandle a' (a'.exprArg0 id)) ∧
      (a'.exprTag id = etagConst1 → LiveLvlHandle a' (a'.exprArg1 id)) ∧
      (a'.exprTag id = etagConst → LiveLvlSlice a' (a'.exprArg1 id) ∧
        ∀ i < lvlSliceLen (a'.exprArg1 id), LiveLvlHandle a' (a'.lvlSliceElemAt (a'.exprArg1 id) i)) ∧
      ((a'.exprTag id = etagApp ∨ a'.exprTag id = etagLam ∨ a'.exprTag id = etagForallE) →
        RealExprHandle a' (a'.exprArg0 id) ∧ RealExprHandle a' (a'.exprArg1 id)) ∧
      (a'.exprTag id = etagLetE →
        RealExprHandle a' (a'.exprArg0 id) ∧ LiveExtraHandle a' (a'.exprArg1 id) ∧
        RealExprHandle a' (a'.extra0At (a'.exprArg1 id)) ∧ RealExprHandle a' (a'.extra1At (a'.exprArg1 id))) ∧
      (a'.exprTag id = etagNatBig → LiveNatHandle a' (a'.exprArg0 id)) ∧
      (a'.exprTag id = etagStrLit → LiveStrHandle a' (a'.exprArg0 id) (a'.exprArg1 id).toNat) ∧
      (a'.exprTag id = etagProj →
        LiveExtraHandle a' (a'.exprArg1 id) ∧ RealExprHandle a' (a'.extra1At (a'.exprArg1 id)))) :
    EnvSoAInv { ce with exprs := ea' } := by
  let ce' : ConIxEnv := { ce with exprs := ea' }
  have hScrL : (ConIxArena.ofEnv ce' 64 64).scratchLvls = (ConIxArena.ofEnv ce 64 64).scratchLvls := rfl
  have hScrE : (ConIxArena.ofEnv ce' 64 64).scratchExprs = (ConIxArena.ofEnv ce 64 64).scratchExprs := rfl
  have hwf' : ce'.wellFormed :=
    ⟨hce.wf.1, hce.wf.2.1, hce.wf.2.2.1, hce.wf.2.2.2.1, hp'.totalGe2, hp'.totalLtMax,
     by change infoIsProofFast (ea'.infoAt blankHandle) = true; rw [hp'.blankInfo]; decide,
     hce.wf.2.2.2.2.2.2.2⟩
  have hliveL : ∀ u, LiveLvlHandle (ConIxArena.ofEnv ce' 64 64) u ↔ LiveLvlHandle (ConIxArena.ofEnv ce 64 64) u := by
    intro u; unfold LiveLvlHandle; simp only [env_ofEnv, hScrL, ce']
  have hlEq : ∀ u, (ConIxArena.ofEnv ce' 64 64).lvlInfo u = (ConIxArena.ofEnv ce 64 64).lvlInfo u ∧
      (ConIxArena.ofEnv ce' 64 64).lvlArg0 u = (ConIxArena.ofEnv ce 64 64).lvlArg0 u ∧
      (ConIxArena.ofEnv ce' 64 64).lvlArg1 u = (ConIxArena.ofEnv ce 64 64).lvlArg1 u := by
    intro u; unfold ConIxArena.lvlInfo ConIxArena.lvlArg0 ConIxArena.lvlArg1
    simp only [env_ofEnv, hScrL, ce', and_self]
  have hLC : ArenaLvlClosed (ConIxArena.ofEnv ce' 64 64) := by
    intro u hu
    have hcl := hce.lvlClosed u ((hliveL u).mp hu)
    have ag := hlEq u
    refine ⟨fun h => (hliveL _).mpr (by rw [ag.2.1]; exact hcl.1 (by unfold ConIxArena.lvlTag at h ⊢; rw [← ag.1]; exact h)),
            fun h => let ⟨c0, c1⟩ := hcl.2 (by unfold ConIxArena.lvlTag at h ⊢; rw [← ag.1]; exact h)
              ⟨(hliveL _).mpr (by rw [ag.2.1]; exact c0), (hliveL _).mpr (by rw [ag.2.2]; exact c1)⟩⟩
  have hlBack : ∀ u L, LvlDenotes (ConIxArena.ofEnv ce' 64 64) u L → LvlDenotes (ConIxArena.ofEnv ce 64 64) u L := by
    intro u L hd; induction hd with
    | @zero u hl ht => exact .zero ((hliveL u).mp hl) (by unfold ConIxArena.lvlTag at ht ⊢; rw [← (hlEq u).1]; exact ht)
    | @succ u x L' hl ht ha0 _ ih =>
      exact .succ ((hliveL u).mp hl) (by unfold ConIxArena.lvlTag at ht ⊢; rw [← (hlEq u).1]; exact ht) ((hlEq u).2.1.symm.trans ha0) ih
    | @max u x y Lx Ly hl ht ha0 ha1 _ _ ih0 ih1 =>
      exact .max ((hliveL u).mp hl) (by unfold ConIxArena.lvlTag at ht ⊢; rw [← (hlEq u).1]; exact ht)
        ((hlEq u).2.1.symm.trans ha0) ((hlEq u).2.2.symm.trans ha1) ih0 ih1
    | @imax u x y Lx Ly hl ht ha0 ha1 _ _ ih0 ih1 =>
      exact .imax ((hliveL u).mp hl) (by unfold ConIxArena.lvlTag at ht ⊢; rw [← (hlEq u).1]; exact ht)
        ((hlEq u).2.1.symm.trans ha0) ((hlEq u).2.2.symm.trans ha1) ih0 ih1
    | @param u p hl ht ha0 =>
      exact .param ((hliveL u).mp hl) (by unfold ConIxArena.lvlTag at ht ⊢; rw [← (hlEq u).1]; exact ht) ((hlEq u).2.1.symm.trans ha0)
  have hLF : LvlFlagsSound (ConIxArena.ofEnv ce' 64 64) := by
    intro u L hd
    have hf := hce.lvlFlags (hlBack u L hd)
    unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlIsNeverZero ConIxArena.lvlHasParam ConIxArena.lvlFlags at hf ⊢
    rw [(hlEq u).1]; exact hf
  have hSplit : ∀ e, RealExprHandle (ConIxArena.ofEnv ce' 64 64) e →
      RealExprHandle (ConIxArena.ofEnv ce 64 64) e ∨ e = ce.exprs.totalSize := by
    intro e hr
    have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    by_cases hlt : e.toNat < ce.exprs.totalSize.toNat
    · exact Or.inl ((ofEnv_realExpr_iff 64 64 e).mpr ⟨hns, h1, hlt⟩)
    · exact Or.inr (u32_eq_of_toNat_eq (by dsimp [ce'] at h2; omega))
  have hEC : ArenaExprClosed (ConIxArena.ofEnv ce' 64 64) := by
    intro e hr
    rcases hSplit e hr with hr0 | rfl
    · have hcl := hce.exprClosed e hr0
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht : (ConIxArena.ofEnv ce' 64 64).exprTag e = (ConIxArena.ofEnv ce 64 64).exprTag e := by
        unfold ConIxArena.exprTag; rw [ag.1]
      rw [ht, ag.2.1, ag.2.2.1]
      refine ⟨fun h => realExpr_of_envExt (by simpa [env_ofEnv] using hext) hScrE (hcl.1 h),
              fun h => (hliveL _).mpr (hcl.2.1 h),
              fun h => (hliveL _).mpr (hcl.2.2.1 h),
              fun h => let ⟨hsl, hel⟩ := hcl.2.2.2.1 h
                ⟨liveLvlSlice_of_envExt (by simpa [env_ofEnv] using hext) hScrE hsl, fun i hi => by
                  have hEl : (ConIxArena.ofEnv ce' 64 64).lvlSliceElemAt ((ConIxArena.ofEnv ce 64 64).exprArg1 e) i =
                      (ConIxArena.ofEnv ce 64 64).lvlSliceElemAt ((ConIxArena.ofEnv ce 64 64).exprArg1 e) i := by
                    unfold ConIxArena.lvlSliceElemAt; unfold LiveLvlSlice at hsl; dsimp only at hsl ⊢
                    cases hb : Nat.ble 0x02000000 (lvlSliceStart ((ConIxArena.ofEnv ce 64 64).exprArg1 e)) with
                    | true => simp [hScrE]
                    | false =>
                      simp only [hb, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hsl ⊢
                      exact congrArg (· ||| 0) (hext.lvlSlicesAgree _ (by omega))
                  rw [hEl]; exact (hliveL _).mpr (hel i hi)⟩,
              fun h => let ⟨c0, c1⟩ := hcl.2.2.2.2.1 h
                ⟨realExpr_of_envExt (by simpa [env_ofEnv] using hext) hScrE c0,
                 realExpr_of_envExt (by simpa [env_ofEnv] using hext) hScrE c1⟩,
              fun h => let ⟨c0, cx, cx0, cx1⟩ := hcl.2.2.2.2.2.1 h
                have hxEq : (ConIxArena.ofEnv ce' 64 64).extra0At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) =
                    (ConIxArena.ofEnv ce 64 64).extra0At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) ∧
                    (ConIxArena.ofEnv ce' 64 64).extra1At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) =
                    (ConIxArena.ofEnv ce 64 64).extra1At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) := by
                  unfold LiveExtraHandle at cx; unfold ConIxArena.extra0At ConIxArena.extra1At
                  cases hs : isScratchHandle ((ConIxArena.ofEnv ce 64 64).exprArg1 e) with
                  | true => simp [hScrE]
                  | false =>
                    simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at cx ⊢
                    have ax := hext.extraAgree _ cx.1
                    exact ⟨congrArg (· ||| 0) ax.1, congrArg (· ||| 0) ax.2⟩
                ⟨realExpr_of_envExt (by simpa [env_ofEnv] using hext) hScrE c0,
                 liveExtra_of_envExt (by simpa [env_ofEnv] using hext) hScrE cx,
                 by rw [hxEq.1]; exact realExpr_of_envExt (by simpa [env_ofEnv] using hext) hScrE cx0,
                 by rw [hxEq.2]; exact realExpr_of_envExt (by simpa [env_ofEnv] using hext) hScrE cx1⟩,
              fun h => liveNat_of_envExt (by simpa [env_ofEnv] using hext) hScrE (hcl.2.2.2.2.2.2.1 h),
              fun h => liveStr_of_envExt (by simpa [env_ofEnv] using hext) hScrE (hcl.2.2.2.2.2.2.2.1 h),
              fun h => let ⟨cx, cx1⟩ := hcl.2.2.2.2.2.2.2.2 h
                have hx1 : (ConIxArena.ofEnv ce' 64 64).extra1At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) =
                    (ConIxArena.ofEnv ce 64 64).extra1At ((ConIxArena.ofEnv ce 64 64).exprArg1 e) := by
                  unfold LiveExtraHandle at cx; unfold ConIxArena.extra1At
                  cases hs : isScratchHandle ((ConIxArena.ofEnv ce 64 64).exprArg1 e) with
                  | true => simp [hScrE]
                  | false =>
                    simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at cx ⊢
                    exact congrArg (· ||| 0) (hext.extraAgree _ cx.1).2
                ⟨liveExtra_of_envExt (by simpa [env_ofEnv] using hext) hScrE cx,
                 by rw [hx1]; exact realExpr_of_envExt (by simpa [env_ofEnv] using hext) hScrE cx1⟩⟩
    · exact hnewCl
  have heBack : ∀ e E, ExprDenotes (ConIxArena.ofEnv ce' 64 64) e E →
      RealExprHandle (ConIxArena.ofEnv ce 64 64) e → ExprDenotes (ConIxArena.ofEnv ce 64 64) e E := by
    intro e E hd
    induction hd with
    | @bvar e idx _ ht ha0 =>
      intro hr0
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      exact .bvar hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht) (ag.2.1.symm.trans ha0)
    | @fvar e fid ty Ty _ ht ha0 ha1 _ ih =>
      intro hr0
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht0 : (ConIxArena.ofEnv ce 64 64).exprTag e = etagFVar := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
      have ha1' : (ConIxArena.ofEnv ce 64 64).exprArg1 e = ty := ag.2.2.1.symm.trans ha1
      exact .fvar hr0 ht0 (ag.2.1.symm.trans ha0) ha1' (ih (ha1' ▸ (hce.exprClosed e hr0).1 ht0))
    | @sort e u L _ ht ha0 hu =>
      intro hr0
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      exact .sort hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht) (ag.2.1.symm.trans ha0) (hlBack u L hu)
    | @const0 e cid _ ht ha0 =>
      intro hr0
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have hk : (ConIxArena.ofEnv ce' 64 64).env.keyOfCid cid = (ConIxArena.ofEnv ce 64 64).env.keyOfCid cid := by
        simp only [env_ofEnv, ce', ConIxEnv.keyOfCid]
      rw [hk]
      exact .const0 hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht) (ag.2.1.symm.trans ha0)
    | @const1 e cid u L _ ht ha0 ha1 hu =>
      intro hr0
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have hk : (ConIxArena.ofEnv ce' 64 64).env.keyOfCid cid = (ConIxArena.ofEnv ce 64 64).env.keyOfCid cid := by
        simp only [env_ofEnv, ce', ConIxEnv.keyOfCid]
      rw [hk]
      exact .const1 hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht)
        (ag.2.1.symm.trans ha0) (ag.2.2.1.symm.trans ha1) (hlBack u L hu)
    | @const e cid p us _ ht ha0 ha1 _ hlen hus =>
      intro hr0
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht0 : (ConIxArena.ofEnv ce 64 64).exprTag e = etagConst := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
      have ha1' : (ConIxArena.ofEnv ce 64 64).exprArg1 e = p := ag.2.2.1.symm.trans ha1
      obtain ⟨hsl0, _⟩ := (hce.exprClosed e hr0).2.2.2.1 ht0
      rw [ha1'] at hsl0
      have hk : (ConIxArena.ofEnv ce' 64 64).env.keyOfCid cid = (ConIxArena.ofEnv ce 64 64).env.keyOfCid cid := by
        simp only [env_ofEnv, ce', ConIxEnv.keyOfCid]
      rw [hk]
      refine .const hr0 ht0 (ag.2.1.symm.trans ha0) ha1' hsl0 hlen (fun i hi => ?_)
      have hEl : (ConIxArena.ofEnv ce' 64 64).lvlSliceElemAt p i = (ConIxArena.ofEnv ce 64 64).lvlSliceElemAt p i := by
        unfold ConIxArena.lvlSliceElemAt; unfold LiveLvlSlice at hsl0; dsimp only at hsl0 ⊢
        cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
        | true => simp [hScrE]
        | false =>
          simp only [hb, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hsl0 ⊢
          exact congrArg (· ||| 0) (hext.lvlSlicesAgree _ (by omega))
      exact hlBack _ _ (hEl ▸ hus i hi)
    | @app e f x F X _ ht ha0 ha1 _ _ ih0 ih1 =>
      intro hr0
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht0 : (ConIxArena.ofEnv ce 64 64).exprTag e = etagApp := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
      have ha0' : (ConIxArena.ofEnv ce 64 64).exprArg0 e = f := ag.2.1.symm.trans ha0
      have ha1' : (ConIxArena.ofEnv ce 64 64).exprArg1 e = x := ag.2.2.1.symm.trans ha1
      have ⟨c0, c1⟩ := (hce.exprClosed e hr0).2.2.2.2.1 (Or.inl ht0)
      exact .app hr0 ht0 ha0' ha1' (ih0 (ha0' ▸ c0)) (ih1 (ha1' ▸ c1))
    | @lam e dom bd Dom Bd _ ht ha0 ha1 _ _ ih0 ih1 =>
      intro hr0
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht0 : (ConIxArena.ofEnv ce 64 64).exprTag e = etagLam := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
      have ha0' : (ConIxArena.ofEnv ce 64 64).exprArg0 e = dom := ag.2.1.symm.trans ha0
      have ha1' : (ConIxArena.ofEnv ce 64 64).exprArg1 e = bd := ag.2.2.1.symm.trans ha1
      have ⟨c0, c1⟩ := (hce.exprClosed e hr0).2.2.2.2.1 (Or.inr (Or.inl ht0))
      have hpw : (ConIxArena.ofEnv ce' 64 64).exprPwCode e = (ConIxArena.ofEnv ce 64 64).exprPwCode e := by
        unfold ConIxArena.exprPwCode; rw [ag.1]
      rw [hpw]
      exact .lam hr0 ht0 ha0' ha1' (ih0 (ha0' ▸ c0)) (ih1 (ha1' ▸ c1))
    | @forallE e dom bd Dom Bd _ ht ha0 ha1 _ _ ih0 ih1 =>
      intro hr0
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht0 : (ConIxArena.ofEnv ce 64 64).exprTag e = etagForallE := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
      have ha0' : (ConIxArena.ofEnv ce 64 64).exprArg0 e = dom := ag.2.1.symm.trans ha0
      have ha1' : (ConIxArena.ofEnv ce 64 64).exprArg1 e = bd := ag.2.2.1.symm.trans ha1
      have ⟨c0, c1⟩ := (hce.exprClosed e hr0).2.2.2.2.1 (Or.inr (Or.inr ht0))
      have hpw : (ConIxArena.ofEnv ce' 64 64).exprPwCode e = (ConIxArena.ofEnv ce 64 64).exprPwCode e := by
        unfold ConIxArena.exprPwCode; rw [ag.1]
      rw [hpw]
      exact .forallE hr0 ht0 ha0' ha1' (ih0 (ha0' ▸ c0)) (ih1 (ha1' ▸ c1))
    | @letE e ty ex v b Ty V B _ ht ha0 ha1 _ hx0 hx1 _ _ _ iht ihv ihb =>
      intro hr0
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht0 : (ConIxArena.ofEnv ce 64 64).exprTag e = etagLetE := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
      have ha0' : (ConIxArena.ofEnv ce 64 64).exprArg0 e = ty := ag.2.1.symm.trans ha0
      have ha1' : (ConIxArena.ofEnv ce 64 64).exprArg1 e = ex := ag.2.2.1.symm.trans ha1
      obtain ⟨c0, hcx, cx0, cx1⟩ := (hce.exprClosed e hr0).2.2.2.2.2.1 ht0
      rw [ha0'] at c0; rw [ha1'] at hcx cx0 cx1
      have hxEq : (ConIxArena.ofEnv ce' 64 64).extra0At ex = (ConIxArena.ofEnv ce 64 64).extra0At ex ∧
          (ConIxArena.ofEnv ce' 64 64).extra1At ex = (ConIxArena.ofEnv ce 64 64).extra1At ex := by
        unfold LiveExtraHandle at hcx; unfold ConIxArena.extra0At ConIxArena.extra1At
        cases hs : isScratchHandle ex with
        | true => simp [hScrE]
        | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hcx ⊢
          have ax := hext.extraAgree ex.toNat hcx.1
          exact ⟨congrArg (· ||| 0) ax.1, congrArg (· ||| 0) ax.2⟩
      have hx0' := hxEq.1.symm.trans hx0
      have hx1' := hxEq.2.symm.trans hx1
      exact .letE hr0 ht0 ha0' ha1' hcx hx0' hx1' (iht c0) (ihv (hx0' ▸ cx0)) (ihb (hx1' ▸ cx1))
    | @natImm e lo hi _ ht ha0 ha1 =>
      intro hr0
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      exact .natImm hr0 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht) (ag.2.1.symm.trans ha0) (ag.2.2.1.symm.trans ha1)
    | @natBig e nh _ ht ha0 _ =>
      intro hr0
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht0 : (ConIxArena.ofEnv ce 64 64).exprTag e = etagNatBig := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
      have ha0' : (ConIxArena.ofEnv ce 64 64).exprArg0 e = nh := ag.2.1.symm.trans ha0
      have hnat0 := ha0' ▸ (hce.exprClosed e hr0).2.2.2.2.2.2.1 ht0
      have hne : (ConIxArena.ofEnv ce' 64 64).natPoolAt nh = (ConIxArena.ofEnv ce 64 64).natPoolAt nh := by
        unfold LiveNatHandle at hnat0; unfold ConIxArena.natPoolAt
        cases hs : isScratchHandle nh with
        | true => simp [hScrE]
        | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hnat0 ⊢
          exact hext.natAgree nh.toNat hnat0
      rw [hne]
      exact .natBig hr0 ht0 ha0' hnat0
    | @strLit e sh len _ ht ha0 ha1 _ =>
      intro hr0
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht0 : (ConIxArena.ofEnv ce 64 64).exprTag e = etagStrLit := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
      have ha0' : (ConIxArena.ofEnv ce 64 64).exprArg0 e = sh := ag.2.1.symm.trans ha0
      have ha1' : (ConIxArena.ofEnv ce 64 64).exprArg1 e = len := ag.2.2.1.symm.trans ha1
      have hstr0 := ha0' ▸ ha1' ▸ (hce.exprClosed e hr0).2.2.2.2.2.2.2.1 ht0
      have hstreq : (ConIxArena.ofEnv ce' 64 64).strLitToString e = (ConIxArena.ofEnv ce 64 64).strLitToString e := by
        unfold ConIxArena.strLitToString; dsimp only
        rw [ag.2.1, ag.2.2.1, ha0', ha1']
        have hoff : (ConIxArena.ofEnv ce' 64 64).strOffAt sh = (ConIxArena.ofEnv ce 64 64).strOffAt sh := by
          unfold LiveStrHandle at hstr0; unfold ConIxArena.strOffAt
          cases hs : isScratchHandle sh with
          | true => simp [hScrE]
          | false =>
            simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hstr0 ⊢
            exact congrArg (· ||| 0) (hext.strOffAgree sh.toNat hstr0.1)
        rw [hoff]
        have hloop : ∀ r k acc, k + r = len.toNat →
            ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce' 64 64) (isScratchHandle sh) ((ConIxArena.ofEnv ce 64 64).strOffAt sh).toNat len.toNat r k acc =
            ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce 64 64) (isScratchHandle sh) ((ConIxArena.ofEnv ce 64 64).strOffAt sh).toNat len.toNat r k acc := by
          intro r; induction r with
          | zero => intro _ _ _; rfl
          | succ r ih =>
            intro k acc hkr; unfold ConIxArena.strLitBytesLoop
            have hnb : Nat.ble len.toNat k = false := by
              cases hb : Nat.ble len.toNat k with
              | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega
            simp only [hnb, Bool.false_eq_true, ↓reduceIte]
            have hb : (ConIxArena.ofEnv ce' 64 64).strByteAt (isScratchHandle sh) (((ConIxArena.ofEnv ce 64 64).strOffAt sh).toNat + k) =
                (ConIxArena.ofEnv ce 64 64).strByteAt (isScratchHandle sh) (((ConIxArena.ofEnv ce 64 64).strOffAt sh).toNat + k) := by
              unfold ConIxArena.strByteAt; unfold LiveStrHandle at hstr0
              cases hs : isScratchHandle sh with
              | true => simp [hScrE]
              | false =>
                simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hstr0 ⊢
                exact congrArg (· ||| (0 : UInt8)) (hext.strBytesAgree (((ConIxArena.ofEnv ce 64 64).strOffAt sh).toNat + k) (by omega))
            rw [hb]; exact ih (k + 1) _ (by omega)
        rw [hloop len.toNat 0 ByteArray.empty (Nat.zero_add _)]
      rw [hstreq]
      exact .strLit hr0 ht0 ha0' ha1' hstr0
    | @proj e scid ex fidx sub Sub _ ht ha0 ha1 _ hx0 hx1 _ ih =>
      intro hr0
      have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) hScrE hr0
      have ht0 : (ConIxArena.ofEnv ce 64 64).exprTag e = etagProj := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
      have ha1' : (ConIxArena.ofEnv ce 64 64).exprArg1 e = ex := ag.2.2.1.symm.trans ha1
      obtain ⟨hcx, cx1⟩ := (hce.exprClosed e hr0).2.2.2.2.2.2.2.2 ht0
      rw [ha1'] at hcx cx1
      have hxEq : (ConIxArena.ofEnv ce' 64 64).extra0At ex = (ConIxArena.ofEnv ce 64 64).extra0At ex ∧
          (ConIxArena.ofEnv ce' 64 64).extra1At ex = (ConIxArena.ofEnv ce 64 64).extra1At ex := by
        unfold LiveExtraHandle at hcx; unfold ConIxArena.extra0At ConIxArena.extra1At
        cases hs : isScratchHandle ex with
        | true => simp [hScrE]
        | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hcx ⊢
          have ax := hext.extraAgree ex.toNat hcx.1
          exact ⟨congrArg (· ||| 0) ax.1, congrArg (· ||| 0) ax.2⟩
      have hx1' := hxEq.2.symm.trans hx1
      have hk : (ConIxArena.ofEnv ce' 64 64).env.keyOfCid scid = (ConIxArena.ofEnv ce 64 64).env.keyOfCid scid := by
        simp only [env_ofEnv, ce', ConIxEnv.keyOfCid]
      rw [hk]
      exact .proj hr0 ht0 (ag.2.1.symm.trans ha0) ha1' hcx (hxEq.1.symm.trans hx0) hx1' (ih (hx1' ▸ cx1))
  refine ⟨hwf', hce.lvlsMax, hp', hLC, hLF, hEC, fun {e E} hd => ?_⟩
  rcases hSplit e hd.real with hr0 | rfl
  · have hd0 := heBack e E hd hr0
    have hm := hce.metaOk hd0
    have ag := exprInfo_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
      (by simpa [env_ofEnv] using hext) hScrE hr0
    exact ⟨by rw [ag.2.2.2.1, ag.2.2.2.2]; exact hm.mask,
           by unfold ConIxArena.exprBVarBound; rw [ag.1]; exact hm.bvb,
           by unfold ConIxArena.exprHasFVar; rw [ag.1]; exact hm.noFVar,
           by unfold ConIxArena.exprHasLP; rw [ag.1]; exact hm.noLP,
           fun hpf => by
             rw [env_ofEnv]
             have hpf0 : (ConIxArena.ofEnv ce 64 64).exprIsProofFast e = true := by
               unfold ConIxArena.exprIsProofFast at hpf ⊢; rw [← ag.1]; exact hpf
             have hp0 := hm.proofFast hpf0; rw [env_ofEnv] at hp0
             exact proofFastSpec_of_same_consts_keys (ce₂ := ce') rfl rfl hp0⟩
  · have hEq : E = Enew := hd.det hden
    subst hEq; exact hmeta

/-! ## Section 2: `pushEnvExtra`, `pushEnvLvlSlice`, `internEnvExpr2`, & All 12 `ConIxEnv.mk*` Specs -/

theorem ConIxEnv.pushEnvExtra_spec (ce : ConIxEnv) (v0 v1 : UInt32) (hce : EnvSoAInv ce) :
    let (ce', ex) := ce.pushEnvExtra v0 v1
    ce'.levels = ce.levels ∧ ce'.consts = ce.consts ∧ ce'.recRules = ce.recRules ∧
    ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧ ce'.constKeys = ce.constKeys ∧
    ce'.failed = ce.failed ∧
    ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 ex = false →
      LiveExtraHandle (ConIxArena.ofEnv ce' 64 64) ex ∧
      (ConIxArena.ofEnv ce' 64 64).extra0At ex = v0 ∧
      (ConIxArena.ofEnv ce' 64 64).extra1At ex = v1) := by
  rcases ce with ⟨lv, ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩, cs, rr, pt, tk, ks, fl⟩
  unfold ConIxEnv.pushEnvExtra
  dsimp only
  cases hlt : Nat.blt extra0.size maxPhaseAHandles with
  | false =>
    rw [ite_eq_left_eb (by simp)]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConIxEnvExt.refl _, hce,
           fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
  | true =>
    rw [ite_eq_right_eb (by simp)]
    have hltM : extra0.size < maxPhaseAHandles := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hlt)
    have hmaxVal : maxPhaseAHandles = 2 ^ 29 := by decide
    have hexEq : extra0.size = extra1.size := hce.pagesInv.extraEq
    have hns : isScratchHandle (UInt32.ofNat extra0.size) = false :=
      isScratchHandle_false_of_lt_maxPhaseA (by rw [u32_ofNat_toNat (by omega)]; exact hltM)
    have htoNat : (UInt32.ofNat extra0.size).toNat = extra0.size := u32_ofNat_toNat (by omega)
    let ea' : EnvExprSoA := ⟨pages, emptyPg, totalSize, lvlSlices,
      extra0.push (v0 ||| 0), extra1.push (v1 ||| 0), natPool, strOff, strBytes, hc⟩
    have hext : ConIxEnvExt ⟨lv, ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩, cs, rr, pt, tk, ks, fl⟩
        ⟨lv, ea', cs, rr, pt, tk, ks, fl⟩ :=
      { ConIxEnvExt.refl _ with
        extraLe := by dsimp [ea']; simp
        extra1Le := by dsimp [ea']; simp
        extraAgree := fun i hi => by
          dsimp [ea'] at hi ⊢; simp only [u32_or_zero]
          exact ⟨by rw [array_getD_eq_getElem! _ i _ (by simp; omega), getElem!_pos _ i (by simp; omega),
                        Array.getElem_push_lt hi, ← getElem!_pos extra0 i hi, ← array_getD_eq_getElem! extra0 i _ hi],
                 by rw [array_getD_eq_getElem! _ i _ (by simp; omega), getElem!_pos _ i (by simp; omega),
                        Array.getElem_push_lt (by omega), ← getElem!_pos extra1 i (by omega), ← array_getD_eq_getElem! extra1 i _ (by omega)]⟩ }
    have hp' : EnvExprPagesInv ea' :=
      { hce.pagesInv with extraEq := by dsimp [ea']; simp [hexEq] }
    have hce' := envSoAInv_with_exprs_aux hce hext hp' rfl
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hext, hce', fun _ => ⟨?_, ?_, ?_⟩⟩
    · unfold LiveExtraHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, htoNat]
      exact ⟨by simp, by simp [hexEq]⟩
    · unfold ConIxArena.extra0At; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, htoNat, u32_or_zero]
      rw [array_getD_eq_getElem! _ extra0.size _ (by simp), getElem!_pos _ extra0.size (by simp), Array.getElem_push_eq]
    · unfold ConIxArena.extra1At; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, htoNat, u32_or_zero]
      rw [array_getD_eq_getElem! _ extra0.size _ (by simp [hexEq]), getElem!_pos _ extra0.size (by simp [hexEq])]
      have hlast : (extra1.push v1)[extra0.size]'(by simp [hexEq]) = (extra1.push v1)[extra1.size]'(by simp) := by congr 1
      rw [hlast, Array.getElem_push_eq]

private theorem pushEnvLvlSlice_go_spec (us : Array LevelId) : ∀ (rem i : Nat) (acc : Array UInt32),
    i + rem = us.size →
    let out := ConIxEnv.pushEnvLvlSlice.go us rem i acc
    out.size = acc.size + rem ∧
    (∀ k, k < acc.size → out.getD k 0 = acc.getD k 0) ∧
    (∀ k, k < rem → out.getD (acc.size + k) 0 = us.getD (i + k) 0)
  | 0, _, acc, _ => by unfold ConIxEnv.pushEnvLvlSlice.go; exact ⟨rfl, fun _ _ => rfl, fun _ hk => by omega⟩
  | rem + 1, i, acc, h => by
    unfold ConIxEnv.pushEnvLvlSlice.go
    have hnb : Nat.ble us.size i = false := by
      cases hb : Nat.ble us.size i with
      | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega
    simp only [hnb, Bool.false_eq_true, ↓reduceIte, u32_or_zero]
    have hih := pushEnvLvlSlice_go_spec us rem (i + 1) (acc.push (us.getD i 0)) (by omega)
    dsimp only at hih
    refine ⟨by rw [hih.1, Array.size_push]; omega, fun k hk => ?_, fun k hk => ?_⟩
    · rw [hih.2.1 k (by simp; omega),
          array_getD_eq_getElem! _ k _ (by simp; omega), getElem!_pos _ k (by simp; omega),
          Array.getElem_push_lt hk, ← getElem!_pos acc k hk, ← array_getD_eq_getElem! acc k _ hk]
    · cases k with
      | zero =>
        simp only [Nat.add_zero]
        rw [hih.2.1 acc.size (by simp),
            array_getD_eq_getElem! _ acc.size _ (by simp), getElem!_pos _ acc.size (by simp),
            Array.getElem_push_eq]
      | succ k' =>
        have h1 : acc.size + (k' + 1) = (acc.push (us.getD i 0)).size + k' := by simp; omega
        have h2 : i + (k' + 1) = (i + 1) + k' := by omega
        rw [h1, h2]; exact hih.2.2 k' (by omega)

theorem ConIxEnv.pushEnvLvlSlice_spec (ce : ConIxEnv) (us : Array LevelId) (hce : EnvSoAInv ce) :
    let (ce', sl) := ce.pushEnvLvlSlice us
    ce'.levels = ce.levels ∧ ce'.consts = ce.consts ∧ ce'.recRules = ce.recRules ∧
    ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧ ce'.constKeys = ce.constKeys ∧
    ce'.failed = ce.failed ∧
    ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 sl = false →
      LiveLvlSlice (ConIxArena.ofEnv ce' 64 64) sl ∧
      lvlSliceLen sl = us.size ∧
      ∀ i, i < us.size → (ConIxArena.ofEnv ce' 64 64).lvlSliceElemAt sl i = us.getD i 0) := by
  rcases ce with ⟨lv, ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩, cs, rr, pt, tk, ks, fl⟩
  unfold ConIxEnv.pushEnvLvlSlice
  dsimp only
  cases hFail : (!Nat.blt lvlSlices.size 0x02000000 || isSentinel32 (packLvlSlice lvlSlices.size us.size)) with
  | true =>
    rw [ite_true_eb]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConIxEnvExt.refl _, hce,
           fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
  | false =>
    rw [ite_false_eb]
    obtain ⟨hStB, hSlB⟩ := Bool.or_eq_false_iff.mp hFail
    have hStLt : lvlSlices.size < 0x02000000 := by
      cases hb : Nat.blt lvlSlices.size 0x02000000 with
      | true => exact Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
      | false => rw [hb] at hStB; exact Bool.noConfusion hStB
    have hUsLt : us.size < 64 := by
      by_cases h0 : us.size < 64
      · exact h0
      · exfalso
        have h1 : Nat.blt us.size 64 = false := by
          cases hb : Nat.blt us.size 64 with
          | false => rfl | true => have := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb); omega
        have hfb : packLvlSlice lvlSlices.size us.size = fallbackSentinel32 := by
          unfold packLvlSlice; simp [h1]
        rw [hfb, isSentinel32_fallback] at hSlB; exact Bool.noConfusion hSlB
    have ⟨_, hStart, hLen⟩ := packLvlSlice_decode_eb hStLt hUsLt
    have hgo := pushEnvLvlSlice_go_spec us us.size 0 lvlSlices (Nat.zero_add _)
    dsimp only at hgo
    let ea' : EnvExprSoA := ⟨pages, emptyPg, totalSize,
      ConIxEnv.pushEnvLvlSlice.go us us.size 0 lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩
    have hext : ConIxEnvExt ⟨lv, ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩, cs, rr, pt, tk, ks, fl⟩
        ⟨lv, ea', cs, rr, pt, tk, ks, fl⟩ :=
      { ConIxEnvExt.refl _ with
        lvlSlicesLe := by dsimp [ea']; rw [hgo.1]; omega
        lvlSlicesAgree := fun i hi => hgo.2.1 i hi }
    have hp' : EnvExprPagesInv ea' :=
      ⟨hce.pagesInv.pagesPos, hce.pagesInv.totalGe2, hce.pagesInv.totalLtMax,
       hce.pagesInv.pageColsEq, hce.pagesInv.fullPages, hce.pagesInv.totalEq,
       hce.pagesInv.nullZero, hce.pagesInv.blankInfo, hce.pagesInv.blankArg0,
       hce.pagesInv.blankMaskLo, hce.pagesInv.blankMaskHi, hce.pagesInv.extraEq⟩
    have hce' := envSoAInv_with_exprs_aux hce hext hp' rfl
    have hnb25 : Nat.ble 0x02000000 lvlSlices.size = false := by
      cases hb : Nat.ble 0x02000000 lvlSlices.size with
      | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hext, hce', fun _ => ⟨?_, hLen, fun i hi => ?_⟩⟩
    · unfold LiveLvlSlice; dsimp only; rw [hStart, hLen, hnb25]
      simp only [Bool.false_eq_true, ↓reduceIte, env_ofEnv, hgo.1]; exact Nat.le_refl _
    · unfold ConIxArena.lvlSliceElemAt; dsimp only; rw [hStart, hnb25]
      simp only [Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
      have := hgo.2.2 i hi; simp only [Nat.zero_add] at this; exact this

theorem ConIxEnv.internEnvExpr2_spec (ce : ConIxEnv) (etag a0 a1 info h mLo mHi : UInt32)
    (hce : EnvSoAInv ce) (hne0 : info ≠ (0 : UInt32)) :
    let (ce', id) := ce.internEnvExpr2 etag a0 a1 info h mLo mHi
    ce'.levels = ce.levels ∧ ce'.consts = ce.consts ∧ ce'.recRules = ce.recRules ∧
    ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧ ce'.constKeys = ce.constKeys ∧
    ce'.failed = ce.failed ∧
    ((ce' = ce ∧ id = fallbackSentinel32) ∨
     (ce' = ce ∧ RealExprHandle (ConIxArena.ofEnv ce 64 64) id ∧
       (ConIxArena.ofEnv ce 64 64).exprInfo id = info ∧
       (ConIxArena.ofEnv ce 64 64).exprArg0 id = a0 ∧
       (ConIxArena.ofEnv ce 64 64).exprArg1 id = a1) ∨
     (id = ce.exprs.totalSize ∧ isScratchHandle id = false ∧
       ce'.exprs.totalSize.toNat = ce.exprs.totalSize.toNat + 1 ∧
       EnvExprPagesInv ce'.exprs ∧ ConIxEnvExt ce ce' ∧
       ce'.exprs.infoAt id = info ∧ ce'.exprs.arg0At id = a0 ∧ ce'.exprs.arg1At id = a1 ∧
       ce'.exprs.maskLoAt id = mLo ∧ ce'.exprs.maskHiAt id = mHi)) := by
  rcases ce with ⟨lv, exprs, cs, rr, pt, tk, ks, fl⟩
  unfold ConIxEnv.internEnvExpr2
  dsimp only
  have hTotLtMax : exprs.totalSize.toNat < maxPhaseAHandles := hce.pagesInv.totalLtMax
  have hNullZ : exprs.infoAt 0 = 0 := hce.pagesInv.nullZero
  have hExtOfPush : ∀ (ea1 : EnvExprSoA) (hc' : ShardedEnvMap64),
      ea1.totalSize.toNat = exprs.totalSize.toNat + 1 →
      ea1.lvlSlices = exprs.lvlSlices → ea1.extra0 = exprs.extra0 → ea1.extra1 = exprs.extra1 →
      ea1.natPool = exprs.natPool → ea1.strOff = exprs.strOff → ea1.strBytes = exprs.strBytes →
      (∀ e : ExprId, e.toNat < exprs.totalSize.toNat →
        ea1.infoAt e = exprs.infoAt e ∧ ea1.arg0At e = exprs.arg0At e ∧ ea1.arg1At e = exprs.arg1At e ∧
        ea1.maskLoAt e = exprs.maskLoAt e ∧ ea1.maskHiAt e = exprs.maskHiAt e) →
      ConIxEnvExt ⟨lv, exprs, cs, rr, pt, tk, ks, fl⟩ ⟨lv, { ea1 with hc := hc' }, cs, rr, pt, tk, ks, fl⟩ :=
    fun ea1 hc' htot1 hsl hx0 hx1 hnp hso hsb hag =>
      { ConIxEnvExt.refl _ with
        exprsLe := by dsimp; omega
        exprsAgree := hag
        lvlSlicesLe := by dsimp; rw [hsl]; exact Nat.le_refl _
        lvlSlicesAgree := fun i _ => by dsimp; rw [hsl]
        extraLe := by dsimp; rw [hx0]; exact Nat.le_refl _
        extra1Le := by dsimp; rw [hx1]; exact Nat.le_refl _
        extraAgree := fun i _ => by dsimp; rw [hx0, hx1]; exact ⟨rfl, rfl⟩
        natLe := by dsimp; rw [hnp]; exact Nat.le_refl _
        natAgree := fun i _ => by dsimp; rw [hnp]
        strOffLe := by dsimp; rw [hso]; exact Nat.le_refl _
        strOffAgree := fun i _ => by dsimp; rw [hso]
        strBytesLe := by dsimp; rw [hsb]; exact Nat.le_refl _
        strBytesAgree := fun i _ => by dsimp; rw [hsb] }
  let exact := ((a0 ||| a1) &&& (0xC0000000 : UInt32)) == (0 : UInt32) && u32Lt etag (14 : UInt32)
  cases hCond : (exact && infoPwCode info == pwCodeUnknown) with
  | true =>
    rw [ite_true_eb]
    generalize hkeyEq : packTagPair29 etag.toUInt8 (a0 &&& scratchIdxMask32) (a1 &&& scratchIdxMask32) = key
    generalize hhitEq : exprs.hc.getRaw key = hit
    cases hHit : (hit != notFound32 && u32Lt hit exprs.totalSize &&
        exprs.infoAt hit == info && exprs.arg0At hit == a0 && exprs.arg1At hit == a1) with
    | true =>
      rw [ite_true_eb]
      simp only [Bool.and_eq_true] at hHit
      have hlt : hit.toNat < exprs.totalSize.toNat := (u32Lt_eq_true _ _).mp hHit.1.1.1.2
      have hinf : exprs.infoAt hit = info := (beqU32_eq_true _ _).mp hHit.1.1.2
      have ha0Eq : exprs.arg0At hit = a0 := (beqU32_eq_true _ _).mp hHit.1.2
      have ha1Eq : exprs.arg1At hit = a1 := (beqU32_eq_true _ _).mp hHit.2
      have hneZero : hit.toNat ≠ 0 := fun hz => by
        have h0 : hit = (0 : UInt32) := u32_eq_of_toNat_eq hz
        rw [h0, hNullZ] at hinf; exact hne0 hinf.symm
      have hns : isScratchHandle hit = false :=
        isScratchHandle_false_of_lt_maxPhaseA (Nat.lt_trans hlt hTotLtMax)
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, ?_, ?_, ?_, ?_⟩)⟩
      · exact (ofEnv_realExpr_iff 64 64 hit).mpr ⟨hns, by omega, hlt⟩
      · unfold ConIxArena.exprInfo; simp [hns, env_ofEnv, hinf]
      · unfold ConIxArena.exprArg0; simp [hns, env_ofEnv, ha0Eq]
      · unfold ConIxArena.exprArg1; simp [hns, env_ofEnv, ha1Eq]
    | false =>
      rw [ite_false_eb]
      have hsp := EnvExprSoA.pushNode_spec exprs info a0 a1 (nonZeroHash32 h) mLo mHi hce.pagesInv
      rcases hp1 : exprs.pushNode info a0 a1 (nonZeroHash32 h) mLo mHi with ⟨ea1, id⟩
      rw [hp1] at hsp
      dsimp only at hsp ⊢
      rcases hsp with ⟨rfl, rfl⟩ | ⟨rfl, hns, htot1, hpi1, hsl, hx0, hx1, hnp, hso, hsb, hag, hiN, ha0N, ha1N, hloN, hhiN⟩
      · rw [ite_eq_left_eb isSentinel32_fallback]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · have hnsent : isSentinel32 exprs.totalSize = false := by
          unfold isSentinel32
          have h2 : maxPhaseAHandles = 2 ^ 29 := by decide
          have h3 : falseSentinel32.toNat = 0xFFFFFFFC := by decide
          cases hb : u32Le falseSentinel32 exprs.totalSize with
          | false => rfl | true => have := (u32Le_eq_true _ _).mp hb; omega
        rw [hnsent, ite_false_eb]
        cases hnf : (hit == notFound32) with
        | true =>
          rw [ite_true_eb]
          have hpi1' : EnvExprPagesInv { ea1 with hc := ea1.hc.insert key exprs.totalSize } :=
            ⟨hpi1.pagesPos, hpi1.totalGe2, hpi1.totalLtMax, hpi1.pageColsEq, hpi1.fullPages,
             hpi1.totalEq, hpi1.nullZero, hpi1.blankInfo, hpi1.blankArg0,
             hpi1.blankMaskLo, hpi1.blankMaskHi, hpi1.extraEq⟩
          have hExt1 := hExtOfPush ea1 (ea1.hc.insert key exprs.totalSize) htot1 hsl hx0 hx1 hnp hso hsb hag
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            Or.inr (Or.inr ⟨rfl, hns, htot1, hpi1', hExt1, hiN, ha0N, ha1N, hloN, hhiN⟩)⟩
        | false =>
          rw [ite_false_eb]
          have hExt1 := hExtOfPush ea1 ea1.hc htot1 hsl hx0 hx1 hnp hso hsb hag
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            Or.inr (Or.inr ⟨rfl, hns, htot1, hpi1, hExt1, hiN, ha0N, ha1N, hloN, hhiN⟩)⟩
  | false =>
    rw [ite_false_eb]
    have hsp := EnvExprSoA.pushNode_spec exprs info a0 a1 (nonZeroHash32 h) mLo mHi hce.pagesInv
    rcases hp1 : exprs.pushNode info a0 a1 (nonZeroHash32 h) mLo mHi with ⟨ea1, id⟩
    rw [hp1] at hsp
    dsimp only at hsp ⊢
    rcases hsp with ⟨rfl, rfl⟩ | ⟨rfl, hns, htot1, hpi1, hsl, hx0, hx1, hnp, hso, hsb, hag, hiN, ha0N, ha1N, hloN, hhiN⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · have hExt1 := hExtOfPush ea1 ea1.hc htot1 hsl hx0 hx1 hnp hso hsb hag
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Or.inr (Or.inr ⟨rfl, hns, htot1, hpi1, hExt1, hiN, ha0N, ha1N, hloN, hhiN⟩)⟩

private theorem mkEnvExpr_fields {ce' : ConIxEnv} {id info a0 a1 mLo mHi : UInt32}
    (hns : isScratchHandle id = false)
    (hi : ce'.exprs.infoAt id = info) (ha0 : ce'.exprs.arg0At id = a0) (ha1 : ce'.exprs.arg1At id = a1)
    (hlo : ce'.exprs.maskLoAt id = mLo) (hhi : ce'.exprs.maskHiAt id = mHi) :
    (ConIxArena.ofEnv ce' 64 64).exprInfo id = info ∧
    (ConIxArena.ofEnv ce' 64 64).exprArg0 id = a0 ∧
    (ConIxArena.ofEnv ce' 64 64).exprArg1 id = a1 ∧
    (ConIxArena.ofEnv ce' 64 64).exprMaskLo id = mLo ∧
    (ConIxArena.ofEnv ce' 64 64).exprMaskHi id = mHi := by
  exact ⟨by unfold ConIxArena.exprInfo; simp [hns, env_ofEnv, hi],
         by unfold ConIxArena.exprArg0; simp [hns, env_ofEnv, ha0],
         by unfold ConIxArena.exprArg1; simp [hns, env_ofEnv, ha1],
         by unfold ConIxArena.exprMaskLo; simp [hns, env_ofEnv, hlo],
         by unfold ConIxArena.exprMaskHi; simp [hns, env_ofEnv, hhi]⟩

/-- Helper closing `EnvSoAInv` on the push branch of `internEnvExpr2` or `pushNode`. -/
private theorem envSoAInv_of_push_node {ce ce' : ConIxEnv} {Enew : Expr .anon}
    (hce : EnvSoAInv ce) (hfields : ce' = { ce with exprs := ce'.exprs })
    (hpi : EnvExprPagesInv ce'.exprs) (htot : ce'.exprs.totalSize.toNat = ce.exprs.totalSize.toNat + 1)
    (hext : ConIxEnvExt ce ce')
    (hden : ExprDenotes (ConIxArena.ofEnv ce' 64 64) ce.exprs.totalSize Enew)
    (hmeta : ExprMetaOk (ConIxArena.ofEnv ce' 64 64) ce.exprs.totalSize Enew)
    (hcl :
      let a' := ConIxArena.ofEnv ce' 64 64
      let id := ce.exprs.totalSize
      (a'.exprTag id = etagFVar → RealExprHandle a' (a'.exprArg1 id)) ∧
      (a'.exprTag id = etagSort → LiveLvlHandle a' (a'.exprArg0 id)) ∧
      (a'.exprTag id = etagConst1 → LiveLvlHandle a' (a'.exprArg1 id)) ∧
      (a'.exprTag id = etagConst → LiveLvlSlice a' (a'.exprArg1 id) ∧
        ∀ i < lvlSliceLen (a'.exprArg1 id), LiveLvlHandle a' (a'.lvlSliceElemAt (a'.exprArg1 id) i)) ∧
      ((a'.exprTag id = etagApp ∨ a'.exprTag id = etagLam ∨ a'.exprTag id = etagForallE) →
        RealExprHandle a' (a'.exprArg0 id) ∧ RealExprHandle a' (a'.exprArg1 id)) ∧
      (a'.exprTag id = etagLetE →
        RealExprHandle a' (a'.exprArg0 id) ∧ LiveExtraHandle a' (a'.exprArg1 id) ∧
        RealExprHandle a' (a'.extra0At (a'.exprArg1 id)) ∧ RealExprHandle a' (a'.extra1At (a'.exprArg1 id))) ∧
      (a'.exprTag id = etagNatBig → LiveNatHandle a' (a'.exprArg0 id)) ∧
      (a'.exprTag id = etagStrLit → LiveStrHandle a' (a'.exprArg0 id) (a'.exprArg1 id).toNat) ∧
      (a'.exprTag id = etagProj →
        LiveExtraHandle a' (a'.exprArg1 id) ∧ RealExprHandle a' (a'.extra1At (a'.exprArg1 id)))) :
    EnvSoAInv ce' := by
  rw [hfields] at hext hden hmeta hcl ⊢
  exact envSoAInv_extend_one_expr hce hpi htot hext hden hmeta hcl

private theorem conIxEnv_eq_with_exprs {ce ce' : ConIxEnv}
    (h1 : ce'.levels = ce.levels) (h2 : ce'.consts = ce.consts) (h3 : ce'.recRules = ce.recRules)
    (h4 : ce'.projTbls = ce.projTbls) (h5 : ce'.tasks = ce.tasks) (h6 : ce'.constKeys = ce.constKeys)
    (h7 : ce'.failed = ce.failed) : ce' = { ce with exprs := ce'.exprs } := by
  cases ce; cases ce'; dsimp at h1 h2 h3 h4 h5 h6 h7; subst h1 h2 h3 h4 h5 h6 h7; rfl

theorem ConIxEnv.mkBVar_spec (ce : ConIxEnv) (idx : UInt32) (hce : EnvSoAInv ce) :
    let (ce', id) := ce.mkBVar idx
    ce'.levels = ce.levels ∧ ce'.consts = ce.consts ∧ ce'.recRules = ce.recRules ∧
    ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧ ce'.constKeys = ce.constKeys ∧
    ce'.failed = ce.failed ∧ ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false → ExprDenotes (ConIxArena.ofEnv ce' 64 64) id (.bvar idx.toNat)) := by
  unfold ConIxEnv.mkBVar
  dsimp only
  let info := packInfo etagBVar false false false false pwCodeUnknown (satSucc16 idx.toNat)
  have hne0 : info ≠ (0 : UInt32) := packInfo_ne_zero_of_bvb_eb _ _ _ _ _ _ _ (satSucc16_lt_2_16_eb _) (by
    unfold satSucc16; split; decide
    intro heq
    have hlt : idx.toNat + 1 < 65535 := by
      by_cases h : idx.toNat + 1 < 65535
      · exact h
      · exfalso; have : Nat.ble 65535 (idx.toNat + 1) = true := Nat.ble_eq_true_of_le (by omega)
        rename_i hf; exact hf this
    have : (UInt32.ofNat (idx.toNat + 1)).toNat = 0 := by rw [heq]; rfl
    rw [u32_ofNat_toNat (by omega)] at this; omega)
  have hsp := ConIxEnv.internEnvExpr2_spec ce etagBVar idx 0 info (mixHash32 3 idx)
    (singleBVarMask32 idx.toNat).1 (singleBVarMask32 idx.toNat).2 hce hne0
  rcases h : ce.internEnvExpr2 etagBVar idx 0 info (mixHash32 3 idx)
      (singleBVarMask32 idx.toNat).1 (singleBVarMask32 idx.toNat).2 with ⟨ce', id⟩
  rw [h] at hsp; dsimp only at hsp ⊢
  obtain ⟨hlv, hcs, hrr, hpt, htk, hks, hfl, hdisj⟩ := hsp
  rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, hr, hinf, ha0, _⟩ |
    ⟨rfl, hns, htot1, hpi1, hext, hiN, ha0N, ha1N, hloN, hhiN⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConIxEnvExt.refl _, hce,
           fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConIxEnvExt.refl _, hce, fun _ =>
      .bvar hr (by unfold ConIxArena.exprTag; rw [hinf]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)) ha0⟩
  · have hfd := mkEnvExpr_fields hns hiN ha0N ha1N hloN hhiN
    have hhr : RealExprHandle (ConIxArena.ofEnv ce' 64 64) ce.exprs.totalSize :=
      (ofEnv_realExpr_iff 64 64 _).mpr ⟨hns, by have := hce.pagesInv.totalGe2; omega, by omega⟩
    have htag : (ConIxArena.ofEnv ce' 64 64).exprTag ce.exprs.totalSize = etagBVar := by
      unfold ConIxArena.exprTag; rw [hfd.1]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
    have hden : ExprDenotes (ConIxArena.ofEnv ce' 64 64) ce.exprs.totalSize (.bvar idx.toNat) :=
      .bvar hhr htag hfd.2.1
    have hmeta : ExprMetaOk (ConIxArena.ofEnv ce' 64 64) ce.exprs.totalSize (.bvar idx.toNat) :=
      ⟨by rw [hfd.2.2.2.1, hfd.2.2.2.2]; exact bVarMaskInv_bvar idx.toNat,
       fun hb => by
         unfold ConIxArena.exprBVarBound at hb ⊢; rw [hfd.1] at hb ⊢
         rw [infoBVarBound_packInfo, u32_and_mask_lt_eb _ 0xFFFF 16 (by decide) (satSucc16_lt_2_16_eb _)] at hb ⊢
         exact satSucc16_ge_eb idx.toNat hb,
       fun _ => rfl, fun _ => trivial,
       fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hfd.1, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩
    have hce' := envSoAInv_of_push_node hce (conIxEnv_eq_with_exprs hlv hcs hrr hpt htk hks hfl) hpi1 htot1 hext hden hmeta
      ⟨fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; rcases ht with h | h | h <;> exact absurd h (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide)⟩
    exact ⟨hlv, hcs, hrr, hpt, htk, hks, hfl, hext, hce', fun _ => hden⟩

theorem ConIxEnv.mkSort_spec (ce : ConIxEnv) (u : LevelId) {L : Level} (hce : EnvSoAInv ce)
    (hu : LvlDenotes (ConIxArena.ofEnv ce 64 64) u L) :
    let (ce', id) := ce.mkSort u
    ce'.levels = ce.levels ∧ ce'.consts = ce.consts ∧ ce'.recRules = ce.recRules ∧
    ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧ ce'.constKeys = ce.constKeys ∧
    ce'.failed = ce.failed ∧ ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false → ExprDenotes (ConIxArena.ofEnv ce' 64 64) id (.sort L)) := by
  unfold ConIxEnv.mkSort
  dsimp only
  let hasLP := ce.levels.hasParamAt u.toNat
  let info := packInfo etagSort false hasLP false false pwCodeUnknown 0
  have hne0 : info ≠ (0 : UInt32) := packInfo_ne_zero_of_tag_eb _ _ _ _ _ _ _ (by decide) (by decide)
  have hsp := ConIxEnv.internEnvExpr2_spec ce etagSort u 0 info (mixHash32 7 u) 0 0 hce hne0
  rcases h : ce.internEnvExpr2 etagSort u 0 info (mixHash32 7 u) 0 0 with ⟨ce', id⟩
  rw [h] at hsp; dsimp only at hsp ⊢
  obtain ⟨hlv, hcs, hrr, hpt, htk, hks, hfl, hdisj⟩ := hsp
  rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, hr, hinf, ha0, _⟩ |
    ⟨rfl, hns, htot1, hpi1, hext, hiN, ha0N, ha1N, hloN, hhiN⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConIxEnvExt.refl _, hce,
           fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConIxEnvExt.refl _, hce, fun _ =>
      .sort hr (by unfold ConIxArena.exprTag; rw [hinf]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)) ha0 hu⟩
  · have hfd := mkEnvExpr_fields hns hiN ha0N ha1N hloN hhiN
    have hhr : RealExprHandle (ConIxArena.ofEnv ce' 64 64) ce.exprs.totalSize :=
      (ofEnv_realExpr_iff 64 64 _).mpr ⟨hns, by have := hce.pagesInv.totalGe2; omega, by omega⟩
    have htag : (ConIxArena.ofEnv ce' 64 64).exprTag ce.exprs.totalSize = etagSort := by
      unfold ConIxArena.exprTag; rw [hfd.1]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
    have hu' : LvlDenotes (ConIxArena.ofEnv ce' 64 64) u L :=
      lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) rfl hu
    have hden : ExprDenotes (ConIxArena.ofEnv ce' 64 64) ce.exprs.totalSize (.sort L) :=
      .sort hhr htag hfd.2.1 hu'
    have hmeta : ExprMetaOk (ConIxArena.ofEnv ce' 64 64) ce.exprs.totalSize (.sort L) :=
      ⟨by rw [hfd.2.2.2.1, hfd.2.2.2.2]; exact bVarMaskInv_sort L,
       fun _ => Nat.zero_le _, fun _ => rfl,
       fun hlp => by
         unfold ConIxArena.exprHasLP at hlp; rw [hfd.1, infoHasLP_packInfo] at hlp
         have ⟨hnsU, _⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hu.live
         exact (hce.lvlFlags hu).2.2 (by
           unfold ConIxArena.lvlHasParam ConIxArena.lvlFlags ConIxArena.lvlInfo
           simp only [hnsU, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]; exact hlp),
       fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hfd.1, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩
    have hce' := envSoAInv_of_push_node hce (conIxEnv_eq_with_exprs hlv hcs hrr hpt htk hks hfl) hpi1 htot1 hext hden hmeta
      ⟨fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun _ => by rw [hfd.2.1]; exact hu'.live,
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; rcases ht with h | h | h <;> exact absurd h (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide)⟩
    exact ⟨hlv, hcs, hrr, hpt, htk, hks, hfl, hext, hce', fun _ => hden⟩

private theorem constMeta_lt_of_pflag {cs : ConstSoA} {cid flag : UInt32}
    (h : ((cmetaPropFlags (cs.meta0At cid) &&& flag) != (0 : UInt32)) = true) :
    cid.toNat < cs.size ∧ (cmetaPropFlags (cs.meta0At cid) &&& flag) ≠ (0 : UInt32) := by
  have hne : (cmetaPropFlags (cs.meta0At cid) &&& flag) ≠ (0 : UInt32) := fun heq => by
    rw [heq] at h; revert h; decide
  refine ⟨?_, hne⟩
  by_cases hlt : cid.toNat < cs.size
  · exact hlt
  · exfalso
    have hm0 : cs.meta0At cid = (0 : UInt32) := by
      unfold ConstSoA.meta0At; simp only [Array.getD, show ¬ (cid.toNat < cs.meta0.size) from hlt, ↓reduceDIte]; rfl
    rw [hm0] at hne
    have : cmetaPropFlags (0 : UInt32) = (0 : UInt32) := by decide
    rw [this] at hne
    have : ((0 : UInt32) &&& flag) = (0 : UInt32) := u32_eq_of_toNat_eq (by rw [UInt32.toNat_and]; simp)
    exact hne this

theorem ConIxEnv.mkConst0_spec (ce : ConIxEnv) (cid : ConstId) (hce : EnvSoAInv ce) :
    let (ce', id) := ce.mkConst0 cid
    ce'.levels = ce.levels ∧ ce'.consts = ce.consts ∧ ce'.recRules = ce.recRules ∧
    ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧ ce'.constKeys = ce.constKeys ∧
    ce'.failed = ce.failed ∧ ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false → ExprDenotes (ConIxArena.ofEnv ce' 64 64) id (.const (ce.keyOfCid cid) [])) := by
  unfold ConIxEnv.mkConst0
  dsimp only
  let m0 := ce.consts.meta0At cid
  let isPrf := (cmetaPropFlags m0 &&& pflagAlwaysProp) != (0 : UInt32) && cmetaNumLvls m0 == (0 : UInt32)
  let info := packInfo etagConst0 false false false isPrf pwCodeUnknown 0
  have hne0 : info ≠ (0 : UInt32) := packInfo_ne_zero_of_tag_eb _ _ _ _ _ _ _ (by decide) (by decide)
  have hsp := ConIxEnv.internEnvExpr2_spec ce etagConst0 cid 0 info (mixHash32 11 cid) 0 0 hce hne0
  rcases h : ce.internEnvExpr2 etagConst0 cid 0 info (mixHash32 11 cid) 0 0 with ⟨ce', id⟩
  rw [h] at hsp; dsimp only at hsp ⊢
  obtain ⟨hlv, hcs, hrr, hpt, htk, hks, hfl, hdisj⟩ := hsp
  rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, hr, hinf, ha0, _⟩ |
    ⟨rfl, hns, htot1, hpi1, hext, hiN, ha0N, ha1N, hloN, hhiN⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConIxEnvExt.refl _, hce,
           fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConIxEnvExt.refl _, hce, fun _ => ?_⟩
    have hkc : ce'.keyOfCid cid = (ConIxArena.ofEnv ce' 64 64).env.keyOfCid cid := by rw [env_ofEnv]
    rw [hkc]
    exact .const0 hr (by unfold ConIxArena.exprTag; rw [hinf]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)) ha0
  · have hfd := mkEnvExpr_fields hns hiN ha0N ha1N hloN hhiN
    have hhr : RealExprHandle (ConIxArena.ofEnv ce' 64 64) ce.exprs.totalSize :=
      (ofEnv_realExpr_iff 64 64 _).mpr ⟨hns, by have := hce.pagesInv.totalGe2; omega, by omega⟩
    have htag : (ConIxArena.ofEnv ce' 64 64).exprTag ce.exprs.totalSize = etagConst0 := by
      unfold ConIxArena.exprTag; rw [hfd.1]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
    have hkc : ce.keyOfCid cid = (ConIxArena.ofEnv ce' 64 64).env.keyOfCid cid := by
      rw [env_ofEnv]; unfold ConIxEnv.keyOfCid; rw [hks]
    have hden : ExprDenotes (ConIxArena.ofEnv ce' 64 64) ce.exprs.totalSize (.const (ce.keyOfCid cid) []) := by
      rw [hkc]; exact .const0 hhr htag hfd.2.1
    have hmeta : ExprMetaOk (ConIxArena.ofEnv ce' 64 64) ce.exprs.totalSize (.const (ce.keyOfCid cid) []) := by
      refine ⟨by rw [hfd.2.2.2.1, hfd.2.2.2.2]; exact bVarMaskInv_const _ _,
       fun _ => Nat.zero_le _, fun _ => rfl, (fun _ _ hu => nomatch hu),
       fun hpf => ?_⟩
      unfold ConIxArena.exprIsProofFast at hpf; rw [hfd.1, infoIsProofFast_packInfo] at hpf
      obtain ⟨hp1, hp2⟩ := Bool.and_eq_true_iff.mp hpf
      have ⟨hlt, hne⟩ := constMeta_lt_of_pflag hp1
      have hnl : cmetaNumLvls (ce.consts.meta0At cid) = (0 : UInt32) := (beqU32_eq_true _ _).mp hp2
      right; left
      refine ⟨cid, [], ?_, by rw [env_ofEnv, hcs]; exact hlt,
              by rw [env_ofEnv, hcs]; exact hne, by rw [env_ofEnv, hcs, hnl]; rfl⟩
      rw [hkc]; rfl
    have hce' := envSoAInv_of_push_node hce (conIxEnv_eq_with_exprs hlv hcs hrr hpt htk hks hfl) hpi1 htot1 hext hden hmeta
      ⟨fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; rcases ht with h | h | h <;> exact absurd h (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide)⟩
    exact ⟨hlv, hcs, hrr, hpt, htk, hks, hfl, hext, hce', fun _ => hden⟩

theorem ConIxEnv.mkConst1_spec (ce : ConIxEnv) (cid : ConstId) (u : LevelId) {L : Level}
    (hce : EnvSoAInv ce) (hu : LvlDenotes (ConIxArena.ofEnv ce 64 64) u L) :
    let (ce', id) := ce.mkConst1 cid u
    ce'.levels = ce.levels ∧ ce'.consts = ce.consts ∧ ce'.recRules = ce.recRules ∧
    ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧ ce'.constKeys = ce.constKeys ∧
    ce'.failed = ce.failed ∧ ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false → ExprDenotes (ConIxArena.ofEnv ce' 64 64) id (.const (ce.keyOfCid cid) [L])) := by
  unfold ConIxEnv.mkConst1
  dsimp only
  let m0 := ce.consts.meta0At cid
  let isPrf := (cmetaPropFlags m0 &&& pflagAlwaysProp) != (0 : UInt32) && cmetaNumLvls m0 == (1 : UInt32)
  let hasLP := ce.levels.hasParamAt u.toNat
  let info := packInfo etagConst1 false hasLP false isPrf pwCodeUnknown 0
  have hne0 : info ≠ (0 : UInt32) := packInfo_ne_zero_of_tag_eb _ _ _ _ _ _ _ (by decide) (by decide)
  have hsp := ConIxEnv.internEnvExpr2_spec ce etagConst1 cid u info (mixHash32 13 (mixHash32 cid u)) 0 0 hce hne0
  rcases h : ce.internEnvExpr2 etagConst1 cid u info (mixHash32 13 (mixHash32 cid u)) 0 0 with ⟨ce', id⟩
  rw [h] at hsp; dsimp only at hsp ⊢
  obtain ⟨hlv, hcs, hrr, hpt, htk, hks, hfl, hdisj⟩ := hsp
  rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, hr, hinf, ha0, ha1⟩ |
    ⟨rfl, hns, htot1, hpi1, hext, hiN, ha0N, ha1N, hloN, hhiN⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConIxEnvExt.refl _, hce,
           fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConIxEnvExt.refl _, hce, fun _ => ?_⟩
    have hkc : ce'.keyOfCid cid = (ConIxArena.ofEnv ce' 64 64).env.keyOfCid cid := by rw [env_ofEnv]
    rw [hkc]
    exact .const1 hr (by unfold ConIxArena.exprTag; rw [hinf]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)) ha0 ha1 hu
  · have hfd := mkEnvExpr_fields hns hiN ha0N ha1N hloN hhiN
    have hhr : RealExprHandle (ConIxArena.ofEnv ce' 64 64) ce.exprs.totalSize :=
      (ofEnv_realExpr_iff 64 64 _).mpr ⟨hns, by have := hce.pagesInv.totalGe2; omega, by omega⟩
    have htag : (ConIxArena.ofEnv ce' 64 64).exprTag ce.exprs.totalSize = etagConst1 := by
      unfold ConIxArena.exprTag; rw [hfd.1]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
    have hkc : ce.keyOfCid cid = (ConIxArena.ofEnv ce' 64 64).env.keyOfCid cid := by
      rw [env_ofEnv]; unfold ConIxEnv.keyOfCid; rw [hks]
    have hu' : LvlDenotes (ConIxArena.ofEnv ce' 64 64) u L :=
      lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
        (by simpa [env_ofEnv] using hext) rfl hu
    have hden : ExprDenotes (ConIxArena.ofEnv ce' 64 64) ce.exprs.totalSize (.const (ce.keyOfCid cid) [L]) := by
      rw [hkc]; exact .const1 hhr htag hfd.2.1 hfd.2.2.1 hu'
    have hmeta : ExprMetaOk (ConIxArena.ofEnv ce' 64 64) ce.exprs.totalSize (.const (ce.keyOfCid cid) [L]) :=
      ⟨by rw [hfd.2.2.2.1, hfd.2.2.2.2]; exact bVarMaskInv_const _ _,
       fun _ => Nat.zero_le _, fun _ => rfl,
       fun hlp u0 hu0 => by
         unfold ConIxArena.exprHasLP at hlp; rw [hfd.1, infoHasLP_packInfo] at hlp
         have hEq : u0 = L := by simpa using hu0
         subst hEq
         have ⟨hnsU, _⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hu.live
         exact (hce.lvlFlags hu).2.2 (by
           unfold ConIxArena.lvlHasParam ConIxArena.lvlFlags ConIxArena.lvlInfo
           simp only [hnsU, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]; exact hlp),
       fun hpf => by
         unfold ConIxArena.exprIsProofFast at hpf; rw [hfd.1, infoIsProofFast_packInfo] at hpf
         obtain ⟨hp1, hp2⟩ := Bool.and_eq_true_iff.mp hpf
         have ⟨hlt, hne⟩ := constMeta_lt_of_pflag hp1
         have hnl : cmetaNumLvls (ce.consts.meta0At cid) = (1 : UInt32) := (beqU32_eq_true _ _).mp hp2
         right; left
         refine ⟨cid, [L], ?_, by rw [env_ofEnv, hcs]; exact hlt,
                 by rw [env_ofEnv, hcs]; exact hne, by rw [env_ofEnv, hcs, hnl]; rfl⟩
         rw [hkc]; rfl⟩
    have hce' := envSoAInv_of_push_node hce (conIxEnv_eq_with_exprs hlv hcs hrr hpt htk hks hfl) hpi1 htot1 hext hden hmeta
      ⟨fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun _ => by rw [hfd.2.2.1]; exact hu'.live,
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; rcases ht with h | h | h <;> exact absurd h (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide)⟩
    exact ⟨hlv, hcs, hrr, hpt, htk, hks, hfl, hext, hce', fun _ => hden⟩

private theorem mkConst_anyLP_false (us : Array LevelId) (lvls : EnvLevelSoA) :
    ∀ (rem i : Nat), i + rem = us.size →
      ConIxEnv.mkConst.anyLP us lvls rem i = false →
      ∀ j, i ≤ j → j < us.size → lvls.hasParamAt (us.getD j 0).toNat = false
  | 0, i, h, _, j, h1, h2 => by omega
  | rem + 1, i, h, hlp, j, h1, h2 => by
    unfold ConIxEnv.mkConst.anyLP at hlp
    have hnb : Nat.ble us.size i = false := by
      cases hb : Nat.ble us.size i with
      | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega
    simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hlp
    cases hpi : lvls.hasParamAt (us.getD i 0).toNat with
    | true => rw [hpi, ite_true_eb] at hlp; exact Bool.noConfusion hlp
    | false =>
      rw [hpi, ite_false_eb] at hlp
      by_cases heq : j = i
      · subst j; exact hpi
      · exact mkConst_anyLP_false us lvls rem (i + 1) (by omega) hlp j (by omega) h2

theorem ConIxEnv.mkConst_spec (ce : ConIxEnv) (cid : ConstId) (us : Array LevelId) {Ls : List Level}
    (hce : EnvSoAInv ce) (hlen : Ls.length = us.size)
    (hus : ∀ (i : Nat) (hi : i < Ls.length), LvlDenotes (ConIxArena.ofEnv ce 64 64) (us.getD i 0) Ls[i]) :
    let (ce', id) := ce.mkConst cid us
    ce'.levels = ce.levels ∧ ce'.consts = ce.consts ∧ ce'.recRules = ce.recRules ∧
    ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧ ce'.constKeys = ce.constKeys ∧
    ce'.failed = ce.failed ∧ ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false → ExprDenotes (ConIxArena.ofEnv ce' 64 64) id (.const (ce.keyOfCid cid) Ls)) := by
  unfold ConIxEnv.mkConst
  cases h0 : Nat.beq us.size 0 with
  | true =>
    rw [ite_true_eb]
    have hsz0 : us.size = 0 := Nat.eq_of_beq_eq_true h0
    have hLs : Ls = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hLs; exact ConIxEnv.mkConst0_spec ce cid hce
  | false =>
    rw [ite_false_eb]
    cases h1 : Nat.beq us.size 1 with
    | true =>
      rw [ite_true_eb]
      have hsz1 : us.size = 1 := Nat.eq_of_beq_eq_true h1
      cases Ls with
      | nil => simp at hlen; omega
      | cons L rest =>
        have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
        subst hrest
        exact ConIxEnv.mkConst1_spec ce cid (us.getD 0 0) hce (hus 0 (by simp))
    | false =>
      rw [ite_false_eb]
      have hps := ConIxEnv.pushEnvLvlSlice_spec ce us hce
      rcases hpsEq : ce.pushEnvLvlSlice us with ⟨ce1, sl⟩
      rw [hpsEq] at hps; dsimp only at hps ⊢
      obtain ⟨hlv1, hcs1, hrr1, hpt1, htk1, hks1, hfl1, hext1, hce1, hslSpec⟩ := hps
      cases hsent : isSentinel32 sl with
      | true =>
        rw [ite_true_eb]
        exact ⟨hlv1, hcs1, hrr1, hpt1, htk1, hks1, hfl1, hext1, hce1,
               fun h => by rw [hsent] at h; exact Bool.noConfusion h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hslLive, hslLen, hslAt⟩ := hslSpec hsent
        rcases ce1 with ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩
        dsimp only at hlv1 hcs1 hrr1 hpt1 htk1 hks1 hfl1 hslLive hslAt ⊢
        let m0 := cs1.meta0At cid
        let isPrf := (cmetaPropFlags m0 &&& pflagAlwaysProp) != (0 : UInt32) &&
          Nat.beq us.size (cmetaNumLvls m0).toNat
        let hasLP := ConIxEnv.mkConst.anyLP us lv1 us.size 0
        let info := packInfo etagConst false hasLP false isPrf pwCodeUnknown 0
        let h := ConIxEnv.mkConst.hashUs us us.size 0 (mixHash32 17 cid)
        have hpn := EnvExprSoA.pushNode_spec exprs1 info cid sl h 0 0 hce1.pagesInv
        rcases hpEq : exprs1.pushNode info cid sl h 0 0 with ⟨ea2, id⟩
        simp only [hpEq] at hpn ⊢
        rcases hpn with ⟨rfl, rfl⟩ | ⟨rfl, hns, htot2, hpi2, hsl2, hx0, hx1, hnp, hso, hsb, hag, hiN, ha0N, ha1N, hloN, hhiN⟩
        · exact ⟨hlv1, hcs1, hrr1, hpt1, htk1, hks1, hfl1, hext1, hce1,
                 fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
        · let ce2 : ConIxEnv := ⟨lv1, ea2, cs1, rr1, pt1, tk1, ks1, fl1⟩
          have hext12 : ConIxEnvExt ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ ce2 :=
            { ConIxEnvExt.refl _ with
              exprsLe := by dsimp [ce2]; omega
              exprsAgree := hag
              lvlSlicesLe := by dsimp [ce2]; rw [hsl2]; exact Nat.le_refl _
              lvlSlicesAgree := fun i _ => by dsimp [ce2]; rw [hsl2]
              extraLe := by dsimp [ce2]; rw [hx0]; exact Nat.le_refl _
              extra1Le := by dsimp [ce2]; rw [hx1]; exact Nat.le_refl _
              extraAgree := fun i _ => by dsimp [ce2]; rw [hx0, hx1]; exact ⟨rfl, rfl⟩
              natLe := by dsimp [ce2]; rw [hnp]; exact Nat.le_refl _
              natAgree := fun i _ => by dsimp [ce2]; rw [hnp]
              strOffLe := by dsimp [ce2]; rw [hso]; exact Nat.le_refl _
              strOffAgree := fun i _ => by dsimp [ce2]; rw [hso]
              strBytesLe := by dsimp [ce2]; rw [hsb]; exact Nat.le_refl _
              strBytesAgree := fun i _ => by dsimp [ce2]; rw [hsb] }
          have hext02 := hext1.trans hext12
          have hfd := mkEnvExpr_fields (ce' := ce2) hns hiN ha0N ha1N hloN hhiN
          have hhr : RealExprHandle (ConIxArena.ofEnv ce2 64 64) exprs1.totalSize :=
            (ofEnv_realExpr_iff 64 64 _).mpr ⟨hns, by have h2 := hce1.pagesInv.totalGe2; dsimp only at h2; omega, by dsimp [ce2]; omega⟩
          have htag : (ConIxArena.ofEnv ce2 64 64).exprTag exprs1.totalSize = etagConst := by
            unfold ConIxArena.exprTag; rw [hfd.1]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
          have hkc : ce.keyOfCid cid = (ConIxArena.ofEnv ce2 64 64).env.keyOfCid cid := by
            rw [env_ofEnv]; exact keyOfCid_of_constKeys_eq hks1.symm cid
          have hslLive2 : LiveLvlSlice (ConIxArena.ofEnv ce2 64 64) sl :=
            liveLvlSlice_of_envExt (a₁ := ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64)
              (a₂ := ConIxArena.ofEnv ce2 64 64) (by simpa [env_ofEnv] using hext12) rfl hslLive
          have hslAt2 : ∀ i, i < us.size → (ConIxArena.ofEnv ce2 64 64).lvlSliceElemAt sl i = us.getD i 0 := by
            intro i hi
            have hEq : (ConIxArena.ofEnv ce2 64 64).lvlSliceElemAt sl i =
                (ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).lvlSliceElemAt sl i := by
              unfold ConIxArena.lvlSliceElemAt; simp only [env_ofEnv, ce2, hsl2]; rfl
            rw [hEq]; exact hslAt i hi
          have hden : ExprDenotes (ConIxArena.ofEnv ce2 64 64) exprs1.totalSize (.const (ce.keyOfCid cid) Ls) := by
            rw [hkc]
            refine .const hhr htag hfd.2.1 hfd.2.2.1 hslLive2 (by omega) (fun i hi => ?_)
            rw [hslAt2 i (by omega)]
            exact lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce2 64 64)
              (by simpa [env_ofEnv] using hext02) rfl (hus i hi)
          have hmeta : ExprMetaOk (ConIxArena.ofEnv ce2 64 64) exprs1.totalSize (.const (ce.keyOfCid cid) Ls) :=
            ⟨by rw [hfd.2.2.2.1, hfd.2.2.2.2]; exact bVarMaskInv_const _ _,
             fun _ => Nat.zero_le _, fun _ => rfl,
             fun hlp u0 hu0 => by
               unfold ConIxArena.exprHasLP at hlp; rw [hfd.1, infoHasLP_packInfo] at hlp
               have hAll := mkConst_anyLP_false us lv1 us.size 0 (Nat.zero_add _) hlp
               obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu0
               have hdI := hus i hi
               have ⟨hnsI, _⟩ := (ofEnv_liveLvl_iff 64 64 (us.getD i 0)).mp hdI.live
               have hF := hAll i (Nat.zero_le _) (by omega)
               exact (hce.lvlFlags hdI).2.2 (by
                 unfold ConIxArena.lvlHasParam ConIxArena.lvlFlags ConIxArena.lvlInfo
                 simp only [hnsI, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
                 rw [← hlv1]; exact hF),
             fun hpf => by
               unfold ConIxArena.exprIsProofFast at hpf; rw [hfd.1, infoIsProofFast_packInfo] at hpf
               obtain ⟨hp1, hp2⟩ := Bool.and_eq_true_iff.mp hpf
               have ⟨hlt, hne⟩ := constMeta_lt_of_pflag hp1
               have hnl : us.size = (cmetaNumLvls (cs1.meta0At cid)).toNat := Nat.eq_of_beq_eq_true hp2
               right; left
               refine ⟨cid, Ls, by rw [hkc]; rfl, by rw [env_ofEnv]; exact hlt,
                       by rw [env_ofEnv]; exact hne, by rw [env_ofEnv]; dsimp [ce2]; omega⟩⟩
          have hce2 := envSoAInv_extend_one_expr hce1 hpi2 htot2 hext12 hden hmeta
            ⟨fun ht => by rw [htag] at ht; exact absurd ht (by decide),
             fun ht => by rw [htag] at ht; exact absurd ht (by decide),
             fun ht => by rw [htag] at ht; exact absurd ht (by decide),
             fun _ => ⟨by rw [hfd.2.2.1]; exact hslLive2, fun i hi => by
               rw [hfd.2.2.1] at hi ⊢; rw [hslAt2 i (by omega)]
               exact (lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce2 64 64)
                 (by simpa [env_ofEnv] using hext02) rfl (hus i (by omega))).live⟩,
             fun ht => by rw [htag] at ht; rcases ht with h | h | h <;> exact absurd h (by decide),
             fun ht => by rw [htag] at ht; exact absurd ht (by decide),
             fun ht => by rw [htag] at ht; exact absurd ht (by decide),
             fun ht => by rw [htag] at ht; exact absurd ht (by decide),
             fun ht => by rw [htag] at ht; exact absurd ht (by decide)⟩
          exact ⟨hlv1, hcs1, hrr1, hpt1, htk1, hks1, hfl1, hext02, hce2, fun _ => hden⟩

theorem ConIxEnv.mkApp_spec (ce : ConIxEnv) (fn arg : ExprId) {F X : Expr .anon}
    (hce : EnvSoAInv ce)
    (hF : ExprDenotes (ConIxArena.ofEnv ce 64 64) fn F)
    (hX : ExprDenotes (ConIxArena.ofEnv ce 64 64) arg X) :
    let (ce', id) := ce.mkApp fn arg
    ce'.levels = ce.levels ∧ ce'.consts = ce.consts ∧ ce'.recRules = ce.recRules ∧
    ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧ ce'.constKeys = ce.constKeys ∧
    ce'.failed = ce.failed ∧ ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false → ExprDenotes (ConIxArena.ofEnv ce' 64 64) id (.app F X)) := by
  have hmF := hce.metaOk hF
  have hmX := hce.metaOk hX
  have ⟨hnsF, _, _⟩ := (ofEnv_realExpr_iff 64 64 fn).mp hF.real
  have ⟨hnsX, _, _⟩ := (ofEnv_realExpr_iff 64 64 arg).mp hX.real
  have hiF : (ConIxArena.ofEnv ce 64 64).exprInfo fn = ce.exprs.infoAt fn := by
    unfold ConIxArena.exprInfo; simp [hnsF, env_ofEnv]
  have hiX : (ConIxArena.ofEnv ce 64 64).exprInfo arg = ce.exprs.infoAt arg := by
    unfold ConIxArena.exprInfo; simp [hnsX, env_ofEnv]
  have hloF : (ConIxArena.ofEnv ce 64 64).exprMaskLo fn = ce.exprs.maskLoAt fn := by
    unfold ConIxArena.exprMaskLo; simp [hnsF, env_ofEnv]
  have hhiF : (ConIxArena.ofEnv ce 64 64).exprMaskHi fn = ce.exprs.maskHiAt fn := by
    unfold ConIxArena.exprMaskHi; simp [hnsF, env_ofEnv]
  have hloX : (ConIxArena.ofEnv ce 64 64).exprMaskLo arg = ce.exprs.maskLoAt arg := by
    unfold ConIxArena.exprMaskLo; simp [hnsX, env_ofEnv]
  have hhiX : (ConIxArena.ofEnv ce 64 64).exprMaskHi arg = ce.exprs.maskHiAt arg := by
    unfold ConIxArena.exprMaskHi; simp [hnsX, env_ofEnv]
  unfold ConIxEnv.mkApp
  dsimp only
  let fi := ce.exprs.infoAt fn
  let ai := ce.exprs.infoAt arg
  let hasFV := infoHasFVar fi || infoHasFVar ai
  let hasLP := infoHasLP fi || infoHasLP ai
  let hasLPj := infoHasLetProj fi || infoHasLetProj ai
  let isPrf := infoIsProofFast fi
  let bvb := u32Max (infoBVarBound fi) (infoBVarBound ai)
  let mLo := ce.exprs.maskLoAt fn ||| ce.exprs.maskLoAt arg
  let mHi := ce.exprs.maskHiAt fn ||| ce.exprs.maskHiAt arg
  let info := packInfo etagApp hasFV hasLP hasLPj isPrf pwCodeUnknown bvb
  have hne0 : info ≠ (0 : UInt32) := packInfo_ne_zero_of_tag_eb _ _ _ _ _ _ _ (by decide) (by decide)
  have hbvbLt : bvb.toNat < 2 ^ 16 := u32Max_lt_2_16_eb (infoBVarBound_lt_2_16 _) (infoBVarBound_lt_2_16 _)
  have hsp := ConIxEnv.internEnvExpr2_spec ce etagApp fn arg info
    (mixHash32 19 (mixHash32 (ce.exprs.hashAt fn) (ce.exprs.hashAt arg))) mLo mHi hce hne0
  rcases h : ce.internEnvExpr2 etagApp fn arg info
      (mixHash32 19 (mixHash32 (ce.exprs.hashAt fn) (ce.exprs.hashAt arg))) mLo mHi with ⟨ce', id⟩
  rw [h] at hsp; dsimp only at hsp ⊢
  obtain ⟨hlv, hcs, hrr, hpt, htk, hks, hfl, hdisj⟩ := hsp
  rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, hr, hinf, ha0, ha1⟩ |
    ⟨rfl, hns, htot1, hpi1, hext, hiN, ha0N, ha1N, hloN, hhiN⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConIxEnvExt.refl _, hce,
           fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConIxEnvExt.refl _, hce, fun _ =>
      .app hr (by unfold ConIxArena.exprTag; rw [hinf]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)) ha0 ha1 hF hX⟩
  · have hfd := mkEnvExpr_fields hns hiN ha0N ha1N hloN hhiN
    have hhr : RealExprHandle (ConIxArena.ofEnv ce' 64 64) ce.exprs.totalSize :=
      (ofEnv_realExpr_iff 64 64 _).mpr ⟨hns, by have := hce.pagesInv.totalGe2; omega, by omega⟩
    have htag : (ConIxArena.ofEnv ce' 64 64).exprTag ce.exprs.totalSize = etagApp := by
      unfold ConIxArena.exprTag; rw [hfd.1]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
    have hF' := exprDenotes_of_envExt_sameKeys (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
      (by simpa [env_ofEnv] using hext) (by simp [env_ofEnv, hks]) rfl rfl hF
    have hX' := exprDenotes_of_envExt_sameKeys (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
      (by simpa [env_ofEnv] using hext) (by simp [env_ofEnv, hks]) rfl rfl hX
    have hden : ExprDenotes (ConIxArena.ofEnv ce' 64 64) ce.exprs.totalSize (.app F X) :=
      .app hhr htag hfd.2.1 hfd.2.2.1 hF' hX'
    have hmeta : ExprMetaOk (ConIxArena.ofEnv ce' 64 64) ce.exprs.totalSize (.app F X) :=
      ⟨by rw [hfd.2.2.2.1, hfd.2.2.2.2]
          exact bVarMaskInv_app (hloF ▸ hhiF ▸ hmF.mask) (hloX ▸ hhiX ▸ hmX.mask),
       fun hb => by
         unfold ConIxArena.exprBVarBound at hb ⊢
         rw [hfd.1, infoBVarBound_packInfo, u32_and_mask_lt_eb _ 0xFFFF 16 (by decide) hbvbLt] at hb ⊢
         dsimp only [bvb] at hb ⊢
         have ⟨h1, h2, hle1, hle2⟩ := u32Max_ne_sat_eb hb (infoBVarBound_lt_2_16 _) (infoBVarBound_lt_2_16 _)
         have hF1 := hmF.bvb (by unfold ConIxArena.exprBVarBound; rw [hiF]; exact h1)
         have hX1 := hmX.bvb (by unfold ConIxArena.exprBVarBound; rw [hiX]; exact h2)
         unfold ConIxArena.exprBVarBound at hF1 hX1; rw [hiF] at hF1; rw [hiX] at hX1
         dsimp only [fi, ai] at hle1 hle2 ⊢
         simp only [Expr.bvarBound]; omega,
       fun hfv => by
         unfold ConIxArena.exprHasFVar at hfv; rw [hfd.1, infoHasFVar_packInfo] at hfv
         obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hfv
         simp [Expr.hasFvar, hmF.noFVar (by unfold ConIxArena.exprHasFVar; rw [hiF]; exact h1),
               hmX.noFVar (by unfold ConIxArena.exprHasFVar; rw [hiX]; exact h2)],
       fun hlp => by
         unfold ConIxArena.exprHasLP at hlp; rw [hfd.1, infoHasLP_packInfo] at hlp
         obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hlp
         exact ⟨hmF.noLP (by unfold ConIxArena.exprHasLP; rw [hiF]; exact h1),
                hmX.noLP (by unfold ConIxArena.exprHasLP; rw [hiX]; exact h2)⟩,
       fun hpf => by
         unfold ConIxArena.exprIsProofFast at hpf; rw [hfd.1, infoIsProofFast_packInfo] at hpf
         have hpF := hmF.proofFast (by unfold ConIxArena.exprIsProofFast; rw [hiF]; exact hpf)
         rw [env_ofEnv] at hpF ⊢
         have hpF' := proofFastSpec_of_same_consts_keys hcs hks hpF
         rcases hpF' with h1 | ⟨cid, us, hfn, hlt, hpf1, hlen⟩ | ⟨fid, dom, hfn, hdom⟩
         · exact Or.inl (by simp [Expr.getAppFn, h1])
         · exact Or.inr (Or.inl ⟨cid, us, by simp [Expr.getAppFn, hfn], hlt, hpf1, hlen⟩)
         · exact Or.inr (Or.inr ⟨fid, dom, by simp [Expr.getAppFn, hfn], hdom⟩)⟩
    have hce' := envSoAInv_of_push_node hce (conIxEnv_eq_with_exprs hlv hcs hrr hpt htk hks hfl) hpi1 htot1 hext hden hmeta
      ⟨fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun _ => ⟨by rw [hfd.2.1]; exact hF'.real, by rw [hfd.2.2.1]; exact hX'.real⟩,
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide)⟩
    exact ⟨hlv, hcs, hrr, hpt, htk, hks, hfl, hext, hce', fun _ => hden⟩

theorem ConIxEnv.mkLam_spec (ce : ConIxEnv) (domTy body pwCode : UInt32) {Dom Body : Expr .anon}
    (hce : EnvSoAInv ce)
    (hD : ExprDenotes (ConIxArena.ofEnv ce 64 64) domTy Dom)
    (hB : ExprDenotes (ConIxArena.ofEnv ce 64 64) body Body) :
    let (ce', id) := ce.mkLam domTy body pwCode
    ce'.levels = ce.levels ∧ ce'.consts = ce.consts ∧ ce'.recRules = ce.recRules ∧
    ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧ ce'.constKeys = ce.constKeys ∧
    ce'.failed = ce.failed ∧ ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false →
      ExprDenotes (ConIxArena.ofEnv ce' 64 64) id (.lam Dom Body { pw := decodePwCode8 (pwCode &&& 0xFF) })) := by
  have hmD := hce.metaOk hD
  have hmB := hce.metaOk hB
  have ⟨hnsD, _, _⟩ := (ofEnv_realExpr_iff 64 64 domTy).mp hD.real
  have ⟨hnsB, _, _⟩ := (ofEnv_realExpr_iff 64 64 body).mp hB.real
  have hiD : (ConIxArena.ofEnv ce 64 64).exprInfo domTy = ce.exprs.infoAt domTy := by
    unfold ConIxArena.exprInfo; simp [hnsD, env_ofEnv]
  have hiB : (ConIxArena.ofEnv ce 64 64).exprInfo body = ce.exprs.infoAt body := by
    unfold ConIxArena.exprInfo; simp [hnsB, env_ofEnv]
  have hloD : (ConIxArena.ofEnv ce 64 64).exprMaskLo domTy = ce.exprs.maskLoAt domTy := by
    unfold ConIxArena.exprMaskLo; simp [hnsD, env_ofEnv]
  have hhiD : (ConIxArena.ofEnv ce 64 64).exprMaskHi domTy = ce.exprs.maskHiAt domTy := by
    unfold ConIxArena.exprMaskHi; simp [hnsD, env_ofEnv]
  have hloB : (ConIxArena.ofEnv ce 64 64).exprMaskLo body = ce.exprs.maskLoAt body := by
    unfold ConIxArena.exprMaskLo; simp [hnsB, env_ofEnv]
  have hhiB : (ConIxArena.ofEnv ce 64 64).exprMaskHi body = ce.exprs.maskHiAt body := by
    unfold ConIxArena.exprMaskHi; simp [hnsB, env_ofEnv]
  rcases ce with ⟨lv, exprs, cs, rr, pt, tk, ks, fl⟩
  unfold ConIxEnv.mkLam
  dsimp only at hiD hiB hloD hhiD hloB hhiB ⊢
  let di := exprs.infoAt domTy
  let bi := exprs.infoAt body
  let hasFV := infoHasFVar di || infoHasFVar bi
  let hasLP := infoHasLP di || infoHasLP bi || u32Le pwCodeOneBase pwCode
  let hasLPj := infoHasLetProj di || infoHasLetProj bi
  let bvb := u32Max (infoBVarBound di) (satPred16 (infoBVarBound bi))
  let sLo := (shiftBinderMask32 (exprs.maskLoAt body) (exprs.maskHiAt body)).1
  let sHi := (shiftBinderMask32 (exprs.maskLoAt body) (exprs.maskHiAt body)).2
  let mLo := exprs.maskLoAt domTy ||| sLo
  let mHi := exprs.maskHiAt domTy ||| sHi
  let info := packInfo etagLam hasFV hasLP hasLPj false pwCode bvb
  let h := mixHash32 23 (mixHash32 (exprs.hashAt domTy) (mixHash32 (exprs.hashAt body) pwCode))
  have hbvbLt : bvb.toNat < 2 ^ 16 :=
    u32Max_lt_2_16_eb (infoBVarBound_lt_2_16 _) (satPred16_lt_2_16_eb (infoBVarBound_lt_2_16 _))
  have hpn := EnvExprSoA.pushNode_spec exprs info domTy body h mLo mHi hce.pagesInv
  rcases hpEq : exprs.pushNode info domTy body h mLo mHi with ⟨ea1, id⟩
  rw [hpEq] at hpn; dsimp only at hpn ⊢
  rcases hpn with ⟨rfl, rfl⟩ | ⟨rfl, hns, htot1, hpi1, hsl, hx0, hx1, hnp, hso, hsb, hag, hiN, ha0N, ha1N, hloN, hhiN⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConIxEnvExt.refl _, hce,
           fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
  · let ce' : ConIxEnv := ⟨lv, ea1, cs, rr, pt, tk, ks, fl⟩
    have hext : ConIxEnvExt ⟨lv, exprs, cs, rr, pt, tk, ks, fl⟩ ce' :=
      { ConIxEnvExt.refl _ with
        exprsLe := by dsimp [ce']; omega
        exprsAgree := hag
        lvlSlicesLe := by dsimp [ce']; rw [hsl]; exact Nat.le_refl _
        lvlSlicesAgree := fun i _ => by dsimp [ce']; rw [hsl]
        extraLe := by dsimp [ce']; rw [hx0]; exact Nat.le_refl _
        extra1Le := by dsimp [ce']; rw [hx1]; exact Nat.le_refl _
        extraAgree := fun i _ => by dsimp [ce']; rw [hx0, hx1]; exact ⟨rfl, rfl⟩
        natLe := by dsimp [ce']; rw [hnp]; exact Nat.le_refl _
        natAgree := fun i _ => by dsimp [ce']; rw [hnp]
        strOffLe := by dsimp [ce']; rw [hso]; exact Nat.le_refl _
        strOffAgree := fun i _ => by dsimp [ce']; rw [hso]
        strBytesLe := by dsimp [ce']; rw [hsb]; exact Nat.le_refl _
        strBytesAgree := fun i _ => by dsimp [ce']; rw [hsb] }
    have hfd := mkEnvExpr_fields (ce' := ce') hns hiN ha0N ha1N hloN hhiN
    have hhr : RealExprHandle (ConIxArena.ofEnv ce' 64 64) exprs.totalSize :=
      (ofEnv_realExpr_iff 64 64 _).mpr ⟨hns, by have h2 := hce.pagesInv.totalGe2; dsimp only at h2; omega, by dsimp [ce']; omega⟩
    have htag : (ConIxArena.ofEnv ce' 64 64).exprTag exprs.totalSize = etagLam := by
      unfold ConIxArena.exprTag; rw [hfd.1]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
    have hpwEq : (ConIxArena.ofEnv ce' 64 64).exprPwCode exprs.totalSize = (pwCode &&& 0xFF) := by
      unfold ConIxArena.exprPwCode; rw [hfd.1]; exact infoPwCode_packInfo _ _ _ _ _ _ _
    have hD' := exprDenotes_of_envExt_sameKeys
      (a₁ := ConIxArena.ofEnv ⟨lv, exprs, cs, rr, pt, tk, ks, fl⟩ 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
      (by simpa [env_ofEnv] using hext) (by simp [env_ofEnv, ce']) rfl rfl hD
    have hB' := exprDenotes_of_envExt_sameKeys
      (a₁ := ConIxArena.ofEnv ⟨lv, exprs, cs, rr, pt, tk, ks, fl⟩ 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
      (by simpa [env_ofEnv] using hext) (by simp [env_ofEnv, ce']) rfl rfl hB
    have hden : ExprDenotes (ConIxArena.ofEnv ce' 64 64) exprs.totalSize
        (.lam Dom Body { pw := decodePwCode8 (pwCode &&& 0xFF) }) := by
      rw [← hpwEq]; exact .lam hhr htag hfd.2.1 hfd.2.2.1 hD' hB'
    have hmeta : ExprMetaOk (ConIxArena.ofEnv ce' 64 64) exprs.totalSize
        (.lam Dom Body { pw := decodePwCode8 (pwCode &&& 0xFF) }) :=
      ⟨by rw [hfd.2.2.2.1, hfd.2.2.2.2]
          exact bVarMaskInv_lam (hloD ▸ hhiD ▸ hmD.mask) (hloB ▸ hhiB ▸ hmB.mask),
       fun hb => by
         unfold ConIxArena.exprBVarBound at hb ⊢
         rw [hfd.1, infoBVarBound_packInfo, u32_and_mask_lt_eb _ 0xFFFF 16 (by decide) hbvbLt] at hb ⊢
         dsimp only [bvb] at hb ⊢
         have ⟨h1, h2, hle1, hle2⟩ := u32Max_ne_sat_eb hb (infoBVarBound_lt_2_16 _) (satPred16_lt_2_16_eb (infoBVarBound_lt_2_16 _))
         have hD1 := hmD.bvb (by unfold ConIxArena.exprBVarBound; rw [hiD]; exact h1)
         have hB1 := satPred16_sound_eb (fun hs => by
           have := hmB.bvb (by unfold ConIxArena.exprBVarBound; rw [hiB]; exact hs)
           unfold ConIxArena.exprBVarBound at this; rw [hiB] at this; exact this) h2
         unfold ConIxArena.exprBVarBound at hD1; rw [hiD] at hD1
         dsimp only [di, bi] at hle1 hle2 hB1 ⊢
         simp only [Expr.bvarBound]; omega,
       fun hfv => by
         unfold ConIxArena.exprHasFVar at hfv; rw [hfd.1, infoHasFVar_packInfo] at hfv
         obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hfv
         simp [Expr.hasFvar, hmD.noFVar (by unfold ConIxArena.exprHasFVar; rw [hiD]; exact h1),
               hmB.noFVar (by unfold ConIxArena.exprHasFVar; rw [hiB]; exact h2)],
       fun hlp => by
         unfold ConIxArena.exprHasLP at hlp; rw [hfd.1, infoHasLP_packInfo] at hlp
         obtain ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp hlp
         obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
         have hpwLt3 : pwCode.toNat < 3 := by
           by_cases h0 : pwCode.toNat < 3
           · exact h0
           · exfalso; rw [(u32Le_eq_true pwCodeOneBase pwCode).mpr (by change 3 ≤ pwCode.toNat; omega)] at h3; exact Bool.noConfusion h3
         have hpwMask : pwCode &&& 0xFF = pwCode := u32_and_mask_lt_eb pwCode 0xFF 8 (by decide) (by omega)
         exact ⟨hmD.noLP (by unfold ConIxArena.exprHasLP; rw [hiD]; exact h1),
                hmB.noLP (by unfold ConIxArena.exprHasLP; rw [hiB]; exact h2),
                by rw [hpwMask]; exact decodePwCode8_lt_oneBase_eb h3⟩,
       fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hfd.1, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩
    have hce' := envSoAInv_extend_one_expr hce hpi1 htot1 hext hden hmeta
      ⟨fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun _ => ⟨by rw [hfd.2.1]; exact hD'.real, by rw [hfd.2.2.1]; exact hB'.real⟩,
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide)⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hext, hce', fun _ => hden⟩

theorem ConIxEnv.mkForallE_spec (ce : ConIxEnv) (domTy body pwCode : UInt32) {Dom Body : Expr .anon}
    (hce : EnvSoAInv ce)
    (hD : ExprDenotes (ConIxArena.ofEnv ce 64 64) domTy Dom)
    (hB : ExprDenotes (ConIxArena.ofEnv ce 64 64) body Body) :
    let (ce', id) := ce.mkForallE domTy body pwCode
    ce'.levels = ce.levels ∧ ce'.consts = ce.consts ∧ ce'.recRules = ce.recRules ∧
    ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧ ce'.constKeys = ce.constKeys ∧
    ce'.failed = ce.failed ∧ ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false →
      ExprDenotes (ConIxArena.ofEnv ce' 64 64) id (.forallE Dom Body { pw := decodePwCode8 (pwCode &&& 0xFF) })) := by
  have hmD := hce.metaOk hD
  have hmB := hce.metaOk hB
  have ⟨hnsD, _, _⟩ := (ofEnv_realExpr_iff 64 64 domTy).mp hD.real
  have ⟨hnsB, _, _⟩ := (ofEnv_realExpr_iff 64 64 body).mp hB.real
  have hiD : (ConIxArena.ofEnv ce 64 64).exprInfo domTy = ce.exprs.infoAt domTy := by
    unfold ConIxArena.exprInfo; simp [hnsD, env_ofEnv]
  have hiB : (ConIxArena.ofEnv ce 64 64).exprInfo body = ce.exprs.infoAt body := by
    unfold ConIxArena.exprInfo; simp [hnsB, env_ofEnv]
  have hloD : (ConIxArena.ofEnv ce 64 64).exprMaskLo domTy = ce.exprs.maskLoAt domTy := by
    unfold ConIxArena.exprMaskLo; simp [hnsD, env_ofEnv]
  have hhiD : (ConIxArena.ofEnv ce 64 64).exprMaskHi domTy = ce.exprs.maskHiAt domTy := by
    unfold ConIxArena.exprMaskHi; simp [hnsD, env_ofEnv]
  have hloB : (ConIxArena.ofEnv ce 64 64).exprMaskLo body = ce.exprs.maskLoAt body := by
    unfold ConIxArena.exprMaskLo; simp [hnsB, env_ofEnv]
  have hhiB : (ConIxArena.ofEnv ce 64 64).exprMaskHi body = ce.exprs.maskHiAt body := by
    unfold ConIxArena.exprMaskHi; simp [hnsB, env_ofEnv]
  rcases ce with ⟨lv, exprs, cs, rr, pt, tk, ks, fl⟩
  unfold ConIxEnv.mkForallE
  dsimp only at hiD hiB hloD hhiD hloB hhiB ⊢
  let di := exprs.infoAt domTy
  let bi := exprs.infoAt body
  let hasFV := infoHasFVar di || infoHasFVar bi
  let hasLP := infoHasLP di || infoHasLP bi || u32Le pwCodeOneBase pwCode
  let hasLPj := infoHasLetProj di || infoHasLetProj bi
  let bvb := u32Max (infoBVarBound di) (satPred16 (infoBVarBound bi))
  let sLo := (shiftBinderMask32 (exprs.maskLoAt body) (exprs.maskHiAt body)).1
  let sHi := (shiftBinderMask32 (exprs.maskLoAt body) (exprs.maskHiAt body)).2
  let mLo := exprs.maskLoAt domTy ||| sLo
  let mHi := exprs.maskHiAt domTy ||| sHi
  let info := packInfo etagForallE hasFV hasLP hasLPj false pwCode bvb
  let h := mixHash32 29 (mixHash32 (exprs.hashAt domTy) (mixHash32 (exprs.hashAt body) pwCode))
  have hbvbLt : bvb.toNat < 2 ^ 16 :=
    u32Max_lt_2_16_eb (infoBVarBound_lt_2_16 _) (satPred16_lt_2_16_eb (infoBVarBound_lt_2_16 _))
  have hpn := EnvExprSoA.pushNode_spec exprs info domTy body h mLo mHi hce.pagesInv
  rcases hpEq : exprs.pushNode info domTy body h mLo mHi with ⟨ea1, id⟩
  rw [hpEq] at hpn; dsimp only at hpn ⊢
  rcases hpn with ⟨rfl, rfl⟩ | ⟨rfl, hns, htot1, hpi1, hsl, hx0, hx1, hnp, hso, hsb, hag, hiN, ha0N, ha1N, hloN, hhiN⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConIxEnvExt.refl _, hce,
           fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
  · let ce' : ConIxEnv := ⟨lv, ea1, cs, rr, pt, tk, ks, fl⟩
    have hext : ConIxEnvExt ⟨lv, exprs, cs, rr, pt, tk, ks, fl⟩ ce' :=
      { ConIxEnvExt.refl _ with
        exprsLe := by dsimp [ce']; omega
        exprsAgree := hag
        lvlSlicesLe := by dsimp [ce']; rw [hsl]; exact Nat.le_refl _
        lvlSlicesAgree := fun i _ => by dsimp [ce']; rw [hsl]
        extraLe := by dsimp [ce']; rw [hx0]; exact Nat.le_refl _
        extra1Le := by dsimp [ce']; rw [hx1]; exact Nat.le_refl _
        extraAgree := fun i _ => by dsimp [ce']; rw [hx0, hx1]; exact ⟨rfl, rfl⟩
        natLe := by dsimp [ce']; rw [hnp]; exact Nat.le_refl _
        natAgree := fun i _ => by dsimp [ce']; rw [hnp]
        strOffLe := by dsimp [ce']; rw [hso]; exact Nat.le_refl _
        strOffAgree := fun i _ => by dsimp [ce']; rw [hso]
        strBytesLe := by dsimp [ce']; rw [hsb]; exact Nat.le_refl _
        strBytesAgree := fun i _ => by dsimp [ce']; rw [hsb] }
    have hfd := mkEnvExpr_fields (ce' := ce') hns hiN ha0N ha1N hloN hhiN
    have hhr : RealExprHandle (ConIxArena.ofEnv ce' 64 64) exprs.totalSize :=
      (ofEnv_realExpr_iff 64 64 _).mpr ⟨hns, by have h2 := hce.pagesInv.totalGe2; dsimp only at h2; omega, by dsimp [ce']; omega⟩
    have htag : (ConIxArena.ofEnv ce' 64 64).exprTag exprs.totalSize = etagForallE := by
      unfold ConIxArena.exprTag; rw [hfd.1]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
    have hpwEq : (ConIxArena.ofEnv ce' 64 64).exprPwCode exprs.totalSize = (pwCode &&& 0xFF) := by
      unfold ConIxArena.exprPwCode; rw [hfd.1]; exact infoPwCode_packInfo _ _ _ _ _ _ _
    have hD' := exprDenotes_of_envExt_sameKeys
      (a₁ := ConIxArena.ofEnv ⟨lv, exprs, cs, rr, pt, tk, ks, fl⟩ 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
      (by simpa [env_ofEnv] using hext) (by simp [env_ofEnv, ce']) rfl rfl hD
    have hB' := exprDenotes_of_envExt_sameKeys
      (a₁ := ConIxArena.ofEnv ⟨lv, exprs, cs, rr, pt, tk, ks, fl⟩ 64 64) (a₂ := ConIxArena.ofEnv ce' 64 64)
      (by simpa [env_ofEnv] using hext) (by simp [env_ofEnv, ce']) rfl rfl hB
    have hden : ExprDenotes (ConIxArena.ofEnv ce' 64 64) exprs.totalSize
        (.forallE Dom Body { pw := decodePwCode8 (pwCode &&& 0xFF) }) := by
      rw [← hpwEq]; exact .forallE hhr htag hfd.2.1 hfd.2.2.1 hD' hB'
    have hmeta : ExprMetaOk (ConIxArena.ofEnv ce' 64 64) exprs.totalSize
        (.forallE Dom Body { pw := decodePwCode8 (pwCode &&& 0xFF) }) :=
      ⟨by rw [hfd.2.2.2.1, hfd.2.2.2.2]
          exact bVarMaskInv_forallE (hloD ▸ hhiD ▸ hmD.mask) (hloB ▸ hhiB ▸ hmB.mask),
       fun hb => by
         unfold ConIxArena.exprBVarBound at hb ⊢
         rw [hfd.1, infoBVarBound_packInfo, u32_and_mask_lt_eb _ 0xFFFF 16 (by decide) hbvbLt] at hb ⊢
         dsimp only [bvb] at hb ⊢
         have ⟨h1, h2, hle1, hle2⟩ := u32Max_ne_sat_eb hb (infoBVarBound_lt_2_16 _) (satPred16_lt_2_16_eb (infoBVarBound_lt_2_16 _))
         have hD1 := hmD.bvb (by unfold ConIxArena.exprBVarBound; rw [hiD]; exact h1)
         have hB1 := satPred16_sound_eb (fun hs => by
           have := hmB.bvb (by unfold ConIxArena.exprBVarBound; rw [hiB]; exact hs)
           unfold ConIxArena.exprBVarBound at this; rw [hiB] at this; exact this) h2
         unfold ConIxArena.exprBVarBound at hD1; rw [hiD] at hD1
         dsimp only [di, bi] at hle1 hle2 hB1 ⊢
         simp only [Expr.bvarBound]; omega,
       fun hfv => by
         unfold ConIxArena.exprHasFVar at hfv; rw [hfd.1, infoHasFVar_packInfo] at hfv
         obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hfv
         simp [Expr.hasFvar, hmD.noFVar (by unfold ConIxArena.exprHasFVar; rw [hiD]; exact h1),
               hmB.noFVar (by unfold ConIxArena.exprHasFVar; rw [hiB]; exact h2)],
       fun hlp => by
         unfold ConIxArena.exprHasLP at hlp; rw [hfd.1, infoHasLP_packInfo] at hlp
         obtain ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp hlp
         obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
         have hpwLt3 : pwCode.toNat < 3 := by
           by_cases h0 : pwCode.toNat < 3
           · exact h0
           · exfalso; rw [(u32Le_eq_true pwCodeOneBase pwCode).mpr (by change 3 ≤ pwCode.toNat; omega)] at h3; exact Bool.noConfusion h3
         have hpwMask : pwCode &&& 0xFF = pwCode := u32_and_mask_lt_eb pwCode 0xFF 8 (by decide) (by omega)
         exact ⟨hmD.noLP (by unfold ConIxArena.exprHasLP; rw [hiD]; exact h1),
                hmB.noLP (by unfold ConIxArena.exprHasLP; rw [hiB]; exact h2),
                by rw [hpwMask]; exact decodePwCode8_lt_oneBase_eb h3⟩,
       fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hfd.1, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩
    have hce' := envSoAInv_extend_one_expr hce hpi1 htot1 hext hden hmeta
      ⟨fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun _ => ⟨by rw [hfd.2.1]; exact hD'.real, by rw [hfd.2.2.1]; exact hB'.real⟩,
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide),
       fun ht => by rw [htag] at ht; exact absurd ht (by decide)⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hext, hce', fun _ => hden⟩

theorem ConIxEnv.mkLetE_spec (ce : ConIxEnv) (ty val body : ExprId) {Ty V B : Expr .anon}
    (hce : EnvSoAInv ce)
    (hT : ExprDenotes (ConIxArena.ofEnv ce 64 64) ty Ty)
    (hV : ExprDenotes (ConIxArena.ofEnv ce 64 64) val V)
    (hB : ExprDenotes (ConIxArena.ofEnv ce 64 64) body B) :
    let (ce', id) := ce.mkLetE ty val body
    ce'.levels = ce.levels ∧ ce'.consts = ce.consts ∧ ce'.recRules = ce.recRules ∧
    ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧ ce'.constKeys = ce.constKeys ∧
    ce'.failed = ce.failed ∧ ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false →
      ExprDenotes (ConIxArena.ofEnv ce' 64 64) id (.letE Ty V B { nonDep := false })) := by
  unfold ConIxEnv.mkLetE
  have hpx := ConIxEnv.pushEnvExtra_spec ce val body hce
  rcases hpxEq : ce.pushEnvExtra val body with ⟨ce1, ex⟩
  rw [hpxEq] at hpx; dsimp only at hpx ⊢
  obtain ⟨hlv1, hcs1, hrr1, hpt1, htk1, hks1, hfl1, hext1, hce1, hexSpec⟩ := hpx
  cases hsent : isSentinel32 ex with
  | true =>
    simp only [↓reduceIte]
    exact ⟨hlv1, hcs1, hrr1, hpt1, htk1, hks1, hfl1, hext1, hce1,
           fun h => by rw [hsent] at h; exact Bool.noConfusion h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hexLive, hex0, hex1⟩ := hexSpec hsent
    have hT1 := exprDenotes_of_envExt_sameKeys (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce1 64 64)
      (by simpa [env_ofEnv] using hext1) (by simp [env_ofEnv, hks1]) rfl rfl hT
    have hV1 := exprDenotes_of_envExt_sameKeys (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce1 64 64)
      (by simpa [env_ofEnv] using hext1) (by simp [env_ofEnv, hks1]) rfl rfl hV
    have hB1 := exprDenotes_of_envExt_sameKeys (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce1 64 64)
      (by simpa [env_ofEnv] using hext1) (by simp [env_ofEnv, hks1]) rfl rfl hB
    have hmT := hce1.metaOk hT1; have hmV := hce1.metaOk hV1; have hmB := hce1.metaOk hB1
    have ⟨hnsT, _, _⟩ := (ofEnv_realExpr_iff 64 64 ty).mp hT1.real
    have ⟨hnsV, _, _⟩ := (ofEnv_realExpr_iff 64 64 val).mp hV1.real
    have ⟨hnsB, _, _⟩ := (ofEnv_realExpr_iff 64 64 body).mp hB1.real
    rcases ce1 with ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩
    dsimp only at hlv1 hcs1 hrr1 hpt1 htk1 hks1 hfl1 hexLive hex0 hex1 ⊢
    have hiT : (ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).exprInfo ty = exprs1.infoAt ty := by
      unfold ConIxArena.exprInfo; simp [hnsT, env_ofEnv]
    have hiV : (ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).exprInfo val = exprs1.infoAt val := by
      unfold ConIxArena.exprInfo; simp [hnsV, env_ofEnv]
    have hiB : (ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).exprInfo body = exprs1.infoAt body := by
      unfold ConIxArena.exprInfo; simp [hnsB, env_ofEnv]
    have hloT : (ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).exprMaskLo ty = exprs1.maskLoAt ty := by
      unfold ConIxArena.exprMaskLo; simp [hnsT, env_ofEnv]
    have hhiT : (ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).exprMaskHi ty = exprs1.maskHiAt ty := by
      unfold ConIxArena.exprMaskHi; simp [hnsT, env_ofEnv]
    have hloV : (ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).exprMaskLo val = exprs1.maskLoAt val := by
      unfold ConIxArena.exprMaskLo; simp [hnsV, env_ofEnv]
    have hhiV : (ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).exprMaskHi val = exprs1.maskHiAt val := by
      unfold ConIxArena.exprMaskHi; simp [hnsV, env_ofEnv]
    have hloB : (ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).exprMaskLo body = exprs1.maskLoAt body := by
      unfold ConIxArena.exprMaskLo; simp [hnsB, env_ofEnv]
    have hhiB : (ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).exprMaskHi body = exprs1.maskHiAt body := by
      unfold ConIxArena.exprMaskHi; simp [hnsB, env_ofEnv]
    let ti := exprs1.infoAt ty; let vi := exprs1.infoAt val; let bi := exprs1.infoAt body
    let hasFV := infoHasFVar ti || infoHasFVar vi || infoHasFVar bi
    let hasLP := infoHasLP ti || infoHasLP vi || infoHasLP bi
    let bvb := u32Max (u32Max (infoBVarBound ti) (infoBVarBound vi)) (satPred16 (infoBVarBound bi))
    let sLo := (shiftBinderMask32 (exprs1.maskLoAt body) (exprs1.maskHiAt body)).1
    let sHi := (shiftBinderMask32 (exprs1.maskLoAt body) (exprs1.maskHiAt body)).2
    let mLo := exprs1.maskLoAt ty ||| exprs1.maskLoAt val ||| sLo
    let mHi := exprs1.maskHiAt ty ||| exprs1.maskHiAt val ||| sHi
    let info := packInfo etagLetE hasFV hasLP true false pwCodeUnknown bvb
    let h := mixHash32 31 (mixHash32 (exprs1.hashAt ty) (mixHash32 (exprs1.hashAt val) (exprs1.hashAt body)))
    have hbvb12 : (u32Max (infoBVarBound ti) (infoBVarBound vi)).toNat < 2 ^ 16 :=
      u32Max_lt_2_16_eb (infoBVarBound_lt_2_16 _) (infoBVarBound_lt_2_16 _)
    have hbvbLt : bvb.toNat < 2 ^ 16 := u32Max_lt_2_16_eb hbvb12 (satPred16_lt_2_16_eb (infoBVarBound_lt_2_16 _))
    have hpn := EnvExprSoA.pushNode_spec exprs1 info ty ex h mLo mHi hce1.pagesInv
    rcases hpEq : exprs1.pushNode info ty ex h mLo mHi with ⟨ea2, id⟩
    simp only [hpEq] at hpn ⊢
    rcases hpn with ⟨rfl, rfl⟩ | ⟨rfl, hns, htot2, hpi2, hsl, hx0, hx1, hnp, hso, hsb, hag, hiN, ha0N, ha1N, hloN, hhiN⟩
    · exact ⟨hlv1, hcs1, hrr1, hpt1, htk1, hks1, hfl1, hext1, hce1,
             fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
    · let ce2 : ConIxEnv := ⟨lv1, ea2, cs1, rr1, pt1, tk1, ks1, fl1⟩
      have hext12 : ConIxEnvExt ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ ce2 :=
        { ConIxEnvExt.refl _ with
          exprsLe := by dsimp [ce2]; omega
          exprsAgree := hag
          lvlSlicesLe := by dsimp [ce2]; rw [hsl]; exact Nat.le_refl _
          lvlSlicesAgree := fun i _ => by dsimp [ce2]; rw [hsl]
          extraLe := by dsimp [ce2]; rw [hx0]; exact Nat.le_refl _
          extra1Le := by dsimp [ce2]; rw [hx1]; exact Nat.le_refl _
          extraAgree := fun i _ => by dsimp [ce2]; rw [hx0, hx1]; exact ⟨rfl, rfl⟩
          natLe := by dsimp [ce2]; rw [hnp]; exact Nat.le_refl _
          natAgree := fun i _ => by dsimp [ce2]; rw [hnp]
          strOffLe := by dsimp [ce2]; rw [hso]; exact Nat.le_refl _
          strOffAgree := fun i _ => by dsimp [ce2]; rw [hso]
          strBytesLe := by dsimp [ce2]; rw [hsb]; exact Nat.le_refl _
          strBytesAgree := fun i _ => by dsimp [ce2]; rw [hsb] }
      have hfd := mkEnvExpr_fields (ce' := ce2) hns hiN ha0N ha1N hloN hhiN
      have hhr : RealExprHandle (ConIxArena.ofEnv ce2 64 64) exprs1.totalSize :=
        (ofEnv_realExpr_iff 64 64 _).mpr ⟨hns, by have h2 := hce1.pagesInv.totalGe2; dsimp only at h2; omega, by dsimp [ce2]; omega⟩
      have htag : (ConIxArena.ofEnv ce2 64 64).exprTag exprs1.totalSize = etagLetE := by
        unfold ConIxArena.exprTag; rw [hfd.1]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
      have hT2 := exprDenotes_of_envExt_sameKeys
        (a₁ := ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64) (a₂ := ConIxArena.ofEnv ce2 64 64)
        (by simpa [env_ofEnv] using hext12) (by simp [env_ofEnv, ce2]) rfl rfl hT1
      have hV2 := exprDenotes_of_envExt_sameKeys
        (a₁ := ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64) (a₂ := ConIxArena.ofEnv ce2 64 64)
        (by simpa [env_ofEnv] using hext12) (by simp [env_ofEnv, ce2]) rfl rfl hV1
      have hB2 := exprDenotes_of_envExt_sameKeys
        (a₁ := ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64) (a₂ := ConIxArena.ofEnv ce2 64 64)
        (by simpa [env_ofEnv] using hext12) (by simp [env_ofEnv, ce2]) rfl rfl hB1
      have hexLive2 := liveExtra_of_envExt (a₁ := ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64)
        (a₂ := ConIxArena.ofEnv ce2 64 64) (by simpa [env_ofEnv] using hext12) rfl hexLive
      have hex0_2 : (ConIxArena.ofEnv ce2 64 64).extra0At ex = val := by
        have hEq : (ConIxArena.ofEnv ce2 64 64).extra0At ex = (ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).extra0At ex := by
          unfold ConIxArena.extra0At; simp only [env_ofEnv, ce2, hx0]; rfl
        exact hEq.trans hex0
      have hex1_2 : (ConIxArena.ofEnv ce2 64 64).extra1At ex = body := by
        have hEq : (ConIxArena.ofEnv ce2 64 64).extra1At ex = (ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).extra1At ex := by
          unfold ConIxArena.extra1At; simp only [env_ofEnv, ce2, hx1]; rfl
        exact hEq.trans hex1
      have hden : ExprDenotes (ConIxArena.ofEnv ce2 64 64) exprs1.totalSize (.letE Ty V B { nonDep := false }) :=
        .letE hhr htag hfd.2.1 hfd.2.2.1 hexLive2 hex0_2 hex1_2 hT2 hV2 hB2
      have hmeta : ExprMetaOk (ConIxArena.ofEnv ce2 64 64) exprs1.totalSize (.letE Ty V B { nonDep := false }) :=
        ⟨by rw [hfd.2.2.2.1, hfd.2.2.2.2]
            exact bVarMaskInv_letE (hloT ▸ hhiT ▸ hmT.mask) (hloV ▸ hhiV ▸ hmV.mask) (hloB ▸ hhiB ▸ hmB.mask),
         fun hb => by
           unfold ConIxArena.exprBVarBound at hb ⊢
           rw [hfd.1, infoBVarBound_packInfo, u32_and_mask_lt_eb _ 0xFFFF 16 (by decide) hbvbLt] at hb ⊢
           dsimp only [bvb] at hb ⊢
           have ⟨h12, h3, hle12, hle3⟩ := u32Max_ne_sat_eb hb hbvb12 (satPred16_lt_2_16_eb (infoBVarBound_lt_2_16 _))
           have ⟨h1, h2, hle1, hle2⟩ := u32Max_ne_sat_eb h12 (infoBVarBound_lt_2_16 _) (infoBVarBound_lt_2_16 _)
           have hT' := hmT.bvb (by unfold ConIxArena.exprBVarBound; rw [hiT]; exact h1)
           have hV' := hmV.bvb (by unfold ConIxArena.exprBVarBound; rw [hiV]; exact h2)
           have hB' := satPred16_sound_eb (fun hs => by
             have := hmB.bvb (by unfold ConIxArena.exprBVarBound; rw [hiB]; exact hs)
             unfold ConIxArena.exprBVarBound at this; rw [hiB] at this; exact this) h3
           unfold ConIxArena.exprBVarBound at hT' hV'; rw [hiT] at hT'; rw [hiV] at hV'
           dsimp only [ti, vi, bi] at hle12 hle3 hle1 hle2 hB' ⊢
           simp only [Expr.bvarBound]; omega,
         fun hfv => by
           unfold ConIxArena.exprHasFVar at hfv; rw [hfd.1, infoHasFVar_packInfo] at hfv
           obtain ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp hfv
           obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
           simp [Expr.hasFvar, hmT.noFVar (by unfold ConIxArena.exprHasFVar; rw [hiT]; exact h1),
                 hmV.noFVar (by unfold ConIxArena.exprHasFVar; rw [hiV]; exact h2),
                 hmB.noFVar (by unfold ConIxArena.exprHasFVar; rw [hiB]; exact h3)],
         fun hlp => by
           unfold ConIxArena.exprHasLP at hlp; rw [hfd.1, infoHasLP_packInfo] at hlp
           obtain ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp hlp
           obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
           exact ⟨hmT.noLP (by unfold ConIxArena.exprHasLP; rw [hiT]; exact h1),
                  hmV.noLP (by unfold ConIxArena.exprHasLP; rw [hiV]; exact h2),
                  hmB.noLP (by unfold ConIxArena.exprHasLP; rw [hiB]; exact h3)⟩,
         fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hfd.1, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩
      have hce2 := envSoAInv_extend_one_expr hce1 hpi2 htot2 hext12 hden hmeta
        ⟨fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; rcases ht with h | h | h <;> exact absurd h (by decide),
         fun _ => ⟨by rw [hfd.2.1]; exact hT2.real, by rw [hfd.2.2.1]; exact hexLive2,
                   by rw [hfd.2.2.1, hex0_2]; exact hV2.real, by rw [hfd.2.2.1, hex1_2]; exact hB2.real⟩,
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide)⟩
      exact ⟨hlv1, hcs1, hrr1, hpt1, htk1, hks1, hfl1, hext1.trans hext12, hce2, fun _ => hden⟩

theorem ConIxEnv.mkProj_spec (ce : ConIxEnv) (structCid fieldIdx : UInt32) (sub : ExprId)
    {Sub : Expr .anon} (hce : EnvSoAInv ce) (hS : ExprDenotes (ConIxArena.ofEnv ce 64 64) sub Sub) :
    let (ce', id) := ce.mkProj structCid fieldIdx sub
    ce'.levels = ce.levels ∧ ce'.consts = ce.consts ∧ ce'.recRules = ce.recRules ∧
    ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧ ce'.constKeys = ce.constKeys ∧
    ce'.failed = ce.failed ∧ ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false →
      ExprDenotes (ConIxArena.ofEnv ce' 64 64) id (.proj (ce.keyOfCid structCid) fieldIdx.toNat Sub)) := by
  unfold ConIxEnv.mkProj
  have hpx := ConIxEnv.pushEnvExtra_spec ce fieldIdx sub hce
  rcases hpxEq : ce.pushEnvExtra fieldIdx sub with ⟨ce1, ex⟩
  rw [hpxEq] at hpx; dsimp only at hpx ⊢
  obtain ⟨hlv1, hcs1, hrr1, hpt1, htk1, hks1, hfl1, hext1, hce1, hexSpec⟩ := hpx
  cases hsent : isSentinel32 ex with
  | true =>
    simp only [↓reduceIte]
    exact ⟨hlv1, hcs1, hrr1, hpt1, htk1, hks1, hfl1, hext1, hce1,
           fun h => by rw [hsent] at h; exact Bool.noConfusion h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hexLive, hex0, hex1⟩ := hexSpec hsent
    have hS1 := exprDenotes_of_envExt_sameKeys (a₁ := ConIxArena.ofEnv ce 64 64) (a₂ := ConIxArena.ofEnv ce1 64 64)
      (by simpa [env_ofEnv] using hext1) (by simp [env_ofEnv, hks1]) rfl rfl hS
    have hmS := hce1.metaOk hS1
    have ⟨hnsS, _, _⟩ := (ofEnv_realExpr_iff 64 64 sub).mp hS1.real
    rcases ce1 with ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩
    dsimp only at hlv1 hcs1 hrr1 hpt1 htk1 hks1 hfl1 hexLive hex0 hex1 ⊢
    have hiS : (ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).exprInfo sub = exprs1.infoAt sub := by
      unfold ConIxArena.exprInfo; simp [hnsS, env_ofEnv]
    have hloS : (ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).exprMaskLo sub = exprs1.maskLoAt sub := by
      unfold ConIxArena.exprMaskLo; simp [hnsS, env_ofEnv]
    have hhiS : (ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).exprMaskHi sub = exprs1.maskHiAt sub := by
      unfold ConIxArena.exprMaskHi; simp [hnsS, env_ofEnv]
    let si := exprs1.infoAt sub
    let info := packInfo etagProj (infoHasFVar si) (infoHasLP si) true false pwCodeUnknown (infoBVarBound si)
    let h := mixHash32 43 (mixHash32 structCid (mixHash32 fieldIdx (exprs1.hashAt sub)))
    have hpn := EnvExprSoA.pushNode_spec exprs1 info structCid ex h (exprs1.maskLoAt sub) (exprs1.maskHiAt sub) hce1.pagesInv
    rcases hpEq : exprs1.pushNode info structCid ex h (exprs1.maskLoAt sub) (exprs1.maskHiAt sub) with ⟨ea2, id⟩
    simp only [hpEq] at hpn ⊢
    rcases hpn with ⟨rfl, rfl⟩ | ⟨rfl, hns, htot2, hpi2, hsl, hx0, hx1, hnp, hso, hsb, hag, hiN, ha0N, ha1N, hloN, hhiN⟩
    · exact ⟨hlv1, hcs1, hrr1, hpt1, htk1, hks1, hfl1, hext1, hce1,
             fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
    · let ce2 : ConIxEnv := ⟨lv1, ea2, cs1, rr1, pt1, tk1, ks1, fl1⟩
      have hext12 : ConIxEnvExt ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ ce2 :=
        { ConIxEnvExt.refl _ with
          exprsLe := by dsimp [ce2]; omega
          exprsAgree := hag
          lvlSlicesLe := by dsimp [ce2]; rw [hsl]; exact Nat.le_refl _
          lvlSlicesAgree := fun i _ => by dsimp [ce2]; rw [hsl]
          extraLe := by dsimp [ce2]; rw [hx0]; exact Nat.le_refl _
          extra1Le := by dsimp [ce2]; rw [hx1]; exact Nat.le_refl _
          extraAgree := fun i _ => by dsimp [ce2]; rw [hx0, hx1]; exact ⟨rfl, rfl⟩
          natLe := by dsimp [ce2]; rw [hnp]; exact Nat.le_refl _
          natAgree := fun i _ => by dsimp [ce2]; rw [hnp]
          strOffLe := by dsimp [ce2]; rw [hso]; exact Nat.le_refl _
          strOffAgree := fun i _ => by dsimp [ce2]; rw [hso]
          strBytesLe := by dsimp [ce2]; rw [hsb]; exact Nat.le_refl _
          strBytesAgree := fun i _ => by dsimp [ce2]; rw [hsb] }
      have hfd := mkEnvExpr_fields (ce' := ce2) hns hiN ha0N ha1N hloN hhiN
      have hhr : RealExprHandle (ConIxArena.ofEnv ce2 64 64) exprs1.totalSize :=
        (ofEnv_realExpr_iff 64 64 _).mpr ⟨hns, by have h2 := hce1.pagesInv.totalGe2; dsimp only at h2; omega, by dsimp [ce2]; omega⟩
      have htag : (ConIxArena.ofEnv ce2 64 64).exprTag exprs1.totalSize = etagProj := by
        unfold ConIxArena.exprTag; rw [hfd.1]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
      have hkc : ce.keyOfCid structCid = (ConIxArena.ofEnv ce2 64 64).env.keyOfCid structCid := by
        rw [env_ofEnv]; exact keyOfCid_of_constKeys_eq hks1.symm structCid
      have hS2 := exprDenotes_of_envExt_sameKeys
        (a₁ := ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64) (a₂ := ConIxArena.ofEnv ce2 64 64)
        (by simpa [env_ofEnv] using hext12) (by simp [env_ofEnv, ce2]) rfl rfl hS1
      have hexLive2 := liveExtra_of_envExt (a₁ := ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64)
        (a₂ := ConIxArena.ofEnv ce2 64 64) (by simpa [env_ofEnv] using hext12) rfl hexLive
      have hex0_2 : (ConIxArena.ofEnv ce2 64 64).extra0At ex = fieldIdx := by
        have hEq : (ConIxArena.ofEnv ce2 64 64).extra0At ex = (ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).extra0At ex := by
          unfold ConIxArena.extra0At; simp only [env_ofEnv, ce2, hx0]; rfl
        exact hEq.trans hex0
      have hex1_2 : (ConIxArena.ofEnv ce2 64 64).extra1At ex = sub := by
        have hEq : (ConIxArena.ofEnv ce2 64 64).extra1At ex = (ConIxArena.ofEnv ⟨lv1, exprs1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).extra1At ex := by
          unfold ConIxArena.extra1At; simp only [env_ofEnv, ce2, hx1]; rfl
        exact hEq.trans hex1
      have hden : ExprDenotes (ConIxArena.ofEnv ce2 64 64) exprs1.totalSize (.proj (ce.keyOfCid structCid) fieldIdx.toNat Sub) := by
        rw [hkc]; exact .proj hhr htag hfd.2.1 hfd.2.2.1 hexLive2 hex0_2 hex1_2 hS2
      have hmeta : ExprMetaOk (ConIxArena.ofEnv ce2 64 64) exprs1.totalSize (.proj (ce.keyOfCid structCid) fieldIdx.toNat Sub) :=
        ⟨by rw [hfd.2.2.2.1, hfd.2.2.2.2]; exact bVarMaskInv_proj (hloS ▸ hhiS ▸ hmS.mask),
         fun hb => by
           unfold ConIxArena.exprBVarBound at hb ⊢
           rw [hfd.1, infoBVarBound_packInfo, u32_and_mask_lt_eb _ 0xFFFF 16 (by decide) (infoBVarBound_lt_2_16 _)] at hb ⊢
           dsimp only [si] at hb ⊢
           have h1 := hmS.bvb (by unfold ConIxArena.exprBVarBound; rw [hiS]; exact hb)
           unfold ConIxArena.exprBVarBound at h1; rw [hiS] at h1; exact h1,
         fun hfv => by
           unfold ConIxArena.exprHasFVar at hfv; rw [hfd.1, infoHasFVar_packInfo] at hfv
           exact hmS.noFVar (by unfold ConIxArena.exprHasFVar; rw [hiS]; exact hfv),
         fun hlp => by
           unfold ConIxArena.exprHasLP at hlp; rw [hfd.1, infoHasLP_packInfo] at hlp
           exact hmS.noLP (by unfold ConIxArena.exprHasLP; rw [hiS]; exact hlp),
         fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hfd.1, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩
      have hce2 := envSoAInv_extend_one_expr hce1 hpi2 htot2 hext12 hden hmeta
        ⟨fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; rcases ht with h | h | h <;> exact absurd h (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun _ => ⟨by rw [hfd.2.2.1]; exact hexLive2, by rw [hfd.2.2.1, hex1_2]; exact hS2.real⟩⟩
      exact ⟨hlv1, hcs1, hrr1, hpt1, htk1, hks1, hfl1, hext1.trans hext12, hce2, fun _ => hden⟩

theorem ConIxEnv.mkNatLit_spec (ce : ConIxEnv) (n : Nat) (hce : EnvSoAInv ce) :
    let (ce', id) := ce.mkNatLit n
    ce'.levels = ce.levels ∧ ce'.consts = ce.consts ∧ ce'.recRules = ce.recRules ∧
    ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧ ce'.constKeys = ce.constKeys ∧
    ce'.failed = ce.failed ∧ ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false → ExprDenotes (ConIxArena.ofEnv ce' 64 64) id (.lit (.natVal n))) := by
  rcases ce with ⟨lv, ea, cs, rr, pt, tk, ks, fl⟩
  unfold ConIxEnv.mkNatLit
  dsimp only
  cases hImm : Nat.blt n 0x10000000000000000 with
  | true =>
    rw [ite_true_eb]
    have hnLt : n < 2 ^ 64 := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hImm)
    let lo := UInt32.ofNat n
    let hi := UInt32.ofNat (n >>> 32)
    have hnRec : lo.toNat + (hi.toNat <<< 32) = n := by
      dsimp only [lo, hi]
      rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega : n / 2 ^ 32 < 2 ^ 32), Nat.shiftLeft_eq]
      have hdm := Nat.div_add_mod n (2 ^ 32)
      rw [Nat.mul_comm] at hdm; omega
    let info := packInfo etagNatImm false false false false pwCodeUnknown 0
    let h := mixHash32 37 (mixHash32 lo hi)
    have hpn := EnvExprSoA.pushNode_spec ea info lo hi h 0 0 hce.pagesInv
    rcases hpEq : ea.pushNode info lo hi h 0 0 with ⟨ea1, id⟩
    rw [hpEq] at hpn; dsimp only at hpn ⊢
    rcases hpn with ⟨rfl, rfl⟩ | ⟨rfl, hns, htot1, hpi1, hsl, hx0, hx1, hnp, hso, hsb, hag, hiN, ha0N, ha1N, hloN, hhiN⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConIxEnvExt.refl _, hce,
             fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
    · let ce' : ConIxEnv := ⟨lv, ea1, cs, rr, pt, tk, ks, fl⟩
      have hext : ConIxEnvExt ⟨lv, ea, cs, rr, pt, tk, ks, fl⟩ ce' :=
        { ConIxEnvExt.refl _ with
          exprsLe := by dsimp [ce']; omega
          exprsAgree := hag
          lvlSlicesLe := by dsimp [ce']; rw [hsl]; exact Nat.le_refl _
          lvlSlicesAgree := fun i _ => by dsimp [ce']; rw [hsl]
          extraLe := by dsimp [ce']; rw [hx0]; exact Nat.le_refl _
          extra1Le := by dsimp [ce']; rw [hx1]; exact Nat.le_refl _
          extraAgree := fun i _ => by dsimp [ce']; rw [hx0, hx1]; exact ⟨rfl, rfl⟩
          natLe := by dsimp [ce']; rw [hnp]; exact Nat.le_refl _
          natAgree := fun i _ => by dsimp [ce']; rw [hnp]
          strOffLe := by dsimp [ce']; rw [hso]; exact Nat.le_refl _
          strOffAgree := fun i _ => by dsimp [ce']; rw [hso]
          strBytesLe := by dsimp [ce']; rw [hsb]; exact Nat.le_refl _
          strBytesAgree := fun i _ => by dsimp [ce']; rw [hsb] }
      have hfd := mkEnvExpr_fields (ce' := ce') hns hiN ha0N ha1N hloN hhiN
      have hhr : RealExprHandle (ConIxArena.ofEnv ce' 64 64) ea.totalSize :=
        (ofEnv_realExpr_iff 64 64 _).mpr ⟨hns, by have h2 := hce.pagesInv.totalGe2; dsimp only at h2; omega, by dsimp [ce']; omega⟩
      have htag : (ConIxArena.ofEnv ce' 64 64).exprTag ea.totalSize = etagNatImm := by
        unfold ConIxArena.exprTag; rw [hfd.1]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
      have hden : ExprDenotes (ConIxArena.ofEnv ce' 64 64) ea.totalSize (.lit (.natVal n)) := by
        rw [← hnRec]; exact .natImm hhr htag hfd.2.1 hfd.2.2.1
      have hmeta : ExprMetaOk (ConIxArena.ofEnv ce' 64 64) ea.totalSize (.lit (.natVal n)) :=
        ⟨by rw [hfd.2.2.2.1, hfd.2.2.2.2]; exact bVarMaskInv_lit _,
         fun _ => Nat.zero_le _, fun _ => rfl, fun _ => trivial,
         fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hfd.1, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩
      have hce' := envSoAInv_extend_one_expr hce hpi1 htot1 hext hden hmeta
        ⟨fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; rcases ht with h | h | h <;> exact absurd h (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide)⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hext, hce', fun _ => hden⟩
  | false =>
    rw [ite_false_eb]
    rcases ea with ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩
    dsimp only
    cases hPool : Nat.blt natPool.size maxPhaseAHandles with
    | false =>
      rw [ite_eq_left_eb (by simp)]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConIxEnvExt.refl _, hce,
             fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
    | true =>
      rw [ite_eq_right_eb (by simp)]
      have hltM : natPool.size < maxPhaseAHandles := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hPool)
      have hmaxVal : maxPhaseAHandles = 2 ^ 29 := by decide
      have hnsP : isScratchHandle (UInt32.ofNat natPool.size) = false :=
        isScratchHandle_false_of_lt_maxPhaseA (by rw [u32_ofNat_toNat (by omega)]; exact hltM)
      have htoP : (UInt32.ofNat natPool.size).toNat = natPool.size := u32_ofNat_toNat (by omega)
      let ea0 : EnvExprSoA := ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool.push n, strOff, strBytes, hc⟩
      have hext0 : ConIxEnvExt ⟨lv, ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩, cs, rr, pt, tk, ks, fl⟩
          ⟨lv, ea0, cs, rr, pt, tk, ks, fl⟩ :=
        { ConIxEnvExt.refl _ with
          natLe := by dsimp [ea0]; simp
          natAgree := fun i hi => by
            dsimp [ea0] at hi ⊢
            have h1 : i < (natPool.push n).size := by simp; omega
            simp only [Array.getD, h1, hi, ↓reduceDIte]
            change (natPool.push n)[i]'h1 = natPool[i]'hi
            exact Array.getElem_push_lt hi }
      have hp0 : EnvExprPagesInv ea0 :=
        ⟨hce.pagesInv.pagesPos, hce.pagesInv.totalGe2, hce.pagesInv.totalLtMax,
         hce.pagesInv.pageColsEq, hce.pagesInv.fullPages, hce.pagesInv.totalEq,
         hce.pagesInv.nullZero, hce.pagesInv.blankInfo, hce.pagesInv.blankArg0,
         hce.pagesInv.blankMaskLo, hce.pagesInv.blankMaskHi, hce.pagesInv.extraEq⟩
      have hce0 := envSoAInv_with_exprs_aux hce hext0 hp0 rfl
      let info := packInfo etagNatBig false false false false pwCodeUnknown 0
      let h := mixHash32 41 (UInt32.ofNat n)
      have hpn := EnvExprSoA.pushNode_spec ea0 info (UInt32.ofNat natPool.size) 0 h 0 0 hce0.pagesInv
      rcases hpEq : ea0.pushNode info (UInt32.ofNat natPool.size) 0 h 0 0 with ⟨ea1, id⟩
      rw [hpEq] at hpn; dsimp only at hpn ⊢
      rcases hpn with ⟨rfl, rfl⟩ | ⟨hidEq, hns, htot1, hpi1, hsl, hx0, hx1, hnp, hso, hsb, hag, hiN, ha0N, ha1N, hloN, hhiN⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hext0, hce0,
               fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
      · subst id
        dsimp only [ea0] at hns htot1 hiN ha0N ha1N hloN hhiN ⊢
        let ce1 : ConIxEnv := ⟨lv, ea1, cs, rr, pt, tk, ks, fl⟩
        have hext01 : ConIxEnvExt ⟨lv, ea0, cs, rr, pt, tk, ks, fl⟩ ce1 :=
          { ConIxEnvExt.refl _ with
            exprsLe := by dsimp [ce1, ea0]; omega
            exprsAgree := hag
            lvlSlicesLe := by dsimp [ce1]; rw [hsl]; exact Nat.le_refl _
            lvlSlicesAgree := fun i _ => by dsimp [ce1]; rw [hsl]
            extraLe := by dsimp [ce1]; rw [hx0]; exact Nat.le_refl _
            extra1Le := by dsimp [ce1]; rw [hx1]; exact Nat.le_refl _
            extraAgree := fun i _ => by dsimp [ce1]; rw [hx0, hx1]; exact ⟨rfl, rfl⟩
            natLe := by dsimp [ce1]; rw [hnp]; exact Nat.le_refl _
            natAgree := fun i _ => by dsimp [ce1]; rw [hnp]
            strOffLe := by dsimp [ce1]; rw [hso]; exact Nat.le_refl _
            strOffAgree := fun i _ => by dsimp [ce1]; rw [hso]
            strBytesLe := by dsimp [ce1]; rw [hsb]; exact Nat.le_refl _
            strBytesAgree := fun i _ => by dsimp [ce1]; rw [hsb] }
        have hfd := mkEnvExpr_fields (ce' := ce1) hns hiN ha0N ha1N hloN hhiN
        have hhr : RealExprHandle (ConIxArena.ofEnv ce1 64 64) totalSize :=
          (ofEnv_realExpr_iff 64 64 _).mpr ⟨hns, by have h2 := hce.pagesInv.totalGe2; dsimp only at h2; omega, by dsimp [ce1]; omega⟩
        have htag : (ConIxArena.ofEnv ce1 64 64).exprTag totalSize = etagNatBig := by
          unfold ConIxArena.exprTag; rw [hfd.1]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
        have hnatLive : LiveNatHandle (ConIxArena.ofEnv ce1 64 64) (UInt32.ofNat natPool.size) := by
          unfold LiveNatHandle; simp only [hnsP, Bool.false_eq_true, ↓reduceIte, env_ofEnv, ce1, hnp, ea0, htoP]; simp
        have hnatVal : (ConIxArena.ofEnv ce1 64 64).natPoolAt (UInt32.ofNat natPool.size) = n := by
          unfold ConIxArena.natPoolAt; simp only [hnsP, Bool.false_eq_true, ↓reduceIte, env_ofEnv, ce1, hnp, ea0, htoP]
          have h1 : natPool.size < (natPool.push n).size := by simp
          simp only [Array.getD, h1, ↓reduceDIte]
          change (natPool.push n)[natPool.size]'h1 = n
          exact Array.getElem_push_eq
        have hden : ExprDenotes (ConIxArena.ofEnv ce1 64 64) totalSize (.lit (.natVal n)) := by
          rw [← hnatVal]; exact .natBig hhr htag hfd.2.1 hnatLive
        have hmeta : ExprMetaOk (ConIxArena.ofEnv ce1 64 64) totalSize (.lit (.natVal n)) :=
          ⟨by rw [hfd.2.2.2.1, hfd.2.2.2.2]; exact bVarMaskInv_lit _,
           fun _ => Nat.zero_le _, fun _ => rfl, fun _ => trivial,
           fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hfd.1, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩
        have hce1 := envSoAInv_extend_one_expr hce0 hpi1 htot1 hext01 hden hmeta
          ⟨fun ht => by rw [htag] at ht; exact absurd ht (by decide),
           fun ht => by rw [htag] at ht; exact absurd ht (by decide),
           fun ht => by rw [htag] at ht; exact absurd ht (by decide),
           fun ht => by rw [htag] at ht; exact absurd ht (by decide),
           fun ht => by rw [htag] at ht; rcases ht with h | h | h <;> exact absurd h (by decide),
           fun ht => by rw [htag] at ht; exact absurd ht (by decide),
           fun _ => by rw [hfd.2.1]; exact hnatLive,
           fun ht => by rw [htag] at ht; exact absurd ht (by decide),
           fun ht => by rw [htag] at ht; exact absurd ht (by decide)⟩
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hext0.trans hext01, hce1, fun _ => hden⟩

theorem ConIxEnv.mkStrLit_spec (ce : ConIxEnv) (bs : Array UInt8) (hce : EnvSoAInv ce) :
    let (ce', id) := ce.mkStrLit bs
    ce'.levels = ce.levels ∧ ce'.consts = ce.consts ∧ ce'.recRules = ce.recRules ∧
    ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧ ce'.constKeys = ce.constKeys ∧
    ce'.failed = ce.failed ∧ ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
    (isSentinel32 id = false →
      ExprDenotes (ConIxArena.ofEnv ce' 64 64) id (.lit (.strVal ((ConIxArena.ofEnv ce' 64 64).strLitToString id))) ∧
      (∀ s : String, bs = s.toUTF8.data → (ConIxArena.ofEnv ce' 64 64).strLitToString id = s)) := by
  rcases ce with ⟨lv, ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩, cs, rr, pt, tk, ks, fl⟩
  unfold ConIxEnv.mkStrLit
  dsimp only
  cases hFail : (!Nat.blt strOff.size maxPhaseAHandles || !Nat.blt strBytes.size maxPhaseAHandles ||
      !Nat.blt bs.size 0x100000000) with
  | true =>
    rw [ite_true_eb]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConIxEnvExt.refl _, hce,
           fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
  | false =>
    rw [ite_false_eb]
    obtain ⟨h12, hBsB⟩ := Bool.or_eq_false_iff.mp hFail
    obtain ⟨hOffB, hByB⟩ := Bool.or_eq_false_iff.mp h12
    have hOffLt : strOff.size < maxPhaseAHandles := by
      cases hb : Nat.blt strOff.size maxPhaseAHandles with
      | true => exact Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
      | false => rw [hb] at hOffB; exact Bool.noConfusion hOffB
    have hByLt : strBytes.size < maxPhaseAHandles := by
      cases hb : Nat.blt strBytes.size maxPhaseAHandles with
      | true => exact Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
      | false => rw [hb] at hByB; exact Bool.noConfusion hByB
    have hBsLt : bs.size < 2 ^ 32 := by
      cases hb : Nat.blt bs.size 0x100000000 with
      | true => exact Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
      | false => rw [hb] at hBsB; exact Bool.noConfusion hBsB
    have hmaxVal : maxPhaseAHandles = 2 ^ 29 := by decide
    have hnsOff : isScratchHandle (UInt32.ofNat strOff.size) = false :=
      isScratchHandle_false_of_lt_maxPhaseA (by rw [u32_ofNat_toNat (by omega)]; exact hOffLt)
    have htoOff : (UInt32.ofNat strOff.size).toNat = strOff.size := u32_ofNat_toNat (by omega)
    have htoBy : (UInt32.ofNat strBytes.size).toNat = strBytes.size := u32_ofNat_toNat (by omega)
    have htoBs : (UInt32.ofNat bs.size).toNat = bs.size := u32_ofNat_toNat hBsLt
    have hAppSz : (ConIxEnv.appendBytesU8Loop bs bs.size 0 strBytes).size = strBytes.size + bs.size :=
      appendBytesU8Loop_size bs bs.size 0 strBytes (Nat.zero_add _)
    let ea0 : EnvExprSoA := ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool,
      strOff.push (UInt32.ofNat strBytes.size), ConIxEnv.appendBytesU8Loop bs bs.size 0 strBytes, hc⟩
    have hext0 : ConIxEnvExt ⟨lv, ⟨pages, emptyPg, totalSize, lvlSlices, extra0, extra1, natPool, strOff, strBytes, hc⟩, cs, rr, pt, tk, ks, fl⟩
        ⟨lv, ea0, cs, rr, pt, tk, ks, fl⟩ :=
      { ConIxEnvExt.refl _ with
        strOffLe := by dsimp [ea0]; simp
        strOffAgree := fun i hi => by
          dsimp [ea0] at hi ⊢
          rw [array_getD_eq_getElem! _ i _ (by simp; omega), getElem!_pos _ i (by simp; omega),
              Array.getElem_push_lt hi, ← getElem!_pos strOff i hi, ← array_getD_eq_getElem! strOff i _ hi]
        strBytesLe := by dsimp [ea0]; rw [hAppSz]; omega
        strBytesAgree := fun i hi => by
          dsimp [ea0] at hi ⊢
          rw [array_getD_eq_getElem! _ i _ (by rw [hAppSz]; omega),
              appendBytesU8Loop_getElem! bs bs.size 0 strBytes i (Nat.zero_add _) (by omega),
              array_getD_eq_getElem! strBytes i _ hi]
          simp [hi] }
    have hp0 : EnvExprPagesInv ea0 :=
      ⟨hce.pagesInv.pagesPos, hce.pagesInv.totalGe2, hce.pagesInv.totalLtMax,
       hce.pagesInv.pageColsEq, hce.pagesInv.fullPages, hce.pagesInv.totalEq,
       hce.pagesInv.nullZero, hce.pagesInv.blankInfo, hce.pagesInv.blankArg0,
       hce.pagesInv.blankMaskLo, hce.pagesInv.blankMaskHi, hce.pagesInv.extraEq⟩
    have hce0 := envSoAInv_with_exprs_aux hce hext0 hp0 rfl
    let info := packInfo etagStrLit false false false false pwCodeUnknown 0
    let h := ConIxEnv.hashBytesU8Loop bs bs.size 0 (mixHash32 47 (UInt32.ofNat bs.size))
    have hpn := EnvExprSoA.pushNode_spec ea0 info (UInt32.ofNat strOff.size) (UInt32.ofNat bs.size) h 0 0 hce0.pagesInv
    rcases hpEq : ea0.pushNode info (UInt32.ofNat strOff.size) (UInt32.ofNat bs.size) h 0 0 with ⟨ea1, id⟩
    rw [hpEq] at hpn; dsimp only at hpn ⊢
    rcases hpn with ⟨rfl, rfl⟩ | ⟨hidEq, hns, htot1, hpi1, hsl, hx0, hx1, hnp, hso, hsb, hag, hiN, ha0N, ha1N, hloN, hhiN⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hext0, hce0,
             fun hs => by rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs⟩
    · subst id
      dsimp only [ea0] at hns htot1 hiN ha0N ha1N hloN hhiN ⊢
      let ce1 : ConIxEnv := ⟨lv, ea1, cs, rr, pt, tk, ks, fl⟩
      have hext01 : ConIxEnvExt ⟨lv, ea0, cs, rr, pt, tk, ks, fl⟩ ce1 :=
        { ConIxEnvExt.refl _ with
          exprsLe := by dsimp [ce1, ea0]; omega
          exprsAgree := hag
          lvlSlicesLe := by dsimp [ce1]; rw [hsl]; exact Nat.le_refl _
          lvlSlicesAgree := fun i _ => by dsimp [ce1]; rw [hsl]
          extraLe := by dsimp [ce1]; rw [hx0]; exact Nat.le_refl _
          extra1Le := by dsimp [ce1]; rw [hx1]; exact Nat.le_refl _
          extraAgree := fun i _ => by dsimp [ce1]; rw [hx0, hx1]; exact ⟨rfl, rfl⟩
          natLe := by dsimp [ce1]; rw [hnp]; exact Nat.le_refl _
          natAgree := fun i _ => by dsimp [ce1]; rw [hnp]
          strOffLe := by dsimp [ce1]; rw [hso]; exact Nat.le_refl _
          strOffAgree := fun i _ => by dsimp [ce1]; rw [hso]
          strBytesLe := by dsimp [ce1]; rw [hsb]; exact Nat.le_refl _
          strBytesAgree := fun i _ => by dsimp [ce1]; rw [hsb] }
      have hfd := mkEnvExpr_fields (ce' := ce1) hns hiN ha0N ha1N hloN hhiN
      have hhr : RealExprHandle (ConIxArena.ofEnv ce1 64 64) totalSize :=
        (ofEnv_realExpr_iff 64 64 _).mpr ⟨hns, by have h2 := hce.pagesInv.totalGe2; dsimp only at h2; omega, by dsimp [ce1]; omega⟩
      have htag : (ConIxArena.ofEnv ce1 64 64).exprTag totalSize = etagStrLit := by
        unfold ConIxArena.exprTag; rw [hfd.1]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
      have hOffAt : (ConIxArena.ofEnv ce1 64 64).strOffAt (UInt32.ofNat strOff.size) = UInt32.ofNat strBytes.size := by
        unfold ConIxArena.strOffAt; simp only [hnsOff, Bool.false_eq_true, ↓reduceIte, env_ofEnv, ce1, hso, ea0, htoOff, u32_or_zero]
        rw [array_getD_eq_getElem! _ strOff.size _ (by simp), getElem!_pos _ strOff.size (by simp), Array.getElem_push_eq]
      have hstrLive : LiveStrHandle (ConIxArena.ofEnv ce1 64 64) (UInt32.ofNat strOff.size) (UInt32.ofNat bs.size).toNat := by
        unfold LiveStrHandle; simp only [hnsOff, Bool.false_eq_true, ↓reduceIte, hOffAt, htoOff, htoBy, htoBs]
        refine ⟨by rw [env_ofEnv]; dsimp [ce1]; rw [hso]; dsimp [ea0]; simp,
                by rw [env_ofEnv]; dsimp [ce1]; rw [hsb]; dsimp [ea0]; rw [hAppSz]; exact Nat.le_refl _⟩
      have hden : ExprDenotes (ConIxArena.ofEnv ce1 64 64) totalSize
          (.lit (.strVal ((ConIxArena.ofEnv ce1 64 64).strLitToString totalSize))) :=
        .strLit hhr htag hfd.2.1 hfd.2.2.1 hstrLive
      have hmeta : ExprMetaOk (ConIxArena.ofEnv ce1 64 64) totalSize
          (.lit (.strVal ((ConIxArena.ofEnv ce1 64 64).strLitToString totalSize))) :=
        ⟨by rw [hfd.2.2.2.1, hfd.2.2.2.2]; exact bVarMaskInv_lit _,
         fun _ => Nat.zero_le _, fun _ => rfl, fun _ => trivial,
         fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hfd.1, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩
      have hce1 := envSoAInv_extend_one_expr hce0 hpi1 htot1 hext01 hden hmeta
        ⟨fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; rcases ht with h | h | h <;> exact absurd h (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun ht => by rw [htag] at ht; exact absurd ht (by decide),
         fun _ => by rw [hfd.2.1, hfd.2.2.1]; exact hstrLive,
         fun ht => by rw [htag] at ht; exact absurd ht (by decide)⟩
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hext0.trans hext01, hce1, fun _ => ⟨hden, fun s hbs => ?_⟩⟩
      unfold ConIxArena.strLitToString; dsimp only
      rw [hfd.2.1, hfd.2.2.1, htoBs, hnsOff, hOffAt, htoBy]
      have hBytesEq : ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce1 64 64) false strBytes.size bs.size bs.size 0 ByteArray.empty =
          ByteArray.mk bs := by
        have hgo : ∀ rem i (acc : ByteArray), i + rem = bs.size →
            acc.data.size = i → (∀ k < i, acc.data[k]! = bs[k]!) →
            (ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce1 64 64) false strBytes.size bs.size rem i acc).data = bs := by
          intro rem; induction rem with
          | zero =>
            intro i acc hir hszA hgetA
            unfold ConIxArena.strLitBytesLoop
            apply Array.ext (by omega)
            intro k hk1 hk2
            rw [← getElem!_pos acc.data k hk1, hgetA k (by omega), getElem!_pos bs k hk2]
          | succ rem ih =>
            intro i acc hir hszA hgetA
            unfold ConIxArena.strLitBytesLoop
            have hnb : Nat.ble bs.size i = false := by
              cases hb : Nat.ble bs.size i with
              | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega
            simp only [hnb, Bool.false_eq_true, ↓reduceIte]
            have hbi : (ConIxArena.ofEnv ce1 64 64).strByteAt false (strBytes.size + i) = bs[i]! := by
              unfold ConIxArena.strByteAt
              simp only [Bool.false_eq_true, ↓reduceIte, env_ofEnv, ce1, hsb, ea0, u8_or_zero]
              rw [array_getD_eq_getElem! _ _ _ (by rw [hAppSz]; omega),
                  appendBytesU8Loop_getElem! bs bs.size 0 strBytes (strBytes.size + i) (Nat.zero_add _) (by omega)]
              simp only [show ¬ (strBytes.size + i < strBytes.size) by omega, ↓reduceIte,
                Nat.add_sub_cancel_left, Nat.zero_add]
              rw [array_getD_eq_getElem! bs i _ (by omega)]
            rw [hbi]
            refine ih (i + 1) (acc.push bs[i]!) (by omega) (by simp [ByteArray.push, hszA]) (fun k hk => ?_)
            simp only [ByteArray.push]
            by_cases hki : k < i
            · rw [getElem!_pos _ k (by simp [hszA]; omega), Array.getElem_push_lt (by omega),
                  ← getElem!_pos acc.data k (by omega), hgetA k hki]
            · have heq : k = i := by omega
              subst k
              rw [getElem!_pos (acc.data.push bs[i]!) i (by simp [hszA])]
              have hlast : (acc.data.push bs[i]!)[i]'(by simp [hszA]) =
                  (acc.data.push bs[i]!)[acc.data.size]'(by simp) := by congr 1; exact hszA.symm
              rw [hlast, Array.getElem_push_eq]
        have hd := hgo bs.size 0 ByteArray.empty (by omega) rfl (fun _ hk => by omega)
        cases hres : ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce1 64 64) false strBytes.size bs.size bs.size 0 ByteArray.empty with
        | mk arr => simp only [hres] at hd; subst hd; rfl
      rw [hBytesEq, hbs]
      have hUtf : String.fromUTF8? (ByteArray.mk s.toUTF8.data) = some s := by
        have hba : ByteArray.mk s.toUTF8.data = s.toByteArray := rfl
        rw [hba]; unfold String.fromUTF8? String.fromUTF8; simp [s.isValidUTF8]
      rw [hUtf]

/-! ## Section 3: `setConstKey`, `ConstSoA.setEntry`, `computePropFlagsForConst`, & `installConstWithMasks` -/

private theorem setConstKey_pad_spec : ∀ (m : Nat) (arr : Array (Key .anon)),
    let out := ConIxEnv.setConstKey.pad m arr
    out.size = arr.size + m ∧
    (∀ i, i < arr.size → out.getD i (conIxEmptyKey i) = arr.getD i (conIxEmptyKey i)) ∧
    (∀ i, arr.size ≤ i → i < arr.size + m → out.getD i (conIxEmptyKey i) = conIxEmptyKey i)
  | 0, arr => by unfold ConIxEnv.setConstKey.pad; exact ⟨rfl, fun _ _ => rfl, fun _ h1 h2 => by omega⟩
  | m + 1, arr => by
    unfold ConIxEnv.setConstKey.pad
    have hih := setConstKey_pad_spec m (arr.push (conIxEmptyKey arr.size))
    dsimp only at hih
    refine ⟨by rw [hih.1, Array.size_push]; omega, fun i hi => ?_, fun i h1 h2 => ?_⟩
    · rw [hih.2.1 i (by simp; omega)]
      have hi1 : i < (arr.push (conIxEmptyKey arr.size)).size := by simp; omega
      simp only [Array.getD, hi1, hi, ↓reduceDIte]
      change (arr.push (conIxEmptyKey arr.size))[i]'hi1 = arr[i]'hi
      exact Array.getElem_push_lt hi
    · by_cases heq : i = arr.size
      · subst i
        rw [hih.2.1 arr.size (by simp)]
        have hi1 : arr.size < (arr.push (conIxEmptyKey arr.size)).size := by simp
        simp only [Array.getD, hi1, ↓reduceDIte]
        change (arr.push (conIxEmptyKey arr.size))[arr.size]'hi1 = conIxEmptyKey arr.size
        exact Array.getElem_push_eq
      · exact hih.2.2 i (by simp; omega) (by simp; omega)

theorem ConIxEnv.setConstKey_spec (ce : ConIxEnv) (cid : ConstId) (k : Key .anon)
    (hce : EnvSoAInv ce) (hclean : ConIxEnvKeysClean ce) (hem0 : ConIxEnvEmptyMetaZero ce)
    (hkNonEmpty : ¬ isConIxEmptyKey k)
    (hSlotOk : isConIxEmptyKey (ce.keyOfCid cid) ∨ ce.keyOfCid cid = k)
    (hRoleOk : ∀ r, cidToRole? cid = some r → k = .role r) :
    let ce' := ce.setConstKey cid k
    ce'.levels = ce.levels ∧ ce'.exprs = ce.exprs ∧ ce'.consts = ce.consts ∧
    ce'.recRules = ce.recRules ∧ ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧
    ce'.failed = ce.failed ∧
    ce'.keyOfCid cid = k ∧
    (∀ c : ConstId, c ≠ cid → ce'.keyOfCid c = ce.keyOfCid c) ∧
    ConIxEnvExt ce ce' ∧ ConIxEnvKeysClean ce' ∧ ConIxEnvEmptyMetaZero ce' ∧ EnvSoAInv ce' := by
  rcases ce with ⟨lv, ex, cs, rr, pt, tk, ks0, fl⟩
  unfold ConIxEnv.setConstKey
  dsimp only
  let ks := if Nat.blt cid.toNat ks0.size then ks0.setIfInBounds cid.toNat k
    else (ConIxEnv.setConstKey.pad (cid.toNat + 1 - ks0.size) ks0).setIfInBounds cid.toNat k
  let ce' : ConIxEnv := ⟨lv, ex, cs, rr, pt, tk, ks, fl⟩
  have hksSz : cid.toNat < ks.size ∧ ks0.size ≤ ks.size := by
    dsimp only [ks]
    cases hb : Nat.blt cid.toNat ks0.size with
    | true =>
      have hlt : cid.toNat < ks0.size := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
      simp [hlt]
    | false =>
      have hge : ks0.size ≤ cid.toNat := by
        by_cases h0 : cid.toNat < ks0.size
        · exfalso; have : Nat.blt cid.toNat ks0.size = true := Nat.ble_eq_true_of_le h0; rw [this] at hb; exact Bool.noConfusion hb
        · omega
      simp only [Bool.false_eq_true, ↓reduceIte, Array.size_setIfInBounds]
      have hp := (setConstKey_pad_spec (cid.toNat + 1 - ks0.size) ks0).1
      omega
  have hAtCid : ce'.keyOfCid cid = k := by
    unfold ConIxEnv.keyOfCid; dsimp only [ce']
    have hb : Nat.blt cid.toNat ks.size = true := Nat.ble_eq_true_of_le hksSz.1
    simp only [hb, ↓reduceIte]
    dsimp only [ks]
    cases hbl : Nat.blt cid.toNat ks0.size with
    | true =>
      have hlt : cid.toNat < ks0.size := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hbl)
      simp only [↓reduceIte]; exact array_getD_setIfInBounds_self ks0 cid.toNat k _ hlt
    | false =>
      have hge : ks0.size ≤ cid.toNat := by
        by_cases h0 : cid.toNat < ks0.size
        · exfalso; have : Nat.blt cid.toNat ks0.size = true := Nat.ble_eq_true_of_le h0; rw [this] at hbl; exact Bool.noConfusion hbl
        · omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hp := (setConstKey_pad_spec (cid.toNat + 1 - ks0.size) ks0).1
      exact array_getD_setIfInBounds_self _ cid.toNat k _ (by omega)
  have hAtOther : ∀ c : ConstId, c ≠ cid →
      ce'.keyOfCid c = ConIxEnv.keyOfCid ⟨lv, ex, cs, rr, pt, tk, ks0, fl⟩ c := by
    intro c hne
    have hneN : c.toNat ≠ cid.toNat := fun heq => hne (u32_eq_of_toNat_eq heq)
    unfold ConIxEnv.keyOfCid; dsimp only [ce']
    by_cases hlt0 : c.toNat < ks0.size
    · have h1 : Nat.blt c.toNat ks0.size = true := Nat.ble_eq_true_of_le hlt0
      have h2 : Nat.blt c.toNat ks.size = true := Nat.ble_eq_true_of_le (by omega)
      simp only [h1, h2, ↓reduceIte]
      dsimp only [ks]
      cases hbl : Nat.blt cid.toNat ks0.size with
      | true => simp only [↓reduceIte]; exact array_getD_setIfInBounds_ne ks0 cid.toNat c.toNat k _ hlt0 hneN
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hp := setConstKey_pad_spec (cid.toNat + 1 - ks0.size) ks0; dsimp only at hp
        rw [array_getD_setIfInBounds_ne _ cid.toNat c.toNat k _ (by omega) hneN, hp.2.1 c.toNat hlt0]
    · have h1 : Nat.blt c.toNat ks0.size = false := by
        cases hb : Nat.blt c.toNat ks0.size with
        | false => rfl | true => have := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb); omega
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt1 : c.toNat < ks.size
      · have h2 : Nat.blt c.toNat ks.size = true := Nat.ble_eq_true_of_le hlt1
        simp only [h2, ↓reduceIte]
        have hcrNone : cidToRole? c = none := by
          cases hcr : cidToRole? c with
          | none => rfl
          | some r => exact absurd (hclean.rolesInBounds c r hcr) hlt0
        rw [hcrNone]
        dsimp only [ks] at hlt1 ⊢
        cases hbl : Nat.blt cid.toNat ks0.size with
        | true =>
          simp only [hbl, ↓reduceIte, Array.size_setIfInBounds] at hlt1
          exact absurd hlt1 hlt0
        | false =>
          simp only [hbl, Bool.false_eq_true, ↓reduceIte, Array.size_setIfInBounds] at hlt1 ⊢
          have hp := setConstKey_pad_spec (cid.toNat + 1 - ks0.size) ks0
          dsimp only at hp
          rw [array_getD_setIfInBounds_ne _ cid.toNat c.toNat k _ hlt1 hneN]
          exact hp.2.2 c.toNat (by omega) (by rw [← hp.1]; exact hlt1)
      · have h2 : Nat.blt c.toNat ks.size = false := by
          cases hb : Nat.blt c.toNat ks.size with
          | false => rfl | true => have := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb); omega
        simp only [h2, Bool.false_eq_true, ↓reduceIte]
  have hext : ConIxEnvExt ⟨lv, ex, cs, rr, pt, tk, ks0, fl⟩ ce' :=
    { ConIxEnvExt.refl _ with
      keysAgree := fun c hne => by
        by_cases hcc : c = cid
        · subst c
          rw [hAtCid]
          rcases hSlotOk with hem | heq
          · exact absurd hem hne
          · exact heq.symm
        · exact hAtOther c hcc }
  have hclean' : ConIxEnvKeysClean ce' := by
    refine ⟨fun c hem => ?_, fun c r hr => ?_, fun c r hr => ?_, fun c hlt hne => ?_⟩
    · by_cases hcc : c = cid
      · subst c; rw [hAtCid] at hem; exact absurd hem hkNonEmpty
      · rw [hAtOther c hcc] at hem ⊢; exact hclean.emptyIdx c hem
    · by_cases hcc : c = cid
      · subst c; rw [hAtCid]; exact hRoleOk r hr
      · rw [hAtOther c hcc]; exact hclean.roles c r hr
    · exact Nat.lt_of_lt_of_le (hclean.rolesInBounds c r hr) hksSz.2
    · by_cases hcc : c = cid
      · subst c; rw [hAtCid]; exact hkNonEmpty
      · rw [hAtOther c hcc]; exact hclean.instNonEmpty c hlt hne
  have hce' : EnvSoAInv ce' :=
    envSoAInv_of_same_lvls_exprs hce hext hclean hem0 rfl rfl (by exact hce.wf.2.2.2.2.2.2.2)
  have hem0' : ConIxEnvEmptyMetaZero ce' := fun c hk => hem0 c hk
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hAtCid, hAtOther, hext, hclean', hem0', hce'⟩

/-! ### `ConstSoA.setEntry` & `packConstMeta0` Bitfield Decoding Specs -/

theorem ConstSoA.growToLoop_spec : ∀ (n : Nat) (cs : ConstSoA), cs.wellFormed →
    let cs' := ConstSoA.growToLoop n cs
    cs'.wellFormed ∧ cs'.size = cs.size + n ∧
    (∀ c : ConstId, c.toNat < cs.size →
      cs'.meta0At c = cs.meta0At c ∧ cs'.typeIdAt c = cs.typeIdAt c ∧
      cs'.valAt c = cs.valAt c ∧ cs'.aux0At c = cs.aux0At c ∧
      cs'.aux1At c = cs.aux1At c ∧ cs'.declLimitAt c = cs.declLimitAt c ∧
      cs'.npMaskLoAt c = cs.npMaskLoAt c ∧ cs'.npMaskHiAt c = cs.npMaskHiAt c ∧
      cs'.maxDepKeyAt c = cs.maxDepKeyAt c ∧ cs'.capsSnapAt c = cs.capsSnapAt c) ∧
    (∀ c : ConstId, cs.size ≤ c.toNat → cs'.meta0At c = 0)
  | 0, cs, hwf => by
    unfold ConstSoA.growToLoop
    refine ⟨hwf, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun c hge => ?_⟩
    unfold ConstSoA.meta0At; rw [u32_or_zero]
    have hnl : ¬ c.toNat < cs.meta0.size := by change ¬ c.toNat < cs.size; omega
    simp [Array.getD, hnl]
  | n + 1, cs, hwf => by
    rcases cs with ⟨m0, ty, val, a0, a1, dl, nLo, nHi, md, cp⟩
    unfold ConstSoA.growToLoop
    unfold ConstSoA.wellFormed at hwf; dsimp only at hwf
    let cs1 : ConstSoA := ⟨m0.push 0, ty.push nullHandle, val.push nullHandle,
      a0.push 0, a1.push 0, dl.push notFound32,
      nLo.push 0xFFFFFFFF, nHi.push 0xFFFFFFFF, md.push 0, cp.push 0⟩
    have hwf1 : cs1.wellFormed := by
      unfold ConstSoA.wellFormed; dsimp only [cs1]
      simp only [Array.size_push]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun i hi => ?_⟩
      by_cases hlt : i < m0.size
      · rw [getElem!_pos (nHi.push 0xFFFFFFFF) i (by simp; omega), Array.getElem_push_lt (by omega),
            ← getElem!_pos nHi i (by omega),
            getElem!_pos (m0.push 0) i (by simp; omega), Array.getElem_push_lt hlt,
            ← getElem!_pos m0 i hlt,
            getElem!_pos (val.push nullHandle) i (by simp; omega), Array.getElem_push_lt (by omega),
            ← getElem!_pos val i (by omega)]
        exact hwf.2.2.2.2.2.2.2.2.2 i hlt
      · have heq : i = m0.size := by omega
        subst i
        have h1 : (nHi.push (0xFFFFFFFF : UInt32))[m0.size]! = 0xFFFFFFFF := by
          rw [getElem!_pos _ m0.size (by simp; omega)]
          have : (nHi.push (0xFFFFFFFF : UInt32))[m0.size]'(by simp; omega) =
              (nHi.push (0xFFFFFFFF : UInt32))[nHi.size]'(by simp) := by congr 1; omega
          rw [this, Array.getElem_push_eq]
        have h2 : (val.push nullHandle)[m0.size]! = nullHandle := by
          rw [getElem!_pos _ m0.size (by simp; omega)]
          have : (val.push nullHandle)[m0.size]'(by simp; omega) =
              (val.push nullHandle)[val.size]'(by simp) := by congr 1; omega
          rw [this, Array.getElem_push_eq]
        rw [h1, h2]
        exact ⟨by decide, fun _ => rfl⟩
    have hih := ConstSoA.growToLoop_spec n cs1 hwf1
    dsimp only at hih
    have hPushLt : ∀ (arr : Array UInt32) (v d : UInt32) (i : Nat), i < arr.size →
        (arr.push v).getD i d = arr.getD i d := fun arr v d i hi => by
      rw [array_getD_eq_getElem! _ i _ (by simp; omega), getElem!_pos _ i (by simp; omega),
          Array.getElem_push_lt hi, ← getElem!_pos arr i hi, ← array_getD_eq_getElem! arr i _ hi]
    refine ⟨hih.1, by rw [hih.2.1]; change (m0.push 0).size + n = m0.size + (n + 1); simp; omega,
            fun c hc => ?_, fun c hge => ?_⟩
    · have hlt1 : c.toNat < cs1.size := by change c.toNat < (m0.push 0).size; simp; change c.toNat < m0.size at hc; omega
      have ha := hih.2.2.1 c hlt1
      have hPushAt : ∀ (arr : Array UInt32) (v d : UInt32), arr.size = m0.size →
          ((arr.push v).getD c.toNat d) ||| 0 = (arr.getD c.toNat d) ||| 0 := fun arr v d hs => by
        rw [hPushLt arr v d c.toNat (by change c.toNat < m0.size at hc; omega)]
      refine ⟨ha.1.trans (hPushAt m0 _ _ rfl),
              ha.2.1.trans (hPushAt ty _ _ hwf.1),
              ha.2.2.1.trans (hPushAt val _ _ hwf.2.1),
              ha.2.2.2.1.trans (hPushAt a0 _ _ hwf.2.2.1),
              ha.2.2.2.2.1.trans (hPushAt a1 _ _ hwf.2.2.2.1),
              ha.2.2.2.2.2.1.trans (hPushAt dl _ _ hwf.2.2.2.2.1),
              ha.2.2.2.2.2.2.1.trans (hPushAt nLo _ _ hwf.2.2.2.2.2.1),
              ha.2.2.2.2.2.2.2.1.trans (hPushAt nHi _ _ hwf.2.2.2.2.2.2.1),
              ha.2.2.2.2.2.2.2.2.1.trans (hPushAt md _ _ hwf.2.2.2.2.2.2.2.1),
              ha.2.2.2.2.2.2.2.2.2.trans (hPushAt cp _ _ hwf.2.2.2.2.2.2.2.2.1)⟩
    · by_cases heq : c.toNat = m0.size
      · have hlt1 : c.toNat < cs1.size := by change c.toNat < (m0.push 0).size; simp; omega
        rw [(hih.2.2.1 c hlt1).1]
        unfold ConstSoA.meta0At; dsimp [cs1]; rw [u32_or_zero, heq]
        rw [array_getD_eq_getElem! _ m0.size _ (by simp), getElem!_pos _ m0.size (by simp), Array.getElem_push_eq]
      · exact hih.2.2.2 c (by change (m0.push 0).size ≤ c.toNat; simp; change m0.size ≤ c.toNat at hge; omega)

theorem ConstSoA.ensureCap_spec (cs : ConstSoA) (idx : Nat) (hwf : cs.wellFormed) :
    let cs' := cs.ensureCap idx
    cs'.wellFormed ∧ cs.size ≤ cs'.size ∧ idx < cs'.size ∧
    (∀ c : ConstId, c.toNat < cs.size →
      cs'.meta0At c = cs.meta0At c ∧ cs'.typeIdAt c = cs.typeIdAt c ∧
      cs'.valAt c = cs.valAt c ∧ cs'.aux0At c = cs.aux0At c ∧
      cs'.aux1At c = cs.aux1At c ∧ cs'.declLimitAt c = cs.declLimitAt c ∧
      cs'.npMaskLoAt c = cs.npMaskLoAt c ∧ cs'.npMaskHiAt c = cs.npMaskHiAt c ∧
      cs'.maxDepKeyAt c = cs.maxDepKeyAt c ∧ cs'.capsSnapAt c = cs.capsSnapAt c) ∧
    (∀ c : ConstId, cs.size ≤ c.toNat → cs'.meta0At c = 0) := by
  unfold ConstSoA.ensureCap
  cases hb : Nat.blt idx cs.meta0.size with
  | true =>
    rw [ite_true_eb]
    have hlt0 : idx < cs.meta0.size := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
    have hlt : idx < cs.size := hlt0
    refine ⟨hwf, Nat.le_refl _, hlt, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun c hge => ?_⟩
    unfold ConstSoA.meta0At; rw [u32_or_zero]
    have hnl : ¬ c.toNat < cs.meta0.size := by change ¬ c.toNat < cs.size; omega
    simp [Array.getD, hnl]
  | false =>
    rw [ite_false_eb]
    have hge : cs.size ≤ idx := by
      by_cases h0 : idx < cs.meta0.size
      · exfalso; have : Nat.blt idx cs.meta0.size = true := Nat.ble_eq_true_of_le h0; rw [this] at hb; exact Bool.noConfusion hb
      · change ¬ idx < cs.size at h0; omega
    have hgr := ConstSoA.growToLoop_spec (idx + 1 - cs.meta0.size) cs hwf
    dsimp only at hgr
    exact ⟨hgr.1, by omega, by change idx < (ConstSoA.growToLoop _ cs).size; rw [hgr.2.1]; change idx < cs.size + (idx + 1 - cs.size); omega,
           hgr.2.2.1, hgr.2.2.2⟩

theorem cmeta_clearCanUnfold (m : UInt32) :
    let m' := m &&& (0xFFFFFFDF : UInt32)
    cmetaKind m' = cmetaKind m ∧
    cmetaCanUnfold m' = false ∧
    cmetaPropFlags m' = cmetaPropFlags m ∧
    cmetaNumLvls m' = cmetaNumLvls m ∧
    cmetaTypeArity m' = cmetaTypeArity m := by
  dsimp only
  have hbit : ∀ k, k < 32 → k ≠ 5 → Nat.testBit (0xFFFFFFDF : UInt32).toNat k = true := by
    intro k hk hne
    have h5 : (0xFFFFFFDF : UInt32).toNat = 0xFFFFFFDF := by decide
    rw [h5]
    have : ∀ j : Fin 32, j.val ≠ 5 → Nat.testBit 0xFFFFFFDF j.val = true := by decide
    exact this ⟨k, hk⟩ hne
  have hbit5 : Nat.testBit (0xFFFFFFDF : UInt32).toNat 5 = false := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply u32_eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
    unfold cmetaKind
    simp only [UInt32.toNat_and, Nat.testBit_and]
    by_cases hk : k < 3
    · rw [hbit k (by omega) (by omega), Bool.and_true]
    · have h0 : Nat.testBit (0x07 : UInt32).toNat k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (0x07 : UInt32).toNat < 2 ^ 3)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0]; simp
  · unfold cmetaCanUnfold
    have hz : (((m &&& (0xFFFFFFDF : UInt32)) >>> (5 : UInt32)) &&& (1 : UInt32)) = (0 : UInt32) := by
      apply u32_eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
      simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, show (5 : UInt32).toNat % 32 = 5 by decide,
        Nat.testBit_and, Nat.testBit_shiftRight, show (0 : UInt32).toNat = 0 by decide, Nat.zero_testBit]
      cases k with
      | zero => rw [Nat.add_zero, hbit5]; simp
      | succ k' =>
        have h0 : Nat.testBit (1 : UInt32).toNat (k' + 1) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (1 : UInt32).toNat < 2 ^ 1)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [h0]; simp
    rw [hz]; decide
  · apply u32_eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
    unfold cmetaPropFlags
    simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, show (6 : UInt32).toNat % 32 = 6 by decide,
      Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hk : k < 4
    · rw [hbit (6 + k) (by omega) (by omega), Bool.and_true]
    · have h0 : Nat.testBit (0x0F : UInt32).toNat k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (0x0F : UInt32).toNat < 2 ^ 4)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0]; simp
  · apply u32_eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
    unfold cmetaNumLvls
    simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, show (10 : UInt32).toNat % 32 = 10 by decide,
      Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hk : k < 6
    · rw [hbit (10 + k) (by omega) (by omega), Bool.and_true]
    · have h0 : Nat.testBit (0x3F : UInt32).toNat k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (0x3F : UInt32).toNat < 2 ^ 6)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0]; simp
  · apply u32_eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
    unfold cmetaTypeArity
    simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, show (16 : UInt32).toNat % 32 = 16 by decide,
      Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hk : k < 16
    · rw [hbit (16 + k) (by omega) (by omega), Bool.and_true]
    · have h0 : Nat.testBit m.toNat (16 + k) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le m.toBitVec.isLt
          (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0]; simp

theorem packConstMeta0_decode (kind hintKind : UInt32) (canUnfold : Bool)
    (propFlags numLvls typeArity : UInt32) :
    let m := packConstMeta0 kind hintKind canUnfold propFlags numLvls typeArity
    cmetaKind m = (kind &&& 0x07) ∧
    cmetaCanUnfold m = canUnfold ∧
    cmetaPropFlags m = (propFlags &&& 0x0F) ∧
    cmetaNumLvls m = (numLvls &&& 0x3F) ∧
    cmetaTypeArity m = (typeArity &&& 0xFFFF) := by
  have hshLt : ∀ (v sh : UInt32) (k : Nat), sh.toNat < 32 → k < sh.toNat →
      Nat.testBit (v <<< sh).toNat k = false := fun v sh k hsh hlt => by
    rw [UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt hsh, Nat.shiftLeft_eq, Nat.testBit_mod_two_pow]
    by_cases hk32 : k < 32
    · simp only [hk32, decide_true, Bool.true_and]
      have : Nat.testBit (v.toNat * 2 ^ sh.toNat) k = false := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [show ¬ sh.toNat ≤ k by omega]
      exact this
    · simp [hk32]
  have hshTest : ∀ (v sh : UInt32) (k : Nat), sh.toNat < 32 → k < 32 → sh.toNat ≤ k →
      Nat.testBit (v <<< sh).toNat k = Nat.testBit v.toNat (k - sh.toNat) := fun v sh k hsh hk hge => by
    rw [UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt hsh,
        Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, Nat.testBit_shiftLeft,
        decide_eq_true hge, Bool.true_and]
  have hMaskZero : ∀ (v mask : UInt32) (w k : Nat), mask.toNat < 2 ^ w → w ≤ k →
      Nat.testBit (v &&& mask).toNat k = false := fun v mask w k hm hk => by
    rw [UInt32.toNat_and, Nat.testBit_and]
    have h0 : Nat.testBit mask.toNat k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hk))
    rw [h0, Bool.and_false]
  have hcuTest : ∀ k, k < 32 →
      Nat.testBit (if canUnfold = true then (1 : UInt32) <<< (5 : UInt32) else (0 : UInt32)).toNat k =
        if k = 5 then canUnfold else false := fun k _ => by
    cases canUnfold with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      by_cases h5 : k = 5
      · subst k; decide
      · rw [show ((1 : UInt32) <<< (5 : UInt32)).toNat = 2 ^ 5 by decide, Nat.testBit_two_pow]
        simp [h5, Ne.symm h5]
  have hMTest : ∀ k, k < 32 →
      Nat.testBit (packConstMeta0 kind hintKind canUnfold propFlags numLvls typeArity).toNat k =
      if k < 3 then Nat.testBit (kind &&& 0x07).toNat k
      else if k < 5 then Nat.testBit (hintKind &&& 0x03).toNat (k - 3)
      else if k = 5 then canUnfold
      else if k < 10 then Nat.testBit (propFlags &&& 0x0F).toNat (k - 6)
      else if k < 16 then Nat.testBit (numLvls &&& 0x3F).toNat (k - 10)
      else Nat.testBit (typeArity &&& 0xFFFF).toNat (k - 16) := by
    intro k hk
    unfold packConstMeta0
    simp only [UInt32.toNat_or, Nat.testBit_or, hcuTest k hk]
    by_cases h3 : k < 3
    · simp only [h3, ↓reduceIte, show ¬ k = 5 by omega,
        hshLt _ 3 k (by decide) (by change k < 3; omega),
        hshLt _ 6 k (by decide) (by change k < 6; omega),
        hshLt _ 10 k (by decide) (by change k < 10; omega),
        hshLt _ 16 k (by decide) (by change k < 16; omega), Bool.or_false]
    · by_cases h5 : k < 5
      · simp only [h3, h5, ↓reduceIte, show ¬ k = 5 by omega,
          hMaskZero kind 0x07 3 k (by decide) (by omega),
          hshTest _ 3 k (by decide) hk (by change 3 ≤ k; omega),
          hshLt _ 6 k (by decide) (by change k < 6; omega),
          hshLt _ 10 k (by decide) (by change k < 10; omega),
          hshLt _ 16 k (by decide) (by change k < 16; omega), Bool.false_or, Bool.or_false]; rfl
      · by_cases heq5 : k = 5
        · subst k
          simp only [show ¬ 5 < 3 by omega, show ¬ 5 < 5 by omega, ↓reduceIte,
            hMaskZero kind 0x07 3 5 (by decide) (by omega),
            hshTest _ 3 5 (by decide) (by omega) (by decide),
            hMaskZero hintKind 0x03 2 (5 - (3 : UInt32).toNat) (by decide) (by decide),
            hshLt _ 6 5 (by decide) (by decide),
            hshLt _ 10 5 (by decide) (by decide),
            hshLt _ 16 5 (by decide) (by decide), Bool.false_or, Bool.or_false]
        · by_cases h10 : k < 10
          · simp only [h3, h5, heq5, h10, ↓reduceIte,
              hMaskZero kind 0x07 3 k (by decide) (by omega),
              hshTest _ 3 k (by decide) hk (by change 3 ≤ k; omega),
              hMaskZero hintKind 0x03 2 (k - (3 : UInt32).toNat) (by decide) (by change 2 ≤ k - 3; omega),
              hshTest _ 6 k (by decide) hk (by change 6 ≤ k; omega),
              hshLt _ 10 k (by decide) (by change k < 10; omega),
              hshLt _ 16 k (by decide) (by change k < 16; omega),
              Bool.false_or, Bool.or_false]; rfl
          · by_cases h16 : k < 16
            · simp only [h3, h5, heq5, h10, h16, ↓reduceIte,
                hMaskZero kind 0x07 3 k (by decide) (by omega),
                hshTest _ 3 k (by decide) hk (by change 3 ≤ k; omega),
                hMaskZero hintKind 0x03 2 (k - (3 : UInt32).toNat) (by decide) (by change 2 ≤ k - 3; omega),
                hshTest _ 6 k (by decide) hk (by change 6 ≤ k; omega),
                hMaskZero propFlags 0x0F 4 (k - (6 : UInt32).toNat) (by decide) (by change 4 ≤ k - 6; omega),
                hshTest _ 10 k (by decide) hk (by change 10 ≤ k; omega),
                hshLt _ 16 k (by decide) (by change k < 16; omega),
                Bool.false_or, Bool.or_false]; rfl
            · simp only [h3, h5, heq5, h10, h16, ↓reduceIte,
                hMaskZero kind 0x07 3 k (by decide) (by omega),
                hshTest _ 3 k (by decide) hk (by change 3 ≤ k; omega),
                hMaskZero hintKind 0x03 2 (k - (3 : UInt32).toNat) (by decide) (by change 2 ≤ k - 3; omega),
                hshTest _ 6 k (by decide) hk (by change 6 ≤ k; omega),
                hMaskZero propFlags 0x0F 4 (k - (6 : UInt32).toNat) (by decide) (by change 4 ≤ k - 6; omega),
                hshTest _ 10 k (by decide) hk (by change 10 ≤ k; omega),
                hMaskZero numLvls 0x3F 6 (k - (10 : UInt32).toNat) (by decide) (by change 6 ≤ k - 10; omega),
                hshTest _ 16 k (by decide) hk (by change 16 ≤ k; omega),
                Bool.false_or, Bool.or_false]; rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply u32_eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
    unfold cmetaKind
    simp only [UInt32.toNat_and, Nat.testBit_and]
    by_cases hk : k < 3
    · rw [hMTest k (by omega)]; simp [hk, UInt32.toNat_and, Nat.testBit_and]
    · have h0 : Nat.testBit (0x07 : UInt32).toNat k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (0x07 : UInt32).toNat < 2 ^ 3)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0]; simp
  · unfold cmetaCanUnfold
    have hv : (((packConstMeta0 kind hintKind canUnfold propFlags numLvls typeArity) >>> (5 : UInt32)) &&& (1 : UInt32)) =
        if canUnfold then (1 : UInt32) else (0 : UInt32) := by
      apply u32_eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
      simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, show (5 : UInt32).toNat % 32 = 5 by decide,
        Nat.testBit_and, Nat.testBit_shiftRight]
      cases k with
      | zero =>
        rw [Nat.add_zero, hMTest 5 (by omega)]
        simp only [show ¬ 5 < 3 by omega, show ¬ 5 < 5 by omega, ↓reduceIte]
        cases canUnfold <;> decide
      | succ k' =>
        have h0 : Nat.testBit (1 : UInt32).toNat (k' + 1) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (1 : UInt32).toNat < 2 ^ 1)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [show (1 : UInt32).toNat = 1 by decide] at h0
        rw [show (1 : UInt32).toNat = 1 by decide, h0]; cases canUnfold <;> simp [h0]
    rw [hv]; cases canUnfold <;> decide
  · apply u32_eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
    unfold cmetaPropFlags
    simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, show (6 : UInt32).toNat % 32 = 6 by decide,
      Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hk : k < 4
    · rw [hMTest (6 + k) (by omega)]
      simp [show ¬ 6 + k < 3 by omega, show ¬ 6 + k < 5 by omega, show ¬ 6 + k = 5 by omega,
        show 6 + k < 10 by omega, Nat.add_sub_cancel_left, UInt32.toNat_and, Nat.testBit_and]
    · have h0 : Nat.testBit (0x0F : UInt32).toNat k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (0x0F : UInt32).toNat < 2 ^ 4)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0]; simp
  · apply u32_eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
    unfold cmetaNumLvls
    simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, show (10 : UInt32).toNat % 32 = 10 by decide,
      Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hk : k < 6
    · rw [hMTest (10 + k) (by omega)]
      simp [show ¬ 10 + k < 3 by omega, show ¬ 10 + k < 5 by omega, show ¬ 10 + k = 5 by omega,
        show ¬ 10 + k < 10 by omega, show 10 + k < 16 by omega, Nat.add_sub_cancel_left,
        UInt32.toNat_and, Nat.testBit_and]
    · have h0 : Nat.testBit (0x3F : UInt32).toNat k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (0x3F : UInt32).toNat < 2 ^ 6)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0]; simp
  · apply u32_eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
    unfold cmetaTypeArity
    simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, show (16 : UInt32).toNat % 32 = 16 by decide,
      Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hk : k < 16
    · rw [hMTest (16 + k) (by omega)]
      simp [show ¬ 16 + k < 3 by omega, show ¬ 16 + k < 5 by omega, show ¬ 16 + k = 5 by omega,
        show ¬ 16 + k < 10 by omega, show ¬ 16 + k < 16 by omega, Nat.add_sub_cancel_left,
        UInt32.toNat_and, Nat.testBit_and]
    · have h0 : Nat.testBit (packConstMeta0 kind hintKind canUnfold propFlags numLvls typeArity).toNat (16 + k) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packConstMeta0 kind hintKind canUnfold propFlags numLvls typeArity).toBitVec.isLt
          (Nat.pow_le_pow_right (by omega) (by omega)))
      have h1 : Nat.testBit (0xFFFF : UInt32).toNat k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (0xFFFF : UInt32).toNat < 2 ^ 16)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0, h1]; simp

theorem ConstSoA.setEntry_spec (cs : ConstSoA) (cid : ConstId)
    (meta0 typeId valOrOff aux0 aux1 declLimit npMaskLo npMaskHi maxDepKey capsSnap : UInt32)
    (hwf : cs.wellFormed) :
    let cs' := cs.setEntry cid meta0 typeId valOrOff aux0 aux1 declLimit npMaskLo npMaskHi maxDepKey capsSnap
    let allowVal := (cmetaKind meta0 == ckindDefn && cmetaCanUnfold meta0)
    cs'.wellFormed ∧ cs.size ≤ cs'.size ∧ cid.toNat < cs'.size ∧
    cs'.meta0At cid = (if allowVal then meta0 else meta0 &&& 0xFFFFFFDF) ∧
    cs'.typeIdAt cid = typeId ∧
    cs'.valAt cid = (if allowVal then valOrOff else nullHandle) ∧
    cs'.aux0At cid = aux0 ∧
    cs'.aux1At cid = aux1 ∧
    cs'.declLimitAt cid = declLimit ∧
    cs'.npMaskLoAt cid = npMaskLo ∧
    cs'.npMaskHiAt cid = (npMaskHi ||| 0x80000000) ∧
    cs'.maxDepKeyAt cid = maxDepKey ∧
    cs'.capsSnapAt cid = capsSnap ∧
    (∀ c : ConstId, c ≠ cid → c.toNat < cs.size →
      cs'.meta0At c = cs.meta0At c ∧ cs'.typeIdAt c = cs.typeIdAt c ∧
      cs'.valAt c = cs.valAt c ∧ cs'.aux0At c = cs.aux0At c ∧
      cs'.aux1At c = cs.aux1At c ∧ cs'.declLimitAt c = cs.declLimitAt c ∧
      cs'.npMaskLoAt c = cs.npMaskLoAt c ∧ cs'.npMaskHiAt c = cs.npMaskHiAt c ∧
      cs'.maxDepKeyAt c = cs.maxDepKeyAt c ∧ cs'.capsSnapAt c = cs.capsSnapAt c) ∧
    (∀ c : ConstId, c ≠ cid → cs.size ≤ c.toNat → cs'.meta0At c = 0) := by
  have hen := ConstSoA.ensureCap_spec cs cid.toNat hwf
  unfold ConstSoA.setEntry
  rcases hEq : cs.ensureCap cid.toNat with ⟨m0, ty, val, a0, a1, dl, nLo, nHi, md, cp⟩
  simp only [hEq] at hen ⊢
  obtain ⟨hwf1, hszLe, hlt1, hag1, hzero1⟩ := hen
  unfold ConstSoA.wellFormed at hwf1
  dsimp only at hwf1
  change cid.toNat < m0.size at hlt1
  simp only [u32_or_zero]
  have hSetSelf : ∀ (arr : Array UInt32) (v d : UInt32), arr.size = m0.size →
      ((arr.setIfInBounds cid.toNat v).getD cid.toNat d) ||| 0 = v := fun arr v d hs => by
    rw [u32_or_zero, array_getD_setIfInBounds_self arr cid.toNat v d (by omega)]
  have hSetNe : ∀ (arr : Array UInt32) (v d : UInt32) (c : ConstId), c ≠ cid →
      ((arr.setIfInBounds cid.toNat v).getD c.toNat d) ||| 0 = (arr.getD c.toNat d) ||| 0 := fun arr v d c hne => by
    rw [u32_or_zero, u32_or_zero]
    have hneN : c.toNat ≠ cid.toNat := fun h => hne (u32_eq_of_toNat_eq h)
    by_cases hlt : c.toNat < arr.size
    · exact array_getD_setIfInBounds_ne arr cid.toNat c.toNat v d hlt hneN
    · have hlt' : ¬ c.toNat < (arr.setIfInBounds cid.toNat v).size := by simp [hlt]
      simp [Array.getD, hlt]
  have hBit31 : ((npMaskHi ||| 0x80000000) &&& (0x80000000 : UInt32)) ≠ 0 := by
    intro h0
    have htb := congrArg (fun w : UInt32 => Nat.testBit w.toNat 31) h0
    simp only [UInt32.toNat_and, UInt32.toNat_or, Nat.testBit_and, Nat.testBit_or,
      show Nat.testBit (0x80000000 : UInt32).toNat 31 = true by decide,
      Bool.or_true, Bool.and_true, show Nat.testBit (0 : UInt32).toNat 31 = false by decide] at htb
    exact Bool.noConfusion htb
  have hWF' : (ConstSoA.mk
      (m0.setIfInBounds cid.toNat (if (cmetaKind meta0 == ckindDefn && cmetaCanUnfold meta0) = true then meta0 else meta0 &&& 0xFFFFFFDF))
      (ty.setIfInBounds cid.toNat typeId)
      (val.setIfInBounds cid.toNat (if (cmetaKind meta0 == ckindDefn && cmetaCanUnfold meta0) = true then valOrOff else nullHandle))
      (a0.setIfInBounds cid.toNat aux0)
      (a1.setIfInBounds cid.toNat aux1)
      (dl.setIfInBounds cid.toNat declLimit)
      (nLo.setIfInBounds cid.toNat npMaskLo)
      (nHi.setIfInBounds cid.toNat (npMaskHi ||| 0x80000000))
      (md.setIfInBounds cid.toNat maxDepKey)
      (cp.setIfInBounds cid.toNat capsSnap)).wellFormed := by
    unfold ConstSoA.wellFormed
    refine ⟨by simp [hwf1.1], by simp [hwf1.2.1], by simp [hwf1.2.2.1], by simp [hwf1.2.2.2.1],
            by simp [hwf1.2.2.2.2.1], by simp [hwf1.2.2.2.2.2.1], by simp [hwf1.2.2.2.2.2.2.1],
            by simp [hwf1.2.2.2.2.2.2.2.1], by simp [hwf1.2.2.2.2.2.2.2.2.1], fun i hi => ?_⟩
    simp only [Array.size_setIfInBounds] at hi
    by_cases hic : i = cid.toNat
    · subst i
      have h1 : (nHi.setIfInBounds cid.toNat (npMaskHi ||| 0x80000000))[cid.toNat]! = npMaskHi ||| 0x80000000 := by
        rw [← array_getD_eq_getElem! _ cid.toNat 0 (by simp [hwf1.2.2.2.2.2.2.1]; omega)]
        exact array_getD_setIfInBounds_self nHi cid.toNat _ 0 (by omega)
      have h2 : (m0.setIfInBounds cid.toNat (if (cmetaKind meta0 == ckindDefn && cmetaCanUnfold meta0) = true then meta0 else meta0 &&& 0xFFFFFFDF))[cid.toNat]! =
          (if (cmetaKind meta0 == ckindDefn && cmetaCanUnfold meta0) = true then meta0 else meta0 &&& 0xFFFFFFDF) := by
        rw [← array_getD_eq_getElem! _ cid.toNat 0 (by simp; omega)]
        exact array_getD_setIfInBounds_self m0 cid.toNat _ 0 hlt1
      have h3 : (val.setIfInBounds cid.toNat (if (cmetaKind meta0 == ckindDefn && cmetaCanUnfold meta0) = true then valOrOff else nullHandle))[cid.toNat]! =
          (if (cmetaKind meta0 == ckindDefn && cmetaCanUnfold meta0) = true then valOrOff else nullHandle) := by
        rw [← array_getD_eq_getElem! _ cid.toNat 0 (by simp [hwf1.2.1]; omega)]
        exact array_getD_setIfInBounds_self val cid.toNat _ 0 (by omega)
      rw [h1, h2, h3]
      refine ⟨hBit31, fun hcond => ?_⟩
      cases ha : (cmetaKind meta0 == ckindDefn && cmetaCanUnfold meta0) with
      | false => rw [ite_false_eb]
      | true =>
        rw [ha, ite_true_eb] at hcond
        rw [ite_true_eb]
        obtain ⟨hkB, huB⟩ := Bool.and_eq_true_iff.mp ha
        have hkEq : cmetaKind meta0 = ckindDefn := (beqU32_eq_true _ _).mp hkB
        rcases hcond with hne | hf
        · exact absurd hkEq hne
        · rw [huB] at hf; exact Bool.noConfusion hf
    · have h1 : (nHi.setIfInBounds cid.toNat (npMaskHi ||| 0x80000000))[i]! = nHi[i]! := by
        rw [← array_getD_eq_getElem! _ i 0 (by simp [hwf1.2.2.2.2.2.2.1]; omega),
            array_getD_setIfInBounds_ne nHi cid.toNat i _ 0 (by omega) hic,
            array_getD_eq_getElem! nHi i 0 (by omega)]
      have h2 : (m0.setIfInBounds cid.toNat (if (cmetaKind meta0 == ckindDefn && cmetaCanUnfold meta0) = true then meta0 else meta0 &&& 0xFFFFFFDF))[i]! = m0[i]! := by
        rw [← array_getD_eq_getElem! _ i 0 (by simp; omega),
            array_getD_setIfInBounds_ne m0 cid.toNat i _ 0 hi hic,
            array_getD_eq_getElem! m0 i 0 hi]
      have h3 : (val.setIfInBounds cid.toNat (if (cmetaKind meta0 == ckindDefn && cmetaCanUnfold meta0) = true then valOrOff else nullHandle))[i]! = val[i]! := by
        rw [← array_getD_eq_getElem! _ i 0 (by simp [hwf1.2.1]; omega),
            array_getD_setIfInBounds_ne val cid.toNat i _ 0 (by omega) hic,
            array_getD_eq_getElem! val i 0 (by omega)]
      rw [h1, h2, h3]
      exact hwf1.2.2.2.2.2.2.2.2.2 i hi
  refine ⟨hWF',
          by change cs.size ≤ (m0.setIfInBounds _ _).size; simp; exact hszLe,
          by change cid.toNat < (m0.setIfInBounds _ _).size; simp; exact hlt1,
          hSetSelf m0 _ _ rfl, hSetSelf ty _ _ hwf1.1, hSetSelf val _ _ hwf1.2.1,
          hSetSelf a0 _ _ hwf1.2.2.1, hSetSelf a1 _ _ hwf1.2.2.2.1, hSetSelf dl _ _ hwf1.2.2.2.2.1,
          hSetSelf nLo _ _ hwf1.2.2.2.2.2.1, hSetSelf nHi _ _ hwf1.2.2.2.2.2.2.1,
          hSetSelf md _ _ hwf1.2.2.2.2.2.2.2.1, hSetSelf cp _ _ hwf1.2.2.2.2.2.2.2.2.1,
          fun c hne hlt0 => ?_, fun c hne hge0 => ?_⟩
  · have ha := hag1 c hlt0
    exact ⟨(hSetNe m0 _ _ c hne).trans ha.1, (hSetNe ty _ _ c hne).trans ha.2.1,
           (hSetNe val _ _ c hne).trans ha.2.2.1, (hSetNe a0 _ _ c hne).trans ha.2.2.2.1,
           (hSetNe a1 _ _ c hne).trans ha.2.2.2.2.1, (hSetNe dl _ _ c hne).trans ha.2.2.2.2.2.1,
           (hSetNe nLo _ _ c hne).trans ha.2.2.2.2.2.2.1, (hSetNe nHi _ _ c hne).trans ha.2.2.2.2.2.2.2.1,
           (hSetNe md _ _ c hne).trans ha.2.2.2.2.2.2.2.2.1, (hSetNe cp _ _ c hne).trans ha.2.2.2.2.2.2.2.2.2⟩
  · exact (hSetNe m0 _ _ c hne).trans (hzero1 c hge0)

/-! ### Phase-A `computePropFlagsForConst` & Level-Instantiation Reflection Specs -/

theorem peelEnvNeverPisLoop_spec {ce : ConIxEnv} : ∀ (fuel : Nat) (e : ExprId) (acc : Nat) {E : Expr .anon},
    ExprDenotes (ConIxArena.ofEnv ce 64 64) e E →
    let (body, n) := peelEnvNeverPisLoop ce.exprs fuel e acc
    ∃ B : Expr .anon,
      ExprDenotes (ConIxArena.ofEnv ce 64 64) body B ∧
      acc ≤ n ∧ E.peelNeverPis (n - acc) = some B
  | 0, e, acc, E, hE => by
    unfold peelEnvNeverPisLoop
    exact ⟨E, hE, Nat.le_refl _, by simp [Expr.peelNeverPis]⟩
  | fuel + 1, e, acc, E, hE => by
    unfold peelEnvNeverPisLoop
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hE.real
    have hInfEq : (ConIxArena.ofEnv ce 64 64).exprInfo e = ce.exprs.infoAt e := by
      unfold ConIxArena.exprInfo; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
    cases hcond : (infoTag (ce.exprs.infoAt e) == etagForallE && infoPwCode (ce.exprs.infoAt e) == pwCodeNever) with
    | false =>
      dsimp only; rw [hcond, ite_false_eb]
      exact ⟨E, hE, Nat.le_refl _, by simp [Expr.peelNeverPis]⟩
    | true =>
      dsimp only; rw [hcond, ite_true_eb]
      obtain ⟨htB, hpwB⟩ := Bool.and_eq_true_iff.mp hcond
      have htEq : (ConIxArena.ofEnv ce 64 64).exprTag e = etagForallE := by
        unfold ConIxArena.exprTag; rw [hInfEq]; exact (beqU32_eq_true _ _).mp htB
      have hpwEq : (ConIxArena.ofEnv ce 64 64).exprPwCode e = pwCodeNever := by
        unfold ConIxArena.exprPwCode; rw [hInfEq]; exact (beqU32_eq_true _ _).mp hpwB
      have ha1Eq : (ConIxArena.ofEnv ce 64 64).exprArg1 e = ce.exprs.arg1At e := by
        unfold ConIxArena.exprArg1; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
      cases hE with
      | forallE _ _ _ ha1 _ hBd =>
        have hBd' : ExprDenotes (ConIxArena.ofEnv ce 64 64) (ce.exprs.arg1At e) _ :=
          (ha1Eq.symm.trans ha1) ▸ hBd
        have hih := peelEnvNeverPisLoop_spec fuel (ce.exprs.arg1At e) (acc + 1) hBd'
        rcases hres : peelEnvNeverPisLoop ce.exprs fuel (ce.exprs.arg1At e) (acc + 1) with ⟨body, n⟩
        rw [hres] at hih; dsimp only at hih ⊢
        obtain ⟨B, hB, hle, hpeel⟩ := hih
        refine ⟨B, hB, by omega, ?_⟩
        have hsub : n - acc = (n - (acc + 1)) + 1 := by omega
        rw [hsub, Expr.peelNeverPis]
        have hnev : (decodePwCode8 ((ConIxArena.ofEnv ce 64 64).exprPwCode e)).isNever = true := by
          rw [hpwEq]; simp [decodePwCode8, pwCodeNever]
        simp only [hnev, ↓reduceIte]
        exact hpeel
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _
      | natImm _ ht _ _ | natBig _ ht _ _ | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
        rw [htEq] at ht; exact absurd ht (by decide)

theorem unwindEnvAppLoop_spec {ce : ConIxEnv} : ∀ (fuel : Nat) (e : ExprId) (acc : Nat) {E : Expr .anon},
    ExprDenotes (ConIxArena.ofEnv ce 64 64) e E →
    let (hd, n) := unwindEnvAppLoop ce.exprs fuel e acc
    ∃ H : Expr .anon,
      ExprDenotes (ConIxArena.ofEnv ce 64 64) hd H ∧
      acc ≤ n ∧
      (infoTag (ce.exprs.infoAt hd) ≠ etagApp → H = E.getAppFn ∧ n - acc = E.numArgs)
  | 0, e, acc, E, hE => by
    unfold unwindEnvAppLoop
    refine ⟨E, hE, Nat.le_refl _, fun hna => ?_⟩
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hE.real
    have hTagEq : (ConIxArena.ofEnv ce 64 64).exprTag e = infoTag (ce.exprs.infoAt e) := by
      unfold ConIxArena.exprTag ConIxArena.exprInfo
      simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
    cases hE with
    | app _ ht _ _ _ _ => rw [hTagEq] at ht; exact absurd ht hna
    | bvar _ _ _ | fvar _ _ _ _ _ | sort _ _ _ _ | const0 _ _ _ | const1 _ _ _ _ _
    | const _ _ _ _ _ _ _ | lam _ _ _ _ _ _ | forallE _ _ _ _ _ _ | letE _ _ _ _ _ _ _ _ _ _
    | natImm _ _ _ _ | natBig _ _ _ _ | strLit _ _ _ _ _ | proj _ _ _ _ _ _ _ _ =>
      exact ⟨rfl, by simp [Expr.numArgs]⟩
  | fuel + 1, e, acc, E, hE => by
    unfold unwindEnvAppLoop
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hE.real
    have hTagEq : (ConIxArena.ofEnv ce 64 64).exprTag e = infoTag (ce.exprs.infoAt e) := by
      unfold ConIxArena.exprTag ConIxArena.exprInfo
      simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
    cases htB : (infoTag (ce.exprs.infoAt e) == etagApp) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hna : infoTag (ce.exprs.infoAt e) ≠ etagApp := fun h => by
        change beqU32 (infoTag (ce.exprs.infoAt e)) etagApp = false at htB
        rw [(beqU32_eq_true _ _).mpr h] at htB; exact Bool.noConfusion htB
      refine ⟨E, hE, Nat.le_refl _, fun _ => ?_⟩
      cases hE with
      | app _ ht _ _ _ _ => rw [hTagEq] at ht; exact absurd ht hna
      | bvar _ _ _ | fvar _ _ _ _ _ | sort _ _ _ _ | const0 _ _ _ | const1 _ _ _ _ _
      | const _ _ _ _ _ _ _ | lam _ _ _ _ _ _ | forallE _ _ _ _ _ _ | letE _ _ _ _ _ _ _ _ _ _
      | natImm _ _ _ _ | natBig _ _ _ _ | strLit _ _ _ _ _ | proj _ _ _ _ _ _ _ _ =>
        exact ⟨rfl, by simp [Expr.numArgs]⟩
    | true =>
      simp only [↓reduceIte]
      have htEq : (ConIxArena.ofEnv ce 64 64).exprTag e = etagApp := hTagEq.trans ((beqU32_eq_true _ _).mp htB)
      have ha0Eq : (ConIxArena.ofEnv ce 64 64).exprArg0 e = ce.exprs.arg0At e := by
        unfold ConIxArena.exprArg0; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
      cases hE with
      | app _ _ ha0 _ hF _ =>
        have hF' : ExprDenotes (ConIxArena.ofEnv ce 64 64) (ce.exprs.arg0At e) _ :=
          (ha0Eq.symm.trans ha0) ▸ hF
        have hih := unwindEnvAppLoop_spec fuel (ce.exprs.arg0At e) (acc + 1) hF'
        rcases hres : unwindEnvAppLoop ce.exprs fuel (ce.exprs.arg0At e) (acc + 1) with ⟨hd, n⟩
        simp only [hres] at hih ⊢
        obtain ⟨H, hH, hle, hfin⟩ := hih
        exact ⟨H, hH, by omega, fun hna => let ⟨hfn, hna'⟩ := hfin hna
          ⟨hfn, by simp only [Expr.numArgs]; omega⟩⟩
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _
      | natImm _ ht _ _ | natBig _ ht _ _ | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
        rw [htEq] at ht; exact absurd ht (by decide)

theorem isTypeSortPropEnv_spec {ce : ConIxEnv} {e : ExprId} {E : Expr .anon}
    (hE : ExprDenotes (ConIxArena.ofEnv ce 64 64) e E)
    (h : isTypeSortPropEnv ce e = true) :
    (∃ d b m, E = .forallE d b m ∧ m.pw = .ifAllZero []) ∨
    (∃ (hcid : ConstId) (us : List Level),
      E.getAppFn = .const (ce.keyOfCid hcid) us ∧
      hcid.toNat < ce.consts.size ∧
      (cmetaPropFlags (ce.consts.meta0At hcid) &&& pflagTypeAlwaysZero) ≠ (0 : UInt32) ∧
      cmetaTypeArity (ce.consts.meta0At hcid) ≠ (0xFFFF : UInt32) ∧
      E.numArgs = (cmetaTypeArity (ce.consts.meta0At hcid)).toNat ∧
      us.length = (cmetaNumLvls (ce.consts.meta0At hcid)).toNat) := by
  have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff 64 64 e).mp hE.real
  have hInfEq : (ConIxArena.ofEnv ce 64 64).exprInfo e = ce.exprs.infoAt e := by
    unfold ConIxArena.exprInfo; simp only [hns, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
  unfold isTypeSortPropEnv at h
  dsimp only at h
  cases hfe : (infoTag (ce.exprs.infoAt e) == etagForallE) with
  | true =>
    simp only [hfe, ↓reduceIte] at h
    have htEq : (ConIxArena.ofEnv ce 64 64).exprTag e = etagForallE := by
      unfold ConIxArena.exprTag; rw [hInfEq]; exact (beqU32_eq_true _ _).mp hfe
    have hpwEq : (ConIxArena.ofEnv ce 64 64).exprPwCode e = pwCodeAlways := by
      unfold ConIxArena.exprPwCode; rw [hInfEq]; exact (beqU32_eq_true _ _).mp h
    cases hE with
    | forallE _ _ _ _ _ _ =>
      left; exact ⟨_, _, _, rfl, by rw [hpwEq]; simp [decodePwCode8, pwCodeAlways, pwCodeNever]⟩
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _
    | natImm _ ht _ _ | natBig _ ht _ _ | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htEq] at ht; exact absurd ht (by decide)
  | false =>
    simp only [hfe, Bool.false_eq_true, ↓reduceIte] at h
    cases hso : (infoTag (ce.exprs.infoAt e) == etagSort) with
    | true => simp [hso] at h
    | false =>
      simp only [hso, Bool.false_eq_true, ↓reduceIte] at h
      have huw := unwindEnvAppLoop_spec 256 e 0 hE
      rcases huwEq : unwindEnvAppLoop ce.exprs 256 e 0 with ⟨head, nArgs⟩
      simp only [huwEq] at huw h
      obtain ⟨H, hH, _, hfin⟩ := huw
      cases hct : isConstTag (infoTag (ce.exprs.infoAt head)) with
      | false => simp [hct] at h
      | true =>
        simp only [hct, ↓reduceIte] at h
        have hNotApp : infoTag (ce.exprs.infoAt head) ≠ etagApp := fun ha => by
          rw [ha] at hct
          have hf : isConstTag etagApp = false := by decide
          rw [hf] at hct; exact Bool.noConfusion hct
        obtain ⟨hFnEq, hNaEq⟩ := hfin hNotApp
        simp only [Nat.sub_zero] at hNaEq
        cases hltB : Nat.blt (ce.exprs.arg0At head).toNat ce.consts.size with
        | false => simp [hltB] at h
        | true =>
          simp only [hltB, ↓reduceIte, Bool.and_eq_true] at h
          have hltC : (ce.exprs.arg0At head).toNat < ce.consts.size :=
            Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hltB)
          have hpfNe : (cmetaPropFlags (ce.consts.meta0At (ce.exprs.arg0At head)) &&& pflagTypeAlwaysZero) ≠ 0 := by
            intro hz
            have hf : ((0 : UInt32) != (0 : UInt32)) = false := by decide
            have h1 := h.1.1.1; rw [hz, hf] at h1; exact Bool.noConfusion h1
          have harNe : cmetaTypeArity (ce.consts.meta0At (ce.exprs.arg0At head)) ≠ 0xFFFF := by
            intro heq
            have hf : ((0xFFFF : UInt32) != (0xFFFF : UInt32)) = false := by decide
            have h1 := h.1.1.2; rw [heq, hf] at h1; exact Bool.noConfusion h1
          have hna : nArgs = (cmetaTypeArity (ce.consts.meta0At (ce.exprs.arg0At head))).toNat :=
            Nat.eq_of_beq_eq_true h.1.2
          have hnl : envConstLvlCount ce.exprs head = (cmetaNumLvls (ce.consts.meta0At (ce.exprs.arg0At head))).toNat :=
            Nat.eq_of_beq_eq_true h.2
          have ⟨hnsH, _, _⟩ := (ofEnv_realExpr_iff 64 64 head).mp hH.real
          have hInfH : (ConIxArena.ofEnv ce 64 64).exprInfo head = ce.exprs.infoAt head := by
            unfold ConIxArena.exprInfo; simp only [hnsH, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
          have hA0H : (ConIxArena.ofEnv ce 64 64).exprArg0 head = ce.exprs.arg0At head := by
            unfold ConIxArena.exprArg0; simp only [hnsH, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
          have hA1H : (ConIxArena.ofEnv ce 64 64).exprArg1 head = ce.exprs.arg1At head := by
            unfold ConIxArena.exprArg1; simp only [hnsH, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
          have hTagH : (ConIxArena.ofEnv ce 64 64).exprTag head = infoTag (ce.exprs.infoAt head) := by
            unfold ConIxArena.exprTag; rw [hInfH]
          right
          cases hH with
          | const0 _ ht ha0 =>
            rw [hA0H] at ha0; subst ha0
            have hcnt0 : envConstLvlCount ce.exprs head = 0 := by
              unfold envConstLvlCount; rw [← hTagH, ht]
              simp only [show (etagConst0 == etagConst0) = true by decide, ↓reduceIte]
            refine ⟨ce.exprs.arg0At head, [], ?_, hltC, hpfNe, harNe, hNaEq.symm.trans hna, by simp [← hcnt0, hnl]⟩
            rw [← hFnEq, env_ofEnv]
          | const1 _ ht ha0 _ _ =>
            rename_i _ L _ _ _
            rw [hA0H] at ha0; subst ha0
            have hcnt1 : envConstLvlCount ce.exprs head = 1 := by
              unfold envConstLvlCount; rw [← hTagH, ht]
              simp only [show (etagConst1 == etagConst0) = false by decide,
                show (etagConst1 == etagConst1) = true by decide, Bool.false_eq_true, ↓reduceIte]
            refine ⟨ce.exprs.arg0At head, [L], ?_, hltC, hpfNe, harNe, hNaEq.symm.trans hna, by simp [← hcnt1, hnl]⟩
            rw [← hFnEq, env_ofEnv]
          | const _ ht ha0 ha1 _ hlen _ =>
            rw [hA0H] at ha0; rw [hA1H] at ha1; subst ha0; subst ha1
            have hcntM : envConstLvlCount ce.exprs head = lvlSliceLen (ce.exprs.arg1At head) := by
              unfold envConstLvlCount; rw [← hTagH, ht]
              simp only [show (etagConst == etagConst0) = false by decide,
                show (etagConst == etagConst1) = false by decide,
                show (etagConst == etagConst) = true by decide, Bool.false_eq_true, ↓reduceIte]
            refine ⟨ce.exprs.arg0At head, _, ?_, hltC, hpfNe, harNe, hNaEq.symm.trans hna, by rw [hlen, ← hcntM, hnl]⟩
            rw [← hFnEq, env_ofEnv]
          | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
          | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
          | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
            rw [hTagH] at ht; rw [ht] at hct; exact absurd hct (by decide)

theorem computePropFlagsForConst_spec {ce : ConIxEnv} (hce : EnvSoAInv ce) (kind : UInt32)
    {typeId : ExprId} {Ty : Expr .anon} (resSort : LevelId)
    (hty : ExprDenotes (ConIxArena.ofEnv ce 64 64) typeId Ty) :
    let (pf, tar) := computePropFlagsForConst ce kind typeId resSort
    pf.toNat < 16 ∧ tar.toNat < 65536 ∧
    ((pf &&& pflagAlwaysProp) ≠ 0 → isTypeSortPropEnv ce typeId = true) ∧
    ((pf &&& pflagTypeAlwaysZero) ≠ 0 → tar ≠ 0xFFFF →
      ∃ L : Level, Ty.peelNeverPis tar.toNat = some (.sort L) ∧ ∀ φ, Level.eval φ L = 0) := by
  unfold computePropFlagsForConst
  cases hk0 : (kind == ckindEmpty) with
  | true =>
    simp only [↓reduceIte]
    exact ⟨by decide, by decide, fun h => absurd rfl h, fun h _ => absurd rfl h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hts : isTypeSortPropEnv ce typeId with
    | true =>
      rw [ite_true_eb]
      exact ⟨by decide, by decide, fun _ => rfl, fun h _ => absurd rfl h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpl := peelEnvNeverPisLoop_spec 256 typeId 0 hty
      rcases hplEq : peelEnvNeverPisLoop ce.exprs 256 typeId 0 with ⟨body, numPis⟩
      simp only [hplEq] at hpl ⊢
      obtain ⟨B, hB, _, hpeel⟩ := hpl
      simp only [Nat.sub_zero] at hpeel
      cases hso : (infoTag (ce.exprs.infoAt body) == etagSort) with
      | true =>
        simp only [↓reduceIte]
        have ⟨hnsB, _, _⟩ := (ofEnv_realExpr_iff 64 64 body).mp hB.real
        have hTagB : (ConIxArena.ofEnv ce 64 64).exprTag body = etagSort := by
          unfold ConIxArena.exprTag ConIxArena.exprInfo
          simp only [hnsB, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
          exact (beqU32_eq_true _ _).mp hso
        have hA0B : (ConIxArena.ofEnv ce 64 64).exprArg0 body = ce.exprs.arg0At body := by
          unfold ConIxArena.exprArg0; simp only [hnsB, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]
        have ⟨L, hBeq, hLu⟩ : ∃ L, B = .sort L ∧ LvlDenotes (ConIxArena.ofEnv ce 64 64) (ce.exprs.arg0At body) L := by
          cases hB with
          | sort _ _ ha0 hu => exact ⟨_, rfl, (hA0B.symm.trans ha0) ▸ hu⟩
          | bvar _ ht _ | fvar _ ht _ _ _ | const0 _ ht _ | const1 _ ht _ _ _ | const _ ht _ _ _ _ _
          | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _
          | natImm _ ht _ _ | natBig _ ht _ _ | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
            rw [hTagB] at ht; exact absurd ht (by decide)
        subst hBeq
        have harLt : (if Nat.blt numPis 65535 then UInt32.ofNat numPis else (0xFFFF : UInt32)).toNat < 65536 := by
          cases hb : Nat.blt numPis 65535 with
          | true =>
            have hlt : numPis < 65535 := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
            have hto : (UInt32.ofNat numPis).toNat = numPis := u32_ofNat_toNat (by omega)
            rw [ite_true_eb, hto]; omega
          | false => rw [ite_false_eb]; decide
        cases haz : ce.levels.isAlwaysZeroAt (ce.exprs.arg0At body).toNat with
        | true =>
          rw [ite_true_eb]; dsimp only
          refine ⟨by decide, harLt, fun h => absurd rfl h, fun _ harNe => ?_⟩
          cases hb : Nat.blt numPis 65535 with
          | false => rw [hb, ite_false_eb] at harNe; exact absurd rfl harNe
          | true =>
            have hlt : numPis < 65535 := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb)
            have hto : (UInt32.ofNat numPis).toNat = numPis := u32_ofNat_toNat (by omega)
            rw [ite_true_eb, hto]
            have ⟨hnsU, _⟩ := (ofEnv_liveLvl_iff 64 64 _).mp hLu.live
            refine ⟨L, hpeel, (hce.lvlFlags hLu).1 ?_⟩
            unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlFlags ConIxArena.lvlInfo
            simp only [hnsU, Bool.false_eq_true, ↓reduceIte, env_ofEnv, u32_or_zero]; exact haz
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hnz : ce.levels.isNeverZeroAt (ce.exprs.arg0At body).toNat with
          | true =>
            simp only [↓reduceIte]
            exact ⟨by decide, harLt, fun h => absurd rfl h, fun h _ => absurd rfl h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨by decide, harLt, fun h => absurd rfl h, fun h _ => absurd rfl h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hki : (kind == ckindInd) with
        | true =>
          simp only [↓reduceIte]
          cases ce.levels.isNeverZeroAt resSort.toNat with
          | true =>
            simp only [↓reduceIte]
            exact ⟨by decide, by decide, fun h => absurd rfl h, fun h _ => absurd rfl h⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases ce.levels.isAlwaysZeroAt resSort.toNat with
            | true =>
              simp only [↓reduceIte]
              exact ⟨by decide, by decide, fun h => absurd rfl h, fun _ hne => absurd rfl hne⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨by decide, by decide, fun h => absurd rfl h, fun h _ => absurd rfl h⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases unwindEnvAppLoop ce.exprs 256 body 0 with ⟨head, nArgs⟩
          dsimp only
          split
          · split
            · split
              · split
                · exact ⟨by decide, by decide, fun h => absurd rfl h, fun h _ => absurd rfl h⟩
                · exact ⟨by decide, by decide, fun h => absurd rfl h, fun h _ => absurd rfl h⟩
              · exact ⟨by decide, by decide, fun h => absurd rfl h, fun h _ => absurd rfl h⟩
            · exact ⟨by decide, by decide, fun h => absurd rfl h, fun h _ => absurd rfl h⟩
          · exact ⟨by decide, by decide, fun h => absurd rfl h, fun h _ => absurd rfl h⟩

/-! ### Level-Instantiation Reflection Helpers for `EnvSim.{typeSortPropConst, proofFastConst}` -/

private theorem substFn_replicate_zero (ps : List LevelParam) (n : Nat) :
    ∀ p : LevelParam, Level.substFn (fun _ => 0) ps (List.replicate n .zero) p = 0 := by
  have hgo : ∀ (qs : List LevelParam) (vs : List Level) (p : LevelParam), (∀ v ∈ vs, v = .zero) →
      Level.substFn (fun _ => 0) qs vs p = 0 := by
    intro qs; induction qs with
    | nil => intro _ _ _; rfl
    | cons q qs' ih =>
      intro vs p hvs; cases vs with
      | nil => rfl
      | cons v vs' =>
        simp only [Level.substFn]
        by_cases hqp : q = p
        · simp [hqp, hvs v (List.mem_cons_self ..), Level.eval]
        · simp [hqp]; exact ih vs' p (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
  intro p; exact hgo ps (List.replicate n .zero) p (fun v hv => List.eq_of_mem_replicate hv)

private theorem substPW_replicate_zero_isNever (ps : List LevelParam) (n : Nat) (pw : PropWhen) :
    (Level.substPW ps (List.replicate n .zero) pw).isNever = true → pw.isNever = true := by
  intro h
  have hnev := PropWhen.isNever_iff.mp h
  cases pw with
  | never => exact PropWhen.isNever_never
  | ifAllZero qs =>
    exfalso
    have h1 := congrArg (PropWhen.holds (fun _ => 0)) hnev
    rw [Level.holds_substPW, PropWhen.holds_ifAllZero, PropWhen.holds_never] at h1
    have htrue : (qs.all fun q => Level.substFn (fun _ => 0) ps (List.replicate n .zero) q == 0) = true := by
      rw [List.all_eq_true]; intro q _; rw [substFn_replicate_zero]; rfl
    rw [htrue] at h1; exact Bool.noConfusion h1

private theorem substFn_replicate_one (ps : List LevelParam) (n : Nat) :
    ∀ p : LevelParam, Level.substFn (fun _ => 1) ps (List.replicate n (.succ .zero)) p = 1 := by
  have hgo : ∀ (qs : List LevelParam) (vs : List Level) (p : LevelParam), (∀ v ∈ vs, v = .succ .zero) →
      Level.substFn (fun _ => 1) qs vs p = 1 := by
    intro qs; induction qs with
    | nil => intro _ _ _; rfl
    | cons q qs' ih =>
      intro vs p hvs; cases vs with
      | nil => rfl
      | cons v vs' =>
        simp only [Level.substFn]
        by_cases hqp : q = p
        · simp [hqp, hvs v (List.mem_cons_self ..), Level.eval]
        · simp [hqp]; exact ih vs' p (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
  intro p; exact hgo ps (List.replicate n (.succ .zero)) p (fun v hv => List.eq_of_mem_replicate hv)

private theorem substPW_replicate_one_alwaysProp (ps : List LevelParam) (n : Nat) (pw : PropWhen) :
    Level.substPW ps (List.replicate n (.succ .zero)) pw = .ifAllZero [] → pw = .ifAllZero [] := by
  intro h
  cases pw with
  | never =>
    have h1 := congrArg (PropWhen.holds (fun _ => 1)) h
    rw [Level.holds_substPW, PropWhen.holds_never, PropWhen.holds_ifAllZero] at h1
    exact Bool.noConfusion h1
  | ifAllZero qs =>
    cases qs with
    | nil => rfl
    | cons q qs' =>
      exfalso
      have h1 := congrArg (PropWhen.holds (fun _ => 1)) h
      rw [Level.holds_substPW, PropWhen.holds_ifAllZero, PropWhen.holds_ifAllZero] at h1
      simp only [List.all_cons, List.all_nil, substFn_replicate_one] at h1
      exact Bool.noConfusion h1

private theorem peelNeverPis_inst_forward (ps : List LevelParam) (us : List Level) :
    ∀ (k : Nat) (E B : Expr .anon),
      E.peelNeverPis k = some B →
      (E.instantiateLevelParams ps us).peelNeverPis k = some (B.instantiateLevelParams ps us)
  | 0, E, B, h => by simp only [Expr.peelNeverPis, Option.some.injEq] at h ⊢; rw [h]
  | k + 1, .forallE d b m, B, h => by
    simp only [Expr.peelNeverPis] at h
    cases hn : m.pw.isNever with
    | false => simp [hn] at h
    | true =>
      simp only [hn, ↓reduceIte] at h
      simp only [Expr.instantiateLevelParams, Expr.peelNeverPis]
      have hpw : m.pw = .never := PropWhen.isNever_iff.mp hn
      have hsub : (Level.substPW ps us m.pw).isNever = true := by
        rw [PropWhen.isNever_iff, PropWhen.eq_iff_holds]; intro φ
        rw [Level.holds_substPW, hpw, PropWhen.holds_never, PropWhen.holds_never]
      simp only [hsub, ↓reduceIte]
      exact peelNeverPis_inst_forward ps us k b B h
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h | _ + 1, .const _ _, _, h
  | _ + 1, .lit _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _ _, _, h
  | _ + 1, .letE _ _ _ _, _, h | _ + 1, .proj _ _ _, _, h => by simp [Expr.peelNeverPis] at h

private theorem peelNeverPis_reflect_replicate_zero (ps : List LevelParam) (n : Nat) :
    ∀ (k : Nat) (E : Expr .anon) (u' : Level),
      (E.instantiateLevelParams ps (List.replicate n .zero)).peelNeverPis k = some (.sort u') →
      ∃ u : Level, E.peelNeverPis k = some (.sort u)
  | 0, .sort u, _, _ => ⟨u, rfl⟩
  | 0, .bvar _, _, h | 0, .fvar _ _, _, h | 0, .const _ _, _, h | 0, .lit _, _, h
  | 0, .app _ _, _, h | 0, .lam _ _ _, _, h | 0, .forallE _ _ _, _, h
  | 0, .letE _ _ _ _, _, h | 0, .proj _ _ _, _, h => by
    simp [Expr.instantiateLevelParams, Expr.peelNeverPis] at h
  | k + 1, .forallE d b m, u', h => by
    simp only [Expr.instantiateLevelParams, Expr.peelNeverPis] at h ⊢
    cases hsn : (Level.substPW ps (List.replicate n .zero) m.pw).isNever with
    | false => simp [hsn] at h
    | true =>
      simp only [hsn, ↓reduceIte] at h
      have hn : m.pw.isNever = true := substPW_replicate_zero_isNever ps n m.pw hsn
      simp only [hn, ↓reduceIte]
      exact peelNeverPis_reflect_replicate_zero ps n k b u' h
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h | _ + 1, .const _ _, _, h
  | _ + 1, .lit _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _ _, _, h
  | _ + 1, .letE _ _ _ _, _, h | _ + 1, .proj _ _ _, _, h => by
    simp [Expr.instantiateLevelParams, Expr.peelNeverPis] at h

theorem peelNeverPis_sort_zero_reflect {TyRaw cvTy : Expr .anon} {ps : List LevelParam}
    {k : Nat} {Lraw : Level}
    (hInst : ∀ us : List Level, us.length = ps.length →
      TyRaw.instantiateLevelParams (List.range us.length) us = cvTy.instantiateLevelParams ps us)
    (hPeel : TyRaw.peelNeverPis k = some (.sort Lraw))
    (hZero : ∀ φ, Level.eval φ Lraw = 0) :
    ∃ Lcv : Level, cvTy.peelNeverPis k = some (.sort Lcv) ∧
      ∀ us : List Level, us.length = ps.length →
        Level.substPW ps us (Level.zeronessOf Lcv) = .ifAllZero [] := by
  have hzInst := hInst (List.replicate ps.length .zero) (List.length_replicate)
  have h1 := peelNeverPis_inst_forward (List.range ps.length) (List.replicate ps.length .zero) k TyRaw (.sort Lraw) hPeel
  rw [List.length_replicate] at hzInst
  rw [hzInst] at h1
  obtain ⟨Lcv, hcv⟩ := peelNeverPis_reflect_replicate_zero ps ps.length k cvTy _ h1
  refine ⟨Lcv, hcv, fun us hus => ?_⟩
  have hA := peelNeverPis_inst_forward (List.range us.length) us k TyRaw (.sort Lraw) hPeel
  have hB := peelNeverPis_inst_forward ps us k cvTy (.sort Lcv) hcv
  rw [hInst us hus] at hA
  have hEqSort : Expr.sort (Level.subst (List.range us.length) us Lraw) =
      Expr.sort (Level.subst ps us Lcv) := Option.some.inj (hA.symm.trans hB)
  have hEqLvl : Level.subst ps us Lcv = Level.subst (List.range us.length) us Lraw :=
    (Expr.sort.inj hEqSort).symm
  rw [PropWhen.eq_iff_holds]; intro φ
  rw [Level.holds_substPW, PropWhen.zeronessOf_sound, ← Level.eval_subst, hEqLvl, Level.eval_subst, hZero,
      PropWhen.holds_ifAllZero]
  rfl

theorem forallE_alwaysProp_reflect {TyRaw cvTy : Expr .anon} {ps : List LevelParam}
    {d b : Expr .anon} {m : BinderMeta}
    (hInst : ∀ us : List Level, us.length = ps.length →
      TyRaw.instantiateLevelParams (List.range us.length) us = cvTy.instantiateLevelParams ps us)
    (hEq : TyRaw = .forallE d b m) (hpw : m.pw = .ifAllZero []) :
    ∃ d' b' m', cvTy = .forallE d' b' m' ∧ m'.pw = .ifAllZero [] := by
  have h1 := hInst (List.replicate ps.length (.succ .zero)) List.length_replicate
  rw [hEq, List.length_replicate] at h1
  cases cvTy with
  | forallE d' b' m' =>
    simp only [Expr.instantiateLevelParams, Expr.forallE.injEq, BinderMeta.mk.injEq] at h1
    have hpwSub : Level.substPW ps (List.replicate ps.length (.succ .zero)) m'.pw = .ifAllZero [] := by
      rw [← h1.2.2.1, hpw, PropWhen.eq_iff_holds]; intro φ
      rw [Level.holds_substPW, PropWhen.holds_ifAllZero, PropWhen.holds_ifAllZero]; rfl
    exact ⟨d', b', m', rfl, substPW_replicate_one_alwaysProp ps ps.length m'.pw hpwSub⟩
  | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ | app _ _ | lam _ _ _ | letE _ _ _ _ | proj _ _ _ =>
    simp [Expr.instantiateLevelParams] at h1

theorem getAppFn_const_reflect {TyRaw cvTy : Expr .anon} {ps : List LevelParam}
    {k : Key .anon} {us0 : List Level} {ar : Nat}
    (hInst : ∀ us : List Level, us.length = ps.length →
      TyRaw.instantiateLevelParams (List.range us.length) us = cvTy.instantiateLevelParams ps us)
    (hFn : TyRaw.getAppFn = .const k us0) (hNa : TyRaw.numArgs = ar) :
    ∃ us' : List Level, cvTy.getAppFn = .const k us' ∧ cvTy.numArgs = ar ∧ us'.length = us0.length := by
  have h0 := hInst (List.replicate ps.length .zero) List.length_replicate
  have hAppFnInst : ∀ (qs : List LevelParam) (vs : List Level) (e : Expr .anon),
      (e.instantiateLevelParams qs vs).getAppFn = e.getAppFn.instantiateLevelParams qs vs ∧
      (e.instantiateLevelParams qs vs).numArgs = e.numArgs := by
    intro qs vs e; induction e with
    | app f _ ihf _ =>
      simp only [Expr.instantiateLevelParams, Expr.getAppFn, Expr.numArgs, ihf.1, ihf.2, and_self]
    | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | proj _ _ _ => exact ⟨rfl, rfl⟩
  have hL := hAppFnInst (List.range (List.replicate ps.length Level.zero).length) (List.replicate ps.length Level.zero) TyRaw
  have hR := hAppFnInst ps (List.replicate ps.length Level.zero) cvTy
  have hFnEq : TyRaw.getAppFn.instantiateLevelParams (List.range (List.replicate ps.length Level.zero).length)
      (List.replicate ps.length Level.zero) = cvTy.getAppFn.instantiateLevelParams ps (List.replicate ps.length Level.zero) := by
    rw [← hL.1, ← hR.1, h0]
  have hNaEq : cvTy.numArgs = ar := by rw [← hR.2, ← h0, hL.2, hNa]
  rw [hFn] at hFnEq
  cases hcv : cvTy.getAppFn with
  | const k' us' =>
    rw [hcv] at hFnEq
    simp only [Expr.instantiateLevelParams, Expr.const.injEq] at hFnEq
    obtain ⟨hk', hus'⟩ := hFnEq
    subst hk'
    have hlen := congrArg List.length hus'
    simp only [List.length_map] at hlen
    exact ⟨us', rfl, hNaEq, hlen.symm⟩
  | bvar _ | fvar _ _ | sort _ | lit _ | app _ _ | lam _ _ _ | forallE _ _ _
  | letE _ _ _ _ | proj _ _ _ =>
    rw [hcv] at hFnEq; simp [Expr.instantiateLevelParams] at hFnEq

/-! ### High-Level `installConstWithMasks` Spec -/

theorem installConstWithMasks_spec (ce : ConIxEnv) (cid : ConstId) (key : Key .anon)
    (kind hintKind : UInt32) (canUnfold : Bool) (numLvls : UInt32)
    (typeId valId aux0 aux1 declLimit maxDepKey capsSnap resSort : UInt32)
    (hce : EnvSoAInv ce) (hclean : ConIxEnvKeysClean ce) (hem0 : ConIxEnvEmptyMetaZero ce)
    (hkNonEmpty : ¬ isConIxEmptyKey key)
    (hSlotKeyOk : isConIxEmptyKey (ce.keyOfCid cid) ∨ ce.keyOfCid cid = key)
    (hRoleOk : ∀ r, cidToRole? cid = some r → key = .role r)
    (hSlotEmpty : cmetaKind (ce.consts.meta0At cid) = ckindEmpty)
    (hKindLt : kind.toNat < 8) (hKindNe0 : kind ≠ ckindEmpty) (hNumLvlsLt : numLvls.toNat < 64)
    {Ty : Expr .anon} (hty : ExprDenotes (ConIxArena.ofEnv ce 64 64) typeId Ty) :
    let ce' := installConstWithMasks ce cid key kind hintKind canUnfold numLvls
      typeId valId aux0 aux1 declLimit maxDepKey capsSnap resSort
    let (pf, tar) := computePropFlagsForConst ce kind typeId resSort
    ce'.levels = ce.levels ∧ ce'.exprs = ce.exprs ∧ ce'.recRules = ce.recRules ∧
    ce'.projTbls = ce.projTbls ∧ ce'.tasks = ce.tasks ∧ ce'.failed = ce.failed ∧
    ce.consts.size ≤ ce'.consts.size ∧ cid.toNat < ce'.consts.size ∧
    ce'.keyOfCid cid = key ∧
    (∀ c : ConstId, c ≠ cid → ce'.keyOfCid c = ce.keyOfCid c) ∧
    cmetaKind (ce'.consts.meta0At cid) = kind ∧
    cmetaCanUnfold (ce'.consts.meta0At cid) = (kind == ckindDefn && canUnfold) ∧
    cmetaPropFlags (ce'.consts.meta0At cid) = pf ∧
    cmetaNumLvls (ce'.consts.meta0At cid) = numLvls ∧
    cmetaTypeArity (ce'.consts.meta0At cid) = tar ∧
    ce'.consts.typeIdAt cid = typeId ∧
    ce'.consts.valAt cid = (if (kind == ckindDefn && canUnfold) then valId else nullHandle) ∧
    ce'.consts.aux0At cid = aux0 ∧
    ce'.consts.aux1At cid = aux1 ∧
    ce'.consts.declLimitAt cid = declLimit ∧
    ce'.consts.capsSnapAt cid = capsSnap ∧
    (∀ c : ConstId, c ≠ cid → c.toNat < ce.consts.size →
      ce'.consts.meta0At c = ce.consts.meta0At c ∧ ce'.consts.typeIdAt c = ce.consts.typeIdAt c ∧
      ce'.consts.valAt c = ce.consts.valAt c ∧ ce'.consts.aux0At c = ce.consts.aux0At c ∧
      ce'.consts.aux1At c = ce.consts.aux1At c ∧ ce'.consts.declLimitAt c = ce.consts.declLimitAt c ∧
      ce'.consts.capsSnapAt c = ce.consts.capsSnapAt c) ∧
    (∀ c : ConstId, c ≠ cid → ce.consts.size ≤ c.toNat → ce'.consts.meta0At c = 0) ∧
    ConIxEnvExt ce ce' ∧ ConIxEnvKeysClean ce' ∧ ConIxEnvEmptyMetaZero ce' ∧ EnvSoAInv ce' := by
  have hpfSpec := computePropFlagsForConst_spec hce kind resSort hty
  unfold installConstWithMasks
  rcases hpfEq : computePropFlagsForConst ce kind typeId resSort with ⟨pf, tar⟩
  rw [hpfEq] at hpfSpec; dsimp only at hpfSpec ⊢
  obtain ⟨hpfLt, htarLt, _, _⟩ := hpfSpec
  rcases hnpEq : computeNonProofMask ce typeId with ⟨npLo, npHi⟩
  let m0 := packConstMeta0 kind hintKind canUnfold pf numLvls tar
  have hdec := packConstMeta0_decode kind hintKind canUnfold pf numLvls tar
  dsimp only at hdec
  have hKindMask : (kind &&& (0x07 : UInt32)) = kind := u32_eq_of_toNat_eq (by
    rw [UInt32.toNat_and, show (0x07 : UInt32).toNat = 2 ^ 3 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hKindLt])
  have hPfMask : (pf &&& (0x0F : UInt32)) = pf := u32_eq_of_toNat_eq (by
    rw [UInt32.toNat_and, show (0x0F : UInt32).toNat = 2 ^ 4 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hpfLt])
  have hNlMask : (numLvls &&& (0x3F : UInt32)) = numLvls := u32_eq_of_toNat_eq (by
    rw [UInt32.toNat_and, show (0x3F : UInt32).toNat = 2 ^ 6 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hNumLvlsLt])
  have hTarMask : (tar &&& (0xFFFF : UInt32)) = tar := u32_eq_of_toNat_eq (by
    rw [UInt32.toNat_and, show (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt htarLt])
  have hmKind : cmetaKind m0 = kind := hdec.1.trans hKindMask
  have hmUnf : cmetaCanUnfold m0 = canUnfold := hdec.2.1
  have hmPf : cmetaPropFlags m0 = pf := hdec.2.2.1.trans hPfMask
  have hmNl : cmetaNumLvls m0 = numLvls := hdec.2.2.2.1.trans hNlMask
  have hmTar : cmetaTypeArity m0 = tar := hdec.2.2.2.2.trans hTarMask
  have hsk := ConIxEnv.setConstKey_spec ce cid key hce hclean hem0 hkNonEmpty hSlotKeyOk hRoleOk
  dsimp only at hsk
  rcases hskEq : ce.setConstKey cid key with ⟨lv1, ex1, cs1, rr1, pt1, tk1, ks1, fl1⟩
  rw [hskEq] at hsk; dsimp only at hsk ⊢
  obtain ⟨hlv1, hex1, hcs1, hrr1, hpt1, htk1, hfl1, hkeyCid1, hkeyOth1, hext1, hclean1, hem01, hce1⟩ := hsk
  have hse := ConstSoA.setEntry_spec cs1 cid m0 typeId valId aux0 aux1 declLimit npLo npHi maxDepKey capsSnap
    hce1.wf.2.2.2.2.2.2.2
  dsimp only at hse
  let cs' := cs1.setEntry cid m0 typeId valId aux0 aux1 declLimit npLo npHi maxDepKey capsSnap
  let ce' : ConIxEnv := ⟨lv1, ex1, cs', rr1, pt1, tk1, ks1, fl1⟩
  have hMeta0Cid : ce'.consts.meta0At cid = if (kind == ckindDefn && canUnfold) then m0 else m0 &&& 0xFFFFFFDF := by
    change cs'.meta0At cid = _
    rw [hse.2.2.2.1, hmKind, hmUnf]; rfl
  have hClr := cmeta_clearCanUnfold m0
  dsimp only at hClr
  have hKindCid : cmetaKind (ce'.consts.meta0At cid) = kind := by
    rw [hMeta0Cid]; cases (kind == ckindDefn && canUnfold) <;> simp [hClr.1, hmKind]
  have hUnfCid : cmetaCanUnfold (ce'.consts.meta0At cid) = (kind == ckindDefn && canUnfold) := by
    rw [hMeta0Cid]
    cases hkd : (kind == ckindDefn) with
    | false => simp [hClr.2.1]
    | true => cases canUnfold with
      | true => simp [hmUnf]
      | false => simp [hClr.2.1]
  have hPfCid : cmetaPropFlags (ce'.consts.meta0At cid) = pf := by
    rw [hMeta0Cid]; cases (kind == ckindDefn && canUnfold) <;> simp [hClr.2.2.1, hmPf]
  have hNlCid : cmetaNumLvls (ce'.consts.meta0At cid) = numLvls := by
    rw [hMeta0Cid]; cases (kind == ckindDefn && canUnfold) <;> simp [hClr.2.2.2.1, hmNl]
  have hTarCid : cmetaTypeArity (ce'.consts.meta0At cid) = tar := by
    rw [hMeta0Cid]; cases (kind == ckindDefn && canUnfold) <;> simp [hClr.2.2.2.2, hmTar]
  have hValCid : ce'.consts.valAt cid = (if (kind == ckindDefn && canUnfold) then valId else nullHandle) := by
    change cs'.valAt cid = _; rw [hse.2.2.2.2.2.1, hmKind, hmUnf]; rfl
  have hkeySame : ∀ c, ce'.keyOfCid c = (ConIxEnv.mk lv1 ex1 cs1 rr1 pt1 tk1 ks1 fl1).keyOfCid c := fun _ => rfl
  have hext12 : ConIxEnvExt ⟨lv1, ex1, cs1, rr1, pt1, tk1, ks1, fl1⟩ ce' :=
    { ConIxEnvExt.refl _ with
      constsLe := hse.2.1
      constsAgree := fun c hlt hne => by
        by_cases hcc : c = cid
        · subst c; rw [hcs1] at hne; exact absurd hSlotEmpty hne
        · have ha := hse.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c hcc hlt
          exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1⟩ }
  have hclean' : ConIxEnvKeysClean ce' := by
    refine ⟨fun c hem => hclean1.emptyIdx c hem, fun c r hr => hclean1.roles c r hr,
            fun c r hr => hclean1.rolesInBounds c r hr, fun c hlt hne => ?_⟩
    by_cases hcc : c = cid
    · subst c; rw [hkeySame, hkeyCid1]; exact hkNonEmpty
    · by_cases hlt1 : c.toNat < cs1.size
      · have ha := hse.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c hcc hlt1
        rw [ha.1] at hne
        exact hclean1.instNonEmpty c hlt1 hne
      · have hz := hse.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c hcc (by omega)
        change cmetaKind (cs'.meta0At c) ≠ ckindEmpty at hne
        rw [hz] at hne; exact absurd rfl hne
  have hem0' : ConIxEnvEmptyMetaZero ce' := by
    unfold ConIxEnvEmptyMetaZero
    intro c hk
    by_cases hcc : c = cid
    · subst c; rw [hKindCid] at hk; exact absurd hk hKindNe0
    · by_cases hlt1 : c.toNat < cs1.size
      · have ha := hse.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c hcc hlt1
        change cs'.meta0At c = 0
        rw [ha.1] at hk ⊢; exact hem01 c hk
      · exact hse.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c hcc (by omega)
  have hce' : EnvSoAInv ce' :=
    envSoAInv_of_same_lvls_exprs hce1 hext12 hclean1 hem01 rfl rfl hse.1
  exact ⟨hlv1, hex1, hrr1, hpt1, htk1, hfl1, hcs1 ▸ hse.2.1, hse.2.2.1,
         hkeyCid1, hkeyOth1, hKindCid, hUnfCid, hPfCid, hNlCid, hTarCid,
         hse.2.2.2.2.1, hValCid, hse.2.2.2.2.2.2.1, hse.2.2.2.2.2.2.2.1,
         hse.2.2.2.2.2.2.2.2.1, hse.2.2.2.2.2.2.2.2.2.2.2.2.1,
         fun c hcc hlt0 => by
           have ha := hse.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c hcc (hcs1 ▸ hlt0)
           exact ⟨ha.1.trans (hcs1 ▸ rfl), ha.2.1.trans (hcs1 ▸ rfl), ha.2.2.1.trans (hcs1 ▸ rfl),
                  ha.2.2.2.1.trans (hcs1 ▸ rfl), ha.2.2.2.2.1.trans (hcs1 ▸ rfl),
                  ha.2.2.2.2.2.1.trans (hcs1 ▸ rfl), ha.2.2.2.2.2.2.2.2.2.trans (hcs1 ▸ rfl)⟩,
         fun c hcc hge0 => hse.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c hcc (hcs1 ▸ hge0),
         hext1.trans hext12, hclean', hem0', hce'⟩

end Ix.ConIx.Verify

module

public import IxCK.ConIx.Mask
public import IxCK.ConIx.Verify.EpochTable
public import IxCK.ConIx.Verify.BVarMask
public import IxCK.Kernel.PropRead
public import IxCK.Kernel.Verify.PropWhen
public import IxCK.Kernel.Rules.Derived

@[expose] public section

/-!
# Soundness of Per-Constant Non-Proof Argument Masks & Proof-Blanking (`IxCK.ConIx.Verify.NonProofMask`)

Machine-checked soundness proofs for Module 3 of `ConIx-KHM` (`Ix 0.6.0` "Bourbaki"):
1. Exact bitwise specification of `maskClearBit`, sticky bit-63 (`bvarOverflowBit32`)
   invariance across `computeNonProofMaskLoop`, `computeNonProofMask`, and `ConstSoA.setEntry`.
2. Formal machine-checked proof of the **Gratzer / `thm`-`opaque` body-leak fence**
   (`constSoA_setEntry_thm_opaque_fence`): `ConstSoA.setEntry` clears `canUnfold` and
   forces `valOrOff = nullHandle` for every non-`defn` or non-unfoldable constant.
3. Full `NonProofMaskSpec` (`installConstWithMasks_nonProofMaskSpec`) and `FillBlankSpec`
   (`blankProofArg_fillBlankSpec`) proofs for `blankHandle = 1` proof-blanking.
4. Direct soundness of proof-blanking (`blankProofArg_defEq`, `blankProofSpine_defEq`) and
   masked constant-spine comparison (`defEqConstSpineMasked_sound`), discharged **strictly**
   via `Ix.Kernel.Rules.DefEq.{refl, constSpine, proofFast, proofIrrel}`!
5. Syntactic `PropRead` agreement (`unwindArenaAppLoop_spec`, `isTypeSortPropArena_sound`,
   `isProofFastExpr_sound`): `ConIx`'s O(1) `isProofFastExpr` & `isTypeSortPropArena` imply
   `Ix.Kernel.isProofFast` & `Ix.Kernel.typeSortPW = some (.ifAllZero [])`!
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (Env Expr Key Level ConstantInfo ConstantVal PropWhen isProofFast proofPW
  headProofPW typeSortPW headTypePW residualPW)
open Ix.Kernel.Rules (Red Infer DefEq DefEqList)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## Sticky Bit-63 & `maskClearBit` Bitwise Specification -/

private theorem u32_ofNat_toNat' (n : Nat) : (UInt32.ofNat n).toNat = n % 2 ^ 32 :=
  BitVec.toNat_ofNat (w := 32) (x := n)

private theorem u32_shiftLeft_getLsbD' (x y : UInt32) {i : Nat} (hi : i < 32) :
    (x <<< y).toBitVec.getLsbD i =
      (decide (y.toNat % 32 ≤ i) && x.toBitVec.getLsbD (i - y.toNat % 32)) := by
  rw [BitVec.getLsbD, UInt32.toNat_toBitVec, UInt32.toNat_shiftLeft,
      Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft,
      BitVec.getLsbD, UInt32.toNat_toBitVec]

theorem or_bvarOverflowBit32_ne_zero (hi : UInt32) :
    ((hi ||| bvarOverflowBit32) &&& bvarOverflowBit32) ≠ (0 : UInt32) := by
  rw [bvarOverflowBit32_ne_zero]
  rw [UInt32.toBitVec_or, BitVec.getLsbD_or]
  have hbit : bvarOverflowBit32.toBitVec.getLsbD 31 = true := by decide
  rw [hbit, Bool.or_true]

theorem maskClearBit_bit63 (lo hi : UInt32) (k : Nat) :
    ((maskClearBit lo hi k).2 &&& bvarOverflowBit32) = (hi &&& bvarOverflowBit32) := by
  unfold maskClearBit
  by_cases h32 : k < 32
  · have hb : Nat.blt k 32 = true := (nat_blt_eq_true _ _).mpr h32
    simp only [hb, ↓reduceIte]
  · have hb : Nat.blt k 32 = false := by
      cases hb0 : Nat.blt k 32 with
      | false => rfl
      | true => exact absurd ((nat_blt_eq_true _ _).mp hb0) h32
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases h63 : k < 63
    · have hb2 : Nat.blt k 63 = true := (nat_blt_eq_true _ _).mpr h63
      simp only [hb2, ↓reduceIte]
      apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi32
      simp only [UInt32.toBitVec_and, UInt32.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor]
      by_cases h31 : i = 31
      · subst h31
        rw [u32_shiftLeft_getLsbD' _ _ (by omega : 31 < 32)]
        have hmod : (UInt32.ofNat (k - 32)).toNat % 32 = k - 32 := by
          rw [u32_ofNat_toNat', Nat.mod_eq_of_lt (by omega : k - 32 < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : k - 32 < 32)]
        rw [hmod]
        have h1 : (1 : UInt32).toBitVec.getLsbD (31 - (k - 32)) = false := by
          rw [BitVec.getLsbD, UInt32.toNat_toBitVec]
          change Nat.testBit 1 (31 - (k - 32)) = false
          have hpos : 31 - (k - 32) ≠ 0 := by omega
          cases hsub : 31 - (k - 32) with
          | zero => exact absurd hsub hpos
          | succ m => simp [Nat.testBit_succ]
        have hall : (0xFFFFFFFF : UInt32).toBitVec.getLsbD 31 = true := by decide
        rw [h1, Bool.and_false, hall]; simp
      · have h0 : bvarOverflowBit32.toBitVec.getLsbD i = false := by
          rw [BitVec.getLsbD, UInt32.toNat_toBitVec]
          have hv : bvarOverflowBit32.toNat = 2 ^ 31 := by decide
          rw [hv, Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm h31)
        rw [h0, Bool.and_false, Bool.and_false]
    · have hb2 : Nat.blt k 63 = false := by
        cases hb0 : Nat.blt k 63 with
        | false => rfl
        | true => exact absurd ((nat_blt_eq_true _ _).mp hb0) h63
      simp only [hb2, Bool.false_eq_true, ↓reduceIte]

/-- Whenever sticky bit 63 is set in `npHi`, every argument at index `argIdx ≥ 63`
is unconditionally compared (`npMaskShouldCompare = true`). -/
theorem npMaskShouldCompare_ge63 {npLo npHi : UInt32}
    (h63 : (npHi &&& bvarOverflowBit32) ≠ (0 : UInt32)) {argIdx : Nat} (hge : 63 ≤ argIdx) :
    npMaskShouldCompare npLo npHi argIdx = true := by
  unfold npMaskShouldCompare
  rw [maskTestBit_iff]
  simp only [show ¬ argIdx < 32 by omega, show ¬ argIdx < 63 by omega, ↓reduceIte]
  exact h63

theorem computeNonProofMaskLoop_bit63 (env : ConIxEnv) :
    ∀ (rem : Nat) (curTy : ExprId) (j : Nat) (accLo accHi : UInt32),
      ((computeNonProofMaskLoop env rem curTy j accLo accHi).2 &&& bvarOverflowBit32) ≠ (0 : UInt32)
  | 0, _, _, _, accHi => or_bvarOverflowBit32_ne_zero accHi
  | rem + 1, curTy, j, accLo, accHi => by
    unfold computeNonProofMaskLoop
    split
    · exact or_bvarOverflowBit32_ne_zero accHi
    · split
      · exact or_bvarOverflowBit32_ne_zero accHi
      · exact computeNonProofMaskLoop_bit63 env rem _ _ _ _

/-- Sticky bit 63 is ALWAYS set in `computeNonProofMask env typeId`. -/
theorem computeNonProofMask_bit63 (env : ConIxEnv) (typeId : ExprId) :
    ((computeNonProofMask env typeId).2 &&& bvarOverflowBit32) ≠ (0 : UInt32) :=
  computeNonProofMaskLoop_bit63 env 63 typeId 0 (0xFFFFFFFF : UInt32) (0xFFFFFFFF : UInt32)

/-! ## `ConstSoA` Structural Sizes, Sticky Bit-63 & Gratzer `thm`/`opaque` Fence -/

def ConstSoASizesAligned (cs : ConstSoA) : Prop :=
  cs.typeId.size = cs.meta0.size ∧
  cs.valOrOff.size = cs.meta0.size ∧
  cs.aux0.size = cs.meta0.size ∧
  cs.aux1.size = cs.meta0.size ∧
  cs.declLimit.size = cs.meta0.size ∧
  cs.npMaskLo.size = cs.meta0.size ∧
  cs.npMaskHi.size = cs.meta0.size ∧
  cs.maxDepKey.size = cs.meta0.size ∧
  cs.capsSnap.size = cs.meta0.size

private theorem constSoA_growToLoop_spec : ∀ (n : Nat) (cs : ConstSoA),
    ConstSoASizesAligned cs →
    (ConstSoA.growToLoop n cs).meta0.size = cs.meta0.size + n ∧
    ConstSoASizesAligned (ConstSoA.growToLoop n cs)
  | 0, cs, hal => ⟨by simp [ConstSoA.growToLoop], hal⟩
  | n + 1, cs, hal => by
    rcases cs with ⟨m0, ty, val, a0, a1, dl, nLo, nHi, md, cp⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hal
    unfold ConstSoA.growToLoop
    dsimp only
    have hal' : ConstSoASizesAligned ⟨m0.push 0, ty.push nullHandle, val.push nullHandle,
        a0.push 0, a1.push 0, dl.push notFound32,
        nLo.push (0xFFFFFFFF : UInt32), nHi.push (0xFFFFFFFF : UInt32),
        md.push 0, cp.push 0⟩ := by
      refine ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
        by simp [h6], by simp [h7], by simp [h8], by simp [h9]⟩
    have ⟨hsz, hal''⟩ := constSoA_growToLoop_spec n _ hal'
    refine ⟨?_, hal''⟩
    simp only [Array.size_push] at hsz
    omega

theorem constSoA_ensureCap_spec (cs : ConstSoA) (idx : Nat) (hal : ConstSoASizesAligned cs) :
    idx < (cs.ensureCap idx).meta0.size ∧ ConstSoASizesAligned (cs.ensureCap idx) := by
  unfold ConstSoA.ensureCap
  by_cases hlt : idx < cs.meta0.size
  · have hb : Nat.blt idx cs.meta0.size = true := (nat_blt_eq_true _ _).mpr hlt
    simp only [hb, ↓reduceIte]
    exact ⟨hlt, hal⟩
  · have hb : Nat.blt idx cs.meta0.size = false := by
      cases hb0 : Nat.blt idx cs.meta0.size with
      | false => rfl
      | true => exact absurd ((nat_blt_eq_true _ _).mp hb0) hlt
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have ⟨hsz, hal'⟩ := constSoA_growToLoop_spec (idx + 1 - cs.meta0.size) cs hal
    exact ⟨by omega, hal'⟩

theorem constSoA_setEntry_sizesAligned (cs : ConstSoA) (hal : ConstSoASizesAligned cs)
    (cid m0 ty val a0 a1 dl npLo npHi md cp : UInt32) :
    ConstSoASizesAligned (cs.setEntry cid m0 ty val a0 a1 dl npLo npHi md cp) := by
  have ⟨_, hal1⟩ := constSoA_ensureCap_spec cs cid.toNat hal
  unfold ConstSoA.setEntry
  dsimp only
  rcases hcs1 : cs.ensureCap cid.toNat with ⟨cm0, cty, cval, ca0, ca1, cdl, cnLo, cnHi, cmd, ccp⟩
  rw [hcs1] at hal1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hal1
  refine ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
    by simp [h6], by simp [h7], by simp [h8], by simp [h9]⟩

private theorem cmetaCanUnfold_clearBit5 (w : UInt32) :
    cmetaCanUnfold (w &&& (0xFFFFFFDF : UInt32)) = false := by
  unfold cmetaCanUnfold
  have hz : (((w &&& (0xFFFFFFDF : UInt32)) >>> (5 : UInt32)) &&& (1 : UInt32)) = (0 : UInt32) := by
    apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_zero, BitVec.getLsbD_zero]
    by_cases h0 : i = 0
    · subst h0
      rw [BitVec.getLsbD, UInt32.toNat_toBitVec, UInt32.toNat_shiftRight, Nat.testBit_shiftRight]
      have h5 : (5 : UInt32).toNat % 32 + 0 = 5 := by decide
      rw [h5]
      have hb : (w &&& (0xFFFFFFDF : UInt32)).toBitVec.getLsbD 5 = false := by
        rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
        have hmask : (0xFFFFFFDF : UInt32).toBitVec.getLsbD 5 = false := by decide
        rw [hmask, Bool.and_false]
      rw [BitVec.getLsbD, UInt32.toNat_toBitVec] at hb
      rw [hb, Bool.false_and]
    · have h1 : (1 : UInt32).toBitVec.getLsbD i = false := by
        rw [BitVec.getLsbD, UInt32.toNat_toBitVec]
        change Nat.testBit 1 i = false
        cases i with
        | zero => exact absurd rfl h0
        | succ m => simp [Nat.testBit_succ]
      rw [h1, Bool.and_false]
  rw [hz]; decide

/-- **Gratzer / `thm`-`opaque` body-leak fence:**
Whenever `cmetaKind m0 ≠ ckindDefn` or `cmetaCanUnfold m0 = false`, `ConstSoA.setEntry`
unconditionally enforces `valAt cid = nullHandle` AND `cmetaCanUnfold (meta0At cid) = false`! -/
theorem constSoA_setEntry_thm_opaque_fence (cs : ConstSoA) (hal : ConstSoASizesAligned cs)
    (cid m0 ty val a0 a1 dl npLo npHi md cp : UInt32)
    (hno : cmetaKind m0 ≠ ckindDefn ∨ cmetaCanUnfold m0 = false) :
    let cs' := cs.setEntry cid m0 ty val a0 a1 dl npLo npHi md cp
    cs'.valAt cid = nullHandle ∧ cmetaCanUnfold (cs'.meta0At cid) = false := by
  have ⟨hlt, hal1⟩ := constSoA_ensureCap_spec cs cid.toNat hal
  have hallow : (cmetaKind m0 == ckindDefn && cmetaCanUnfold m0) = false := by
    rcases hno with hne | hf
    · have hb : (cmetaKind m0 == ckindDefn) = false := (beqU32_eq_false _ _).mpr hne
      rw [hb]; rfl
    · rw [hf]; exact Bool.and_false _
  unfold ConstSoA.setEntry
  dsimp only
  rw [hallow]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases hcs1 : cs.ensureCap cid.toNat with ⟨cm0, cty, cval, ca0, ca1, cdl, cnLo, cnHi, cmd, ccp⟩
  rw [hcs1] at hlt hal1
  dsimp only [ConstSoASizesAligned] at hal1
  obtain ⟨_, hvalSz, _⟩ := hal1
  constructor
  · unfold ConstSoA.valAt
    rw [array_getD_eq_getElem! _ cid.toNat _ (by simp [hvalSz]; exact hlt),
        array_setIfInBounds_getElem! cval cid.toNat cid.toNat _ (by rw [hvalSz]; exact hlt)]
    simp
  · unfold ConstSoA.meta0At
    rw [array_getD_eq_getElem! _ cid.toNat _ (by simp; exact hlt),
        array_setIfInBounds_getElem! cm0 cid.toNat cid.toNat _ hlt]
    simp only [↓reduceIte, u32_or_zero]
    exact cmetaCanUnfold_clearBit5 m0

/-- `ConstSoA.setEntry` always sets sticky bit 63 in `npMaskHiAt cid`, and reads back exact
`typeIdAt cid = ty`, `npMaskLoAt cid = npLo`, `npMaskHiAt cid = npHi ||| bvarOverflowBit32`. -/
theorem constSoA_setEntry_readback (cs : ConstSoA) (hal : ConstSoASizesAligned cs)
    (cid m0 ty val a0 a1 dl npLo npHi md cp : UInt32) :
    let cs' := cs.setEntry cid m0 ty val a0 a1 dl npLo npHi md cp
    cs'.typeIdAt cid = ty ∧
    cs'.npMaskLoAt cid = npLo ∧
    cs'.npMaskHiAt cid = (npHi ||| bvarOverflowBit32) ∧
    (cs'.npMaskHiAt cid &&& bvarOverflowBit32) ≠ (0 : UInt32) := by
  have ⟨hlt, hal1⟩ := constSoA_ensureCap_spec cs cid.toNat hal
  unfold ConstSoA.setEntry
  dsimp only
  rcases hcs1 : cs.ensureCap cid.toNat with ⟨cm0, cty, cval, ca0, ca1, cdl, cnLo, cnHi, cmd, ccp⟩
  rw [hcs1] at hlt hal1
  dsimp only [ConstSoASizesAligned] at hal1
  obtain ⟨htySz, _, _, _, _, hloSz, hhiSz, _, _⟩ := hal1
  have hhiEq :
      (ConstSoA.npMaskHiAt
        { meta0 := cm0.setIfInBounds cid.toNat
            ((if (cmetaKind m0 == ckindDefn && cmetaCanUnfold m0) = true then m0
              else m0 &&& (0xFFFFFFDF : UInt32)) ||| (0 : UInt32))
          typeId := cty.setIfInBounds cid.toNat (ty ||| (0 : UInt32))
          valOrOff := cval.setIfInBounds cid.toNat
            ((if (cmetaKind m0 == ckindDefn && cmetaCanUnfold m0) = true then val else nullHandle) ||| (0 : UInt32))
          aux0 := ca0.setIfInBounds cid.toNat (a0 ||| (0 : UInt32))
          aux1 := ca1.setIfInBounds cid.toNat (a1 ||| (0 : UInt32))
          declLimit := cdl.setIfInBounds cid.toNat (dl ||| (0 : UInt32))
          npMaskLo := cnLo.setIfInBounds cid.toNat (npLo ||| (0 : UInt32))
          npMaskHi := cnHi.setIfInBounds cid.toNat ((npHi ||| (0x80000000 : UInt32)) ||| (0 : UInt32))
          maxDepKey := cmd.setIfInBounds cid.toNat (md ||| (0 : UInt32))
          capsSnap := ccp.setIfInBounds cid.toNat (cp ||| (0 : UInt32)) } cid) =
      (npHi ||| bvarOverflowBit32) := by
    unfold ConstSoA.npMaskHiAt bvarOverflowBit32
    rw [array_getD_eq_getElem! _ cid.toNat _ (by simp [hhiSz]; exact hlt),
        array_setIfInBounds_getElem! cnHi cid.toNat cid.toNat _ (by rw [hhiSz]; exact hlt)]
    simp
  refine ⟨?_, ?_, hhiEq, ?_⟩
  · unfold ConstSoA.typeIdAt
    rw [array_getD_eq_getElem! _ cid.toNat _ (by simp [htySz]; exact hlt),
        array_setIfInBounds_getElem! cty cid.toNat cid.toNat _ (by rw [htySz]; exact hlt)]
    simp
  · unfold ConstSoA.npMaskLoAt
    rw [array_getD_eq_getElem! _ cid.toNat _ (by simp [hloSz]; exact hlt),
        array_setIfInBounds_getElem! cnLo cid.toNat cid.toNat _ (by rw [hloSz]; exact hlt)]
    simp
  · rw [hhiEq]
    exact or_bvarOverflowBit32_ne_zero npHi

/-- `installConstWithMasks` satisfies `NonProofMaskSpec` whenever `computeNonProofMask`
depends only on existing constants (i.e. `typeId` does not reference `cid` itself, so
`computeNonProofMask env' typeId = computeNonProofMask env typeId`). -/
theorem installConstWithMasks_nonProofMaskSpec (env : ConIxEnv) (hal : ConstSoASizesAligned env.consts)
    (cid : ConstId) (key : Key .anon) (kind hintKind : UInt32) (canUnfold : Bool)
    (numLvls typeId valId aux0 aux1 declLimit maxDepKey capsSnap : UInt32)
    (resSort : LevelId)
    (hnoSelf : computeNonProofMask
      (installConstWithMasks env cid key kind hintKind canUnfold numLvls typeId valId
        aux0 aux1 declLimit maxDepKey capsSnap resSort) typeId =
      computeNonProofMask env typeId) :
    let env' := installConstWithMasks env cid key kind hintKind canUnfold numLvls typeId valId
      aux0 aux1 declLimit maxDepKey capsSnap resSort
    NonProofMaskSpec env' cid (env'.consts.npMaskLoAt cid) (env'.consts.npMaskHiAt cid) := by
  dsimp only
  unfold installConstWithMasks at hnoSelf ⊢
  dsimp only at hnoSelf ⊢
  have hrb := constSoA_setEntry_readback env.consts hal cid
    (packConstMeta0 kind hintKind canUnfold (computePropFlagsForConst env kind typeId resSort).1
      numLvls (computePropFlagsForConst env kind typeId resSort).2)
    typeId valId aux0 aux1 declLimit
    (computeNonProofMask env typeId).1 (computeNonProofMask env typeId).2 maxDepKey capsSnap
  obtain ⟨hty, hlo, hhi, h63⟩ := hrb
  have hhiId : (computeNonProofMask env typeId).2 ||| bvarOverflowBit32 =
      (computeNonProofMask env typeId).2 := by
    have hbit := (bvarOverflowBit32_ne_zero _).mp (computeNonProofMask_bit63 env typeId)
    apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi32
    rw [UInt32.toBitVec_or, BitVec.getLsbD_or]
    by_cases h31 : i = 31
    · subst h31; rw [hbit]; simp
    · have h0 : bvarOverflowBit32.toBitVec.getLsbD i = false := by
        rw [BitVec.getLsbD, UInt32.toNat_toBitVec]
        have hv : bvarOverflowBit32.toNat = 2 ^ 31 := by decide
        rw [hv, Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm h31)
      rw [h0, Bool.or_false]
  have hsetKeyConsts : (env.setConstKey cid key).consts = env.consts := by
    unfold ConIxEnv.setConstKey; rfl
  refine ⟨by rw [hsetKeyConsts]; exact h63, ?_⟩
  rw [hsetKeyConsts] at hnoSelf ⊢
  rw [hty, hlo, hhi, hhiId, hnoSelf]

/-! ## `FillBlankSpec` & Soundness of Proof-Blanking via `DefEq.{refl, proofFast, proofIrrel}` -/

/-- Unconditional proof of Track 1's `FillBlankSpec` hook for `blankProofArg`. -/
theorem blankProofArg_fillBlankSpec (a : ConIxArena) (npLo npHi : UInt32)
    (argIdx : Nat) (arg : ExprId) :
    FillBlankSpec a npLo npHi argIdx arg := by
  unfold FillBlankSpec blankProofArg
  intro heq
  by_cases hcond : (!npMaskShouldCompare npLo npHi argIdx &&
      isProofFastExpr a arg && a.exprBVarBound arg == (0 : UInt32)) = true
  · right
    rw [Bool.and_eq_true, Bool.and_eq_true] at hcond
    refine ⟨?_, hcond.1.2, (beqU32_eq_true _ _).mp hcond.2⟩
    cases hb : npMaskShouldCompare npLo npHi argIdx with
    | false => rfl
    | true => rw [hb] at hcond; exact Bool.noConfusion hcond.1.1
  · left
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at heq
    exact heq

/-- Either `blankProofArg` leaves `arg` untouched, OR it replaces `arg` with `blankHandle`
having verified `npMaskShouldCompare = false ∧ isProofFastExpr = true ∧ bvarBound = 0`. -/
theorem blankProofArg_cases (a : ConIxArena) (npLo npHi : UInt32) (argIdx : Nat) (arg : ExprId) :
    blankProofArg a npLo npHi argIdx arg = arg ∨
    (blankProofArg a npLo npHi argIdx arg = blankHandle ∧
     npMaskShouldCompare npLo npHi argIdx = false ∧
     isProofFastExpr a arg = true ∧
     a.exprBVarBound arg = (0 : UInt32)) := by
  unfold blankProofArg
  by_cases hcond : (!npMaskShouldCompare npLo npHi argIdx &&
      isProofFastExpr a arg && a.exprBVarBound arg == (0 : UInt32)) = true
  · right
    rw [Bool.and_eq_true, Bool.and_eq_true] at hcond
    refine ⟨by simp only [hcond.1.1, hcond.1.2, hcond.2, Bool.and_self, ↓reduceIte], ?_, hcond.1.2,
      (beqU32_eq_true _ _).mp hcond.2⟩
    cases hb : npMaskShouldCompare npLo npHi argIdx with
    | false => rfl
    | true => rw [hb] at hcond; exact Bool.noConfusion hcond.1.1
  · left
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]

/-- Soundness of `blankProofArg` discharged **strictly via `DefEq.refl` and `DefEq.proofFast`**:
if `decode blankHandle` is `isProofFast` and every `isProofFastExpr` handle decodes to an
`isProofFast` term, then `decode arg` is definitionally equal to `decode (blankProofArg ...)`. -/
theorem blankProofArg_defEq {env : Env .anon} {d : Nat} {a : ConIxArena}
    {decode : ExprId → Expr .anon}
    (hblank : isProofFast env.find? (decode blankHandle) = true)
    (hpf : ∀ e, isProofFastExpr a e = true → isProofFast env.find? (decode e) = true)
    (npLo npHi : UInt32) (argIdx : Nat) (arg : ExprId) :
    DefEq env d (decode arg) (decode (blankProofArg a npLo npHi argIdx arg)) := by
  rcases blankProofArg_cases a npLo npHi argIdx arg with hsame | ⟨hbl, _, hargPf, _⟩
  · rw [hsame]; exact .refl
  · rw [hbl]; exact .proofFast (hpf arg hargPf) hblank

/-- Slow-path proof-irrelevance witness (exact premises of `Ix.Kernel.Rules.DefEq.proofIrrel`). -/
def IsSlowProof (env : Env .anon) (d : Nat) (e : Expr .anon) : Prop :=
  ∃ (ta tta : Expr .anon) (u : Level),
    Infer env .io d e ta ∧
    Infer env .io d ta tta ∧
    Red env d tta (.sort u) ∧
    (∀ φ, Level.eval φ u = 0)

/-- Discharging a `0`-bit proof-slot pair strictly via `DefEq.proofFast` or `DefEq.proofIrrel`. -/
theorem defEq_of_proofSlot {env : Env .anon} {d : Nat} {x y : Expr .anon}
    (h : (isProofFast env.find? x = true ∧ isProofFast env.find? y = true) ∨
         (IsSlowProof env d x ∧ IsSlowProof env d y)) :
    DefEq env d x y := by
  rcases h with ⟨hx, hy⟩ | ⟨⟨tx, ttx, u, hx1, hx2, hx3, hx4⟩, ⟨ty, tty, v, hy1, hy2, hy3, hy4⟩⟩
  · exact .proofFast hx hy
  · exact .proofIrrel hx1 hx2 hx3 hx4 hy1 hy2 hy3 hy4

/-- Pairwise masked argument-list `DefEqList` builder (`defEqConstSpineMaskedLoop` model):
every `1`-bit slot is compared via `DefEq`; every `0`-bit slot is skipped and discharged
strictly via `DefEq.proofFast` or `DefEq.proofIrrel`! -/
theorem defEqList_of_masked {env : Env .anon} {d : Nat} (npLo npHi : UInt32) :
    ∀ (idx : Nat) (as bs : List (Expr .anon)),
      as.length = bs.length →
      (∀ (k : Nat) (hka : k < as.length) (hkb : k < bs.length),
        if npMaskShouldCompare npLo npHi (idx + k) then
          DefEq env d as[k] bs[k]
        else
          (isProofFast env.find? as[k] = true ∧ isProofFast env.find? bs[k] = true) ∨
          (IsSlowProof env d as[k] ∧ IsSlowProof env d bs[k])) →
      DefEqList env d as bs
  | _, [], [], _, _ => .nil
  | _, _ :: _, [], hlen, _ => by simp at hlen
  | _, [], _ :: _, hlen, _ => by simp at hlen
  | idx, a :: as, b :: bs, hlen, hslot => by
    have h0 := hslot 0 (by simp) (by simp)
    have hd : DefEq env d a b := by
      simp only [Nat.add_zero] at h0
      cases hcmp : npMaskShouldCompare npLo npHi idx with
      | true => simpa [hcmp] using h0
      | false =>
        simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at h0
        exact defEq_of_proofSlot h0
    refine .cons hd (defEqList_of_masked npLo npHi (idx + 1) as bs (by simp at hlen; omega) ?_)
    intro k hka hkb
    have hk := hslot (k + 1) (by simp; omega) (by simp; omega)
    have hadd : idx + (k + 1) = idx + 1 + k := by omega
    rw [hadd] at hk
    simpa using hk

/-- **Soundness of `defEqConstSpineMasked` (discharged strictly via `DefEq.{constSpine, proofFast, proofIrrel}`):**
Two applications of the same constant `n` at equivalent universe levels and equal arity are
`DefEq` whenever every `1`-bit non-proof argument is `DefEq` and every `0`-bit proof slot is
either `isProofFast` on both sides or `IsSlowProof` on both sides. -/
theorem defEqConstSpineMasked_sound {env : Env .anon} {d : Nat}
    {n : Key .anon} {us us' : List Level} {as bs : List (Expr .anon)}
    (npLo npHi : UInt32)
    (hus : ∀ φ, Level.EvalEqList φ us us')
    (hlen : as.length = bs.length)
    (hslot : ∀ (k : Nat) (hka : k < as.length) (hkb : k < bs.length),
      if npMaskShouldCompare npLo npHi k then
        DefEq env d as[k] bs[k]
      else
        (isProofFast env.find? as[k] = true ∧ isProofFast env.find? bs[k] = true) ∨
        (IsSlowProof env d as[k] ∧ IsSlowProof env d bs[k])) :
    DefEq env d (Expr.mkAppN (.const n us) as) (Expr.mkAppN (.const n us') bs) :=
  DefEq.mkAppN (.const hus) (defEqList_of_masked npLo npHi 0 as bs hlen (by simpa using hslot))

/-- **Soundness of full-spine proof-blanking (`blankHandle = 1`):**
Replacing `0`-bit `isProofFast` closed arguments by `blankHandle` across a constant spine
preserves `DefEq` strictly via `DefEq.constSpine` + `DefEq.proofFast`. -/
theorem blankProofSpine_defEq {env : Env .anon} {d : Nat} {a : ConIxArena}
    {decode : ExprId → Expr .anon}
    (hblank : isProofFast env.find? (decode blankHandle) = true)
    (hpf : ∀ e, isProofFastExpr a e = true → isProofFast env.find? (decode e) = true)
    (n : Key .anon) (us : List Level) (npLo npHi : UInt32) (args : List ExprId) :
    let blanked := args.zipIdx.map (fun p => decode (blankProofArg a npLo npHi p.2 p.1))
    DefEq env d (Expr.mkAppN (.const n us) (args.map decode))
                (Expr.mkAppN (.const n us) blanked) := by
  dsimp only
  refine DefEq.mkAppN .refl ?_
  have haux : ∀ (base : Nat) (xs : List ExprId),
      DefEqList env d (xs.map decode)
        ((xs.zipIdx base).map (fun p => decode (blankProofArg a npLo npHi p.2 p.1))) := by
    intro base xs
    induction xs generalizing base with
    | nil => exact .nil
    | cons x xs ih =>
      simp only [List.zipIdx_cons, List.map_cons]
      exact .cons (blankProofArg_defEq hblank hpf npLo npHi base x) (ih (base + 1))
  exact haux 0 args

/-! ## Syntactic `PropRead` Agreement (`isTypeSortPropArena` & `isProofFastExpr` → `Ix.Kernel.isProofFast`) -/

private theorem decodePwCode8_always : decodePwCode8 pwCodeAlways = .ifAllZero [] := by
  unfold decodePwCode8 pwCodeAlways pwCodeNever
  simp

private theorem toExpr_not_app_leaf (a : ConIxArena) (lvlFuel : Nat) :
    ∀ (exprFuel : Nat) (e : ExprId),
      a.exprTag e ≠ etagApp →
      (a.toExpr lvlFuel exprFuel e).getAppFn = a.toExpr lvlFuel exprFuel e ∧
      (a.toExpr lvlFuel exprFuel e).numArgs = 0
  | 0, e, _ => ⟨rfl, rfl⟩
  | ef + 1, e, hne => by
    have hnot : (a.exprTag e == etagApp) = false := (beqU32_eq_false _ _).mpr hne
    unfold ConIxArena.toExpr
    dsimp only
    by_cases h0 : (a.exprTag e == etagBVar) = true
    · simp only [h0, ↓reduceIte]; exact ⟨rfl, rfl⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (a.exprTag e == etagFVar) = true
      · simp only [h1, ↓reduceIte]; exact ⟨rfl, rfl⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (a.exprTag e == etagSort) = true
        · simp only [h2, ↓reduceIte]; exact ⟨rfl, rfl⟩
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : isConstTag (a.exprTag e) = true
          · simp only [h3, ↓reduceIte]; exact ⟨rfl, rfl⟩
          · simp only [h3, Bool.false_eq_true, ↓reduceIte, hnot]
            by_cases h5 : (a.exprTag e == etagLam) = true
            · simp only [h5, ↓reduceIte]; exact ⟨rfl, rfl⟩
            · simp only [h5, Bool.false_eq_true, ↓reduceIte]
              by_cases h6 : (a.exprTag e == etagForallE) = true
              · simp only [h6, ↓reduceIte]; exact ⟨rfl, rfl⟩
              · simp only [h6, Bool.false_eq_true, ↓reduceIte]
                by_cases h7 : (a.exprTag e == etagLetE) = true
                · simp only [h7, ↓reduceIte]; exact ⟨rfl, rfl⟩
                · simp only [h7, Bool.false_eq_true, ↓reduceIte]
                  by_cases h8 : isNatTag (a.exprTag e) = true
                  · simp only [h8, ↓reduceIte]; exact ⟨rfl, rfl⟩
                  · simp only [h8, Bool.false_eq_true, ↓reduceIte]
                    by_cases h9 : (a.exprTag e == etagStrLit) = true
                    · simp only [h9, ↓reduceIte]; exact ⟨rfl, rfl⟩
                    · simp only [h9, Bool.false_eq_true, ↓reduceIte]
                      by_cases h10 : (a.exprTag e == etagProj) = true
                      · simp only [h10, ↓reduceIte]; exact ⟨rfl, rfl⟩
                      · simp only [h10, Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl⟩

/-- Unwinding `etagApp` in `ConIxArena` matches `Expr.getAppFn` and `Expr.numArgs` on `toExpr`. -/
theorem unwindArenaAppLoop_spec (a : ConIxArena) (lvlFuel : Nat) :
    ∀ (loopFuel : Nat) (exprFuel : Nat) (e : ExprId) (acc : Nat),
      loopFuel ≤ exprFuel →
      a.exprTag (unwindArenaAppLoop a loopFuel e acc).1 ≠ etagApp →
      (a.toExpr lvlFuel exprFuel e).getAppFn =
        a.toExpr lvlFuel (exprFuel - ((unwindArenaAppLoop a loopFuel e acc).2 - acc))
          (unwindArenaAppLoop a loopFuel e acc).1 ∧
      (a.toExpr lvlFuel exprFuel e).numArgs + acc = (unwindArenaAppLoop a loopFuel e acc).2 ∧
      (unwindArenaAppLoop a loopFuel e acc).2 - acc ≤ exprFuel
  | 0, exprFuel, e, acc, _, hne => by
    simp only [unwindArenaAppLoop, Nat.sub_self, Nat.sub_zero] at hne ⊢
    have ⟨h1, h2⟩ := toExpr_not_app_leaf a lvlFuel exprFuel e hne
    exact ⟨h1, by omega, Nat.zero_le _⟩
  | lf + 1, exprFuel, e, acc, hle, hne => by
    obtain ⟨ef, rfl⟩ : ∃ ef, exprFuel = ef + 1 := ⟨exprFuel - 1, by omega⟩
    unfold unwindArenaAppLoop at hne ⊢
    by_cases happ : (a.exprTag e == etagApp) = true
    · simp only [happ, ↓reduceIte] at hne ⊢
      have htag : a.exprTag e = etagApp := (beqU32_eq_true _ _).mp happ
      have ⟨hfn, hna, hsub⟩ :=
        unwindArenaAppLoop_spec a lvlFuel lf ef (a.exprArg0 e) (acc + 1) (by omega) hne
      have hge : acc + 1 ≤ (unwindArenaAppLoop a lf (a.exprArg0 e) (acc + 1)).2 := by omega
      have heqSub :
          ef + 1 - ((unwindArenaAppLoop a lf (a.exprArg0 e) (acc + 1)).2 - acc) =
          ef - ((unwindArenaAppLoop a lf (a.exprArg0 e) (acc + 1)).2 - (acc + 1)) := by omega
      rw [toExpr_app a lvlFuel ef e htag]
      simp only [Expr.getAppFn, Expr.numArgs]
      rw [heqSub]
      exact ⟨hfn, by omega, by omega⟩
    · simp only [happ, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.sub_zero] at hne ⊢
      have ⟨h1, h2⟩ := toExpr_not_app_leaf a lvlFuel (ef + 1) e hne
      exact ⟨h1, by omega, Nat.zero_le _⟩

/-- Constant-table soundness contract for Phase-A `pflagTypeAlwaysZero` & `pflagAlwaysProp`:
whenever a constant carries `pflagTypeAlwaysZero` at finite arity `ar`, its stored type in
`env` has `residualPW (cv.type.peelNeverPis ar) = some (.ifAllZero [])`; and whenever it
carries `pflagAlwaysProp`, its stored type has `typeSortPW env.find? cv.type = some (.ifAllZero [])`. -/
structure ConstPropFlagsSound (cenv : ConIxEnv) (env : Env .anon) : Prop where
  typeAlwaysZero : ∀ (cid : ConstId), cid.toNat < cenv.consts.size →
    let m0 := cenv.consts.meta0At cid
    (cmetaPropFlags m0 &&& pflagTypeAlwaysZero) ≠ (0 : UInt32) →
    cmetaTypeArity m0 ≠ (0xFFFF : UInt32) →
    ∃ ci : ConstantInfo .anon,
      env.find? (cenv.keyOfCid cid) = some ci ∧
      ci.isTowerEntry = false ∧
      ci.toConstantVal.levelParams.length = (cmetaNumLvls m0).toNat ∧
      residualPW (ci.toConstantVal.type.peelNeverPis (cmetaTypeArity m0).toNat) =
        some (.ifAllZero [])
  alwaysProp : ∀ (cid : ConstId), cid.toNat < cenv.consts.size →
    let m0 := cenv.consts.meta0At cid
    (cmetaPropFlags m0 &&& pflagAlwaysProp) ≠ (0 : UInt32) →
    ∃ ci : ConstantInfo .anon,
      env.find? (cenv.keyOfCid cid) = some ci ∧
      ci.isTowerEntry = false ∧
      ci.toConstantVal.levelParams.length = (cmetaNumLvls m0).toNat ∧
      typeSortPW env.find? ci.toConstantVal.type = some (.ifAllZero [])

private theorem toLevelListLoop_length (lvlFuel : Nat) (a : ConIxArena) (e : ExprId) (len : Nat) :
    ∀ (rem i : Nat) (acc : List Level), i + rem = len →
      (ConIxArena.toLevelListLoop lvlFuel a e len rem i acc).length = acc.length + rem
  | 0, _, acc, _ => by simp [ConIxArena.toLevelListLoop]
  | rem + 1, i, acc, heq => by
    unfold ConIxArena.toLevelListLoop
    have hnot : Nat.ble len i = false := by
      cases hb : Nat.ble len i with
      | false => rfl
      | true => have := (nat_ble_eq_true _ _).mp hb; omega
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    rw [toLevelListLoop_length lvlFuel a e len rem (i + 1) _ (by omega)]
    simp; omega

theorem toConstLevels_length (lvlFuel : Nat) (a : ConIxArena) (e : ExprId) :
    (a.toConstLevels lvlFuel e).length = a.exprConstLvlCount e := by
  unfold ConIxArena.toConstLevels
  simpa using toLevelListLoop_length lvlFuel a e (a.exprConstLvlCount e) (a.exprConstLvlCount e) 0 [] (by omega)

/-- **`isTypeSortPropArena` soundness:** whenever `isTypeSortPropArena a e = true` (at
sufficient decoding fuel `exprFuel > 256`), `Ix.Kernel.typeSortPW env.find? (a.toExpr ...) = some (.ifAllZero [])`! -/
theorem isTypeSortPropArena_sound {a : ConIxArena} {env : Env .anon}
    (hflags : ConstPropFlagsSound a.env env)
    (lvlFuel exprFuel : Nat) (hfuel : 256 < exprFuel) (e : ExprId)
    (hprop : isTypeSortPropArena a e = true) :
    typeSortPW env.find? (a.toExpr lvlFuel exprFuel e) = some (.ifAllZero []) := by
  unfold isTypeSortPropArena at hprop
  dsimp only at hprop
  obtain ⟨ef, rfl⟩ : ∃ ef, exprFuel = ef + 1 := ⟨exprFuel - 1, by omega⟩
  by_cases hfa : (a.exprTag e == etagForallE) = true
  · simp only [hfa, ↓reduceIte] at hprop
    have htag : a.exprTag e = etagForallE := (beqU32_eq_true _ _).mp hfa
    have hpw : a.exprPwCode e = pwCodeAlways := (beqU32_eq_true _ _).mp hprop
    rw [toExpr_forallE a lvlFuel ef e htag, hpw, decodePwCode8_always]
    rfl
  · simp only [hfa, Bool.false_eq_true, ↓reduceIte] at hprop
    by_cases hso : (a.exprTag e == etagSort) = true
    · simp only [hso, ↓reduceIte] at hprop; exact Bool.noConfusion hprop
    · simp only [hso, Bool.false_eq_true, ↓reduceIte] at hprop
      rcases hu : unwindArenaAppLoop a 256 e 0 with ⟨head, nArgs⟩
      rw [hu] at hprop
      dsimp only at hprop
      by_cases hct : isConstTag (a.exprTag head) = true
      · simp only [hct, ↓reduceIte] at hprop
        by_cases hcid : Nat.blt (a.exprArg0 head).toNat a.env.consts.size = true
        · simp only [hcid, ↓reduceIte] at hprop
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hprop
          obtain ⟨⟨⟨hpf, har⟩, hnArgs⟩, hlvls⟩ := hprop
          have hpf' : (cmetaPropFlags (a.env.consts.meta0At (a.exprArg0 head)) &&& pflagTypeAlwaysZero) ≠ (0 : UInt32) :=
            (bneU32_eq_true _ _).mp hpf
          have har' : cmetaTypeArity (a.env.consts.meta0At (a.exprArg0 head)) ≠ (0xFFFF : UInt32) :=
            (bneU32_eq_true _ _).mp har
          have hcidLt := (nat_blt_eq_true _ _).mp hcid
          obtain ⟨ci, hfind, hnt, hlpLen, hres⟩ := hflags.typeAlwaysZero (a.exprArg0 head) hcidLt hpf' har'
          have hnotApp : a.exprTag head ≠ etagApp := by
            intro happ; rw [happ] at hct; exact Bool.noConfusion hct
          have hus := unwindArenaAppLoop_spec a lvlFuel 256 (ef + 1) e 0 (by omega)
            (by rw [hu]; exact hnotApp)
          rw [hu] at hus
          obtain ⟨hfn, hna, hsub⟩ := hus
          have hremPos : 0 < ef + 1 - (nArgs - 0) := by
            have hle256 : ∀ (f : Nat) (x : ExprId) (ac : Nat),
                (unwindArenaAppLoop a f x ac).2 ≤ ac + f := by
              intro f; induction f with
              | zero => intro _ _; simp [unwindArenaAppLoop]
              | succ f ih =>
                intro x ac; unfold unwindArenaAppLoop; split
                · have := ih (a.exprArg0 x) (ac + 1); omega
                · omega
            have hle := hle256 256 e 0; rw [hu] at hle; omega
          obtain ⟨rf, hrf⟩ : ∃ rf, ef + 1 - (nArgs - 0) = rf + 1 :=
            ⟨ef + 1 - (nArgs - 0) - 1, by omega⟩
          rw [hrf] at hfn
          have hheadConst : a.toExpr lvlFuel (rf + 1) head =
              .const (a.env.keyOfCid (a.exprArg0 head)) (a.toConstLevels lvlFuel head) := by
            unfold isConstTag at hct
            rw [Bool.or_eq_true, Bool.or_eq_true] at hct
            rcases hct with (h0 | h1) | h2
            · exact toExpr_const a lvlFuel rf head ((beqU32_eq_true _ _).mp h0)
            · exact toExpr_const0 a lvlFuel rf head ((beqU32_eq_true _ _).mp h1)
            · exact toExpr_const1 a lvlFuel rf head ((beqU32_eq_true _ _).mp h2)
          have hnotFaSort :
              typeSortPW env.find? (a.toExpr lvlFuel (ef + 1) e) =
                headTypePW env.find? (a.toExpr lvlFuel (ef + 1) e).getAppFn
                  (a.toExpr lvlFuel (ef + 1) e).numArgs := by
            unfold typeSortPW
            cases heq : a.toExpr lvlFuel (ef + 1) e with
            | forallE ty0 b0 m0 =>
              exfalso
              have hfn0 : (a.toExpr lvlFuel (ef + 1) e).getAppFn = .forallE ty0 b0 m0 := by rw [heq]; rfl
              rw [hfn, hheadConst] at hfn0; exact nomatch hfn0
            | sort u0 =>
              exfalso
              have hfn0 : (a.toExpr lvlFuel (ef + 1) e).getAppFn = .sort u0 := by rw [heq]; rfl
              rw [hfn, hheadConst] at hfn0; exact nomatch hfn0
            | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
              rfl
          rw [hnotFaSort, hfn, hheadConst]
          have hnaEq : (a.toExpr lvlFuel (ef + 1) e).numArgs =
              (cmetaTypeArity (a.env.consts.meta0At (a.exprArg0 head))).toNat := by
            have := (nat_beq_eq_true _ _).mp hnArgs; omega
          have hlenEq : (a.toConstLevels lvlFuel head).length = ci.toConstantVal.levelParams.length := by
            rw [toConstLevels_length, hlpLen]; exact (nat_beq_eq_true _ _).mp hlvls
          unfold headTypePW
          dsimp only
          rw [hfind]
          dsimp only
          rw [hnt]
          simp only [Bool.false_eq_true, ↓reduceIte, hlenEq, hnaEq, hres, Option.map_some]
          have hsub : Ix.Kernel.Level.substPW ci.toConstantVal.levelParams
              (a.toConstLevels lvlFuel head) (.ifAllZero []) = .ifAllZero [] :=
            (Ix.Kernel.Level.zeronessOf_subst ci.toConstantVal.levelParams
              (a.toConstLevels lvlFuel head) .zero).symm
          rw [hsub]
        · simp only [hcid, Bool.false_eq_true, ↓reduceIte] at hprop
      · simp only [hct, Bool.false_eq_true, ↓reduceIte] at hprop

/-- Arena-level `exprIsProofFast` soundness invariant: every live non-blank handle `e`
whose `infoIsProofFast` bit is `1` decodes to a term with `Ix.Kernel.isProofFast env.find? = true`. -/
def ArenaProofFastSound (a : ConIxArena) (env : Env .anon) (lvlFuel fuel : Nat) : Prop :=
  ∀ f ≤ fuel, ∀ e : ExprId, LiveExprHandle a e → e ≠ blankHandle →
    a.exprIsProofFast e = true →
    isProofFast env.find? (a.toExpr lvlFuel f e) = true

/-- **O(1) `isProofFastExpr` soundness:**
For any non-blank live handle `e`, `isProofFastExpr a e = true` implies
`Ix.Kernel.isProofFast env.find? (a.toExpr lvlFuel (fuel + 1) e) = true`!
(Handles BOTH the `infoIsProofFast` bit on `const`/`fvar`/`app` AND unapplied `λ` with
`pwCode == pwCodeAlways`!) -/
theorem isProofFastExpr_sound {a : ConIxArena} {env : Env .anon} {lvlFuel fuel : Nat}
    (hpf : ArenaProofFastSound a env lvlFuel (fuel + 1))
    {e : ExprId} (hlive : LiveExprHandle a e) (hnb : e ≠ blankHandle)
    (his : isProofFastExpr a e = true) :
    isProofFast env.find? (a.toExpr lvlFuel (fuel + 1) e) = true := by
  unfold isProofFastExpr at his
  rw [Bool.or_eq_true, Bool.or_eq_true] at his
  rcases his with (hbl | hbit) | hlam
  · exact absurd ((beqU32_eq_true _ _).mp hbl) hnb
  · exact hpf (fuel + 1) (Nat.le_refl _) e hlive hnb hbit
  · rw [Bool.and_eq_true] at hlam
    have htag : a.exprTag e = etagLam := (beqU32_eq_true _ _).mp hlam.1
    have hpw : a.exprPwCode e = pwCodeAlways := (beqU32_eq_true _ _).mp hlam.2
    rw [toExpr_lam a lvlFuel fuel e htag, hpw, decodePwCode8_always]
    simp [isProofFast, proofPW, PropWhen.isProp]

end Ix.ConIx.Verify

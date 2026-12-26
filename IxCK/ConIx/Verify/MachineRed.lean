module

public import IxCK.ConIx.Machine
public import IxCK.ConIx.Verify.EpochTable
public import IxCK.ConIx.Verify.BVarMask
public import IxCK.ConIx.Verify.NonProofMask
public import IxCK.ConIx.Verify.RenameFVar
public import IxCK.Kernel.Rules.Annot
import all IxCK.Kernel.Verify.Level
import all IxCK.Kernel.PropWhen

public section

/-!
# Krivine Head Machine (`WmArea`) Reduction Soundness (`IxCK.ConIx.Verify.MachineRed`)

Machine-checked soundness proofs for Module 5 of `ConIx-KHM` (`Ix 0.6.0` "Bourbaki"):
1. `WmArea` stack well-formedness & LIFO slice algebra (`argStack`, `envExprs`, `projStack`, `lvlBuf`).
2. Fuel-independent DAG denotation relations (`LvlDenotes`, `ExprDenotes`), monotonic `ArenaExt`,
   universe-level flag soundness (`LvlFlagsSound`), expression metadata soundness (`ArenaMetaSound`),
   and exact bridge to Track 1's `ConIxArena.{toLevel, toExpr}`.
3. Soundness of universe-level constructors, `lvlZeronessPwCode`, `pwCodeSubstFromBuf`,
   `peelLvlSucc`, `lvlInstFromBufGo`, `lvlSubstParamGo`, memoized `lvlLeqCore`/`lvlLeqSplitParam`,
   `lvlIsEquiv`, `constLvlsIsEquiv`, and `wmIotaCheckLvls`.
4. Soundness of `exprInstLevels`, `wmInstEnv`, `wmInst1`, `wmAbstract1`, `unwindAppToStackLoop`,
   `rebuildArgsLoop`, `applyStackSliceLoop`, and `telescopeSlotsAllNever`.
5. `EnvSim` / `CapsSound` simulation relation and 1-to-1 `KhmRed` soundness for `wmBeta`, `wmZeta`,
   `wmDelta`, `wmNatLitToCtor`, `wmNatOpEval`, `wmNatLit`, `wmProj`, `wmIota`, `wmFinishStuck`,
   `wmRunLoop`, and `wmRun` (including `.needBeta` / `.needProjCert` / `.needIotaCert` continuations
   for Module 6 `FastSound.lean`).
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (Env Expr Key Level LevelParam Literal BinderMeta ConstantInfo ConstantVal
  RecRule ProjEntry PropWhen EnvExt StoreClosed unfoldDefinition natLitSupported
  strLitSupported natOpStored natOpResult natLitToConstructor rawNatLit?
  piResidual recFireComparands isProofFast isUnitLikeTy natName natZeroName natSuccName
  natPredName natAddName natSubName natMulName natPowName natDivName natModName natGcdName
  natLandName natLorName natXorName natShiftLeftName natShiftRightName natBeqName natBleName
  stringName boolFalseName boolTrueName punitName)
open Ix.Kernel.Rules (Grade FireSem natBinOpNames)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## 1. Bitfield Extraction Lemmas (`packLvlInfo`, `packInfo`) -/

private theorem u32_testBit_iff_getLsbD (x : UInt32) (i : Nat) :
    x.toBitVec.getLsbD i = Nat.testBit x.toNat i := by
  rw [BitVec.getLsbD, UInt32.toNat_toBitVec]

private theorem u32_shiftLeft_getLsbD (x y : UInt32) {i : Nat} (hi : i < 32) :
    (x <<< y).toBitVec.getLsbD i =
      (decide (y.toNat % 32 ≤ i) && x.toBitVec.getLsbD (i - y.toNat % 32)) := by
  rw [BitVec.getLsbD, UInt32.toNat_toBitVec, UInt32.toNat_shiftLeft,
      Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft,
      BitVec.getLsbD, UInt32.toNat_toBitVec]

private theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u32_ofNat_toNat {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem u8_ofNat_toNat {n : Nat} (h : n < 2 ^ 8) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem u32_sub_toNat {a b : UInt32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt32.toNat_sub_of_le a b (UInt32.le_iff_toNat_le.mpr h)

private theorem isSentinel32_fallback : isSentinel32 fallbackSentinel32 = true := by decide

private theorem eq_false_of_not_eq_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b with | false => rfl | true => exact absurd rfl h

private theorem eq_true_of_not_eq_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b with | true => rfl | false => exact absurd rfl h

private theorem u32_and_mask_lt_m {x m : UInt32} {k : Nat} (hm : m.toNat = 2 ^ k - 1) (hx : x.toNat < 2 ^ k) :
    x &&& m = x := by
  apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_testBit_iff_getLsbD, u32_testBit_iff_getLsbD,
      hm, Nat.testBit_two_pow_sub_one]
  by_cases hik : i < k
  · simp [hik]
  · have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hik, Nat.testBit_lt_two_pow hlt]

theorem lvlInfoTag_packLvlInfo (tag flags : UInt32) :
    lvlInfoTag (packLvlInfo tag flags) = tag &&& (0x0F : UInt32) := by
  unfold lvlInfoTag packLvlInfo
  apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  by_cases h4 : i < 4
  · have hm : (0x0F : UInt32).toBitVec.getLsbD i = true := by
      rw [u32_testBit_iff_getLsbD]; change Nat.testBit (2 ^ 4 - 1) i = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true h4
    have hsh : ((flags &&& (0x0F : UInt32)) <<< (4 : UInt32)).toBitVec.getLsbD i = false := by
      rw [u32_shiftLeft_getLsbD _ _ hi]
      have : (4 : UInt32).toNat % 32 = 4 := by decide
      rw [this, decide_eq_false (by omega)]; rfl
    rw [hm, hsh]; simp
  · have hm : (0x0F : UInt32).toBitVec.getLsbD i = false := by
      rw [u32_testBit_iff_getLsbD]; change Nat.testBit (2 ^ 4 - 1) i = false
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false h4
    rw [hm]; simp

theorem lvlInfoFlags_packLvlInfo (tag flags : UInt32) :
    lvlInfoFlags (packLvlInfo tag flags) = flags &&& (0x0F : UInt32) := by
  unfold lvlInfoFlags packLvlInfo
  apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and]
  by_cases h4 : i < 4
  · have hm : (0x0F : UInt32).toBitVec.getLsbD i = true := by
      rw [u32_testBit_iff_getLsbD]; change Nat.testBit (2 ^ 4 - 1) i = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true h4
    rw [hm, Bool.and_true, Bool.and_true]
    rw [u32_testBit_iff_getLsbD, u32_testBit_iff_getLsbD, UInt32.toNat_shiftRight,
        Nat.testBit_shiftRight]
    have h4n : (4 : UInt32).toNat % 32 = 4 := by decide
    rw [h4n, UInt32.toNat_or, Nat.testBit_or, UInt32.toNat_and]
    have htag0 : Nat.testBit (tag.toNat &&& (0x0F : UInt32).toNat) (4 + i) = false := by
      rw [Nat.testBit_and]
      have : Nat.testBit (0x0F : UInt32).toNat (4 + i) = false := by
        change Nat.testBit (2 ^ 4 - 1) (4 + i) = false
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
      rw [this, Bool.and_false]
    rw [htag0, Bool.false_or, ← u32_testBit_iff_getLsbD, u32_shiftLeft_getLsbD _ _ (by omega),
        h4n, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel_left,
        u32_testBit_iff_getLsbD, UInt32.toNat_and, Nat.testBit_and]
    have hmi : Nat.testBit (0x0F : UInt32).toNat i = true := by
      change Nat.testBit (2 ^ 4 - 1) i = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true h4
    rw [hmi, Bool.and_true]
  · have hm : (0x0F : UInt32).toBitVec.getLsbD i = false := by
      rw [u32_testBit_iff_getLsbD]; change Nat.testBit (2 ^ 4 - 1) i = false
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false h4
    rw [hm]; simp

private theorem packInfo_testBit (etag : UInt32) (hf hl hlp hp : Bool) (pw bvb : UInt32)
    {i : Nat} (hi : i < 32) :
    Nat.testBit (packInfo etag hf hl hlp hp pw bvb).toNat i =
      if i < 4 then Nat.testBit etag.toNat i
      else if i = 4 then hf
      else if i = 5 then hl
      else if i = 6 then hlp
      else if i = 7 then hp
      else if i < 16 then Nat.testBit pw.toNat (i - 8)
      else Nat.testBit bvb.toNat (i - 16) := by
  unfold packInfo infoFlagHasFVar infoFlagHasLP infoFlagHasLetProj infoFlagIsProofFast
  simp only [UInt32.toNat_or, Nat.testBit_or]
  have h1 : Nat.testBit (etag &&& (0x0F : UInt32)).toNat i =
      (decide (i < 4) && Nat.testBit etag.toNat i) := by
    rw [UInt32.toNat_and, Nat.testBit_and, Bool.and_comm]
    congr 1; change Nat.testBit (2 ^ 4 - 1) i = _; rw [Nat.testBit_two_pow_sub_one]
  have hb : ∀ (b : Bool) (c : UInt32) (k : Nat), c.toNat = 2 ^ k →
      Nat.testBit (if b = true then c else (0 : UInt32)).toNat i = (decide (i = k) && b) := by
    intro b c k hc; cases b
    · simp
    · simp only [↓reduceIte, hc, Nat.testBit_two_pow, Bool.and_true]
      by_cases h : k = i
      · subst h; simp
      · have h' : i ≠ k := fun heq => h heq.symm
        simp [h, h']
  have h2 := hb hf (0x00000010 : UInt32) 4 (by decide)
  have h3 := hb hl (0x00000020 : UInt32) 5 (by decide)
  have h4 := hb hlp (0x00000040 : UInt32) 6 (by decide)
  have h5 := hb hp (0x00000080 : UInt32) 7 (by decide)
  have h6 : Nat.testBit ((pw &&& (0xFF : UInt32)) <<< (8 : UInt32)).toNat i =
      (decide (8 ≤ i) && decide (i < 16) && Nat.testBit pw.toNat (i - 8)) := by
    rw [← u32_testBit_iff_getLsbD, u32_shiftLeft_getLsbD _ _ hi]
    have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
    rw [h8, u32_testBit_iff_getLsbD, UInt32.toNat_and, Nat.testBit_and]
    have hff : Nat.testBit (0xFF : UInt32).toNat (i - 8) = decide (i - 8 < 8) := by
      change Nat.testBit (2 ^ 8 - 1) (i - 8) = _; rw [Nat.testBit_two_pow_sub_one]
    rw [hff]
    by_cases hge : 8 ≤ i <;> by_cases hlt : i < 16 <;> simp [hge, hlt] <;> omega
  have h7 : Nat.testBit ((bvb &&& (0xFFFF : UInt32)) <<< (16 : UInt32)).toNat i =
      (decide (16 ≤ i) && Nat.testBit bvb.toNat (i - 16)) := by
    rw [← u32_testBit_iff_getLsbD, u32_shiftLeft_getLsbD _ _ hi]
    have h16 : (16 : UInt32).toNat % 32 = 16 := by decide
    rw [h16, u32_testBit_iff_getLsbD, UInt32.toNat_and, Nat.testBit_and]
    have hffff : Nat.testBit (0xFFFF : UInt32).toNat (i - 16) = decide (i - 16 < 16) := by
      change Nat.testBit (2 ^ 16 - 1) (i - 16) = _; rw [Nat.testBit_two_pow_sub_one]
    rw [hffff]
    by_cases hge : 16 ≤ i
    · have : i - 16 < 16 := by omega
      simp [hge, this]
    · simp [hge]
  rw [h1, h2, h3, h4, h5, h6, h7]
  by_cases c4 : i < 4
  · simp [c4, show i ≠ 4 by omega, show i ≠ 5 by omega, show i ≠ 6 by omega,
          show i ≠ 7 by omega, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega]
  · by_cases c4e : i = 4
    · subst c4e; simp
    · by_cases c5e : i = 5
      · subst c5e; simp
      · by_cases c6e : i = 6
        · subst c6e; simp
        · by_cases c7e : i = 7
          · subst c7e; simp
          · by_cases c16 : i < 16
            · simp [c4, c4e, c5e, c6e, c7e, c16, show 8 ≤ i by omega, show ¬(16 ≤ i) by omega]
            · simp [c4, c4e, c5e, c6e, c7e, c16, show 16 ≤ i by omega]

private theorem u32_and_bit_ne_zero (w c : UInt32) (k : Nat) (_hk : k < 32) (hc : c.toNat = 2 ^ k) :
    ((w &&& c) != (0 : UInt32)) = Nat.testBit w.toNat k := by
  cases h : Nat.testBit w.toNat k with
  | true =>
    rw [bneU32_eq_true]
    intro heq
    have := congrArg (fun u : UInt32 => Nat.testBit u.toNat k) heq
    rw [UInt32.toNat_and, Nat.testBit_and, hc, Nat.testBit_two_pow_self, h] at this
    simp at this
  | false =>
    have heq : (w &&& c) = (0 : UInt32) := by
      apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi
      rw [u32_testBit_iff_getLsbD, u32_testBit_iff_getLsbD, UInt32.toNat_and, Nat.testBit_and,
          hc, Nat.testBit_two_pow]
      by_cases hki : k = i
      · subst hki; simp [h]
      · simp [hki]
    rw [heq]; decide

theorem infoHasFVar_packInfo (etag : UInt32) (hf hl hlp hp : Bool) (pw bvb : UInt32) :
    infoHasFVar (packInfo etag hf hl hlp hp pw bvb) = hf := by
  unfold infoHasFVar infoFlagHasFVar
  rw [u32_and_bit_ne_zero _ _ 4 (by omega) (by decide), packInfo_testBit _ _ _ _ _ _ _ (by omega)]
  simp

theorem infoHasLP_packInfo (etag : UInt32) (hf hl hlp hp : Bool) (pw bvb : UInt32) :
    infoHasLP (packInfo etag hf hl hlp hp pw bvb) = hl := by
  unfold infoHasLP infoFlagHasLP
  rw [u32_and_bit_ne_zero _ _ 5 (by omega) (by decide), packInfo_testBit _ _ _ _ _ _ _ (by omega)]
  simp

theorem infoIsProofFast_packInfo (etag : UInt32) (hf hl hlp hp : Bool) (pw bvb : UInt32) :
    infoIsProofFast (packInfo etag hf hl hlp hp pw bvb) = hp := by
  unfold infoIsProofFast infoFlagIsProofFast
  rw [u32_and_bit_ne_zero _ _ 7 (by omega) (by decide), packInfo_testBit _ _ _ _ _ _ _ (by omega)]
  simp

theorem infoPwCode_packInfo (etag : UInt32) (hf hl hlp hp : Bool) (pw bvb : UInt32) :
    infoPwCode (packInfo etag hf hl hlp hp pw bvb) = pw &&& (0xFF : UInt32) := by
  unfold infoPwCode
  apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi
  rw [u32_testBit_iff_getLsbD, u32_testBit_iff_getLsbD, UInt32.toNat_and, UInt32.toNat_and,
      Nat.testBit_and, Nat.testBit_and]
  have hff : Nat.testBit (0xFF : UInt32).toNat i = decide (i < 8) := by
    change Nat.testBit (2 ^ 8 - 1) i = _; rw [Nat.testBit_two_pow_sub_one]
  rw [hff]
  by_cases h8 : i < 8
  · simp only [h8, decide_true, Bool.and_true]
    rw [UInt32.toNat_shiftRight, Nat.testBit_shiftRight]
    have h8m : (8 : UInt32).toNat % 32 = 8 := by decide
    rw [h8m, packInfo_testBit _ _ _ _ _ _ _ (by omega)]
    have c1 : ¬(8 + i < 4) := by omega
    have c2 : 8 + i ≠ 4 := by omega
    have c3 : 8 + i ≠ 5 := by omega
    have c4 : 8 + i ≠ 6 := by omega
    have c5 : 8 + i ≠ 7 := by omega
    have c6 : 8 + i < 16 := by omega
    simp [c1, c2, c3, c4, c5, c6]
  · simp [h8]

theorem infoBVarBound_packInfo (etag : UInt32) (hf hl hlp hp : Bool) (pw bvb : UInt32) :
    infoBVarBound (packInfo etag hf hl hlp hp pw bvb) = bvb &&& (0xFFFF : UInt32) := by
  unfold infoBVarBound
  apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi
  rw [u32_testBit_iff_getLsbD, u32_testBit_iff_getLsbD, UInt32.toNat_shiftRight,
      Nat.testBit_shiftRight, UInt32.toNat_and, Nat.testBit_and]
  have h16m : (16 : UInt32).toNat % 32 = 16 := by decide
  rw [h16m]
  have hffff : Nat.testBit (0xFFFF : UInt32).toNat i = decide (i < 16) := by
    change Nat.testBit (2 ^ 16 - 1) i = _; rw [Nat.testBit_two_pow_sub_one]
  rw [hffff]
  by_cases h16 : i < 16
  · simp only [h16, decide_true, Bool.and_true]
    rw [packInfo_testBit _ _ _ _ _ _ _ (by omega)]
    have c1 : ¬(16 + i < 4) := by omega
    have c2 : 16 + i ≠ 4 := by omega
    have c3 : 16 + i ≠ 5 := by omega
    have c4 : 16 + i ≠ 6 := by omega
    have c5 : 16 + i ≠ 7 := by omega
    have c6 : ¬(16 + i < 16) := by omega
    simp [c1, c2, c3, c4, c5, c6]
  · simp only [h16, decide_false, Bool.and_false]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt32.toNat_lt _)
      (Nat.pow_le_pow_right (by omega) (by omega)))

/-! ## 2. `WmArea` Structural Invariant & LIFO Stack Specifications -/

namespace WmArea

theorem empty_wf (ac ec pc lc : Nat) (hac : ac < 2 ^ 32) (hec : ec < 2 ^ 32)
    (hpc : pc < 2 ^ 32) (hlc : lc < 2 ^ 32) :
    (WmArea.empty ac ec pc lc).WellFormed := by
  unfold WmArea.empty WmArea.WellFormed
  have hcap : ∀ n k : Nat, n < 2 ^ 32 → k < 2 ^ 32 →
      (UInt32.ofNat (if Nat.blt n k then k else n)).toNat = if Nat.blt n k then k else n := by
    intro n k hn hk
    split
    · exact u32_ofNat_toNat hk
    · exact u32_ofNat_toNat hn
  dsimp only
  refine ⟨Nat.zero_le _, ?_, Nat.zero_le _, ?_, Nat.zero_le _, ?_, ?_, ?_, Nat.zero_le _, ?_⟩ <;>
    rw [mkFill32_size, hcap _ _ (by omega) (by omega)]

theorem reset_wf {w : WmArea} (hw : w.WellFormed) : w.reset.WellFormed := by
  rcases hw with ⟨_, h2, _, h4, _, h6, h7, h8, _, h10⟩
  exact ⟨Nat.zero_le _, h2, Nat.zero_le _, h4, Nat.zero_le _, h6, h7, h8, Nat.zero_le _, h10⟩

theorem setArgSp_wf {w : WmArea} (hw : w.WellFormed) {sp : UInt32} (hsp : sp.toNat ≤ w.argCap.toNat) :
    (w.setArgSp sp).WellFormed := by
  rcases hw with ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨hsp, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem setEnvSp_wf {w : WmArea} (hw : w.WellFormed) {sp : UInt32} (hsp : sp.toNat ≤ w.envCap.toNat) :
    (w.setEnvSp sp).WellFormed := by
  rcases hw with ⟨h1, h2, _, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨h1, h2, hsp, h4, h5, h6, h7, h8, h9, h10⟩

theorem setProjSp_wf {w : WmArea} (hw : w.WellFormed) {sp : UInt32} (hsp : sp.toNat ≤ w.projCap.toNat) :
    (w.setProjSp sp).WellFormed := by
  rcases hw with ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10⟩
  exact ⟨h1, h2, h3, h4, hsp, h6, h7, h8, h9, h10⟩

theorem setLvlSp_wf {w : WmArea} (hw : w.WellFormed) {sp : UInt32} (hsp : sp.toNat ≤ w.lvlCap.toNat) :
    (w.setLvlSp sp).WellFormed := by
  rcases hw with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hsp, h10⟩

theorem pushArg_spec {w : WmArea} (hw : w.WellFormed) (e : ExprId) :
    let (w', ok) := w.pushArg e
    w'.WellFormed ∧
    w'.argCap = w.argCap ∧ w'.envExprs = w.envExprs ∧ w'.envSp = w.envSp ∧ w'.envCap = w.envCap ∧
    w'.projStruct = w.projStruct ∧ w'.projField = w.projField ∧ w'.projArgMark = w.projArgMark ∧
    w'.projSp = w.projSp ∧ w'.projCap = w.projCap ∧
    w'.lvlBuf = w.lvlBuf ∧ w'.lvlSp = w.lvlSp ∧ w'.lvlCap = w.lvlCap ∧
    (ok = false → w' = w) ∧
    (ok = true →
      w'.argSp.toNat = w.argSp.toNat + 1 ∧
      w'.argAt w.argSp = e ∧
      ∀ i : UInt32, i.toNat < w.argSp.toNat → w'.argAt i = w.argAt i) := by
  rcases w with ⟨aS, aSp, aC, eS, eSp, eC, pSt, pFd, pMk, pSp, pC, lB, lSp, lC⟩
  unfold WmArea.pushArg
  by_cases hfull : u32Le aC aSp = true
  · simp only [hfull, ↓reduceIte]
    exact ⟨hw, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
           trivial, trivial, trivial, fun _ => trivial, fun h => Bool.noConfusion h⟩
  · have hnf : u32Le aC aSp = false := by
      cases hb : u32Le aC aSp with | false => rfl | true => exact absurd hb hfull
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    dsimp only [WmArea.WellFormed] at hw
    rcases hw with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    have hlt : aSp.toNat < aC.toNat := by
      by_cases h : aSp.toNat < aC.toNat
      · exact h
      · exfalso; exact hfull ((u32Le_eq_true _ _).mpr (by omega))
    have hadd : (aSp + (1 : UInt32)).toNat = aSp.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := UInt32.toNat_lt aC; omega)]
    refine ⟨⟨by dsimp only; rw [hadd]; omega, by simp [h2], h3, h4, h5, h6, h7, h8, h9, h10⟩,
            trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            trivial, trivial, trivial, fun h => Bool.noConfusion h, fun _ => ⟨hadd, ?_, ?_⟩⟩
    · unfold WmArea.argAt
      rw [array_getD_eq_getElem! _ _ _ (by simp [h2]; omega),
          array_setIfInBounds_getElem! aS aSp.toNat aSp.toNat _ (by rw [h2]; omega)]
      simp
    · intro i hi
      unfold WmArea.argAt
      rw [array_getD_eq_getElem! _ _ _ (by simp [h2]; omega),
          array_getD_eq_getElem! _ _ _ (by rw [h2]; omega),
          array_setIfInBounds_getElem! aS aSp.toNat i.toNat _ (by rw [h2]; omega)]
      simp [Nat.ne_of_lt hi]

theorem popArg_spec {w : WmArea} (hw : w.WellFormed) (hne : w.argSp ≠ (0 : UInt32)) :
    let (w', v) := w.popArg
    w'.WellFormed ∧
    w'.argSp = w.argSp - (1 : UInt32) ∧
    w'.argSp.toNat + 1 = w.argSp.toNat ∧
    v = w.argAt (w.argSp - (1 : UInt32)) ∧
    w'.argStack = w.argStack ∧ w'.argCap = w.argCap ∧
    w'.envExprs = w.envExprs ∧ w'.envSp = w.envSp ∧ w'.envCap = w.envCap ∧
    w'.projStruct = w.projStruct ∧ w'.projField = w.projField ∧ w'.projArgMark = w.projArgMark ∧
    w'.projSp = w.projSp ∧ w'.projCap = w.projCap ∧
    w'.lvlBuf = w.lvlBuf ∧ w'.lvlSp = w.lvlSp ∧ w'.lvlCap = w.lvlCap := by
  unfold WmArea.popArg
  have hbe : (w.argSp == (0 : UInt32)) = false := by
    cases hb : (w.argSp == (0 : UInt32)) with
    | false => rfl
    | true => exact absurd ((beqU32_eq_true _ _).mp hb) hne
  simp only [hbe, Bool.false_eq_true, ↓reduceIte]
  have hpos : 0 < w.argSp.toNat := by
    by_cases h0 : w.argSp.toNat = 0
    · exfalso; exact hne (u32_eq_of_toNat_eq h0)
    · omega
  have hsub : (w.argSp - (1 : UInt32)).toNat = w.argSp.toNat - 1 := by
    rw [u32_sub_toNat (by show (1 : UInt32).toNat ≤ w.argSp.toNat; change 1 ≤ w.argSp.toNat; omega)]
    rfl
  dsimp only [WmArea.WellFormed] at hw
  rcases hw with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨⟨by dsimp only; rw [hsub]; omega, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩,
          trivial, by omega, rfl, trivial, trivial, trivial, trivial, trivial, trivial,
          trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem pushEnv_spec {w : WmArea} (hw : w.WellFormed) (e : ExprId) :
    let (w', ok) := w.pushEnv e
    w'.WellFormed ∧
    w'.argStack = w.argStack ∧ w'.argSp = w.argSp ∧ w'.argCap = w.argCap ∧
    w'.envCap = w.envCap ∧
    w'.projStruct = w.projStruct ∧ w'.projField = w.projField ∧ w'.projArgMark = w.projArgMark ∧
    w'.projSp = w.projSp ∧ w'.projCap = w.projCap ∧
    w'.lvlBuf = w.lvlBuf ∧ w'.lvlSp = w.lvlSp ∧ w'.lvlCap = w.lvlCap ∧
    (ok = false → w' = w) ∧
    (ok = true →
      w'.envSp.toNat = w.envSp.toNat + 1 ∧
      w'.envAt w.envSp = e ∧
      ∀ i : UInt32, i.toNat < w.envSp.toNat → w'.envAt i = w.envAt i) := by
  rcases w with ⟨aS, aSp, aC, eS, eSp, eC, pSt, pFd, pMk, pSp, pC, lB, lSp, lC⟩
  unfold WmArea.pushEnv
  by_cases hfull : u32Le eC eSp = true
  · simp only [hfull, ↓reduceIte]
    exact ⟨hw, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
           trivial, trivial, trivial, fun _ => trivial, fun h => Bool.noConfusion h⟩
  · have hnf : u32Le eC eSp = false := by
      cases hb : u32Le eC eSp with | false => rfl | true => exact absurd hb hfull
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    dsimp only [WmArea.WellFormed] at hw
    rcases hw with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    have hlt : eSp.toNat < eC.toNat := by
      by_cases h : eSp.toNat < eC.toNat
      · exact h
      · exfalso; exact hfull ((u32Le_eq_true _ _).mpr (by omega))
    have hadd : (eSp + (1 : UInt32)).toNat = eSp.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := UInt32.toNat_lt eC; omega)]
    refine ⟨⟨h1, h2, by dsimp only; rw [hadd]; omega, by simp [h4], h5, h6, h7, h8, h9, h10⟩,
            trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            trivial, trivial, trivial, fun h => Bool.noConfusion h, fun _ => ⟨hadd, ?_, ?_⟩⟩
    · unfold WmArea.envAt
      rw [array_getD_eq_getElem! _ _ _ (by simp [h4]; omega),
          array_setIfInBounds_getElem! eS eSp.toNat eSp.toNat _ (by rw [h4]; omega)]
      simp
    · intro i hi
      unfold WmArea.envAt
      rw [array_getD_eq_getElem! _ _ _ (by simp [h4]; omega),
          array_getD_eq_getElem! _ _ _ (by rw [h4]; omega),
          array_setIfInBounds_getElem! eS eSp.toNat i.toNat _ (by rw [h4]; omega)]
      simp [Nat.ne_of_lt hi]

theorem pushProj_spec {w : WmArea} (hw : w.WellFormed) (sCid fIdx aMk : UInt32) :
    let (w', ok) := w.pushProj sCid fIdx aMk
    w'.WellFormed ∧
    w'.argStack = w.argStack ∧ w'.argSp = w.argSp ∧ w'.argCap = w.argCap ∧
    w'.envExprs = w.envExprs ∧ w'.envSp = w.envSp ∧ w'.envCap = w.envCap ∧
    w'.projCap = w.projCap ∧
    w'.lvlBuf = w.lvlBuf ∧ w'.lvlSp = w.lvlSp ∧ w'.lvlCap = w.lvlCap ∧
    (ok = false → w' = w) ∧
    (ok = true →
      w'.projSp.toNat = w.projSp.toNat + 1 ∧
      (w'.projStruct.getD w.projSp.toNat 0 ||| 0) = sCid ∧
      (w'.projField.getD w.projSp.toNat 0 ||| 0) = fIdx ∧
      (w'.projArgMark.getD w.projSp.toNat 0 ||| 0) = aMk ∧
      ∀ i, i < w.projSp.toNat →
        w'.projStruct.getD i 0 = w.projStruct.getD i 0 ∧
        w'.projField.getD i 0 = w.projField.getD i 0 ∧
        w'.projArgMark.getD i 0 = w.projArgMark.getD i 0) := by
  rcases w with ⟨aS, aSp, aC, eS, eSp, eC, pSt, pFd, pMk, pSp, pC, lB, lSp, lC⟩
  unfold WmArea.pushProj
  by_cases hfull : u32Le pC pSp = true
  · simp only [hfull, ↓reduceIte]
    exact ⟨hw, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
           trivial, fun _ => trivial, fun h => Bool.noConfusion h⟩
  · have hnf : u32Le pC pSp = false := by
      cases hb : u32Le pC pSp with | false => rfl | true => exact absurd hb hfull
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    dsimp only [WmArea.WellFormed] at hw
    rcases hw with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    have hlt : pSp.toNat < pC.toNat := by
      by_cases h : pSp.toNat < pC.toNat
      · exact h
      · exfalso; exact hfull ((u32Le_eq_true _ _).mpr (by omega))
    have hadd : (pSp + (1 : UInt32)).toNat = pSp.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := UInt32.toNat_lt pC; omega)]
    refine ⟨⟨h1, h2, h3, h4, by dsimp only; rw [hadd]; omega,
             by simp [h6], by simp [h7], by simp [h8], h9, h10⟩,
            trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            trivial, fun h => Bool.noConfusion h, fun _ => ⟨hadd, ?_, ?_, ?_, ?_⟩⟩
    · rw [array_getD_eq_getElem! _ _ _ (by simp [h6]; omega),
          array_setIfInBounds_getElem! pSt pSp.toNat pSp.toNat _ (by rw [h6]; omega)]; simp
    · rw [array_getD_eq_getElem! _ _ _ (by simp [h7]; omega),
          array_setIfInBounds_getElem! pFd pSp.toNat pSp.toNat _ (by rw [h7]; omega)]; simp
    · rw [array_getD_eq_getElem! _ _ _ (by simp [h8]; omega),
          array_setIfInBounds_getElem! pMk pSp.toNat pSp.toNat _ (by rw [h8]; omega)]; simp
    · intro i hi
      refine ⟨?_, ?_, ?_⟩
      · rw [array_getD_eq_getElem! _ _ _ (by simp [h6]; omega),
            array_getD_eq_getElem! _ _ _ (by rw [h6]; omega),
            array_setIfInBounds_getElem! pSt pSp.toNat i _ (by rw [h6]; omega)]
        simp [Nat.ne_of_lt hi]
      · rw [array_getD_eq_getElem! _ _ _ (by simp [h7]; omega),
            array_getD_eq_getElem! _ _ _ (by rw [h7]; omega),
            array_setIfInBounds_getElem! pFd pSp.toNat i _ (by rw [h7]; omega)]
        simp [Nat.ne_of_lt hi]
      · rw [array_getD_eq_getElem! _ _ _ (by simp [h8]; omega),
            array_getD_eq_getElem! _ _ _ (by rw [h8]; omega),
            array_setIfInBounds_getElem! pMk pSp.toNat i _ (by rw [h8]; omega)]
        simp [Nat.ne_of_lt hi]

theorem pushLvl_spec {w : WmArea} (hw : w.WellFormed) (u : LevelId) :
    let (w', ok) := w.pushLvl u
    w'.WellFormed ∧
    w'.argStack = w.argStack ∧ w'.argSp = w.argSp ∧ w'.argCap = w.argCap ∧
    w'.envExprs = w.envExprs ∧ w'.envSp = w.envSp ∧ w'.envCap = w.envCap ∧
    w'.projStruct = w.projStruct ∧ w'.projField = w.projField ∧ w'.projArgMark = w.projArgMark ∧
    w'.projSp = w.projSp ∧ w'.projCap = w.projCap ∧
    w'.lvlCap = w.lvlCap ∧
    (ok = false → w' = w) ∧
    (ok = true →
      w'.lvlSp.toNat = w.lvlSp.toNat + 1 ∧
      w'.lvlAt w.lvlSp = u ∧
      ∀ i : UInt32, i.toNat < w.lvlSp.toNat → w'.lvlAt i = w.lvlAt i) := by
  rcases w with ⟨aS, aSp, aC, eS, eSp, eC, pSt, pFd, pMk, pSp, pC, lB, lSp, lC⟩
  unfold WmArea.pushLvl
  by_cases hfull : u32Le lC lSp = true
  · simp only [hfull, ↓reduceIte]
    exact ⟨hw, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
           trivial, trivial, trivial, fun _ => trivial, fun h => Bool.noConfusion h⟩
  · have hnf : u32Le lC lSp = false := by
      cases hb : u32Le lC lSp with | false => rfl | true => exact absurd hb hfull
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    dsimp only [WmArea.WellFormed] at hw
    rcases hw with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    have hlt : lSp.toNat < lC.toNat := by
      by_cases h : lSp.toNat < lC.toNat
      · exact h
      · exfalso; exact hfull ((u32Le_eq_true _ _).mpr (by omega))
    have hadd : (lSp + (1 : UInt32)).toNat = lSp.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := UInt32.toNat_lt lC; omega)]
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, by dsimp only; rw [hadd]; omega, by simp [h10]⟩,
            trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            trivial, trivial, trivial, fun h => Bool.noConfusion h, fun _ => ⟨hadd, ?_, ?_⟩⟩
    · unfold WmArea.lvlAt
      rw [array_getD_eq_getElem! _ _ _ (by simp [h10]; omega),
          array_setIfInBounds_getElem! lB lSp.toNat lSp.toNat _ (by rw [h10]; omega)]
      simp
    · intro i hi
      unfold WmArea.lvlAt
      rw [array_getD_eq_getElem! _ _ _ (by simp [h10]; omega),
          array_getD_eq_getElem! _ _ _ (by rw [h10]; omega),
          array_setIfInBounds_getElem! lB lSp.toNat i.toNat _ (by rw [h10]; omega)]
      simp [Nat.ne_of_lt hi]

end WmArea

/-! ## 3. Fuel-Independent DAG Denotations (`LvlDenotes`, `ExprDenotes`) & `ArenaExt` -/

/-- A live universe-level handle in `ConIxArena` (`PhaseA` or live `PhaseB` scratch slot). -/
@[expose] def LiveLvlHandle (a : ConIxArena) (u : LevelId) : Prop :=
  if isScratchHandle u then scratchIndex u < a.scratchLvls.count.toNat
  else u.toNat < a.env.levels.info.size

/-- Structural column-size invariant of `ScratchLevelSoA`. -/
@[expose] def ScratchLvlSizesOk (s : ScratchLevelSoA) : Prop :=
  s.cap.toNat < 2 ^ 29 ∧
  s.count.toNat ≤ s.cap.toNat ∧
  s.info.size = s.cap.toNat ∧
  s.arg0.size = s.cap.toNat ∧
  s.arg1.size = s.cap.toNat

/-- Monotonic extension of `ScratchLevelSoA` (append-only within one epoch session). -/
structure ScratchLvlExt (s s' : ScratchLevelSoA) : Prop where
  cap_eq     : s'.cap = s.cap
  count_le   : s.count.toNat ≤ s'.count.toNat
  info_agree : ∀ i < s.count.toNat, s'.infoAt i = s.infoAt i
  arg0_agree : ∀ i < s.count.toNat, s'.arg0At i = s.arg0At i
  arg1_agree : ∀ i < s.count.toNat, s'.arg1At i = s.arg1At i

theorem ScratchLvlExt.refl (s : ScratchLevelSoA) : ScratchLvlExt s s :=
  ⟨rfl, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem ScratchLvlExt.trans {s₁ s₂ s₃ : ScratchLevelSoA}
    (h12 : ScratchLvlExt s₁ s₂) (h23 : ScratchLvlExt s₂ s₃) : ScratchLvlExt s₁ s₃ :=
  ⟨h23.cap_eq.trans h12.cap_eq,
   Nat.le_trans h12.count_le h23.count_le,
   fun i hi => (h23.info_agree i (Nat.lt_of_lt_of_le hi h12.count_le)).trans (h12.info_agree i hi),
   fun i hi => (h23.arg0_agree i (Nat.lt_of_lt_of_le hi h12.count_le)).trans (h12.arg0_agree i hi),
   fun i hi => (h23.arg1_agree i (Nat.lt_of_lt_of_le hi h12.count_le)).trans (h12.arg1_agree i hi)⟩

/-- Monotonic Phase-B arena extension (immutable `PhaseA` `envBox`, append-only scratch levels & exprs). -/
structure ArenaExt (a a' : ConIxArena) : Prop where
  env_eq  : a'.envBox = a.envBox
  lvlExt  : ScratchLvlExt a.scratchLvls a'.scratchLvls
  exprExt : ScratchExprExt a.scratchExprs a'.scratchExprs

theorem ArenaExt.refl (a : ConIxArena) : ArenaExt a a :=
  ⟨rfl, ScratchLvlExt.refl _, ScratchExprExt.refl _⟩

theorem ArenaExt.trans {a₁ a₂ a₃ : ConIxArena}
    (h12 : ArenaExt a₁ a₂) (h23 : ArenaExt a₂ a₃) : ArenaExt a₁ a₃ :=
  ⟨h23.env_eq.trans h12.env_eq, h12.lvlExt.trans h23.lvlExt, h12.exprExt.trans h23.exprExt⟩

theorem ArenaExt.env_eq_get {a a' : ConIxArena} (h : ArenaExt a a') : a'.env = a.env := by
  unfold ConIxArena.env; rw [h.env_eq]

theorem ArenaExt.liveLvl_mono {a a' : ConIxArena} (h : ArenaExt a a') {u : LevelId}
    (hu : LiveLvlHandle a u) : LiveLvlHandle a' u := by
  unfold LiveLvlHandle at hu ⊢
  cases hs : isScratchHandle u with
  | true => simp only [hs, ↓reduceIte] at hu ⊢; exact Nat.lt_of_lt_of_le hu h.lvlExt.count_le
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hu ⊢; rw [h.env_eq_get]; exact hu

theorem ArenaExt.lvlInfo_eq {a a' : ConIxArena} (h : ArenaExt a a') {u : LevelId}
    (hu : LiveLvlHandle a u) : a'.lvlInfo u = a.lvlInfo u := by
  unfold ConIxArena.lvlInfo; unfold LiveLvlHandle at hu
  cases hs : isScratchHandle u with
  | true =>
    simp only [hs, ↓reduceIte] at hu ⊢
    rw [h.lvlExt.info_agree _ hu]
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hu ⊢
    rw [h.env_eq_get]

theorem ArenaExt.lvlTag_eq {a a' : ConIxArena} (h : ArenaExt a a') {u : LevelId}
    (hu : LiveLvlHandle a u) : a'.lvlTag u = a.lvlTag u := by
  unfold ConIxArena.lvlTag; rw [h.lvlInfo_eq hu]

theorem ArenaExt.lvlFlags_eq {a a' : ConIxArena} (h : ArenaExt a a') {u : LevelId}
    (hu : LiveLvlHandle a u) : a'.lvlFlags u = a.lvlFlags u := by
  unfold ConIxArena.lvlFlags; rw [h.lvlInfo_eq hu]

theorem ArenaExt.lvlArg0_eq {a a' : ConIxArena} (h : ArenaExt a a') {u : LevelId}
    (hu : LiveLvlHandle a u) : a'.lvlArg0 u = a.lvlArg0 u := by
  unfold ConIxArena.lvlArg0; unfold LiveLvlHandle at hu
  cases hs : isScratchHandle u with
  | true =>
    simp only [hs, ↓reduceIte] at hu ⊢
    rw [h.lvlExt.arg0_agree _ hu]
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hu ⊢
    rw [h.env_eq_get]

theorem ArenaExt.lvlArg1_eq {a a' : ConIxArena} (h : ArenaExt a a') {u : LevelId}
    (hu : LiveLvlHandle a u) : a'.lvlArg1 u = a.lvlArg1 u := by
  unfold ConIxArena.lvlArg1; unfold LiveLvlHandle at hu
  cases hs : isScratchHandle u with
  | true =>
    simp only [hs, ↓reduceIte] at hu ⊢
    rw [h.lvlExt.arg1_agree _ hu]
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hu ⊢
    rw [h.env_eq_get]

theorem ArenaExt.liveExpr_mono {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : LiveExprHandle a' e := by
  unfold LiveExprHandle at he ⊢
  cases hs : isScratchHandle e with
  | true => simp only [hs, ↓reduceIte] at he ⊢; exact Nat.lt_of_lt_of_le he h.exprExt.exprCount_le
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at he ⊢; rw [h.env_eq_get]; exact he

theorem ArenaExt.exprInfo_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprInfo e = a.exprInfo e := by
  unfold ConIxArena.exprInfo; unfold LiveExprHandle at he
  cases hs : isScratchHandle e with
  | true => simp only [hs, ↓reduceIte] at he ⊢; rw [h.exprExt.info_agree _ he]
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at he ⊢; rw [h.env_eq_get]

theorem ArenaExt.exprTag_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprTag e = a.exprTag e := by
  unfold ConIxArena.exprTag; rw [h.exprInfo_eq he]

theorem ArenaExt.exprArg0_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprArg0 e = a.exprArg0 e := by
  unfold ConIxArena.exprArg0; unfold LiveExprHandle at he
  cases hs : isScratchHandle e with
  | true => simp only [hs, ↓reduceIte] at he ⊢; rw [h.exprExt.arg0_agree _ he]
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at he ⊢; rw [h.env_eq_get]

theorem ArenaExt.exprArg1_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprArg1 e = a.exprArg1 e := by
  unfold ConIxArena.exprArg1; unfold LiveExprHandle at he
  cases hs : isScratchHandle e with
  | true => simp only [hs, ↓reduceIte] at he ⊢; rw [h.exprExt.arg1_agree _ he]
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at he ⊢; rw [h.env_eq_get]

theorem ArenaExt.exprMaskLo_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprMaskLo e = a.exprMaskLo e := by
  unfold ConIxArena.exprMaskLo; unfold LiveExprHandle at he
  cases hs : isScratchHandle e with
  | true => simp only [hs, ↓reduceIte] at he ⊢; rw [h.exprExt.maskLo_agree _ he]
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at he ⊢; rw [h.env_eq_get]

theorem ArenaExt.exprMaskHi_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprMaskHi e = a.exprMaskHi e := by
  unfold ConIxArena.exprMaskHi; unfold LiveExprHandle at he
  cases hs : isScratchHandle e with
  | true => simp only [hs, ↓reduceIte] at he ⊢; rw [h.exprExt.maskHi_agree _ he]
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at he ⊢; rw [h.env_eq_get]

/-- Fuel-independent DAG denotation of a `LevelId` in `ConIxArena`. -/
inductive LvlDenotes (a : ConIxArena) : LevelId → Level → Prop where
  | zero {u : LevelId} :
      LiveLvlHandle a u → a.lvlTag u = ltagZero → LvlDenotes a u .zero
  | succ {u u0 : LevelId} {L : Level} :
      LiveLvlHandle a u → a.lvlTag u = ltagSucc → a.lvlArg0 u = u0 →
      LvlDenotes a u0 L → LvlDenotes a u (.succ L)
  | max {u u0 u1 : LevelId} {L0 L1 : Level} :
      LiveLvlHandle a u → a.lvlTag u = ltagMax → a.lvlArg0 u = u0 → a.lvlArg1 u = u1 →
      LvlDenotes a u0 L0 → LvlDenotes a u1 L1 → LvlDenotes a u (.max L0 L1)
  | imax {u u0 u1 : LevelId} {L0 L1 : Level} :
      LiveLvlHandle a u → a.lvlTag u = ltagIMax → a.lvlArg0 u = u0 → a.lvlArg1 u = u1 →
      LvlDenotes a u0 L0 → LvlDenotes a u1 L1 → LvlDenotes a u (.imax L0 L1)
  | param {u p : LevelId} :
      LiveLvlHandle a u → a.lvlTag u = ltagParam → a.lvlArg0 u = p →
      LvlDenotes a u (.param p.toNat)

theorem LvlDenotes.live {a : ConIxArena} {u : LevelId} {L : Level}
    (h : LvlDenotes a u L) : LiveLvlHandle a u := by
  cases h <;> assumption

theorem LvlDenotes.det {a : ConIxArena} {u : LevelId} {L₁ L₂ : Level}
    (h1 : LvlDenotes a u L₁) (h2 : LvlDenotes a u L₂) : L₁ = L₂ := by
  induction h1 generalizing L₂ with
  | zero _ ht => cases h2 with
    | zero _ _ => rfl
    | succ _ ht' _ _ | max _ ht' _ _ _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
      rw [ht] at ht'; exact absurd ht' (by decide)
  | succ _ ht ha _ ih => cases h2 with
    | succ _ _ ha' h2' => subst ha; subst ha'; exact congrArg Level.succ (ih h2')
    | zero _ ht' | max _ ht' _ _ _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
      rw [ht] at ht'; exact absurd ht' (by decide)
  | max _ ht ha0 ha1 _ _ ih0 ih1 => cases h2 with
    | max _ _ ha0' ha1' h20 h21 =>
      subst ha0; subst ha1; subst ha0'; subst ha1'
      rw [ih0 h20, ih1 h21]
    | zero _ ht' | succ _ ht' _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
      rw [ht] at ht'; exact absurd ht' (by decide)
  | imax _ ht ha0 ha1 _ _ ih0 ih1 => cases h2 with
    | imax _ _ ha0' ha1' h20 h21 =>
      subst ha0; subst ha1; subst ha0'; subst ha1'
      rw [ih0 h20, ih1 h21]
    | zero _ ht' | succ _ ht' _ _ | max _ ht' _ _ _ _ | param _ ht' _ =>
      rw [ht] at ht'; exact absurd ht' (by decide)
  | param _ ht ha => cases h2 with
    | param _ _ ha' => rw [← ha, ha']
    | zero _ ht' | succ _ ht' _ _ | max _ ht' _ _ _ _ | imax _ ht' _ _ _ _ =>
      rw [ht] at ht'; exact absurd ht' (by decide)

theorem LvlDenotes.mono {a a' : ConIxArena} (hext : ArenaExt a a') {u : LevelId} {L : Level}
    (h : LvlDenotes a u L) : LvlDenotes a' u L := by
  induction h with
  | zero hl ht => exact .zero (hext.liveLvl_mono hl) (by rw [hext.lvlTag_eq hl, ht])
  | succ hl ht ha _ ih =>
    exact .succ (hext.liveLvl_mono hl) (by rw [hext.lvlTag_eq hl, ht])
      (by rw [hext.lvlArg0_eq hl, ha]) ih
  | max hl ht ha0 ha1 _ _ ih0 ih1 =>
    exact .max (hext.liveLvl_mono hl) (by rw [hext.lvlTag_eq hl, ht])
      (by rw [hext.lvlArg0_eq hl, ha0]) (by rw [hext.lvlArg1_eq hl, ha1]) ih0 ih1
  | imax hl ht ha0 ha1 _ _ ih0 ih1 =>
    exact .imax (hext.liveLvl_mono hl) (by rw [hext.lvlTag_eq hl, ht])
      (by rw [hext.lvlArg0_eq hl, ha0]) (by rw [hext.lvlArg1_eq hl, ha1]) ih0 ih1
  | param hl ht ha =>
    exact .param (hext.liveLvl_mono hl) (by rw [hext.lvlTag_eq hl, ht])
      (by rw [hext.lvlArg0_eq hl, ha])

theorem LvlDenotes.toLevel_eq {a : ConIxArena} {u : LevelId} {L : Level}
    (h : LvlDenotes a u L) : ∃ f₀, ∀ f ≥ f₀, a.toLevel f u = L := by
  induction h with
  | zero _ ht =>
    refine ⟨1, fun f hf => ?_⟩
    cases f with | zero => omega | succ f =>
      unfold ConIxArena.toLevel; rw [ht]; rfl
  | succ _ ht ha _ ih =>
    obtain ⟨f0, hf0⟩ := ih
    refine ⟨f0 + 1, fun f hf => ?_⟩
    cases f with | zero => omega | succ f =>
      unfold ConIxArena.toLevel; rw [ht, ha]
      show (if beqU32 ltagSucc ltagZero then _ else if beqU32 ltagSucc ltagSucc then _ else _) = _
      simp only [show beqU32 ltagSucc ltagZero = false from by decide,
                 show beqU32 ltagSucc ltagSucc = true from by decide,
                 Bool.false_eq_true, ↓reduceIte]
      exact congrArg Level.succ (hf0 f (by omega))
  | max _ ht ha0 ha1 _ _ ih0 ih1 =>
    obtain ⟨f0, hf0⟩ := ih0; obtain ⟨f1, hf1⟩ := ih1
    refine ⟨Nat.max f0 f1 + 1, fun f hf => ?_⟩
    cases f with | zero => omega | succ f =>
      unfold ConIxArena.toLevel; rw [ht, ha0, ha1]
      simp only [show (ltagMax == ltagZero) = false from by decide,
                 show (ltagMax == ltagSucc) = false from by decide,
                 show (ltagMax == ltagMax) = true from by decide,
                 Bool.false_eq_true, ↓reduceIte]
      have hge0 : f0 ≤ f := Nat.le_trans (Nat.le_max_left f0 f1) (Nat.le_of_succ_le_succ hf)
      have hge1 : f1 ≤ f := Nat.le_trans (Nat.le_max_right f0 f1) (Nat.le_of_succ_le_succ hf)
      rw [hf0 f hge0, hf1 f hge1]
  | imax _ ht ha0 ha1 _ _ ih0 ih1 =>
    obtain ⟨f0, hf0⟩ := ih0; obtain ⟨f1, hf1⟩ := ih1
    refine ⟨Nat.max f0 f1 + 1, fun f hf => ?_⟩
    cases f with | zero => omega | succ f =>
      unfold ConIxArena.toLevel; rw [ht, ha0, ha1]
      simp only [show (ltagIMax == ltagZero) = false from by decide,
                 show (ltagIMax == ltagSucc) = false from by decide,
                 show (ltagIMax == ltagMax) = false from by decide,
                 show (ltagIMax == ltagIMax) = true from by decide,
                 Bool.false_eq_true, ↓reduceIte]
      have hge0 : f0 ≤ f := Nat.le_trans (Nat.le_max_left f0 f1) (Nat.le_of_succ_le_succ hf)
      have hge1 : f1 ≤ f := Nat.le_trans (Nat.le_max_right f0 f1) (Nat.le_of_succ_le_succ hf)
      rw [hf0 f hge0, hf1 f hge1]
  | param _ ht ha =>
    refine ⟨1, fun f hf => ?_⟩
    cases f with | zero => omega | succ f =>
      unfold ConIxArena.toLevel; rw [ht, ha]
      simp only [show (ltagParam == ltagZero) = false from by decide,
                 show (ltagParam == ltagSucc) = false from by decide,
                 show (ltagParam == ltagMax) = false from by decide,
                 show (ltagParam == ltagIMax) = false from by decide,
                 show (ltagParam == ltagParam) = true from by decide,
                 Bool.false_eq_true, ↓reduceIte]

/-- Semantic soundness of cached `lflagAlwaysZero`, `lflagNeverZero`, and `lflagHasParam` flags. -/
@[expose] def LvlFlagsSound (a : ConIxArena) : Prop :=
  ∀ {u : LevelId} {L : Level}, LvlDenotes a u L →
    (a.lvlIsAlwaysZero u = true → ∀ φ, Level.eval φ L = 0) ∧
    (a.lvlIsNeverZero u = true → ∀ φ, 0 < Level.eval φ L) ∧
    (a.lvlHasParam u = false → ∀ φ₁ φ₂, Level.eval φ₁ L = Level.eval φ₂ L)

/-- Every live level node in `a` has live children in `a` (DAG closure). -/
@[expose] def ArenaLvlClosed (a : ConIxArena) : Prop :=
  ∀ u : LevelId, LiveLvlHandle a u →
    (a.lvlTag u = ltagSucc → LiveLvlHandle a (a.lvlArg0 u)) ∧
    ((a.lvlTag u = ltagMax ∨ a.lvlTag u = ltagIMax) →
      LiveLvlHandle a (a.lvlArg0 u) ∧ LiveLvlHandle a (a.lvlArg1 u))

/-- Full level-arena invariant for `ConIxArena`. -/
structure ArenaLvlInv (a : ConIxArena) : Prop where
  envZeroPos : 0 < a.env.levels.info.size
  envMax     : a.env.levels.info.size < 2 ^ 29
  envTag0    : a.env.levels.tagAt 0 = ltagZero
  sizesOk    : ScratchLvlSizesOk a.scratchLvls
  closed     : ArenaLvlClosed a
  flagsSound : LvlFlagsSound a

theorem ArenaLvlInv.zero_denotes {a : ConIxArena} (hi : ArenaLvlInv a) :
    LvlDenotes a (0 : UInt32) .zero := by
  have hl : LiveLvlHandle a (0 : UInt32) := by
    unfold LiveLvlHandle; simp [show isScratchHandle (0 : UInt32) = false from by decide, hi.envZeroPos]
  refine .zero hl ?_
  unfold ConIxArena.lvlTag ConIxArena.lvlInfo
  simp only [show isScratchHandle (0 : UInt32) = false from by decide, Bool.false_eq_true,
    ↓reduceIte, u32_or_zero]
  exact hi.envTag0

private theorem lvlDenotes_of_same_slot {a : ConIxArena} {u v : LevelId} {L : Level}
    (hv : LiveLvlHandle a v)
    (ht : a.lvlTag v = a.lvlTag u) (h0 : a.lvlArg0 v = a.lvlArg0 u) (h1 : a.lvlArg1 v = a.lvlArg1 u)
    (hdu : LvlDenotes a u L) : LvlDenotes a v L := by
  cases hdu with
  | zero _ ht' => exact .zero hv (ht.trans ht')
  | succ _ ht' ha' hd => exact .succ hv (ht.trans ht') (h0.trans ha') hd
  | max _ ht' ha0' ha1' hd0 hd1 => exact .max hv (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hd0 hd1
  | imax _ ht' ha0' ha1' hd0 hd1 => exact .imax hv (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hd0 hd1
  | param _ ht' ha' => exact .param hv (ht.trans ht') (h0.trans ha')

private theorem lvlDenotes_restrict {a a' : ConIxArena} (hext : ArenaExt a a')
    (hcl : ArenaLvlClosed a) :
    ∀ {u : LevelId} {L : Level}, LvlDenotes a' u L → LiveLvlHandle a u → LvlDenotes a u L := by
  intro u L hd
  induction hd with
  | @zero u _ ht =>
    intro hl; exact .zero hl (by rw [← hext.lvlTag_eq hl]; exact ht)
  | @succ u u0 L _ ht ha _ ih =>
    intro hl
    have ht' : a.lvlTag u = ltagSucc := by rw [← hext.lvlTag_eq hl]; exact ht
    have ha' : a.lvlArg0 u = u0 := by rw [← hext.lvlArg0_eq hl]; exact ha
    have hl0 : LiveLvlHandle a u0 := ha' ▸ (hcl u hl).1 ht'
    exact .succ hl ht' ha' (ih hl0)
  | @max u u0 u1 L0 L1 _ ht ha0 ha1 _ _ ih0 ih1 =>
    intro hl
    have ht' : a.lvlTag u = ltagMax := by rw [← hext.lvlTag_eq hl]; exact ht
    have ha0' : a.lvlArg0 u = u0 := by rw [← hext.lvlArg0_eq hl]; exact ha0
    have ha1' : a.lvlArg1 u = u1 := by rw [← hext.lvlArg1_eq hl]; exact ha1
    have ⟨hl0, hl1⟩ := (hcl u hl).2 (Or.inl ht')
    exact .max hl ht' ha0' ha1' (ih0 (ha0' ▸ hl0)) (ih1 (ha1' ▸ hl1))
  | @imax u u0 u1 L0 L1 _ ht ha0 ha1 _ _ ih0 ih1 =>
    intro hl
    have ht' : a.lvlTag u = ltagIMax := by rw [← hext.lvlTag_eq hl]; exact ht
    have ha0' : a.lvlArg0 u = u0 := by rw [← hext.lvlArg0_eq hl]; exact ha0
    have ha1' : a.lvlArg1 u = u1 := by rw [← hext.lvlArg1_eq hl]; exact ha1
    have ⟨hl0, hl1⟩ := (hcl u hl).2 (Or.inr ht')
    exact .imax hl ht' ha0' ha1' (ih0 (ha0' ▸ hl0)) (ih1 (ha1' ▸ hl1))
  | @param u p _ ht ha =>
    intro hl
    exact .param hl (by rw [← hext.lvlTag_eq hl]; exact ht) (by rw [← hext.lvlArg0_eq hl]; exact ha)

/-! ### `ScratchLevelSoA.internRaw` and `ConIxArena.mkLvl*` Soundness -/

theorem scratchLvl_internRaw_spec (s : ScratchLevelSoA) (tag x y flags epoch : UInt32)
    (hsz : ScratchLvlSizesOk s) :
    let (s', id) := s.internRaw tag x y flags epoch
    isSentinel32 id = false →
    ScratchLvlSizesOk s' ∧
    ScratchLvlExt s s' ∧
    isScratchHandle id = true ∧
    scratchIndex id < s'.count.toNat ∧
    s'.tagAt (scratchIndex id) = tag &&& (0x0F : UInt32) ∧
    s'.arg0At (scratchIndex id) = x ∧
    s'.arg1At (scratchIndex id) = y ∧
    ((s' = s ∧ scratchIndex id < s.count.toNat) ∨
     (s'.flagsAt (scratchIndex id) = flags &&& (0x0F : UInt32) ∧
      id = mkScratchHandle s.count.toNat ∧
      s'.count.toNat = s.count.toNat + 1)) := by
  have hAlloc : ∀ (hcWrap : EpochMap64 → LevelId → EpochMap64),
      (∀ (info a0 a1 : Array UInt32) (cnt cap : UInt32) (hc : EpochMap64),
        ScratchLvlSizesOk ⟨info, a0, a1, cnt, cap, hc⟩ →
        u32Le cap cnt = false →
        let idx := cnt.toNat
        let id := mkScratchHandle idx
        let s' : ScratchLevelSoA :=
          ⟨info.setIfInBounds idx (packLvlInfo (tag &&& 0x0F) (flags &&& 0x0F)),
           a0.setIfInBounds idx (x ||| 0),
           a1.setIfInBounds idx (y ||| 0),
           cnt + 1, cap, hcWrap hc id⟩
        ScratchLvlSizesOk s' ∧
        ScratchLvlExt ⟨info, a0, a1, cnt, cap, hc⟩ s' ∧
        isScratchHandle id = true ∧
        scratchIndex id < s'.count.toNat ∧
        s'.tagAt (scratchIndex id) = tag &&& (0x0F : UInt32) ∧
        s'.arg0At (scratchIndex id) = x ∧
        s'.arg1At (scratchIndex id) = y ∧
        s'.flagsAt (scratchIndex id) = flags &&& (0x0F : UInt32) ∧
        id = mkScratchHandle cnt.toNat ∧
        s'.count.toNat = cnt.toNat + 1) := by
    intro hcWrap info a0 a1 cnt cap hc hsz' hnf
    dsimp only [ScratchLvlSizesOk] at hsz'
    rcases hsz' with ⟨hcap, hcnt, hinf, ha0, ha1⟩
    have hlt : cnt.toNat < cap.toNat := by
      by_cases h : cnt.toNat < cap.toNat
      · exact h
      · exfalso
        have ht : u32Le cap cnt = true := (u32Le_eq_true _ _).mpr (by omega)
        rw [ht] at hnf; exact Bool.noConfusion hnf
    have hadd : (cnt + (1 : UInt32)).toNat = cnt.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hsi : scratchIndex (mkScratchHandle cnt.toNat) = cnt.toNat :=
      scratchIndex_mkScratchHandle (by omega)
    have hinfAt : (info.setIfInBounds cnt.toNat (packLvlInfo (tag &&& 0x0F) (flags &&& 0x0F))).getD cnt.toNat 0 ||| 0 =
        packLvlInfo (tag &&& 0x0F) (flags &&& 0x0F) := by
      rw [array_getD_eq_getElem! _ _ _ (by simp [hinf]; omega),
          array_setIfInBounds_getElem! info cnt.toNat cnt.toNat _ (by rw [hinf]; omega)]
      simp
    have ht0f : ((tag &&& (0x0F : UInt32)) &&& (0x0F : UInt32)) = tag &&& (0x0F : UInt32) := by
      apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i _; simp
    have hf0f : ((flags &&& (0x0F : UInt32)) &&& (0x0F : UInt32)) = flags &&& (0x0F : UInt32) := by
      apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i _; simp
    refine ⟨⟨hcap, by dsimp only; rw [hadd]; omega, by simp [hinf], by simp [ha0], by simp [ha1]⟩,
            ⟨rfl, by dsimp only; rw [hadd]; omega, ?_, ?_, ?_⟩,
            isScratchHandle_mkScratchHandle cnt.toNat, by dsimp only; rw [hsi, hadd]; omega,
            ?_, ?_, ?_, ?_, rfl, hadd⟩
    · intro i hi; unfold ScratchLevelSoA.infoAt; dsimp only at hi ⊢
      rw [array_getD_eq_getElem! _ i _ (by simp [hinf]; omega),
          array_getD_eq_getElem! _ i _ (by rw [hinf]; omega),
          array_setIfInBounds_getElem! info cnt.toNat i _ (by rw [hinf]; omega)]
      simp [Nat.ne_of_lt hi]
    · intro i hi; unfold ScratchLevelSoA.arg0At; dsimp only at hi ⊢
      rw [array_getD_eq_getElem! _ i _ (by simp [ha0]; omega),
          array_getD_eq_getElem! _ i _ (by rw [ha0]; omega),
          array_setIfInBounds_getElem! a0 cnt.toNat i _ (by rw [ha0]; omega)]
      simp [Nat.ne_of_lt hi]
    · intro i hi; unfold ScratchLevelSoA.arg1At; dsimp only at hi ⊢
      rw [array_getD_eq_getElem! _ i _ (by simp [ha1]; omega),
          array_getD_eq_getElem! _ i _ (by rw [ha1]; omega),
          array_setIfInBounds_getElem! a1 cnt.toNat i _ (by rw [ha1]; omega)]
      simp [Nat.ne_of_lt hi]
    · unfold ScratchLevelSoA.tagAt ScratchLevelSoA.infoAt; rw [hsi]; dsimp only
      rw [hinfAt, lvlInfoTag_packLvlInfo, ht0f]
    · unfold ScratchLevelSoA.arg0At; rw [hsi]; dsimp only
      rw [array_getD_eq_getElem! _ _ _ (by simp [ha0]; omega),
          array_setIfInBounds_getElem! a0 cnt.toNat cnt.toNat _ (by rw [ha0]; omega)]; simp
    · unfold ScratchLevelSoA.arg1At; rw [hsi]; dsimp only
      rw [array_getD_eq_getElem! _ _ _ (by simp [ha1]; omega),
          array_setIfInBounds_getElem! a1 cnt.toNat cnt.toNat _ (by rw [ha1]; omega)]; simp
    · unfold ScratchLevelSoA.flagsAt ScratchLevelSoA.infoAt; rw [hsi]; dsimp only
      rw [hinfAt, lvlInfoFlags_packLvlInfo, hf0f]
  rcases s with ⟨info, a0, a1, cnt, cap, hc⟩
  unfold ScratchLevelSoA.internRaw
  dsimp only
  split
  · rename_i hhit
    generalize hc.getSessionRaw (packTagPair30 (tag &&& 0x0F).toUInt8 (x ||| 0) (y ||| 0)) epoch = hit at hhit ⊢
    have hscr : isScratchHandle hit = true :=
      (Bool.and_eq_true _ _).mp hhit |>.2
    split
    · rename_i hok
      intro _
      have h1 := (Bool.and_eq_true _ _).mp hok
      have h2 := (Bool.and_eq_true _ _).mp h1.1
      have h3 := (Bool.and_eq_true _ _).mp h2.1
      have hlt : scratchIndex hit < cnt.toNat := (nat_blt_eq_true _ _).mp h3.1
      have htg : ScratchLevelSoA.tagAt ⟨info, a0, a1, cnt, cap, hc⟩ (scratchIndex hit) = tag &&& 0x0F :=
        (beqU32_eq_true _ _).mp h3.2
      have hx0 : ScratchLevelSoA.arg0At ⟨info, a0, a1, cnt, cap, hc⟩ (scratchIndex hit) = x := by
        have h := (beqU32_eq_true _ (x ||| 0)).mp h2.2
        rw [u32_or_zero] at h; exact h
      have hy0 : ScratchLevelSoA.arg1At ⟨info, a0, a1, cnt, cap, hc⟩ (scratchIndex hit) = y := by
        have h := (beqU32_eq_true _ (y ||| 0)).mp h1.2
        rw [u32_or_zero] at h; exact h
      exact ⟨hsz, ScratchLvlExt.refl _, hscr, hlt, htg, hx0, hy0, Or.inl ⟨rfl, hlt⟩⟩
    · split
      · intro hs; rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs
      · rename_i hnf
        have hnf' : u32Le cap cnt = false := by
          cases hb : u32Le cap cnt with | false => rfl | true => exact absurd hb hnf
        intro _
        obtain ⟨a, b, c, d, e, f, g, h, i, j⟩ := hAlloc (fun h _ => h) info a0 a1 cnt cap hc hsz hnf'
        exact ⟨a, b, c, d, e, f, g, Or.inr ⟨h, i, j⟩⟩
  · split
    · intro hs; rw [isSentinel32_fallback] at hs; exact Bool.noConfusion hs
    · rename_i hnf
      have hnf' : u32Le cap cnt = false := by
        cases hb : u32Le cap cnt with | false => rfl | true => exact absurd hb hnf
      intro _
      obtain ⟨a, b, c, d, e, f, g, h, i, j⟩ :=
        hAlloc (fun h id => h.insertSession (packTagPair30 (tag &&& 0x0F).toUInt8 (x ||| 0) (y ||| 0)) id epoch)
          info a0 a1 cnt cap hc hsz hnf'
      exact ⟨a, b, c, d, e, f, g, Or.inr ⟨h, i, j⟩⟩

theorem mkLvlRaw_spec (a : ConIxArena) (tag x y flags epoch : UInt32) (hi : ArenaLvlInv a) :
    let (a', id) := a.mkLvlRaw tag x y flags epoch
    isSentinel32 id = false →
    ArenaExt a a' ∧
    a'.scratchExprs = a.scratchExprs ∧
    ScratchLvlSizesOk a'.scratchLvls ∧
    LiveLvlHandle a' id ∧
    a'.lvlTag id = tag &&& (0x0F : UInt32) ∧
    a'.lvlArg0 id = x ∧
    a'.lvlArg1 id = y ∧
    ((a' = a ∧ LiveLvlHandle a id) ∨
     (a'.lvlFlags id = flags &&& (0x0F : UInt32) ∧
      id = mkScratchHandle a.scratchLvls.count.toNat ∧
      a'.scratchLvls.count.toNat = a.scratchLvls.count.toNat + 1)) := by
  have hScrBranch : ∀ (hns : isSentinel32 (a.scratchLvls.internRaw tag x y flags epoch).2 = false),
      let (sl', id) := a.scratchLvls.internRaw tag x y flags epoch
      let a' : ConIxArena := ⟨a.envBox, sl', a.scratchExprs⟩
      ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ScratchLvlSizesOk a'.scratchLvls ∧
      LiveLvlHandle a' id ∧ a'.lvlTag id = tag &&& 0x0F ∧ a'.lvlArg0 id = x ∧ a'.lvlArg1 id = y ∧
      ((a' = a ∧ LiveLvlHandle a id) ∨
       (a'.lvlFlags id = flags &&& 0x0F ∧
        id = mkScratchHandle a.scratchLvls.count.toNat ∧
        a'.scratchLvls.count.toNat = a.scratchLvls.count.toNat + 1)) := by
    intro hns
    have hsp := scratchLvl_internRaw_spec a.scratchLvls tag x y flags epoch hi.sizesOk
    cases hret : a.scratchLvls.internRaw tag x y flags epoch with
    | mk sl' id =>
      rw [hret] at hsp hns
      dsimp only at hsp hns ⊢
      obtain ⟨hsz', hext, hscr, hlt, htg, ha0, ha1, hdisj⟩ := hsp hns
      refine ⟨⟨rfl, hext, ScratchExprExt.refl _⟩, rfl, hsz',
              by unfold LiveLvlHandle; simp [hscr, hlt],
              by unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hscr]; exact htg,
              by unfold ConIxArena.lvlArg0; simp [hscr]; exact ha0,
              by unfold ConIxArena.lvlArg1; simp [hscr]; exact ha1, ?_⟩
      rcases hdisj with ⟨hseq, hlt0⟩ | ⟨hfl, hid, hcnt⟩
      · left
        refine ⟨by cases a; dsimp only at hseq ⊢; congr 1,
                by unfold LiveLvlHandle; simp [hscr, hlt0]⟩
      · right
        refine ⟨by unfold ConIxArena.lvlFlags ConIxArena.lvlInfo; simp [hscr]; exact hfl,
                hid, hcnt⟩
  unfold ConIxArena.mkLvlRaw
  dsimp only
  split
  · split
    · rename_i hhit
      intro _
      generalize a.env.levels.hc.getRaw (packTagPair29 tag.toUInt8 x y) = hit at hhit ⊢
      have h1 := (Bool.and_eq_true _ _).mp hhit
      have h2 := (Bool.and_eq_true _ _).mp h1.1
      have h3 := (Bool.and_eq_true _ _).mp h2.1
      have h4 := (Bool.and_eq_true _ _).mp h3.1
      have hlt : hit.toNat < a.env.levels.info.size := (nat_blt_eq_true _ _).mp h4.2
      have hnotscr : isScratchHandle hit = false :=
        isScratchHandle_false_of_lt_maxPhaseA (Nat.lt_trans hlt hi.envMax)
      have hlive : LiveLvlHandle a hit := by
        unfold LiveLvlHandle; simp [hnotscr, hlt]
      have htgEq : a.env.levels.tagAt hit.toNat = tag :=
        (beqU32_eq_true _ _).mp h3.2
      have htagMask : tag &&& (0x0F : UInt32) = tag := by
        rw [← htgEq]; unfold EnvLevelSoA.tagAt lvlInfoTag
        apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i _; simp
      refine ⟨ArenaExt.refl a, rfl, hi.sizesOk, hlive, ?_, ?_, ?_, Or.inl ⟨rfl, hlive⟩⟩
      · unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hnotscr]
        rw [htagMask]; exact htgEq
      · unfold ConIxArena.lvlArg0; simp [hnotscr]; exact (beqU32_eq_true _ _).mp h2.2
      · unfold ConIxArena.lvlArg1; simp [hnotscr]; exact (beqU32_eq_true _ _).mp h1.2
    · intro hns; exact hScrBranch hns
  · intro hns; exact hScrBranch hns

private theorem arenaLvlInv_extend {a a' : ConIxArena} {id : LevelId} {Lnew : Level}
    (hi : ArenaLvlInv a) (hext : ArenaExt a a') (hsz' : ScratchLvlSizesOk a'.scratchLvls)
    (hid : id = mkScratchHandle a.scratchLvls.count.toNat)
    (hcnt : a'.scratchLvls.count.toNat = a.scratchLvls.count.toNat + 1)
    (hden : LvlDenotes a' id Lnew)
    (hchSucc : a'.lvlTag id = ltagSucc → LiveLvlHandle a' (a'.lvlArg0 id))
    (hchBin : (a'.lvlTag id = ltagMax ∨ a'.lvlTag id = ltagIMax) →
      LiveLvlHandle a' (a'.lvlArg0 id) ∧ LiveLvlHandle a' (a'.lvlArg1 id))
    (haz : a'.lvlIsAlwaysZero id = true → ∀ φ, Level.eval φ Lnew = 0)
    (hnz : a'.lvlIsNeverZero id = true → ∀ φ, 0 < Level.eval φ Lnew)
    (hnp : a'.lvlHasParam id = false → ∀ φ₁ φ₂, Level.eval φ₁ Lnew = Level.eval φ₂ Lnew) :
    ArenaLvlInv a' := by
  have hclt : a.scratchLvls.count.toNat < a.scratchLvls.cap.toNat := by
    have := hsz'.2.1; rw [hext.lvlExt.cap_eq] at this; omega
  have hsi : scratchIndex id = a.scratchLvls.count.toNat := by
    rw [hid]; exact scratchIndex_mkScratchHandle (by have := hi.sizesOk.1; omega)
  have hscrId : isScratchHandle id = true := by rw [hid]; exact isScratchHandle_mkScratchHandle _
  have hsame : ∀ u : LevelId, isScratchHandle u = true → scratchIndex u = a.scratchLvls.count.toNat →
      a'.lvlInfo u = a'.lvlInfo id ∧ a'.lvlTag u = a'.lvlTag id ∧
      a'.lvlFlags u = a'.lvlFlags id ∧ a'.lvlArg0 u = a'.lvlArg0 id ∧ a'.lvlArg1 u = a'.lvlArg1 id := by
    intro u hsu hiu
    have hiEq : a'.lvlInfo u = a'.lvlInfo id := by
      unfold ConIxArena.lvlInfo; simp [hsu, hscrId, hiu, hsi]
    refine ⟨hiEq, by unfold ConIxArena.lvlTag; rw [hiEq], by unfold ConIxArena.lvlFlags; rw [hiEq],
            by unfold ConIxArena.lvlArg0; simp [hsu, hscrId, hiu, hsi],
            by unfold ConIxArena.lvlArg1; simp [hsu, hscrId, hiu, hsi]⟩
  have hliveCases : ∀ u : LevelId, LiveLvlHandle a' u →
      LiveLvlHandle a u ∨ (isScratchHandle u = true ∧ scratchIndex u = a.scratchLvls.count.toNat) := by
    intro u hl
    unfold LiveLvlHandle at hl ⊢
    cases hs : isScratchHandle u with
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      left; rw [← hext.env_eq_get]; exact hl
    | true =>
      simp only [hs, ↓reduceIte] at hl ⊢
      by_cases heq : scratchIndex u = a.scratchLvls.count.toNat
      · exact Or.inr ⟨trivial, heq⟩
      · exact Or.inl (by omega)
  refine ⟨by rw [hext.env_eq_get]; exact hi.envZeroPos,
          by rw [hext.env_eq_get]; exact hi.envMax,
          by rw [hext.env_eq_get]; exact hi.envTag0,
          hsz', ?_, ?_⟩
  · intro u hl
    rcases hliveCases u hl with hla | ⟨hsu, hiu⟩
    · refine ⟨fun ht => by
        rw [hext.lvlArg0_eq hla]; exact hext.liveLvl_mono ((hi.closed u hla).1 (by rw [← hext.lvlTag_eq hla]; exact ht)),
        fun ht => by
          have ⟨c0, c1⟩ := (hi.closed u hla).2 (by rw [← hext.lvlTag_eq hla]; exact ht)
          rw [hext.lvlArg0_eq hla, hext.lvlArg1_eq hla]
          exact ⟨hext.liveLvl_mono c0, hext.liveLvl_mono c1⟩⟩
    · obtain ⟨_, ht, _, h0, h1⟩ := hsame u hsu hiu
      rw [ht, h0, h1]; exact ⟨hchSucc, hchBin⟩
  · intro u L hdu
    rcases hliveCases u hdu.live with hla | ⟨hsu, hiu⟩
    · have hda := lvlDenotes_restrict hext hi.closed hdu hla
      have ⟨f1, f2, f3⟩ := hi.flagsSound hda
      have hfl : a'.lvlFlags u = a.lvlFlags u := hext.lvlFlags_eq hla
      refine ⟨fun h => f1 (by unfold ConIxArena.lvlIsAlwaysZero at h ⊢; rw [← hfl]; exact h),
              fun h => f2 (by unfold ConIxArena.lvlIsNeverZero at h ⊢; rw [← hfl]; exact h),
              fun h => f3 (by unfold ConIxArena.lvlHasParam at h ⊢; rw [← hfl]; exact h)⟩
    · obtain ⟨_, ht, hfl, h0, h1⟩ := hsame u hsu hiu
      have hdu' : LvlDenotes a' id L := lvlDenotes_of_same_slot hden.live ht.symm h0.symm h1.symm hdu
      obtain rfl := hdu'.det hden
      refine ⟨fun h => haz (by unfold ConIxArena.lvlIsAlwaysZero at h ⊢; rw [← hfl]; exact h),
              fun h => hnz (by unfold ConIxArena.lvlIsNeverZero at h ⊢; rw [← hfl]; exact h),
              fun h => hnp (by unfold ConIxArena.lvlHasParam at h ⊢; rw [← hfl]; exact h)⟩

private theorem u32_flag_bit_true {fl bit : UInt32} {k : Nat} (hk : k < 4) (hb : bit.toNat = 2 ^ k) :
    (((fl &&& (0x0F : UInt32)) &&& bit) != (0 : UInt32)) = ((fl &&& bit) != (0 : UInt32)) := by
  rw [u32_and_bit_ne_zero _ bit k (by omega) hb, u32_and_bit_ne_zero fl bit k (by omega) hb,
      UInt32.toNat_and, Nat.testBit_and]
  have : Nat.testBit (0x0F : UInt32).toNat k = true := by
    change Nat.testBit (2 ^ 4 - 1) k = true; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
  rw [this, Bool.and_true]

theorem mkLvlZero_spec (a : ConIxArena) (hi : ArenaLvlInv a) :
    let (a', r) := a.mkLvlZero
    ArenaExt a a' ∧ ArenaLvlInv a' ∧ LvlDenotes a' r .zero :=
  ⟨ArenaExt.refl a, hi, hi.zero_denotes⟩

theorem mkLvlSucc_spec (a : ConIxArena) (u epoch : UInt32) {L : Level}
    (hi : ArenaLvlInv a) (hu : LvlDenotes a u L) :
    let (a', r) := a.mkLvlSucc u epoch
    isSentinel32 r = false →
    ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ArenaLvlInv a' ∧ LvlDenotes a' r (.succ L) := by
  unfold ConIxArena.mkLvlSucc
  intro hns
  have hsp := mkLvlRaw_spec a ltagSucc u 0 ((a.lvlFlags u &&& lflagHasParam) ||| lflagNeverZero) epoch hi hns
  obtain ⟨hext, hexpr, hsz', hlive, htg, ha0, _, hdisj⟩ := hsp
  have htg' : _ = ltagSucc := htg.trans (by decide)
  have hden : LvlDenotes _ _ (.succ L) := .succ hlive htg' ha0 (hu.mono hext)
  refine ⟨hext, hexpr, ?_, hden⟩
  rcases hdisj with ⟨haeq, _⟩ | ⟨hfl, hid, hcnt⟩
  · rw [haeq]; exact hi
  · refine arenaLvlInv_extend hi hext hsz' hid hcnt hden
      (fun _ => by rw [ha0]; exact (hu.mono hext).live)
      (fun h => by rw [htg'] at h; rcases h with h | h <;> exact absurd h (by decide))
      ?haz ?hnz ?hnp
    · intro haz
      unfold ConIxArena.lvlIsAlwaysZero at haz
      rw [hfl, u32_flag_bit_true (k := 1) (by omega) (by decide)] at haz
      rw [u32_and_bit_ne_zero _ lflagAlwaysZero 1 (by omega) (by decide)] at haz
      rw [UInt32.toNat_or, Nat.testBit_or, UInt32.toNat_and, Nat.testBit_and] at haz
      have h1 : Nat.testBit lflagHasParam.toNat 1 = false := by decide
      have h2 : Nat.testBit lflagNeverZero.toNat 1 = false := by decide
      rw [h1, h2] at haz; simp at haz
    · intro _ φ; simp [Level.eval]
    · intro hnp φ₁ φ₂
      unfold ConIxArena.lvlHasParam at hnp
      rw [hfl, u32_flag_bit_true (k := 0) (by omega) (by decide)] at hnp
      rw [u32_and_bit_ne_zero _ lflagHasParam 0 (by omega) (by decide)] at hnp
      rw [UInt32.toNat_or, Nat.testBit_or, UInt32.toNat_and, Nat.testBit_and] at hnp
      have h1 : Nat.testBit lflagHasParam.toNat 0 = true := by decide
      have h2 : Nat.testBit lflagNeverZero.toNat 0 = false := by decide
      rw [h1, h2, Bool.and_true, Bool.or_false] at hnp
      have hnpu : a.lvlHasParam u = false := by
        unfold ConIxArena.lvlHasParam
        rw [u32_and_bit_ne_zero _ lflagHasParam 0 (by omega) (by decide)]; exact hnp
      simp [Level.eval, (hi.flagsSound hu).2.2 hnpu φ₁ φ₂]

theorem mkLvlParam_spec (a : ConIxArena) (p epoch : UInt32) (hi : ArenaLvlInv a) :
    let (a', r) := a.mkLvlParam p epoch
    isSentinel32 r = false →
    ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ArenaLvlInv a' ∧
    LvlDenotes a' r (.param p.toNat) := by
  unfold ConIxArena.mkLvlParam
  intro hns
  have hsp := mkLvlRaw_spec a ltagParam p 0 lflagHasParam epoch hi hns
  obtain ⟨hext, hexpr, hsz', hlive, htg, ha0, _, hdisj⟩ := hsp
  have htg' : _ = ltagParam := htg.trans (by decide)
  have hden : LvlDenotes _ _ (.param p.toNat) := .param hlive htg' ha0
  refine ⟨hext, hexpr, ?_, hden⟩
  rcases hdisj with ⟨haeq, _⟩ | ⟨hfl, hid, hcnt⟩
  · rw [haeq]; exact hi
  · refine arenaLvlInv_extend hi hext hsz' hid hcnt hden
      (fun h => by rw [htg'] at h; exact absurd h (by decide))
      (fun h => by rw [htg'] at h; rcases h with h | h <;> exact absurd h (by decide))
      ?haz ?hnz ?hnp
    · intro haz; unfold ConIxArena.lvlIsAlwaysZero at haz
      rw [hfl] at haz; exfalso; exact Bool.noConfusion ((by decide : _ = false).symm.trans haz)
    · intro hnz; unfold ConIxArena.lvlIsNeverZero at hnz
      rw [hfl] at hnz; exfalso; exact Bool.noConfusion ((by decide : _ = false).symm.trans hnz)
    · intro hnp; unfold ConIxArena.lvlHasParam at hnp
      rw [hfl] at hnp; exfalso; exact Bool.noConfusion ((by decide : _ = true).symm.trans hnp)

private theorem lvlMax_mkRaw_spec (a : ConIxArena) (u v epoch : UInt32) {Lu Lv : Level}
    (hi : ArenaLvlInv a) (hu : LvlDenotes a u Lu) (hv : LvlDenotes a v Lv)
    (includeAZ : Bool) :
    let fu := a.lvlFlags u
    let fv := a.lvlFlags v
    let fl :=
      if includeAZ then
        ((fu ||| fv) &&& (lflagHasParam ||| lflagNeverZero)) ||| ((fu &&& fv) &&& lflagAlwaysZero)
      else
        (fu ||| fv) &&& (lflagHasParam ||| lflagNeverZero)
    let (a', r) := a.mkLvlRaw ltagMax u v fl epoch
    isSentinel32 r = false →
    ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ArenaLvlInv a' ∧
    LvlDenotes a' r (.max Lu Lv) := by
  intro fu fv fl
  intro hns
  have hsp := mkLvlRaw_spec a ltagMax u v fl epoch hi hns
  obtain ⟨hext, hexpr, hsz', hlive, htg, ha0, ha1, hdisj⟩ := hsp
  have htg' : _ = ltagMax := htg.trans (by decide)
  have hden : LvlDenotes _ _ (.max Lu Lv) := .max hlive htg' ha0 ha1 (hu.mono hext) (hv.mono hext)
  refine ⟨hext, hexpr, ?_, hden⟩
  rcases hdisj with ⟨haeq, _⟩ | ⟨hfl, hid, hcnt⟩
  · rw [haeq]; exact hi
  · refine arenaLvlInv_extend hi hext hsz' hid hcnt hden
      (fun h => by rw [htg'] at h; exact absurd h (by decide))
      (fun _ => ⟨by rw [ha0]; exact (hu.mono hext).live, by rw [ha1]; exact (hv.mono hext).live⟩)
      ?haz ?hnz ?hnp
    · intro haz φ
      unfold ConIxArena.lvlIsAlwaysZero at haz
      rw [hfl, u32_flag_bit_true (k := 1) (by omega) (by decide),
          u32_and_bit_ne_zero _ lflagAlwaysZero 1 (by omega) (by decide)] at haz
      cases includeAZ with
      | false =>
        simp only [fl, fu, fv, Bool.false_eq_true, ↓reduceIte, UInt32.toNat_and, Nat.testBit_and,
          UInt32.toNat_or, Nat.testBit_or] at haz
        have h1 : Nat.testBit lflagHasParam.toNat 1 = false := by decide
        have h2 : Nat.testBit lflagNeverZero.toNat 1 = false := by decide
        rw [h1, h2] at haz; simp at haz
      | true =>
        simp only [fl, fu, fv, ↓reduceIte, UInt32.toNat_or, Nat.testBit_or,
          UInt32.toNat_and, Nat.testBit_and] at haz
        have h1 : Nat.testBit lflagHasParam.toNat 1 = false := by decide
        have h2 : Nat.testBit lflagNeverZero.toNat 1 = false := by decide
        have h3 : Nat.testBit lflagAlwaysZero.toNat 1 = true := by decide
        rw [h1, h2, h3] at haz
        simp only [Bool.or_false, Bool.and_false, Bool.false_or, Bool.and_true] at haz
        have ⟨hz1, hz2⟩ := (Bool.and_eq_true _ _).mp haz
        have hazu : a.lvlIsAlwaysZero u = true := by
          unfold ConIxArena.lvlIsAlwaysZero
          rw [u32_and_bit_ne_zero _ lflagAlwaysZero 1 (by omega) (by decide)]; exact hz1
        have hazv : a.lvlIsAlwaysZero v = true := by
          unfold ConIxArena.lvlIsAlwaysZero
          rw [u32_and_bit_ne_zero _ lflagAlwaysZero 1 (by omega) (by decide)]; exact hz2
        simp [Level.eval, (hi.flagsSound hu).1 hazu φ, (hi.flagsSound hv).1 hazv φ]
    · intro hnz φ
      unfold ConIxArena.lvlIsNeverZero at hnz
      rw [hfl, u32_flag_bit_true (k := 2) (by omega) (by decide),
          u32_and_bit_ne_zero _ lflagNeverZero 2 (by omega) (by decide)] at hnz
      have hor : Nat.testBit fu.toNat 2 = true ∨ Nat.testBit fv.toNat 2 = true := by
        cases includeAZ with
        | false =>
          simp only [fl, Bool.false_eq_true, ↓reduceIte, UInt32.toNat_and, Nat.testBit_and,
            UInt32.toNat_or, Nat.testBit_or] at hnz
          have h1 : Nat.testBit lflagHasParam.toNat 2 = false := by decide
          have h2 : Nat.testBit lflagNeverZero.toNat 2 = true := by decide
          rw [h1, h2] at hnz; simp only [Bool.false_or, Bool.and_true] at hnz
          exact (Bool.or_eq_true _ _).mp hnz
        | true =>
          simp only [fl, ↓reduceIte, UInt32.toNat_or, Nat.testBit_or,
            UInt32.toNat_and, Nat.testBit_and] at hnz
          have h1 : Nat.testBit lflagHasParam.toNat 2 = false := by decide
          have h2 : Nat.testBit lflagNeverZero.toNat 2 = true := by decide
          have h3 : Nat.testBit lflagAlwaysZero.toNat 2 = false := by decide
          rw [h1, h2, h3] at hnz
          simp only [Bool.false_or, Bool.and_true, Bool.and_false, Bool.or_false] at hnz
          exact (Bool.or_eq_true _ _).mp hnz
      simp only [Level.eval]
      rcases hor with h1 | h2
      · have hnzu : a.lvlIsNeverZero u = true := by
          unfold ConIxArena.lvlIsNeverZero
          rw [u32_and_bit_ne_zero _ lflagNeverZero 2 (by omega) (by decide)]; exact h1
        have := (hi.flagsSound hu).2.1 hnzu φ; omega
      · have hnzv : a.lvlIsNeverZero v = true := by
          unfold ConIxArena.lvlIsNeverZero
          rw [u32_and_bit_ne_zero _ lflagNeverZero 2 (by omega) (by decide)]; exact h2
        have := (hi.flagsSound hv).2.1 hnzv φ; omega
    · intro hnp φ₁ φ₂
      unfold ConIxArena.lvlHasParam at hnp
      rw [hfl, u32_flag_bit_true (k := 0) (by omega) (by decide),
          u32_and_bit_ne_zero _ lflagHasParam 0 (by omega) (by decide)] at hnp
      have hboth : Nat.testBit fu.toNat 0 = false ∧ Nat.testBit fv.toNat 0 = false := by
        cases includeAZ with
        | false =>
          simp only [fl, Bool.false_eq_true, ↓reduceIte, UInt32.toNat_and, Nat.testBit_and,
            UInt32.toNat_or, Nat.testBit_or] at hnp
          have h1 : Nat.testBit lflagHasParam.toNat 0 = true := by decide
          have h2 : Nat.testBit lflagNeverZero.toNat 0 = false := by decide
          rw [h1, h2] at hnp; simp only [Bool.true_or, Bool.and_true] at hnp
          exact (Bool.or_eq_false_iff.mp hnp)
        | true =>
          simp only [fl, ↓reduceIte, UInt32.toNat_or, Nat.testBit_or,
            UInt32.toNat_and, Nat.testBit_and] at hnp
          have h1 : Nat.testBit lflagHasParam.toNat 0 = true := by decide
          have h2 : Nat.testBit lflagNeverZero.toNat 0 = false := by decide
          have h3 : Nat.testBit lflagAlwaysZero.toNat 0 = false := by decide
          rw [h1, h2, h3] at hnp
          simp only [Bool.and_true, Bool.and_false, Bool.or_false] at hnp
          exact (Bool.or_eq_false_iff.mp hnp)
      have hnpu : a.lvlHasParam u = false := by
        unfold ConIxArena.lvlHasParam
        rw [u32_and_bit_ne_zero _ lflagHasParam 0 (by omega) (by decide)]; exact hboth.1
      have hnpv : a.lvlHasParam v = false := by
        unfold ConIxArena.lvlHasParam
        rw [u32_and_bit_ne_zero _ lflagHasParam 0 (by omega) (by decide)]; exact hboth.2
      simp [Level.eval, (hi.flagsSound hu).2.2 hnpu φ₁ φ₂, (hi.flagsSound hv).2.2 hnpv φ₁ φ₂]

theorem mkLvlMaxCore_spec : ∀ (fuel : Nat) (a : ConIxArena) (u v epoch : UInt32) {Lu Lv : Level},
    ArenaLvlInv a → LvlDenotes a u Lu → LvlDenotes a v Lv →
    let (a', r) := ConIxArena.mkLvlMaxCore fuel a u v epoch
    isSentinel32 r = false →
    ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ArenaLvlInv a' ∧
    ∃ Lr, LvlDenotes a' r Lr ∧ LevelEquiv Lr (.max Lu Lv)
  | 0, a, u, v, epoch, Lu, Lv, hi, hu, hv => by
    unfold ConIxArena.mkLvlMaxCore; intro hns
    obtain ⟨hext, hexpr, hi', hd⟩ := lvlMax_mkRaw_spec a u v epoch hi hu hv true hns
    exact ⟨hext, hexpr, hi', _, hd, fun _ => rfl⟩
  | fuel + 1, a, u, v, epoch, Lu, Lv, hi, hu, hv => by
    unfold ConIxArena.mkLvlMaxCore
    by_cases huv : (u == v) = true
    · simp only [huv, ↓reduceIte]; intro _
      obtain rfl := (beqU32_eq_true _ _).mp huv
      obtain rfl := hu.det hv
      exact ⟨ArenaExt.refl a, trivial, hi, Lu, hu, fun φ => by simp [Level.eval]⟩
    · have huvf : (u == v) = false := eq_false_of_not_eq_true ‹_›
      simp only [huvf, Bool.false_eq_true, ↓reduceIte]
      by_cases hazu : a.lvlIsAlwaysZero u = true
      · simp only [hazu, ↓reduceIte]; intro _
        exact ⟨ArenaExt.refl a, trivial, hi, Lv, hv, fun φ => by
          simp [Level.eval, (hi.flagsSound hu).1 hazu φ]⟩
      · have hazuf : a.lvlIsAlwaysZero u = false := eq_false_of_not_eq_true ‹_›
        simp only [hazuf, Bool.false_eq_true, ↓reduceIte]
        by_cases hazv : a.lvlIsAlwaysZero v = true
        · simp only [hazv, ↓reduceIte]; intro _
          exact ⟨ArenaExt.refl a, trivial, hi, Lu, hu, fun φ => by
            simp [Level.eval, (hi.flagsSound hv).1 hazv φ]⟩
        · have hazvf : a.lvlIsAlwaysZero v = false := eq_false_of_not_eq_true ‹_›
          simp only [hazvf, Bool.false_eq_true, ↓reduceIte]
          by_cases hss : (a.lvlTag u == ltagSucc && a.lvlTag v == ltagSucc) = true
          · simp only [hss, ↓reduceIte]
            have ⟨hsu, hsv⟩ := (Bool.and_eq_true _ _).mp hss
            have htu := (beqU32_eq_true _ _).mp hsu
            have htv := (beqU32_eq_true _ _).mp hsv
            cases hu with
            | succ _ _ ha0 hu0 =>
              cases hv with
              | succ _ _ hb0 hv0 =>
                rw [ha0, hb0]
                cases hrec : ConIxArena.mkLvlMaxCore fuel a _ _ epoch with
                | mk a1 m =>
                  dsimp only
                  by_cases hm : isSentinel32 m = true
                  · simp only [hm, ↓reduceIte]; intro h; exact Bool.noConfusion h
                  · have hmf : isSentinel32 m = false := eq_false_of_not_eq_true ‹_›
                    simp only [hmf, Bool.false_eq_true, ↓reduceIte]
                    have hih := mkLvlMaxCore_spec fuel a _ _ epoch hi hu0 hv0
                    rw [hrec] at hih
                    obtain ⟨hext1, hexpr1, hi1, Lm, hmD, hmEq⟩ := hih hmf
                    intro hns2
                    obtain ⟨hext2, hexpr2, hi2, hsD⟩ := mkLvlSucc_spec a1 m epoch hi1 hmD hns2
                    refine ⟨hext1.trans hext2, hexpr2.trans hexpr1, hi2, .succ Lm, hsD, fun φ => ?_⟩
                    simp only [Level.eval, hmEq φ]; omega
              | zero _ ht' | max _ ht' _ _ _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
                rw [htv] at ht'; exact absurd ht' (by decide)
            | zero _ ht' | max _ ht' _ _ _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
              rw [htu] at ht'; exact absurd ht' (by decide)
          · have hssf : (a.lvlTag u == ltagSucc && a.lvlTag v == ltagSucc) = false := eq_false_of_not_eq_true ‹_›
            simp only [hssf, Bool.false_eq_true, ↓reduceIte]
            intro hns
            obtain ⟨hext, hexpr, hi', hd⟩ := lvlMax_mkRaw_spec a u v epoch hi hu hv false hns
            exact ⟨hext, hexpr, hi', _, hd, fun _ => rfl⟩

theorem mkLvlMax_spec (a : ConIxArena) (u v epoch : UInt32) {Lu Lv : Level}
    (hi : ArenaLvlInv a) (hu : LvlDenotes a u Lu) (hv : LvlDenotes a v Lv) :
    let (a', r) := a.mkLvlMax u v epoch
    isSentinel32 r = false →
    ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ArenaLvlInv a' ∧
    ∃ Lr, LvlDenotes a' r Lr ∧ LevelEquiv Lr (.max Lu Lv) :=
  mkLvlMaxCore_spec 64 a u v epoch hi hu hv

theorem mkLvlIMax_spec (a : ConIxArena) (u v epoch : UInt32) {Lu Lv : Level}
    (hi : ArenaLvlInv a) (hu : LvlDenotes a u Lu) (hv : LvlDenotes a v Lv) :
    let (a', r) := a.mkLvlIMax u v epoch
    isSentinel32 r = false →
    ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ArenaLvlInv a' ∧
    ∃ Lr, LvlDenotes a' r Lr ∧ LevelEquiv Lr (.imax Lu Lv) := by
  unfold ConIxArena.mkLvlIMax
  by_cases hazv : a.lvlIsAlwaysZero v = true
  · simp only [hazv, ↓reduceIte]; intro _
    exact ⟨ArenaExt.refl a, trivial, hi, .zero, hi.zero_denotes, fun φ => by
      simp [Level.eval, (hi.flagsSound hv).1 hazv φ]⟩
  · have hazvf : a.lvlIsAlwaysZero v = false := eq_false_of_not_eq_true ‹_›
    simp only [hazvf, Bool.false_eq_true, ↓reduceIte]
    by_cases hnzv : a.lvlIsNeverZero v = true
    · simp only [hnzv, ↓reduceIte]; intro hns
      obtain ⟨hext, hexpr, hi', Lr, hrD, hrEq⟩ := mkLvlMax_spec a u v epoch hi hu hv hns
      refine ⟨hext, hexpr, hi', Lr, hrD, fun φ => ?_⟩
      have hpos := (hi.flagsSound hv).2.1 hnzv φ
      rw [hrEq φ]; simp [Level.eval, Nat.ne_of_gt hpos]
    · have hnzvf : a.lvlIsNeverZero v = false := eq_false_of_not_eq_true ‹_›
      simp only [hnzvf, Bool.false_eq_true, ↓reduceIte]
      by_cases hazu : a.lvlIsAlwaysZero u = true
      · simp only [hazu, ↓reduceIte]; intro _
        refine ⟨ArenaExt.refl a, trivial, hi, Lv, hv, fun φ => ?_⟩
        simp only [Level.eval, (hi.flagsSound hu).1 hazu φ]
        by_cases h0 : Level.eval φ Lv = 0 <;> simp [h0]
      · have hazuf : a.lvlIsAlwaysZero u = false := eq_false_of_not_eq_true ‹_›
        simp only [hazuf, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : (a.lvlTag u == ltagSucc && a.lvlIsAlwaysZero (a.lvlArg0 u)) = true
        · simp only [h1, ↓reduceIte]; intro _
          have ⟨hsu, haz0⟩ := (Bool.and_eq_true _ _).mp h1
          have htu := (beqU32_eq_true _ _).mp hsu
          cases hu with
          | succ _ _ ha0 hu0 =>
            rw [ha0] at haz0
            refine ⟨ArenaExt.refl a, trivial, hi, Lv, hv, fun φ => ?_⟩
            simp only [Level.eval, (hi.flagsSound hu0).1 haz0 φ]
            by_cases h0 : Level.eval φ Lv = 0 <;> simp [h0]; omega
          | zero _ ht' | max _ ht' _ _ _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
            rw [htu] at ht'; exact absurd ht' (by decide)
        · have h1f : (a.lvlTag u == ltagSucc && a.lvlIsAlwaysZero (a.lvlArg0 u)) = false := eq_false_of_not_eq_true ‹_›
          simp only [h1f, Bool.false_eq_true, ↓reduceIte]
          by_cases huv : (u == v) = true
          · simp only [huv, ↓reduceIte]; intro _
            obtain rfl := (beqU32_eq_true _ _).mp huv
            obtain rfl := hu.det hv
            refine ⟨ArenaExt.refl a, trivial, hi, Lu, hu, fun φ => ?_⟩
            simp only [Level.eval]
            by_cases h0 : Level.eval φ Lu = 0 <;> simp [h0]
          · have huvf : (u == v) = false := eq_false_of_not_eq_true ‹_›
            simp only [huvf, Bool.false_eq_true, ↓reduceIte]
            intro hns
            have hsp := mkLvlRaw_spec a ltagIMax u v ((a.lvlFlags u ||| a.lvlFlags v) &&& lflagHasParam) epoch hi
            cases hraw : a.mkLvlRaw ltagIMax u v ((a.lvlFlags u ||| a.lvlFlags v) &&& lflagHasParam) epoch with
            | mk a' r =>
              rw [hraw] at hsp hns; dsimp only at hsp hns ⊢
              obtain ⟨hext, hexpr, hsz', hlive, htg, ha0, ha1, hdisj⟩ := hsp hns
              have htg' : a'.lvlTag r = ltagIMax := htg.trans (by decide)
              have hden : LvlDenotes a' r (.imax Lu Lv) := .imax hlive htg' ha0 ha1 (hu.mono hext) (hv.mono hext)
              refine ⟨hext, hexpr, ?_, .imax Lu Lv, hden, fun _ => rfl⟩
              rcases hdisj with ⟨haeq, _⟩ | ⟨hfl, hid, hcnt⟩
              · rw [haeq]; exact hi
              · refine arenaLvlInv_extend hi hext hsz' hid hcnt hden
                  (fun h => by rw [htg'] at h; exact absurd h (by decide))
                  (fun _ => ⟨by rw [ha0]; exact (hu.mono hext).live, by rw [ha1]; exact (hv.mono hext).live⟩)
                  ?haz ?hnz ?hnp
                · intro haz; unfold ConIxArena.lvlIsAlwaysZero at haz
                  rw [hfl, u32_flag_bit_true (k := 1) (by omega) (by decide),
                      u32_and_bit_ne_zero _ lflagAlwaysZero 1 (by omega) (by decide),
                      UInt32.toNat_and, Nat.testBit_and] at haz
                  have : Nat.testBit lflagHasParam.toNat 1 = false := by decide
                  rw [this, Bool.and_false] at haz; exact Bool.noConfusion haz
                · intro hnz; unfold ConIxArena.lvlIsNeverZero at hnz
                  rw [hfl, u32_flag_bit_true (k := 2) (by omega) (by decide),
                      u32_and_bit_ne_zero _ lflagNeverZero 2 (by omega) (by decide),
                      UInt32.toNat_and, Nat.testBit_and] at hnz
                  have : Nat.testBit lflagHasParam.toNat 2 = false := by decide
                  rw [this, Bool.and_false] at hnz; exact Bool.noConfusion hnz
                · intro hnp φ₁ φ₂; unfold ConIxArena.lvlHasParam at hnp
                  rw [hfl, u32_flag_bit_true (k := 0) (by omega) (by decide),
                      u32_and_bit_ne_zero _ lflagHasParam 0 (by omega) (by decide),
                      UInt32.toNat_and, Nat.testBit_and, UInt32.toNat_or, Nat.testBit_or] at hnp
                  have : Nat.testBit lflagHasParam.toNat 0 = true := by decide
                  rw [this, Bool.and_true] at hnp
                  have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hnp
                  have hnpu : a.lvlHasParam u = false := by
                    unfold ConIxArena.lvlHasParam
                    rw [u32_and_bit_ne_zero _ lflagHasParam 0 (by omega) (by decide)]; exact h1
                  have hnpv : a.lvlHasParam v = false := by
                    unfold ConIxArena.lvlHasParam
                    rw [u32_and_bit_ne_zero _ lflagHasParam 0 (by omega) (by decide)]; exact h2
                  simp [Level.eval, (hi.flagsSound hu).2.2 hnpu φ₁ φ₂, (hi.flagsSound hv).2.2 hnpv φ₁ φ₂]

/-! ## 4. Soundness of `peelLvlSucc`, `lvlZeronessPwCode`, `pwCodeSubstFromBuf`, `lvlInstFromBufGo`, `lvlSubstParamGo`, `lvlLeqCore`, & `lvlIsEquiv` -/

theorem peelLvlSuccLoop_sound (a : ConIxArena) :
    ∀ (fuel : Nat) (u : LevelId) (acc : Nat) {Lu : Level},
      LvlDenotes a u Lu →
      let (u', d) := peelLvlSuccLoop a fuel u acc
      ∃ Lu', LvlDenotes a u' Lu' ∧ ∀ φ, Level.eval φ Lu + acc = Level.eval φ Lu' + d
  | 0, u, acc, Lu, hu => ⟨Lu, hu, fun _ => rfl⟩
  | fuel + 1, u, acc, Lu, hu => by
    unfold peelLvlSuccLoop
    by_cases hs : (a.lvlTag u == ltagSucc) = true
    · simp only [hs, ↓reduceIte]
      have htu := (beqU32_eq_true _ _).mp hs
      cases hu with
      | succ _ _ ha0 hu0 =>
        rw [ha0]
        obtain ⟨Lu', hu', heq⟩ := peelLvlSuccLoop_sound a fuel _ (acc + 1) hu0
        exact ⟨Lu', hu', fun φ => by have := heq φ; simp only [Level.eval]; omega⟩
      | zero _ ht' | max _ ht' _ _ _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
        rw [htu] at ht'; exact absurd ht' (by decide)
    · have hsf : (a.lvlTag u == ltagSucc) = false := eq_false_of_not_eq_true ‹_›
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Lu, hu, fun _ => rfl⟩

theorem peelLvlSucc_sound (a : ConIxArena) (u : LevelId) {Lu : Level} (hu : LvlDenotes a u Lu) :
    let (u', d) := peelLvlSucc a u
    ∃ Lu', LvlDenotes a u' Lu' ∧ ∀ φ, Level.eval φ Lu = Level.eval φ Lu' + d := by
  obtain ⟨Lu', hu', heq⟩ := peelLvlSuccLoop_sound a 256 u 0 hu
  exact ⟨Lu', hu', fun φ => by simpa using heq φ⟩

private theorem decodePair16_encodePair16 (lo hi : UInt32) (hlo : lo.toNat < hi.toNat) (hhi : hi.toNat < 16) :
    decodePair16 (encodePair16 lo hi) = (lo, hi) ∧ (encodePair16 lo hi).toNat < 120 := by
  have hdec : ∀ (p q : Nat), p < 16 → q < 16 → p < q →
      decodePair16 (encodePair16 (UInt32.ofNat p) (UInt32.ofNat q)) = (UInt32.ofNat p, UInt32.ofNat q) ∧
      (encodePair16 (UInt32.ofNat p) (UInt32.ofNat q)).toNat < 120 := by
    intro p q hp hq hpq
    have haux : ∀ (a b : Fin 16), a.val < b.val →
        decodePair16 (encodePair16 (UInt32.ofNat a.val) (UInt32.ofNat b.val)) =
          (UInt32.ofNat a.val, UInt32.ofNat b.val) ∧
        (encodePair16 (UInt32.ofNat a.val) (UInt32.ofNat b.val)).toNat < 120 := by
      decide
    exact haux ⟨p, hp⟩ ⟨q, hq⟩ hpq
  have hloEq : UInt32.ofNat lo.toNat = lo := u32_eq_of_toNat_eq (u32_ofNat_toNat (by omega))
  have hhiEq : UInt32.ofNat hi.toNat = hi := u32_eq_of_toNat_eq (u32_ofNat_toNat (by omega))
  rw [← hloEq, ← hhiEq]
  exact hdec lo.toNat hi.toNat (by omega) hhi hlo

private theorem pwCodeOfOne_sound (p : UInt32) (hv : pwCodeValid (pwCodeOfOne p) = true) :
    decodePwCode8 (pwCodeOfOne p) = PropWhen.ifAllZero [p.toNat] := by
  unfold pwCodeOfOne at hv ⊢
  by_cases hlt : u32Lt p (128 : UInt32) = true
  · simp only [hlt, ↓reduceIte] at hv ⊢
    have hp : p.toNat < 128 := (u32Lt_eq_true _ _).mp hlt
    have hadd : (pwCodeOneBase + p).toNat = 3 + p.toNat := by
      rw [UInt32.toNat_add]; change (3 + p.toNat) % 2 ^ 32 = 3 + p.toNat; exact Nat.mod_eq_of_lt (by omega)
    have hne1 : ((pwCodeOneBase + p) == pwCodeNever) = false := by
      cases hb : ((pwCodeOneBase + p) == pwCodeNever) with
      | false => rfl
      | true => have := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hb); rw [hadd] at this; change 3 + p.toNat = 1 at this; omega
    have hne2 : ((pwCodeOneBase + p) == pwCodeAlways) = false := by
      cases hb : ((pwCodeOneBase + p) == pwCodeAlways) with
      | false => rfl
      | true => have := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hb); rw [hadd] at this; change 3 + p.toNat = 2 at this; omega
    have hge : u32Le pwCodeOneBase (pwCodeOneBase + p) = true := (u32Le_eq_true _ _).mpr (by rw [hadd]; change 3 ≤ 3 + p.toNat; omega)
    have hlt2 : u32Lt (pwCodeOneBase + p) pwCodeTwoBase = true := (u32Lt_eq_true _ _).mpr (by rw [hadd]; change 3 + p.toNat < 131; omega)
    have hsub : ((pwCodeOneBase + p) - pwCodeOneBase).toNat = p.toNat := by
      rw [u32_sub_toNat ((u32Le_eq_true _ _).mp hge), hadd]
      change 3 + p.toNat - 3 = p.toNat; omega
    unfold decodePwCode8
    simp only [hne1, hne2, hge, hlt2, Bool.false_eq_true, Bool.and_true, ↓reduceIte, hsub]
  · have hltf : u32Lt p (128 : UInt32) = false := eq_false_of_not_eq_true ‹_›
    simp only [hltf, Bool.false_eq_true, ↓reduceIte] at hv
    exact absurd hv (by decide)

private theorem pwCodeOfTwo_sound (p q : UInt32) (hv : pwCodeValid (pwCodeOfTwo p q) = true) :
    ∀ φ, (decodePwCode8 (pwCodeOfTwo p q)).holds φ = true ↔ φ p.toNat = 0 ∧ φ q.toNat = 0 := by
  unfold pwCodeOfTwo at hv ⊢
  by_cases hpq : (p == q) = true
  · simp only [hpq, ↓reduceIte] at hv ⊢
    obtain rfl := (beqU32_eq_true _ _).mp hpq
    rw [pwCodeOfOne_sound p hv]
    intro φ; simp [PropWhen.holds_ifAllZero]
  · have hpqf : (p == q) = false := eq_false_of_not_eq_true ‹_›
    simp only [hpqf, Bool.false_eq_true, ↓reduceIte] at hv ⊢
    have hne : p ≠ q := fun h => by subst h; exact Bool.noConfusion (((beqU32_eq_true p p).mpr rfl).symm.trans hpqf)
    by_cases hhi : u32Lt (u32Max p q) (16 : UInt32) = true
    · simp only [hhi, ↓reduceIte] at hv ⊢
      have hmaxLt : (u32Max p q).toNat < 16 := (u32Lt_eq_true _ _).mp hhi
      have hloLtHi : (u32Min p q).toNat < (u32Max p q).toNat := by
        unfold u32Min u32Max
        by_cases hle : u32Le p q = true
        · simp only [hle, ↓reduceIte]
          have := (u32Le_eq_true _ _).mp hle
          have hneN : p.toNat ≠ q.toNat := fun h => hne (u32_eq_of_toNat_eq h)
          omega
        · have hlef : u32Le p q = false := eq_false_of_not_eq_true ‹_›
          simp only [hlef, Bool.false_eq_true, ↓reduceIte]
          have : ¬(p.toNat ≤ q.toNat) := fun h => hle ((u32Le_eq_true _ _).mpr h)
          omega
      obtain ⟨hdp, hencLt⟩ := decodePair16_encodePair16 (u32Min p q) (u32Max p q) hloLtHi hmaxLt
      have hadd : (pwCodeTwoBase + encodePair16 (u32Min p q) (u32Max p q)).toNat =
          131 + (encodePair16 (u32Min p q) (u32Max p q)).toNat := by
        rw [UInt32.toNat_add]; change (131 + _) % 2 ^ 32 = 131 + _; exact Nat.mod_eq_of_lt (by omega)
      have hge2 : u32Le pwCodeTwoBase (pwCodeTwoBase + encodePair16 (u32Min p q) (u32Max p q)) = true :=
        (u32Le_eq_true _ _).mpr (by rw [hadd]; change 131 ≤ 131 + _; omega)
      have hlt251 : u32Lt (pwCodeTwoBase + encodePair16 (u32Min p q) (u32Max p q)) (251 : UInt32) = true :=
        (u32Lt_eq_true _ _).mpr (by rw [hadd]; change 131 + _ < 251; omega)
      have hsub : (pwCodeTwoBase + encodePair16 (u32Min p q) (u32Max p q)) - pwCodeTwoBase =
          encodePair16 (u32Min p q) (u32Max p q) := by
        apply u32_eq_of_toNat_eq
        rw [u32_sub_toNat ((u32Le_eq_true _ _).mp hge2), hadd]
        change 131 + _ - 131 = _; omega
      have hne1 : ((pwCodeTwoBase + encodePair16 (u32Min p q) (u32Max p q)) == pwCodeNever) = false := by
        cases hb : (_ == pwCodeNever) with | false => rfl | true =>
          have := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hb); rw [hadd] at this; change 131 + _ = 1 at this; omega
      have hne2 : ((pwCodeTwoBase + encodePair16 (u32Min p q) (u32Max p q)) == pwCodeAlways) = false := by
        cases hb : (_ == pwCodeAlways) with | false => rfl | true =>
          have := congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hb); rw [hadd] at this; change 131 + _ = 2 at this; omega
      have hnlt2 : u32Lt (pwCodeTwoBase + encodePair16 (u32Min p q) (u32Max p q)) pwCodeTwoBase = false := by
        cases hb : u32Lt _ pwCodeTwoBase with | false => rfl | true =>
          have := (u32Lt_eq_true _ _).mp hb; rw [hadd] at this; change 131 + _ < 131 at this; omega
      unfold decodePwCode8
      simp only [hne1, hne2, hnlt2, hge2, hlt251, Bool.false_eq_true, Bool.and_false, Bool.and_true,
        ↓reduceIte, hsub, hdp]
      intro φ
      rw [PropWhen.holds_ifAllZero]
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq]
      unfold u32Min u32Max
      by_cases hle : u32Le p q = true
      · simp [hle]
      · have hlef : u32Le p q = false := eq_false_of_not_eq_true ‹_›
        simp [hlef, and_comm]
    · have hhif : u32Lt (u32Max p q) (16 : UInt32) = false := eq_false_of_not_eq_true ‹_›
      simp only [hhif, Bool.false_eq_true, ↓reduceIte] at hv
      exact absurd hv (by decide)

theorem pwCodeInter_sound (a b : UInt32) (hv : pwCodeValid (pwCodeInter a b) = true) :
    (a = pwCodeNever ∨ b = pwCodeNever ∨ (pwCodeValid a = true ∧ pwCodeValid b = true)) ∧
    ∀ φ, (decodePwCode8 (pwCodeInter a b)).holds φ = true ↔
      (if a = pwCodeNever then False else (decodePwCode8 a).holds φ = true) ∧
      (if b = pwCodeNever then False else (decodePwCode8 b).holds φ = true) := by
  have hdecN : decodePwCode8 pwCodeNever = .never := rfl
  have hdecA : decodePwCode8 pwCodeAlways = .ifAllZero [] := rfl
  unfold pwCodeInter at hv ⊢
  by_cases hnev : (a == pwCodeNever || b == pwCodeNever) = true
  · simp only [hnev, ↓reduceIte] at hv ⊢
    rcases (Bool.or_eq_true _ _).mp hnev with ha | hb
    · obtain rfl := (beqU32_eq_true _ _).mp ha
      exact ⟨Or.inl rfl, fun φ => by simp [hdecN, PropWhen.holds_never]⟩
    · obtain rfl := (beqU32_eq_true _ _).mp hb
      exact ⟨Or.inr (Or.inl rfl), fun φ => by simp [hdecN, PropWhen.holds_never]⟩
  · have hnevf : (a == pwCodeNever || b == pwCodeNever) = false := eq_false_of_not_eq_true ‹_›
    have ⟨hna, hnb⟩ := Bool.or_eq_false_iff.mp hnevf
    have haNe : a ≠ pwCodeNever := fun h => by subst h; exact Bool.noConfusion (((beqU32_eq_true _ _).mpr rfl).symm.trans hna)
    have hbNe : b ≠ pwCodeNever := fun h => by subst h; exact Bool.noConfusion (((beqU32_eq_true _ _).mpr rfl).symm.trans hnb)
    simp only [hnevf, Bool.false_eq_true, ↓reduceIte, haNe, hbNe] at hv ⊢
    by_cases haA : (a == pwCodeAlways) = true
    · simp only [haA, ↓reduceIte] at hv ⊢
      obtain rfl := (beqU32_eq_true _ _).mp haA
      exact ⟨Or.inr (Or.inr ⟨by decide, hv⟩), fun φ => by simp [hdecA, PropWhen.holds_ifAllZero]⟩
    · have haAf : (a == pwCodeAlways) = false := eq_false_of_not_eq_true ‹_›
      simp only [haAf, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      by_cases hbA : (b == pwCodeAlways) = true
      · simp only [hbA, ↓reduceIte] at hv ⊢
        obtain rfl := (beqU32_eq_true _ _).mp hbA
        exact ⟨Or.inr (Or.inr ⟨hv, by decide⟩), fun φ => by simp [hdecA, PropWhen.holds_ifAllZero]⟩
      · have hbAf : (b == pwCodeAlways) = false := eq_false_of_not_eq_true ‹_›
        simp only [hbAf, Bool.false_eq_true, ↓reduceIte] at hv ⊢
        by_cases hab : (a == b) = true
        · simp only [hab, ↓reduceIte] at hv ⊢
          obtain rfl := (beqU32_eq_true _ _).mp hab
          exact ⟨Or.inr (Or.inr ⟨hv, hv⟩), fun φ => by simp⟩
        · have habf : (a == b) = false := eq_false_of_not_eq_true ‹_›
          simp only [habf, Bool.false_eq_true, ↓reduceIte] at hv ⊢
          by_cases hinv : (!pwCodeValid a || !pwCodeValid b) = true
          · simp only [hinv, ↓reduceIte] at hv; exact absurd hv (by decide)
          · have hinvf : (!pwCodeValid a || !pwCodeValid b) = false := eq_false_of_not_eq_true ‹_›
            have ⟨hva', hvb'⟩ := Bool.or_eq_false_iff.mp hinvf
            have hva : pwCodeValid a = true := by cases hx : pwCodeValid a with | true => rfl | false => rw [hx] at hva'; exact Bool.noConfusion hva'
            have hvb : pwCodeValid b = true := by cases hx : pwCodeValid b with | true => rfl | false => rw [hx] at hvb'; exact Bool.noConfusion hvb'
            simp only [hinvf, Bool.false_eq_true, ↓reduceIte] at hv ⊢
            have haGe3 : u32Le pwCodeOneBase a = true := by
              have hne0 := (Bool.and_eq_true _ _).mp hva |>.1
              have ha0 : a ≠ (0 : UInt32) := (bneU32_eq_true _ _).mp hne0
              have ha1 : a ≠ (1 : UInt32) := haNe
              have ha2 : a ≠ (2 : UInt32) := fun h => by subst h; simp [pwCodeAlways] at haAf
              have ha0n : a.toNat ≠ 0 := fun h => ha0 (u32_eq_of_toNat_eq h)
              have ha1n : a.toNat ≠ 1 := fun h => ha1 (u32_eq_of_toNat_eq h)
              have ha2n : a.toNat ≠ 2 := fun h => ha2 (u32_eq_of_toNat_eq h)
              exact (u32Le_eq_true _ _).mpr (by change 3 ≤ a.toNat; omega)
            have hbGe3 : u32Le pwCodeOneBase b = true := by
              have hne0 := (Bool.and_eq_true _ _).mp hvb |>.1
              have hb0 : b ≠ (0 : UInt32) := (bneU32_eq_true _ _).mp hne0
              have hb1 : b ≠ (1 : UInt32) := hbNe
              have hb2 : b ≠ (2 : UInt32) := fun h => by subst h; simp [pwCodeAlways] at hbAf
              have hb0n : b.toNat ≠ 0 := fun h => hb0 (u32_eq_of_toNat_eq h)
              have hb1n : b.toNat ≠ 1 := fun h => hb1 (u32_eq_of_toNat_eq h)
              have hb2n : b.toNat ≠ 2 := fun h => hb2 (u32_eq_of_toNat_eq h)
              exact (u32Le_eq_true _ _).mpr (by change 3 ≤ b.toNat; omega)
            have haLt251 : u32Lt a (251 : UInt32) = true := (Bool.and_eq_true _ _).mp hva |>.2
            have hbLt251 : u32Lt b (251 : UInt32) = true := (Bool.and_eq_true _ _).mp hvb |>.2
            refine ⟨Or.inr (Or.inr ⟨hva, hvb⟩), fun φ => ?_⟩
            cases ha1 : u32Lt a pwCodeTwoBase <;> cases hb1 : u32Lt b pwCodeTwoBase
            · simp only [ha1, hb1, Bool.false_and, Bool.and_false, Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hv
              exact absurd hv (by decide)
            · simp only [ha1, hb1, Bool.false_and, Bool.not_false, Bool.not_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hv ⊢
              by_cases hmem : ((b - pwCodeOneBase == (decodePair16 (a - pwCodeTwoBase)).1) ||
                  (b - pwCodeOneBase == (decodePair16 (a - pwCodeTwoBase)).2)) = true
              · simp only [hmem, ↓reduceIte]
                have haGe2 : u32Le pwCodeTwoBase a = true := by
                  have : ¬(a.toNat < pwCodeTwoBase.toNat) := fun h => by
                    rw [(u32Lt_eq_true _ _).mpr h] at ha1; exact Bool.noConfusion ha1
                  exact (u32Le_eq_true _ _).mpr (by omega)
                have hda : decodePwCode8 a = PropWhen.ifAllZero [(decodePair16 (a - pwCodeTwoBase)).1.toNat,
                    (decodePair16 (a - pwCodeTwoBase)).2.toNat] := by
                  unfold decodePwCode8
                  simp only [hna, haAf, ha1, haGe2, haLt251, Bool.false_eq_true, Bool.and_false, Bool.and_true, ↓reduceIte]
                have hdb : decodePwCode8 b = PropWhen.ifAllZero [(b - pwCodeOneBase).toNat] := by
                  unfold decodePwCode8
                  simp only [hnb, hbAf, hbGe3, hb1, Bool.false_eq_true, Bool.and_true, ↓reduceIte]
                rw [hda, hdb, PropWhen.holds_ifAllZero, PropWhen.holds_ifAllZero]
                simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq]
                rcases (Bool.or_eq_true _ _).mp hmem with h1 | h2
                · have heq := (beqU32_eq_true _ _).mp h1; rw [heq]
                  exact ⟨fun ⟨x, y⟩ => ⟨⟨x, y⟩, x⟩, fun ⟨h, _⟩ => h⟩
                · have heq := (beqU32_eq_true _ _).mp h2; rw [heq]
                  exact ⟨fun ⟨x, y⟩ => ⟨⟨x, y⟩, y⟩, fun ⟨h, _⟩ => h⟩
              · have hmemf := eq_false_of_not_eq_true hmem
                simp only [hmemf, Bool.false_eq_true, ↓reduceIte] at hv
                exact absurd hv (by decide)
            · simp only [ha1, hb1, Bool.and_false, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hv ⊢
              by_cases hmem : ((a - pwCodeOneBase == (decodePair16 (b - pwCodeTwoBase)).1) ||
                  (a - pwCodeOneBase == (decodePair16 (b - pwCodeTwoBase)).2)) = true
              · simp only [hmem, ↓reduceIte]
                have hbGe2 : u32Le pwCodeTwoBase b = true := by
                  have : ¬(b.toNat < pwCodeTwoBase.toNat) := fun h => by
                    rw [(u32Lt_eq_true _ _).mpr h] at hb1; exact Bool.noConfusion hb1
                  exact (u32Le_eq_true _ _).mpr (by omega)
                have hda : decodePwCode8 a = PropWhen.ifAllZero [(a - pwCodeOneBase).toNat] := by
                  unfold decodePwCode8
                  simp only [hna, haAf, haGe3, ha1, Bool.false_eq_true, Bool.and_true, ↓reduceIte]
                have hdb : decodePwCode8 b = PropWhen.ifAllZero [(decodePair16 (b - pwCodeTwoBase)).1.toNat,
                    (decodePair16 (b - pwCodeTwoBase)).2.toNat] := by
                  unfold decodePwCode8
                  simp only [hnb, hbAf, hb1, hbGe2, hbLt251, Bool.false_eq_true, Bool.and_false, Bool.and_true, ↓reduceIte]
                rw [hda, hdb, PropWhen.holds_ifAllZero, PropWhen.holds_ifAllZero]
                simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq]
                rcases (Bool.or_eq_true _ _).mp hmem with h1 | h2
                · have heq := (beqU32_eq_true _ _).mp h1; rw [heq]
                  exact ⟨fun ⟨x, y⟩ => ⟨x, ⟨x, y⟩⟩, fun ⟨_, h⟩ => h⟩
                · have heq := (beqU32_eq_true _ _).mp h2; rw [heq]
                  exact ⟨fun ⟨x, y⟩ => ⟨y, ⟨x, y⟩⟩, fun ⟨_, h⟩ => h⟩
              · have hmemf := eq_false_of_not_eq_true hmem
                simp only [hmemf, Bool.false_eq_true, ↓reduceIte] at hv
                exact absurd hv (by decide)
            · simp only [ha1, hb1, Bool.and_true, ↓reduceIte] at hv ⊢
              have hda : decodePwCode8 a = PropWhen.ifAllZero [(a - pwCodeOneBase).toNat] := by
                unfold decodePwCode8
                simp only [hna, haAf, haGe3, ha1, Bool.false_eq_true, Bool.and_true, ↓reduceIte]
              have hdb : decodePwCode8 b = PropWhen.ifAllZero [(b - pwCodeOneBase).toNat] := by
                unfold decodePwCode8
                simp only [hnb, hbAf, hbGe3, hb1, Bool.false_eq_true, Bool.and_true, ↓reduceIte]
              rw [hda, hdb, pwCodeOfTwo_sound _ _ hv φ, PropWhen.holds_ifAllZero, PropWhen.holds_ifAllZero]
              simp only [List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq]

theorem lvlZeronessPwCodeGo_sound (a : ConIxArena) (hi : ArenaLvlInv a) :
    ∀ (fuel : Nat) (u : LevelId) {L : Level}, LvlDenotes a u L →
      pwCodeValid (a.lvlZeronessPwCodeGo fuel u) = true →
      decodePwCode8 (a.lvlZeronessPwCodeGo fuel u) = Level.zeronessOf L
  | 0, _, _, _, hv => by unfold ConIxArena.lvlZeronessPwCodeGo at hv; exact absurd hv (by decide)
  | fuel + 1, u, L, hu, hv => by
    unfold ConIxArena.lvlZeronessPwCodeGo at hv ⊢
    by_cases haz : a.lvlIsAlwaysZero u = true
    · simp only [haz, ↓reduceIte]
      rw [PropWhen.eq_iff_holds]; intro φ
      rw [PropWhen.zeronessOf_sound, (hi.flagsSound hu).1 haz φ]
      have hdecA : decodePwCode8 pwCodeAlways = .ifAllZero [] := rfl
      rw [hdecA, PropWhen.holds_ifAllZero]; rfl
    · have hazf : a.lvlIsAlwaysZero u = false := eq_false_of_not_eq_true ‹_›
      simp only [hazf, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      by_cases hnz : a.lvlIsNeverZero u = true
      · simp only [hnz, ↓reduceIte]
        rw [PropWhen.eq_iff_holds]; intro φ
        rw [PropWhen.zeronessOf_sound]
        have hpos := (hi.flagsSound hu).2.1 hnz φ
        have hdecN : decodePwCode8 pwCodeNever = .never := rfl
        rw [hdecN, PropWhen.holds_never]
        have hne : (Level.eval φ L == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
        rw [hne]
      · have hnzf : a.lvlIsNeverZero u = false := eq_false_of_not_eq_true ‹_›
        simp only [hnzf, Bool.false_eq_true, ↓reduceIte] at hv ⊢
        by_cases hp : (a.lvlTag u == ltagParam) = true
        · simp only [hp, ↓reduceIte] at hv ⊢
          have htp := (beqU32_eq_true _ _).mp hp
          cases hu with
          | param _ _ ha0 =>
            rw [ha0] at hv ⊢
            rw [pwCodeOfOne_sound _ hv]
            rw [PropWhen.eq_iff_holds]; intro φ
            rw [PropWhen.zeronessOf_sound, PropWhen.holds_ifAllZero]
            simp [Level.eval]
          | zero _ ht' | succ _ ht' _ _ | max _ ht' _ _ _ _ | imax _ ht' _ _ _ _ =>
            rw [htp] at ht'; exact absurd ht' (by decide)
        · have hpf : (a.lvlTag u == ltagParam) = false := eq_false_of_not_eq_true ‹_›
          simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hv ⊢
          by_cases him : (a.lvlTag u == ltagIMax) = true
          · simp only [him, ↓reduceIte] at hv ⊢
            have hti := (beqU32_eq_true _ _).mp him
            cases hu with
            | @imax _ _ u1 L0 L1 _ _ _ ha1 _ hu1 =>
              rw [ha1] at hv ⊢
              rw [lvlZeronessPwCodeGo_sound a hi fuel u1 hu1 hv]
              rw [PropWhen.eq_iff_holds]; intro φ
              rw [PropWhen.zeronessOf_sound, PropWhen.zeronessOf_sound]
              simp only [Level.eval]
              by_cases h0 : Level.eval φ L1 = 0
              · simp [h0]
              · have hne : (Level.eval φ L1 == 0) = false := beq_false_of_ne h0
                have hm : ¬(Nat.max (Level.eval φ L0) (Level.eval φ L1) = 0) := by
                  simp only [Nat.max_def]; split <;> omega
                have hne2 : (Nat.max (Level.eval φ L0) (Level.eval φ L1) == 0) = false := beq_false_of_ne hm
                simp [h0, hne, hne2]
            | zero _ ht' | succ _ ht' _ _ | max _ ht' _ _ _ _ | param _ ht' _ =>
              rw [hti] at ht'; exact absurd ht' (by decide)
          · have himf : (a.lvlTag u == ltagIMax) = false := eq_false_of_not_eq_true ‹_›
            simp only [himf, Bool.false_eq_true, ↓reduceIte] at hv ⊢
            by_cases hmx : (a.lvlTag u == ltagMax) = true
            · simp only [hmx, ↓reduceIte] at hv ⊢
              have htm := (beqU32_eq_true _ _).mp hmx
              cases hu with
              | @max _ u0 u1 L0 L1 _ _ ha0 ha1 hu0 hu1 =>
                rw [ha0, ha1] at hv ⊢
                by_cases hpaN : (a.lvlZeronessPwCodeGo fuel u0 == pwCodeNever) = true
                · simp only [hpaN, ↓reduceIte]
                  have hpaEq := (beqU32_eq_true _ _).mp hpaN
                  have h0 := lvlZeronessPwCodeGo_sound a hi fuel u0 hu0 (by rw [hpaEq]; decide)
                  rw [hpaEq] at h0
                  rw [PropWhen.eq_iff_holds]; intro φ
                  rw [PropWhen.zeronessOf_sound]
                  have hdecN : decodePwCode8 pwCodeNever = .never := rfl
                  rw [hdecN, PropWhen.holds_never]
                  have hpos : Level.eval φ L0 ≠ 0 := by
                    intro hzero
                    have hzs := PropWhen.zeronessOf_sound φ L0
                    rw [← h0, hdecN, PropWhen.holds_never, hzero] at hzs
                    exact Bool.noConfusion hzs
                  have hm : ¬(Nat.max (Level.eval φ L0) (Level.eval φ L1) = 0) := by
                    simp only [Nat.max_def]; split <;> omega
                  exact (beq_false_of_ne hm).symm
                · have hpaNf : (a.lvlZeronessPwCodeGo fuel u0 == pwCodeNever) = false := eq_false_of_not_eq_true ‹_›
                  simp only [hpaNf, Bool.false_eq_true, ↓reduceIte] at hv ⊢
                  obtain ⟨hcases, hiff⟩ := pwCodeInter_sound _ _ hv
                  rw [PropWhen.eq_iff_holds]; intro φ
                  rw [Bool.eq_iff_iff, hiff φ, PropWhen.zeronessOf_sound, beq_iff_eq]
                  have hpaNe : a.lvlZeronessPwCodeGo fuel u0 ≠ pwCodeNever := fun h => by
                    rw [h] at hpaNf; exact Bool.noConfusion (((beqU32_eq_true _ _).mpr rfl).symm.trans hpaNf)
                  have hdecN : decodePwCode8 pwCodeNever = .never := rfl
                  rcases hcases with h1 | h2 | ⟨hv0, hv1⟩
                  · exact absurd h1 hpaNe
                  · have h1 := lvlZeronessPwCodeGo_sound a hi fuel u1 hu1 (by rw [h2]; decide)
                    rw [h2] at h1
                    have hpos : Level.eval φ L1 ≠ 0 := by
                      intro hzero
                      have hzs := PropWhen.zeronessOf_sound φ L1
                      rw [← h1, hdecN, PropWhen.holds_never, hzero] at hzs
                      exact Bool.noConfusion hzs
                    simp only [h2, ↓reduceIte, and_false, Level.eval]
                    exact ⟨False.elim, fun h => by simp only [Nat.max_def] at h; split at h <;> omega⟩
                  · have h0 := lvlZeronessPwCodeGo_sound a hi fuel u0 hu0 hv0
                    have h1 := lvlZeronessPwCodeGo_sound a hi fuel u1 hu1 hv1
                    have h0h : (decodePwCode8 (a.lvlZeronessPwCodeGo fuel u0)).holds φ = true ↔ Level.eval φ L0 = 0 := by
                      rw [h0, PropWhen.zeronessOf_sound, beq_iff_eq]
                    have h1h : (decodePwCode8 (a.lvlZeronessPwCodeGo fuel u1)).holds φ = true ↔ Level.eval φ L1 = 0 := by
                      rw [h1, PropWhen.zeronessOf_sound, beq_iff_eq]
                    by_cases hpbN : a.lvlZeronessPwCodeGo fuel u1 = pwCodeNever
                    · rw [hpbN, hdecN, PropWhen.holds_never] at h1h
                      simp only [hpbN, ↓reduceIte, and_false, Level.eval]
                      have hpos : Level.eval φ L1 ≠ 0 := fun hz => Bool.noConfusion (h1h.mpr hz)
                      exact ⟨False.elim, fun h => by simp only [Nat.max_def] at h; split at h <;> omega⟩
                    · simp only [hpaNe, hpbN, ↓reduceIte, h0h, h1h, Level.eval]
                      exact ⟨fun ⟨h0, h1⟩ => by simp [h0, h1], fun h => by simp only [Nat.max_def] at h; split at h <;> omega⟩
              | zero _ ht' | succ _ ht' _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
                rw [htm] at ht'; exact absurd ht' (by decide)
            · have hmxf : (a.lvlTag u == ltagMax) = false := eq_false_of_not_eq_true ‹_›
              simp only [hmxf, Bool.false_eq_true, ↓reduceIte] at hv
              exact absurd hv (by decide)

theorem lvlZeronessPwCode_sound (a : ConIxArena) (hi : ArenaLvlInv a) (u : LevelId) {L : Level}
    (hu : LvlDenotes a u L) (hv : pwCodeValid (a.lvlZeronessPwCode u) = true) :
    decodePwCode8 (a.lvlZeronessPwCode u) = Level.zeronessOf L :=
  lvlZeronessPwCodeGo_sound a hi 64 u hu hv

/-- Level slice predicate for `wm.lvlBuf[lvlBase .. lvlBase + lvlLen)` denoting `us : List Level`. -/
@[expose] def WmLvlSliceDenotes (a : ConIxArena) (wm : WmArea) (lvlBase lvlLen : UInt32)
    (us : List Level) : Prop :=
  us.length = lvlLen.toNat ∧
  lvlBase.toNat + lvlLen.toNat < 2 ^ 32 ∧
  ∀ i : Nat, (hi : i < us.length) →
    LvlDenotes a (wm.lvlAt (lvlBase + UInt32.ofNat i)) us[i]

private theorem level_substFn_range (φ : LevelParam → Nat) (us : List Level) (p : Nat) :
    Level.substFn φ (List.range us.length) us p =
      if h : p < us.length then Level.eval φ us[p] else φ p := by
  have aux : ∀ (k : Nat) (xs : List Level) (q : Nat),
      Level.substFn φ (List.range' k xs.length) xs q =
        if h : k ≤ q ∧ q < k + xs.length then Level.eval φ xs[q - k] else φ q := by
    intro k xs
    induction xs generalizing k with
    | nil =>
      intro q
      have hneg : ¬(k ≤ q ∧ q < k + 0) := by omega
      simp only [List.length_nil, List.range', Level.substFn, hneg, ↓reduceDIte]
    | cons x xs ih =>
      intro q
      simp only [List.length_cons, List.range', Level.substFn]
      by_cases hq : k = q
      · subst hq
        simp only [↓reduceIte, Nat.le_refl, Nat.lt_add_of_pos_right (Nat.succ_pos _),
          and_self, ↓reduceDIte, Nat.sub_self, List.getElem_cons_zero]
      · simp only [hq, ↓reduceIte]
        rw [ih (k + 1) q]
        split <;> split
        · have hsub : q - k = (q - (k + 1)) + 1 := by omega
          simp [hsub]
        · omega
        · omega
        · rfl
  have hr : List.range us.length = List.range' 0 us.length := List.range_eq_range'
  rw [hr, aux 0 us p]
  by_cases h : p < us.length
  · have h' : 0 ≤ p ∧ p < 0 + us.length := by omega
    simp [h, h']
  · simp [h]

theorem pwCodeSubstFromBuf_sound (a : ConIxArena) (wm : WmArea) (lvlBase lvlLen pwCode : UInt32)
    {us : List Level} (hi : ArenaLvlInv a) (hus : WmLvlSliceDenotes a wm lvlBase lvlLen us)
    (hvIn : pwCodeValid pwCode = true)
    (hvOut : pwCodeValid (pwCodeSubstFromBuf a wm lvlBase lvlLen pwCode) = true) :
    decodePwCode8 (pwCodeSubstFromBuf a wm lvlBase lvlLen pwCode) =
      Level.substPW (List.range us.length) us (decodePwCode8 pwCode) := by
  have hdecN : decodePwCode8 pwCodeNever = .never := rfl
  have hdecA : decodePwCode8 pwCodeAlways = .ifAllZero [] := rfl
  have hone : ∀ p : UInt32,
      let code := if u32Lt p lvlLen then a.lvlZeronessPwCode (wm.lvlAt (lvlBase + p)) else pwCodeOfOne p
      pwCodeValid code = true →
      ∀ φ, (decodePwCode8 code).holds φ = true ↔
        Level.substFn φ (List.range us.length) us p.toNat = 0 := by
    intro p code hvc φ
    dsimp only [code] at hvc ⊢
    rw [level_substFn_range]
    by_cases hlt : u32Lt p lvlLen = true
    · simp only [hlt, ↓reduceIte] at hvc ⊢
      have hp : p.toNat < us.length := by rw [hus.1]; exact (u32Lt_eq_true _ _).mp hlt
      simp only [hp, ↓reduceDIte]
      have hpEq : UInt32.ofNat p.toNat = p := u32_eq_of_toNat_eq (u32_ofNat_toNat (UInt32.toNat_lt p))
      have hden := hpEq ▸ hus.2.2 p.toNat hp
      rw [lvlZeronessPwCode_sound a hi _ hden hvc, PropWhen.zeronessOf_sound, beq_iff_eq]
    · have hltf : u32Lt p lvlLen = false := eq_false_of_not_eq_true ‹_›
      simp only [hltf, Bool.false_eq_true, ↓reduceIte] at hvc ⊢
      have hge : ¬(p.toNat < us.length) := fun h => by
        rw [hus.1] at h; rw [(u32Lt_eq_true _ _).mpr h] at hltf; exact Bool.noConfusion hltf
      simp only [hge, ↓reduceDIte, pwCodeOfOne_sound p hvc, PropWhen.holds_ifAllZero,
        List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq]
  unfold pwCodeSubstFromBuf at hvOut ⊢
  by_cases hnev : (pwCode == pwCodeNever) = true
  · simp only [hnev, ↓reduceIte]
    obtain rfl := (beqU32_eq_true _ _).mp hnev
    rw [PropWhen.eq_iff_holds]; intro φ
    rw [Level.holds_substPW, hdecN, PropWhen.holds_never, PropWhen.holds_never]
  · have hnevf : (pwCode == pwCodeNever) = false := eq_false_of_not_eq_true ‹_›
    simp only [hnevf, Bool.false_eq_true, ↓reduceIte] at hvOut ⊢
    by_cases halw : (pwCode == pwCodeAlways) = true
    · simp only [halw, ↓reduceIte]
      obtain rfl := (beqU32_eq_true _ _).mp halw
      rw [PropWhen.eq_iff_holds]; intro φ
      rw [Level.holds_substPW, hdecA, PropWhen.holds_ifAllZero, PropWhen.holds_ifAllZero]; rfl
    · have halwf : (pwCode == pwCodeAlways) = false := eq_false_of_not_eq_true ‹_›
      simp only [halwf, Bool.false_eq_true, ↓reduceIte, hvIn, Bool.not_true] at hvOut ⊢
      have hge3 : u32Le pwCodeOneBase pwCode = true := by
        have hne0 : pwCode ≠ (0 : UInt32) := (bneU32_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hvIn).1
        have hne1 : pwCode ≠ (1 : UInt32) := fun h => by subst h; simp [pwCodeNever] at hnevf
        have hne2 : pwCode ≠ (2 : UInt32) := fun h => by subst h; simp [pwCodeAlways] at halwf
        have n0 : pwCode.toNat ≠ 0 := fun h => hne0 (u32_eq_of_toNat_eq h)
        have n1 : pwCode.toNat ≠ 1 := fun h => hne1 (u32_eq_of_toNat_eq h)
        have n2 : pwCode.toNat ≠ 2 := fun h => hne2 (u32_eq_of_toNat_eq h)
        exact (u32Le_eq_true _ _).mpr (by change 3 ≤ pwCode.toNat; omega)
      have hlt251 : u32Lt pwCode (251 : UInt32) = true := ((Bool.and_eq_true _ _).mp hvIn).2
      by_cases h1 : u32Lt pwCode pwCodeTwoBase = true
      · simp only [h1, ↓reduceIte] at hvOut ⊢
        have hdecIn : decodePwCode8 pwCode = PropWhen.ifAllZero [(pwCode - pwCodeOneBase).toNat] := by
          unfold decodePwCode8
          simp only [hnevf, halwf, hge3, h1, Bool.false_eq_true, Bool.and_true, ↓reduceIte]
        have hpo : pwCodeOfOne (pwCode - pwCodeOneBase) = pwCode := by
          have hgeN : 3 ≤ pwCode.toNat := (u32Le_eq_true _ _).mp hge3
          have hltN : pwCode.toNat < 131 := (u32Lt_eq_true _ _).mp h1
          have hsubN : (pwCode - pwCodeOneBase).toNat = pwCode.toNat - 3 := u32_sub_toNat hgeN
          unfold pwCodeOfOne
          have hlt128 : u32Lt (pwCode - pwCodeOneBase) (128 : UInt32) = true :=
            (u32Lt_eq_true _ _).mpr (by rw [hsubN]; change pwCode.toNat - 3 < 128; omega)
          simp only [hlt128, ↓reduceIte]
          apply u32_eq_of_toNat_eq
          rw [UInt32.toNat_add, hsubN]; change (3 + (pwCode.toNat - 3)) % 2 ^ 32 = pwCode.toNat
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hvOut' : pwCodeValid (if u32Lt (pwCode - pwCodeOneBase) lvlLen = true then
            a.lvlZeronessPwCode (wm.lvlAt (lvlBase + (pwCode - pwCodeOneBase)))
            else pwCodeOfOne (pwCode - pwCodeOneBase)) = true := by
          rw [hpo]; exact hvOut
        rw [PropWhen.eq_iff_holds]; intro φ
        rw [Bool.eq_iff_iff, Level.holds_substPW, hdecIn, PropWhen.holds_ifAllZero]
        simp only [List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq]
        have hfn := hone (pwCode - pwCodeOneBase) hvOut' φ
        rw [hpo] at hfn; exact hfn
      · have h1f : u32Lt pwCode pwCodeTwoBase = false := eq_false_of_not_eq_true ‹_›
        simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hvOut ⊢
        have hge2 : u32Le pwCodeTwoBase pwCode = true := by
          have : ¬(pwCode.toNat < pwCodeTwoBase.toNat) := fun h => by
            rw [(u32Lt_eq_true _ _).mpr h] at h1f; exact Bool.noConfusion h1f
          exact (u32Le_eq_true _ _).mpr (by omega)
        have hdecIn : decodePwCode8 pwCode =
            PropWhen.ifAllZero [(decodePair16 (pwCode - pwCodeTwoBase)).1.toNat,
                                (decodePair16 (pwCode - pwCodeTwoBase)).2.toNat] := by
          unfold decodePwCode8
          simp only [hnevf, halwf, h1f, hge2, hlt251, Bool.false_eq_true, Bool.and_false, Bool.and_true, ↓reduceIte]
        obtain ⟨hcases, hiff⟩ := pwCodeInter_sound _ _ hvOut
        rw [PropWhen.eq_iff_holds]; intro φ
        rw [Bool.eq_iff_iff, Level.holds_substPW, hdecIn, hiff φ, PropWhen.holds_ifAllZero]
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq]
        rcases hcases with hpN | hqN | ⟨hvp, hvq⟩
        · have hpEq := hone (decodePair16 (pwCode - pwCodeTwoBase)).1 (by rw [hpN]; decide) φ
          rw [hpN, hdecN, PropWhen.holds_never] at hpEq
          have hfalse : ¬(Level.substFn φ (List.range us.length) us (decodePair16 (pwCode - pwCodeTwoBase)).1.toNat = 0) :=
            fun hz => Bool.noConfusion (hpEq.mpr hz)
          simp only [hpN, ↓reduceIte]; exact ⟨fun h => False.elim h.1, fun h => False.elim (hfalse h.1)⟩
        · have hqEq := hone (decodePair16 (pwCode - pwCodeTwoBase)).2 (by rw [hqN]; decide) φ
          rw [hqN, hdecN, PropWhen.holds_never] at hqEq
          have hfalse : ¬(Level.substFn φ (List.range us.length) us (decodePair16 (pwCode - pwCodeTwoBase)).2.toNat = 0) :=
            fun hz => Bool.noConfusion (hqEq.mpr hz)
          simp only [hqN, ↓reduceIte]; exact ⟨fun h => False.elim h.2, fun h => False.elim (hfalse h.2)⟩
        · have hpEq := hone (decodePair16 (pwCode - pwCodeTwoBase)).1 hvp φ
          have hqEq := hone (decodePair16 (pwCode - pwCodeTwoBase)).2 hvq φ
          by_cases hpn : (if u32Lt (decodePair16 (pwCode - pwCodeTwoBase)).1 lvlLen = true then
              a.lvlZeronessPwCode (wm.lvlAt (lvlBase + (decodePair16 (pwCode - pwCodeTwoBase)).1))
              else pwCodeOfOne (decodePair16 (pwCode - pwCodeTwoBase)).1) = pwCodeNever
          · rw [hpn, hdecN, PropWhen.holds_never] at hpEq
            have hfalse : ¬(Level.substFn φ (List.range us.length) us (decodePair16 (pwCode - pwCodeTwoBase)).1.toNat = 0) :=
              fun hz => Bool.noConfusion (hpEq.mpr hz)
            simp only [hpn, ↓reduceIte]; exact ⟨fun h => False.elim h.1, fun h => False.elim (hfalse h.1)⟩
          · by_cases hqn : (if u32Lt (decodePair16 (pwCode - pwCodeTwoBase)).2 lvlLen = true then
                a.lvlZeronessPwCode (wm.lvlAt (lvlBase + (decodePair16 (pwCode - pwCodeTwoBase)).2))
                else pwCodeOfOne (decodePair16 (pwCode - pwCodeTwoBase)).2) = pwCodeNever
            · rw [hqn, hdecN, PropWhen.holds_never] at hqEq
              have hfalse : ¬(Level.substFn φ (List.range us.length) us (decodePair16 (pwCode - pwCodeTwoBase)).2.toNat = 0) :=
                fun hz => Bool.noConfusion (hqEq.mpr hz)
              simp only [hqn, ↓reduceIte]; exact ⟨fun h => False.elim h.2, fun h => False.elim (hfalse h.2)⟩
            · simp only [hpn, hqn, ↓reduceIte, hpEq, hqEq]

theorem lvlInstFromBufGo_sound (wm : WmArea) (lvlBase lvlLen epoch : UInt32) {us : List Level} :
    ∀ (fuel : Nat) (a : ConIxArena) (u : LevelId) {Lu : Level},
      ArenaLvlInv a → WmLvlSliceDenotes a wm lvlBase lvlLen us → LvlDenotes a u Lu →
      let (a', r) := lvlInstFromBufGo wm lvlBase lvlLen epoch fuel a u
      isSentinel32 r = false →
      ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ArenaLvlInv a' ∧
      ∃ Lr, LvlDenotes a' r Lr ∧ LevelEquiv Lr (Level.subst (List.range us.length) us Lu)
  | 0, a, _, _, _, _, _ => by
    unfold lvlInstFromBufGo; intro h; rw [isSentinel32_fallback] at h; exact Bool.noConfusion h
  | fuel + 1, a, u, Lu, hi, hus, hu => by
    unfold lvlInstFromBufGo
    by_cases hnp : a.lvlHasParam u = false
    · simp only [hnp, Bool.not_false, ↓reduceIte]; intro _
      refine ⟨ArenaExt.refl a, trivial, hi, Lu, hu, fun φ => ?_⟩
      rw [Level.eval_subst]
      exact (hi.flagsSound hu).2.2 hnp φ (Level.substFn φ (List.range us.length) us)
    · have hhp : a.lvlHasParam u = true := eq_true_of_not_eq_false ‹_›
      simp only [hhp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases htp : (a.lvlTag u == ltagParam) = true
      · simp only [htp, ↓reduceIte]
        have htpeq := (beqU32_eq_true _ _).mp htp
        cases hu with
        | @param _ p0 hl _ ha0 =>
          rw [ha0]
          by_cases hlt : u32Lt p0 lvlLen = true
          · simp only [hlt, ↓reduceIte]; intro _
            have hp : p0.toNat < us.length := by rw [hus.1]; exact (u32Lt_eq_true _ _).mp hlt
            have hpEq : UInt32.ofNat p0.toNat = p0 :=
              u32_eq_of_toNat_eq (u32_ofNat_toNat (UInt32.toNat_lt p0))
            refine ⟨ArenaExt.refl a, trivial, hi, us[p0.toNat],
              hpEq ▸ hus.2.2 p0.toNat hp, fun φ => ?_⟩
            rw [Level.eval_subst, Level.eval, level_substFn_range]
            simp [hp]
          · have hltf : u32Lt p0 lvlLen = false := eq_false_of_not_eq_true ‹_›
            simp only [hltf, Bool.false_eq_true, ↓reduceIte]; intro _
            have hge : ¬(p0.toNat < us.length) := fun h => by
              rw [hus.1] at h; rw [(u32Lt_eq_true _ _).mpr h] at hltf; exact Bool.noConfusion hltf
            refine ⟨ArenaExt.refl a, trivial, hi, .param p0.toNat, .param hl htpeq ha0, fun φ => ?_⟩
            rw [Level.eval_subst, Level.eval, Level.eval, level_substFn_range]
            simp [hge]
        | zero _ ht' | succ _ ht' _ _ | max _ ht' _ _ _ _ | imax _ ht' _ _ _ _ =>
          rw [htpeq] at ht'; exact absurd ht' (by decide)
      · have htpf : (a.lvlTag u == ltagParam) = false := eq_false_of_not_eq_true ‹_›
        simp only [htpf, Bool.false_eq_true, ↓reduceIte]
        by_cases hts : (a.lvlTag u == ltagSucc) = true
        · simp only [hts, ↓reduceIte]
          have htseq := (beqU32_eq_true _ _).mp hts
          cases hu with
          | succ _ _ ha0 hu0 =>
            rw [ha0]
            cases hrec : lvlInstFromBufGo wm lvlBase lvlLen epoch fuel a _ with
            | mk a1 inner =>
              dsimp only
              by_cases hs : isSentinel32 inner = true
              · simp only [hs, ↓reduceIte]; intro h; exact Bool.noConfusion h
              · have hsf : isSentinel32 inner = false := eq_false_of_not_eq_true ‹_›
                simp only [hsf, Bool.false_eq_true, ↓reduceIte]
                have hih := lvlInstFromBufGo_sound wm lvlBase lvlLen epoch fuel a _ hi hus hu0
                rw [hrec] at hih
                obtain ⟨hext1, hexpr1, hi1, L1, hd1, heq1⟩ := hih hsf
                intro hns2
                obtain ⟨hext2, hexpr2, hi2, hd2⟩ := mkLvlSucc_spec a1 inner epoch hi1 hd1 hns2
                refine ⟨hext1.trans hext2, hexpr2.trans hexpr1, hi2, .succ L1, hd2, fun φ => ?_⟩
                simp [Level.eval, Level.subst, heq1 φ]
          | zero _ ht' | max _ ht' _ _ _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
            rw [htseq] at ht'; exact absurd ht' (by decide)
        · have htsf : (a.lvlTag u == ltagSucc) = false := eq_false_of_not_eq_true ‹_›
          simp only [htsf, Bool.false_eq_true, ↓reduceIte]
          by_cases htm : (a.lvlTag u == ltagMax) = true
          · simp only [htm, ↓reduceIte]
            have htmeq := (beqU32_eq_true _ _).mp htm
            cases hu with
            | max _ _ ha0 ha1 hu0 hu1 =>
              rw [ha0, ha1]
              cases hr0 : lvlInstFromBufGo wm lvlBase lvlLen epoch fuel a _ with
              | mk a1 l0 =>
                dsimp only
                by_cases hs0 : isSentinel32 l0 = true
                · simp only [hs0, ↓reduceIte]; intro h; exact Bool.noConfusion h
                · have hs0f : isSentinel32 l0 = false := eq_false_of_not_eq_true ‹_›
                  simp only [hs0f, Bool.false_eq_true, ↓reduceIte]
                  have hih0 := lvlInstFromBufGo_sound wm lvlBase lvlLen epoch fuel a _ hi hus hu0
                  rw [hr0] at hih0
                  obtain ⟨hext1, hexpr1, hi1, L0, hd0, heq0⟩ := hih0 hs0f
                  have hus1 : WmLvlSliceDenotes a1 wm lvlBase lvlLen us :=
                    ⟨hus.1, hus.2.1, fun i hii => (hus.2.2 i hii).mono hext1⟩
                  cases hr1 : lvlInstFromBufGo wm lvlBase lvlLen epoch fuel a1 _ with
                  | mk a2 l1 =>
                    dsimp only
                    by_cases hs1 : isSentinel32 l1 = true
                    · simp only [hs1, ↓reduceIte]; intro h; exact Bool.noConfusion h
                    · have hs1f : isSentinel32 l1 = false := eq_false_of_not_eq_true ‹_›
                      simp only [hs1f, Bool.false_eq_true, ↓reduceIte]
                      have hih1 := lvlInstFromBufGo_sound wm lvlBase lvlLen epoch fuel a1 _ hi1 hus1 (hu1.mono hext1)
                      rw [hr1] at hih1
                      obtain ⟨hext2, hexpr2, hi2, L1, hd1, heq1⟩ := hih1 hs1f
                      intro hns3
                      obtain ⟨hext3, hexpr3, hi3, Lr, hdr, heqr⟩ :=
                        mkLvlMax_spec a2 l0 l1 epoch hi2 (hd0.mono hext2) hd1 hns3
                      refine ⟨(hext1.trans hext2).trans hext3, hexpr3.trans (hexpr2.trans hexpr1), hi3,
                              Lr, hdr, fun φ => ?_⟩
                      rw [heqr φ]; simp [Level.eval, Level.subst, heq0 φ, heq1 φ]
            | zero _ ht' | succ _ ht' _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
              rw [htmeq] at ht'; exact absurd ht' (by decide)
          · have htmf : (a.lvlTag u == ltagMax) = false := eq_false_of_not_eq_true ‹_›
            simp only [htmf, Bool.false_eq_true, ↓reduceIte]
            by_cases hti : (a.lvlTag u == ltagIMax) = true
            · simp only [hti, ↓reduceIte]
              have htieq := (beqU32_eq_true _ _).mp hti
              cases hu with
              | imax _ _ ha0 ha1 hu0 hu1 =>
                rw [ha0, ha1]
                cases hr0 : lvlInstFromBufGo wm lvlBase lvlLen epoch fuel a _ with
                | mk a1 l0 =>
                  dsimp only
                  by_cases hs0 : isSentinel32 l0 = true
                  · simp only [hs0, ↓reduceIte]; intro h; exact Bool.noConfusion h
                  · have hs0f : isSentinel32 l0 = false := eq_false_of_not_eq_true ‹_›
                    simp only [hs0f, Bool.false_eq_true, ↓reduceIte]
                    have hih0 := lvlInstFromBufGo_sound wm lvlBase lvlLen epoch fuel a _ hi hus hu0
                    rw [hr0] at hih0
                    obtain ⟨hext1, hexpr1, hi1, L0, hd0, heq0⟩ := hih0 hs0f
                    have hus1 : WmLvlSliceDenotes a1 wm lvlBase lvlLen us :=
                      ⟨hus.1, hus.2.1, fun i hii => (hus.2.2 i hii).mono hext1⟩
                    cases hr1 : lvlInstFromBufGo wm lvlBase lvlLen epoch fuel a1 _ with
                    | mk a2 l1 =>
                      dsimp only
                      by_cases hs1 : isSentinel32 l1 = true
                      · simp only [hs1, ↓reduceIte]; intro h; exact Bool.noConfusion h
                      · have hs1f : isSentinel32 l1 = false := eq_false_of_not_eq_true ‹_›
                        simp only [hs1f, Bool.false_eq_true, ↓reduceIte]
                        have hih1 := lvlInstFromBufGo_sound wm lvlBase lvlLen epoch fuel a1 _ hi1 hus1 (hu1.mono hext1)
                        rw [hr1] at hih1
                        obtain ⟨hext2, hexpr2, hi2, L1, hd1, heq1⟩ := hih1 hs1f
                        intro hns3
                        obtain ⟨hext3, hexpr3, hi3, Lr, hdr, heqr⟩ :=
                          mkLvlIMax_spec a2 l0 l1 epoch hi2 (hd0.mono hext2) hd1 hns3
                        refine ⟨(hext1.trans hext2).trans hext3, hexpr3.trans (hexpr2.trans hexpr1), hi3,
                                Lr, hdr, fun φ => ?_⟩
                        rw [heqr φ]; simp [Level.eval, Level.subst, heq0 φ, heq1 φ]
              | zero _ ht' | succ _ ht' _ _ | max _ ht' _ _ _ _ | param _ ht' _ =>
                rw [htieq] at ht'; exact absurd ht' (by decide)
            · have htif : (a.lvlTag u == ltagIMax) = false := eq_false_of_not_eq_true ‹_›
              simp only [htif, Bool.false_eq_true, ↓reduceIte]; intro _
              cases hu with
              | zero hl ht =>
                exact ⟨ArenaExt.refl a, trivial, hi, .zero, .zero hl ht, fun _ => rfl⟩
              | succ _ ht _ _ => rw [ht] at htsf; exact absurd htsf (by decide)
              | max _ ht _ _ _ _ => rw [ht] at htmf; exact absurd htmf (by decide)
              | imax _ ht _ _ _ _ => rw [ht] at htif; exact absurd htif (by decide)
              | param _ ht _ => rw [ht] at htpf; exact absurd htpf (by decide)

theorem lvlSubstParamGo_sound (p rep epoch : UInt32) {Lrep : Level} :
    ∀ (fuel : Nat) (a : ConIxArena) (u : LevelId) {Lu : Level},
      ArenaLvlInv a → LvlDenotes a rep Lrep → LvlDenotes a u Lu →
      let (a', r) := lvlSubstParamGo p rep epoch fuel a u
      isSentinel32 r = false →
      ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ArenaLvlInv a' ∧
      ∃ Lr, LvlDenotes a' r Lr ∧ LevelEquiv Lr (Level.subst [p.toNat] [Lrep] Lu)
  | 0, a, _, _, _, _, _ => by
    unfold lvlSubstParamGo; intro h; rw [isSentinel32_fallback] at h; exact Bool.noConfusion h
  | fuel + 1, a, u, Lu, hi, hrep, hu => by
    unfold lvlSubstParamGo
    by_cases hnp : a.lvlHasParam u = false
    · simp only [hnp, Bool.not_false, ↓reduceIte]; intro _
      refine ⟨ArenaExt.refl a, trivial, hi, Lu, hu, fun φ => ?_⟩
      rw [Level.eval_subst]
      exact (hi.flagsSound hu).2.2 hnp φ (Level.substFn φ [p.toNat] [Lrep])
    · have hhp : a.lvlHasParam u = true := eq_true_of_not_eq_false ‹_›
      simp only [hhp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases htp : (a.lvlTag u == ltagParam) = true
      · simp only [htp, ↓reduceIte]
        have htpeq := (beqU32_eq_true _ _).mp htp
        cases hu with
        | @param _ p0 hl _ ha0 =>
          rw [ha0]
          by_cases heq : (p0 == p) = true
          · simp only [heq, ↓reduceIte]; intro _
            obtain rfl := (beqU32_eq_true _ _).mp heq
            exact ⟨ArenaExt.refl a, trivial, hi, Lrep, hrep, fun φ => by simp [Level.subst, Level.subst.go]⟩
          · have heqf : (p0 == p) = false := eq_false_of_not_eq_true ‹_›
            have hne : p.toNat ≠ p0.toNat := fun h => by
              have hEq := u32_eq_of_toNat_eq h.symm; subst hEq
              exact Bool.noConfusion (((beqU32_eq_true _ _).mpr rfl).symm.trans heqf)
            simp only [heqf, Bool.false_eq_true, ↓reduceIte]; intro _
            exact ⟨ArenaExt.refl a, trivial, hi, .param p0.toNat, .param hl htpeq ha0, fun φ => by
              simp [Level.subst, Level.subst.go, Level.eval, hne]⟩
        | zero _ ht' | succ _ ht' _ _ | max _ ht' _ _ _ _ | imax _ ht' _ _ _ _ =>
          rw [htpeq] at ht'; exact absurd ht' (by decide)
      · have htpf : (a.lvlTag u == ltagParam) = false := eq_false_of_not_eq_true ‹_›
        simp only [htpf, Bool.false_eq_true, ↓reduceIte]
        by_cases hts : (a.lvlTag u == ltagSucc) = true
        · simp only [hts, ↓reduceIte]
          have htseq := (beqU32_eq_true _ _).mp hts
          cases hu with
          | succ _ _ ha0 hu0 =>
            rw [ha0]
            cases hrec : lvlSubstParamGo p rep epoch fuel a _ with
            | mk a1 inner =>
              dsimp only
              by_cases hs : isSentinel32 inner = true
              · simp only [hs, ↓reduceIte]; intro h; exact Bool.noConfusion h
              · have hsf : isSentinel32 inner = false := eq_false_of_not_eq_true ‹_›
                simp only [hsf, Bool.false_eq_true, ↓reduceIte]
                have hih := lvlSubstParamGo_sound p rep epoch fuel a _ hi hrep hu0
                rw [hrec] at hih
                obtain ⟨hext1, hexpr1, hi1, L1, hd1, heq1⟩ := hih hsf
                intro hns2
                obtain ⟨hext2, hexpr2, hi2, hd2⟩ := mkLvlSucc_spec a1 inner epoch hi1 hd1 hns2
                refine ⟨hext1.trans hext2, hexpr2.trans hexpr1, hi2, .succ L1, hd2, fun φ => ?_⟩
                simp [Level.eval, Level.subst, heq1 φ]
          | zero _ ht' | max _ ht' _ _ _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
            rw [htseq] at ht'; exact absurd ht' (by decide)
        · have htsf : (a.lvlTag u == ltagSucc) = false := eq_false_of_not_eq_true ‹_›
          simp only [htsf, Bool.false_eq_true, ↓reduceIte]
          by_cases htm : (a.lvlTag u == ltagMax) = true
          · simp only [htm, ↓reduceIte]
            have htmeq := (beqU32_eq_true _ _).mp htm
            cases hu with
            | max _ _ ha0 ha1 hu0 hu1 =>
              rw [ha0, ha1]
              cases hr0 : lvlSubstParamGo p rep epoch fuel a _ with
              | mk a1 l0 =>
                dsimp only
                by_cases hs0 : isSentinel32 l0 = true
                · simp only [hs0, ↓reduceIte]; intro h; exact Bool.noConfusion h
                · have hs0f : isSentinel32 l0 = false := eq_false_of_not_eq_true ‹_›
                  simp only [hs0f, Bool.false_eq_true, ↓reduceIte]
                  have hih0 := lvlSubstParamGo_sound p rep epoch fuel a _ hi hrep hu0
                  rw [hr0] at hih0
                  obtain ⟨hext1, hexpr1, hi1, L0, hd0, heq0⟩ := hih0 hs0f
                  cases hr1 : lvlSubstParamGo p rep epoch fuel a1 _ with
                  | mk a2 l1 =>
                    dsimp only
                    by_cases hs1 : isSentinel32 l1 = true
                    · simp only [hs1, ↓reduceIte]; intro h; exact Bool.noConfusion h
                    · have hs1f : isSentinel32 l1 = false := eq_false_of_not_eq_true ‹_›
                      simp only [hs1f, Bool.false_eq_true, ↓reduceIte]
                      have hih1 := lvlSubstParamGo_sound p rep epoch fuel a1 _ hi1 (hrep.mono hext1) (hu1.mono hext1)
                      rw [hr1] at hih1
                      obtain ⟨hext2, hexpr2, hi2, L1, hd1, heq1⟩ := hih1 hs1f
                      intro hns3
                      obtain ⟨hext3, hexpr3, hi3, Lr, hdr, heqr⟩ :=
                        mkLvlMax_spec a2 l0 l1 epoch hi2 (hd0.mono hext2) hd1 hns3
                      refine ⟨(hext1.trans hext2).trans hext3, hexpr3.trans (hexpr2.trans hexpr1), hi3,
                              Lr, hdr, fun φ => ?_⟩
                      rw [heqr φ]; simp [Level.eval, Level.subst, heq0 φ, heq1 φ]
            | zero _ ht' | succ _ ht' _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
              rw [htmeq] at ht'; exact absurd ht' (by decide)
          · have htmf : (a.lvlTag u == ltagMax) = false := eq_false_of_not_eq_true ‹_›
            simp only [htmf, Bool.false_eq_true, ↓reduceIte]
            by_cases hti : (a.lvlTag u == ltagIMax) = true
            · simp only [hti, ↓reduceIte]
              have htieq := (beqU32_eq_true _ _).mp hti
              cases hu with
              | imax _ _ ha0 ha1 hu0 hu1 =>
                rw [ha0, ha1]
                cases hr0 : lvlSubstParamGo p rep epoch fuel a _ with
                | mk a1 l0 =>
                  dsimp only
                  by_cases hs0 : isSentinel32 l0 = true
                  · simp only [hs0, ↓reduceIte]; intro h; exact Bool.noConfusion h
                  · have hs0f : isSentinel32 l0 = false := eq_false_of_not_eq_true ‹_›
                    simp only [hs0f, Bool.false_eq_true, ↓reduceIte]
                    have hih0 := lvlSubstParamGo_sound p rep epoch fuel a _ hi hrep hu0
                    rw [hr0] at hih0
                    obtain ⟨hext1, hexpr1, hi1, L0, hd0, heq0⟩ := hih0 hs0f
                    cases hr1 : lvlSubstParamGo p rep epoch fuel a1 _ with
                    | mk a2 l1 =>
                      dsimp only
                      by_cases hs1 : isSentinel32 l1 = true
                      · simp only [hs1, ↓reduceIte]; intro h; exact Bool.noConfusion h
                      · have hs1f : isSentinel32 l1 = false := eq_false_of_not_eq_true ‹_›
                        simp only [hs1f, Bool.false_eq_true, ↓reduceIte]
                        have hih1 := lvlSubstParamGo_sound p rep epoch fuel a1 _ hi1 (hrep.mono hext1) (hu1.mono hext1)
                        rw [hr1] at hih1
                        obtain ⟨hext2, hexpr2, hi2, L1, hd1, heq1⟩ := hih1 hs1f
                        intro hns3
                        obtain ⟨hext3, hexpr3, hi3, Lr, hdr, heqr⟩ :=
                          mkLvlIMax_spec a2 l0 l1 epoch hi2 (hd0.mono hext2) hd1 hns3
                        refine ⟨(hext1.trans hext2).trans hext3, hexpr3.trans (hexpr2.trans hexpr1), hi3,
                                Lr, hdr, fun φ => ?_⟩
                        rw [heqr φ]; simp [Level.eval, Level.subst, heq0 φ, heq1 φ]
              | zero _ ht' | succ _ ht' _ _ | max _ ht' _ _ _ _ | param _ ht' _ =>
                rw [htieq] at ht'; exact absurd ht' (by decide)
            · have htif : (a.lvlTag u == ltagIMax) = false := eq_false_of_not_eq_true ‹_›
              simp only [htif, Bool.false_eq_true, ↓reduceIte]; intro _
              cases hu with
              | zero hl ht => exact ⟨ArenaExt.refl a, trivial, hi, .zero, .zero hl ht, fun _ => rfl⟩
              | succ _ ht _ _ => rw [ht] at htsf; exact absurd htsf (by decide)
              | max _ ht _ _ _ _ => rw [ht] at htmf; exact absurd htmf (by decide)
              | imax _ ht _ _ _ _ => rw [ht] at htif; exact absurd htif (by decide)
              | param _ ht _ => rw [ht] at htpf; exact absurd htpf (by decide)

/-! ### Memoized `lvlLeqC` Cache Invariant & `lvlLeqCore` / `lvlIsEquiv` Soundness -/

/-- Semantic cache predicate for `WmState.lvlLeqC`:
whenever `val = acceptVerdict32` and `key = packLvlLeqKey u v ku kv &&& keyMask63` with
`lvlLeqCanCache u v ku kv = true`, `u` and `v` denote levels satisfying `∀ φ, U + ku ≤ V + kv`. -/
@[expose] def LvlLeqPred (a : ConIxArena) (key : UInt64) (val _rLim _caps : UInt32) : Prop :=
  val = acceptVerdict32 →
  ∀ (u v : LevelId) (ku kv : Nat),
    lvlLeqCanCache u v ku kv = true →
    key = packLvlLeqKey u v ku kv &&& keyMask63 →
    ∃ Lu Lv, LvlDenotes a u Lu ∧ LvlDenotes a v Lv ∧
      ∀ φ, Level.eval φ Lu + ku ≤ Level.eval φ Lv + kv

@[expose] def LvlLeqCacheInv (a : ConIxArena) (ep : UInt32) (m : EpochMap64) : Prop :=
  m.Inv (LvlLeqPred a) ep

theorem lvlLeqPred_mono {a a' : ConIxArena} (hext : ArenaExt a a') :
    ∀ {k v r c}, LvlLeqPred a k v r c → LvlLeqPred a' k v r c := by
  intro k v r c hp hv u v' ku kv hcan hk
  obtain ⟨Lu, Lv, hu, hv', hle⟩ := hp hv u v' ku kv hcan hk
  exact ⟨Lu, Lv, hu.mono hext, hv'.mono hext, hle⟩

theorem lvlLeqCacheInv_mono {a a' : ConIxArena} {ep : UInt32} {m : EpochMap64}
    (hext : ArenaExt a a') (hc : LvlLeqCacheInv a ep m) :
    LvlLeqCacheInv a' ep m :=
  ⟨hc.1, hc.2.1, fun i hi hst => lvlLeqPred_mono hext (hc.2.2 i hi hst)⟩

private theorem packLvlLeqKey_inj {u₁ v₁ u₂ v₂ : LevelId} {ku₁ kv₁ ku₂ kv₂ : Nat}
    (h1 : lvlLeqCanCache u₁ v₁ ku₁ kv₁ = true) (h2 : lvlLeqCanCache u₂ v₂ ku₂ kv₂ = true)
    (heq : packLvlLeqKey u₁ v₁ ku₁ kv₁ &&& keyMask63 = packLvlLeqKey u₂ v₂ ku₂ kv₂ &&& keyMask63) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ ku₁ = ku₂ ∧ kv₁ = kv₂ := by
  have hparse : ∀ (u v : LevelId) (ku kv : Nat), lvlLeqCanCache u v ku kv = true →
      u.toNat < 2 ^ 30 ∧ v.toNat < 2 ^ 30 ∧
      ((ku = 0 ∧ kv < 4) ∨ (kv = 0 ∧ ku < 4)) ∧
      (if Nat.beq ku 0 then UInt8.ofNat kv else UInt8.ofNat (3 + ku)).toNat < 8 := by
    intro u v ku kv hc
    unfold lvlLeqCanCache at hc
    have ⟨huv, hkk⟩ := (Bool.and_eq_true _ _).mp hc
    have ⟨hu, hv⟩ := (Bool.and_eq_true _ _).mp huv
    have huLt : u.toNat < 2 ^ 30 := (u32Lt_eq_true _ _).mp hu
    have hvLt : v.toNat < 2 ^ 30 := (u32Lt_eq_true _ _).mp hv
    have hcases : (ku = 0 ∧ kv < 4) ∨ (kv = 0 ∧ ku < 4) := by
      rcases (Bool.or_eq_true _ _).mp hkk with h | h
      · have ⟨a, b⟩ := (Bool.and_eq_true _ _).mp h
        exact Or.inl ⟨(nat_beq_eq_true _ _).mp a, (nat_blt_eq_true _ _).mp b⟩
      · have ⟨a, b⟩ := (Bool.and_eq_true _ _).mp h
        exact Or.inr ⟨(nat_beq_eq_true _ _).mp a, (nat_blt_eq_true _ _).mp b⟩
    refine ⟨huLt, hvLt, hcases, ?_⟩
    by_cases hk0 : ku = 0
    · simp only [(nat_beq_eq_true _ _).mpr hk0, ↓reduceIte]
      rcases hcases with ⟨_, hkv⟩ | ⟨hkv0, _⟩
      · rw [u8_ofNat_toNat (by omega)]; omega
      · subst hkv0; rw [u8_ofNat_toNat (by omega)]; omega
    · have hk0f : Nat.beq ku 0 = false := by cases hb : Nat.beq ku 0 with | false => rfl | true => exact absurd ((nat_beq_eq_true _ _).mp hb) hk0
      simp only [hk0f, Bool.false_eq_true, ↓reduceIte]
      rcases hcases with ⟨h, _⟩ | ⟨_, hku⟩
      · exact absurd h hk0
      · rw [u8_ofNat_toNat (by omega)]; omega
  obtain ⟨hu1, hv1, hc1, ht1⟩ := hparse u₁ v₁ ku₁ kv₁ h1
  obtain ⟨hu2, hv2, hc2, ht2⟩ := hparse u₂ v₂ ku₂ kv₂ h2
  unfold packLvlLeqKey at heq
  rw [packTagPair30_and_keyMask63, packTagPair30_and_keyMask63] at heq
  obtain ⟨hteq, hueq, hveq⟩ := packTagPair30_inj ht1 ht2 hu1 hv1 hu2 hv2 heq
  refine ⟨hueq, hveq, ?_⟩
  have htn := congrArg UInt8.toNat hteq
  by_cases h10 : ku₁ = 0 <;> by_cases h20 : ku₂ = 0
  · simp only [(nat_beq_eq_true _ _).mpr h10, (nat_beq_eq_true _ _).mpr h20, ↓reduceIte] at htn
    rcases hc1 with ⟨_, hkv1⟩ | ⟨hkv1, _⟩ <;> rcases hc2 with ⟨_, hkv2⟩ | ⟨hkv2, _⟩
    · rw [u8_ofNat_toNat (by omega), u8_ofNat_toNat (by omega)] at htn; omega
    · subst hkv2; rw [u8_ofNat_toNat (by omega), u8_ofNat_toNat (by omega)] at htn; omega
    · subst hkv1; rw [u8_ofNat_toNat (by omega), u8_ofNat_toNat (by omega)] at htn; omega
    · subst hkv1; subst hkv2; omega
  · have h20f : Nat.beq ku₂ 0 = false := by cases hb : Nat.beq ku₂ 0 with | false => rfl | true => exact absurd ((nat_beq_eq_true _ _).mp hb) h20
    simp only [(nat_beq_eq_true _ _).mpr h10, h20f, Bool.false_eq_true, ↓reduceIte] at htn
    rcases hc1 with ⟨_, hkv1⟩ | ⟨hkv1, _⟩ <;> rcases hc2 with ⟨h, _⟩ | ⟨_, hku2⟩
    · exact absurd h h20
    · rw [u8_ofNat_toNat (by omega), u8_ofNat_toNat (by omega)] at htn; omega
    · exact absurd h h20
    · subst hkv1; rw [u8_ofNat_toNat (by omega), u8_ofNat_toNat (by omega)] at htn; omega
  · have h10f : Nat.beq ku₁ 0 = false := by cases hb : Nat.beq ku₁ 0 with | false => rfl | true => exact absurd ((nat_beq_eq_true _ _).mp hb) h10
    simp only [h10f, (nat_beq_eq_true _ _).mpr h20, Bool.false_eq_true, ↓reduceIte] at htn
    rcases hc1 with ⟨h, _⟩ | ⟨_, hku1⟩ <;> rcases hc2 with ⟨_, hkv2⟩ | ⟨hkv2, _⟩
    · exact absurd h h10
    · exact absurd h h10
    · rw [u8_ofNat_toNat (by omega), u8_ofNat_toNat (by omega)] at htn; omega
    · subst hkv2; rw [u8_ofNat_toNat (by omega), u8_ofNat_toNat (by omega)] at htn; omega
  · have h10f : Nat.beq ku₁ 0 = false := by cases hb : Nat.beq ku₁ 0 with | false => rfl | true => exact absurd ((nat_beq_eq_true _ _).mp hb) h10
    have h20f : Nat.beq ku₂ 0 = false := by cases hb : Nat.beq ku₂ 0 with | false => rfl | true => exact absurd ((nat_beq_eq_true _ _).mp hb) h20
    simp only [h10f, h20f, Bool.false_eq_true, ↓reduceIte] at htn
    rcases hc1 with ⟨h, _⟩ | ⟨hkv1, hku1⟩
    · exact absurd h h10
    · rcases hc2 with ⟨h, _⟩ | ⟨hkv2, hku2⟩
      · exact absurd h h20
      · rw [u8_ofNat_toNat (by omega), u8_ofNat_toNat (by omega)] at htn; omega

theorem lvlLeqCacheInv_hit {a : ConIxArena} {ep : UInt32} {m : EpochMap64}
    (hc : LvlLeqCacheInv a ep m) {u v : LevelId} {ku kv : Nat} {Lu Lv : Level}
    (hcan : lvlLeqCanCache u v ku kv = true) (hu : LvlDenotes a u Lu) (hv : LvlDenotes a v Lv)
    (hget : m.getSessionRaw (packLvlLeqKey u v ku kv) ep = acceptVerdict32) :
    ∀ φ, Level.eval φ Lu + ku ≤ Level.eval φ Lv + kv := by
  have hne : m.getSessionRaw (packLvlLeqKey u v ku kv) ep ≠ notFound32 := by
    rw [hget]; decide
  obtain ⟨_, _, hP⟩ := EpochMap64.getSessionRaw_sound hc (packLvlLeqKey u v ku kv) hne
  obtain ⟨Lu', Lv', hu', hv', hle⟩ := hP hget u v ku kv hcan rfl
  obtain rfl := hu.det hu'
  obtain rfl := hv.det hv'
  exact hle

theorem lvlLeqCacheInv_insert {a : ConIxArena} {ep : UInt32} {m : EpochMap64}
    (hc : LvlLeqCacheInv a ep m) {u v : LevelId} {ku kv : Nat} {Lu Lv : Level}
    (hcan : lvlLeqCanCache u v ku kv = true) (hu : LvlDenotes a u Lu) (hv : LvlDenotes a v Lv)
    (hle : ∀ φ, Level.eval φ Lu + ku ≤ Level.eval φ Lv + kv) :
    LvlLeqCacheInv a ep (m.insertSession (packLvlLeqKey u v ku kv) acceptVerdict32 ep) := by
  refine EpochMap64.insertSession_inv hc ?_
  intro _ u' v' ku' kv' hcan' heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := packLvlLeqKey_inj hcan hcan' heq
  exact ⟨Lu, Lv, hu, hv, hle⟩

private theorem nat_max_distrib_left (x y z : Nat) :
    Nat.max x (Nat.max y z) = Nat.max (Nat.max x y) (Nat.max x z) :=
  Nat.le_antisymm
    (Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left x y) (Nat.le_max_left _ _),
      Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_right x y) (Nat.le_max_left _ _),
                      Nat.le_trans (Nat.le_max_right x z) (Nat.le_max_right _ _)⟩⟩)
    (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_left y z) (Nat.le_max_right _ _)⟩,
                     Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_right y z) (Nat.le_max_right _ _)⟩⟩)

private theorem nat_max_distrib_right (x y z : Nat) :
    Nat.max x (Nat.max y z) = Nat.max (Nat.max x z) (Nat.max y z) :=
  Nat.le_antisymm
    (Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left x z) (Nat.le_max_left _ _),
      Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left y z) (Nat.le_max_right _ _),
                      Nat.le_trans (Nat.le_max_right y z) (Nat.le_max_right _ _)⟩⟩)
    (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_max_right y z) (Nat.le_max_right _ _)⟩,
                     Nat.le_max_right _ _⟩)

private theorem lvl_eval_imax_max (φ : LevelParam → Nat) (a b c : Level) :
    Level.eval φ (.imax a (.max b c)) = Nat.max (Level.eval φ (.imax a b)) (Level.eval φ (.imax a c)) := by
  have h : ∀ x y z : Nat,
      (if Nat.max y z = 0 then 0 else Nat.max x (Nat.max y z)) =
        Nat.max (if y = 0 then 0 else Nat.max x y) (if z = 0 then 0 else Nat.max x z) := by
    intro x y z
    cases y with
    | zero =>
      cases z with
      | zero => simp
      | succ z' =>
        have h1 : Nat.max 0 (z' + 1) = z' + 1 := Nat.zero_max _
        have h2 : Nat.max 0 (Nat.max x (z' + 1)) = Nat.max x (z' + 1) := Nat.zero_max _
        simp [h1, h2]
    | succ y' =>
      cases z with
      | zero =>
        have h1 : Nat.max (y' + 1) 0 = y' + 1 := Nat.max_zero _
        have h2 : Nat.max (Nat.max x (y' + 1)) 0 = Nat.max x (y' + 1) := Nat.max_zero _
        simp [h1, h2]
      | succ z' =>
        have hne : Nat.max (y' + 1) (z' + 1) ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos y') (Nat.le_max_left _ _))
        simp only [Nat.succ_ne_zero, hne, ↓reduceIte]
        exact nat_max_distrib_left x (y' + 1) (z' + 1)
  exact h (Level.eval φ a) (Level.eval φ b) (Level.eval φ c)

private theorem lvl_eval_imax_imax (φ : LevelParam → Nat) (a b c : Level) :
    Level.eval φ (.imax a (.imax b c)) = Nat.max (Level.eval φ (.imax a c)) (Level.eval φ (.imax b c)) := by
  have h : ∀ x y z : Nat,
      (if (if z = 0 then 0 else Nat.max y z) = 0 then 0 else Nat.max x (if z = 0 then 0 else Nat.max y z)) =
        Nat.max (if z = 0 then 0 else Nat.max x z) (if z = 0 then 0 else Nat.max y z) := by
    intro x y z
    cases z with
    | zero => simp
    | succ z' =>
      have hne : Nat.max y (z' + 1) ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos z') (Nat.le_max_right _ _))
      simp only [Nat.succ_ne_zero, hne, ↓reduceIte]
      exact nat_max_distrib_right x y (z' + 1)
  exact h (Level.eval φ a) (Level.eval φ b) (Level.eval φ c)

theorem isSentinel32_mkScratchHandle {idx : Nat} (h : idx < 2 ^ 29) :
    isSentinel32 (mkScratchHandle idx) = false := by
  unfold isSentinel32 mkScratchHandle
  have hlt : (scratchFlag32 ||| (UInt32.ofNat idx &&& scratchIdxMask32)).toNat < falseSentinel32.toNat := by
    have h1 : (UInt32.ofNat idx).toNat = idx := u32_ofNat_toNat (by omega)
    have hmask : (UInt32.ofNat idx &&& scratchIdxMask32).toNat < 2 ^ 29 := by
      rw [u32_and_mask_lt_m (k := 29) (by decide) (by omega), h1]; exact h
    have h2 : (scratchFlag32 ||| (UInt32.ofNat idx &&& scratchIdxMask32)).toNat < 2 ^ 30 := by
      rw [UInt32.toNat_or]
      exact Nat.or_lt_two_pow (by decide : scratchFlag32.toNat < 2 ^ 30) (by omega)
    have h3 : 2 ^ 30 < falseSentinel32.toNat := by decide
    omega
  cases hb : u32Le falseSentinel32 (scratchFlag32 ||| (UInt32.ofNat idx &&& scratchIdxMask32)) with
  | false => rfl
  | true => have := (u32Le_eq_true _ _).mp hb; omega

private theorem scratchLvl_internRaw_sentinel (s : ScratchLevelSoA) (tag x y flags epoch : UInt32)
    (hsz : ScratchLvlSizesOk s) :
    let (s', id) := s.internRaw tag x y flags epoch
    isSentinel32 id = true → s' = s := by
  rcases s with ⟨info, a0, a1, cnt, cap, hc⟩
  dsimp only [ScratchLvlSizesOk] at hsz
  rcases hsz with ⟨hcap, hcnt, _, _, _⟩
  unfold ScratchLevelSoA.internRaw; dsimp only
  split
  · split
    · intro _; rfl
    · split
      · intro _; rfl
      · intro hs
        rw [isSentinel32_mkScratchHandle (by omega)] at hs; exact Bool.noConfusion hs
  · split
    · intro _; rfl
    · intro hs
      rw [isSentinel32_mkScratchHandle (by omega)] at hs; exact Bool.noConfusion hs

private theorem mkLvlRaw_sentinel (a : ConIxArena) (tag x y flags epoch : UInt32)
    (hi : ArenaLvlInv a) :
    let (a', id) := a.mkLvlRaw tag x y flags epoch
    isSentinel32 id = true → a' = a := by
  unfold ConIxArena.mkLvlRaw; dsimp only
  split
  · split
    · intro _; rfl
    · intro hs
      have h := scratchLvl_internRaw_sentinel a.scratchLvls tag x y flags epoch hi.sizesOk hs
      cases a; dsimp only at h ⊢; congr 1
  · intro hs
    have h := scratchLvl_internRaw_sentinel a.scratchLvls tag x y flags epoch hi.sizesOk hs
    cases a; dsimp only at h ⊢; congr 1

theorem mkLvlSucc_ext (a : ConIxArena) (u epoch : UInt32) {L : Level}
    (hi : ArenaLvlInv a) (hu : LvlDenotes a u L) :
    let (a', _) := a.mkLvlSucc u epoch
    ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ArenaLvlInv a' := by
  cases hs : isSentinel32 (a.mkLvlSucc u epoch).2 with
  | false =>
    obtain ⟨h1, h2, h3, _⟩ := mkLvlSucc_spec a u epoch hi hu hs
    exact ⟨h1, h2, h3⟩
  | true =>
    unfold ConIxArena.mkLvlSucc at hs ⊢
    have heq := mkLvlRaw_sentinel a ltagSucc u 0 ((a.lvlFlags u &&& lflagHasParam) ||| lflagNeverZero) epoch hi
    cases hr : a.mkLvlRaw ltagSucc u 0 ((a.lvlFlags u &&& lflagHasParam) ||| lflagNeverZero) epoch with
    | mk a' id =>
      rw [hr] at hs heq; dsimp only at hs heq ⊢
      rw [heq hs]; exact ⟨ArenaExt.refl a, rfl, hi⟩

theorem mkLvlParam_ext (a : ConIxArena) (p epoch : UInt32) (hi : ArenaLvlInv a) :
    let (a', _) := a.mkLvlParam p epoch
    ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ArenaLvlInv a' := by
  cases hs : isSentinel32 (a.mkLvlParam p epoch).2 with
  | false =>
    obtain ⟨h1, h2, h3, _⟩ := mkLvlParam_spec a p epoch hi hs
    exact ⟨h1, h2, h3⟩
  | true =>
    unfold ConIxArena.mkLvlParam at hs ⊢
    have heq := mkLvlRaw_sentinel a ltagParam p 0 lflagHasParam epoch hi
    cases hr : a.mkLvlRaw ltagParam p 0 lflagHasParam epoch with
    | mk a' id =>
      rw [hr] at hs heq; dsimp only at hs heq ⊢
      rw [heq hs]; exact ⟨ArenaExt.refl a, rfl, hi⟩

theorem mkLvlMaxCore_ext : ∀ (fuel : Nat) (a : ConIxArena) (u v epoch : UInt32) {Lu Lv : Level},
    ArenaLvlInv a → LvlDenotes a u Lu → LvlDenotes a v Lv →
    let (a', _) := ConIxArena.mkLvlMaxCore fuel a u v epoch
    ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ArenaLvlInv a'
  | 0, a, u, v, epoch, Lu, Lv, hi, hu, hv => by
    cases hs : isSentinel32 (ConIxArena.mkLvlMaxCore 0 a u v epoch).2 with
    | false =>
      obtain ⟨h1, h2, h3, _⟩ := mkLvlMaxCore_spec 0 a u v epoch hi hu hv hs
      exact ⟨h1, h2, h3⟩
    | true =>
      unfold ConIxArena.mkLvlMaxCore at hs ⊢
      have heq := mkLvlRaw_sentinel a ltagMax u v
        (((a.lvlFlags u ||| a.lvlFlags v) &&& (lflagHasParam ||| lflagNeverZero)) |||
         ((a.lvlFlags u &&& a.lvlFlags v) &&& lflagAlwaysZero)) epoch hi
      cases hr : a.mkLvlRaw ltagMax u v
        (((a.lvlFlags u ||| a.lvlFlags v) &&& (lflagHasParam ||| lflagNeverZero)) |||
         ((a.lvlFlags u &&& a.lvlFlags v) &&& lflagAlwaysZero)) epoch with
      | mk a' id =>
        rw [hr] at hs heq; dsimp only at hs heq ⊢
        rw [heq hs]; exact ⟨ArenaExt.refl a, rfl, hi⟩
  | fuel + 1, a, u, v, epoch, Lu, Lv, hi, hu, hv => by
    unfold ConIxArena.mkLvlMaxCore
    by_cases huv : (u == v) = true
    · simp only [huv, ↓reduceIte]; exact ⟨ArenaExt.refl a, trivial, hi⟩
    · have huvf : (u == v) = false := eq_false_of_not_eq_true ‹_›
      simp only [huvf, Bool.false_eq_true, ↓reduceIte]
      by_cases hazu : a.lvlIsAlwaysZero u = true
      · simp only [hazu, ↓reduceIte]; exact ⟨ArenaExt.refl a, trivial, hi⟩
      · have hazuf : a.lvlIsAlwaysZero u = false := eq_false_of_not_eq_true ‹_›
        simp only [hazuf, Bool.false_eq_true, ↓reduceIte]
        by_cases hazv : a.lvlIsAlwaysZero v = true
        · simp only [hazv, ↓reduceIte]; exact ⟨ArenaExt.refl a, trivial, hi⟩
        · have hazvf : a.lvlIsAlwaysZero v = false := eq_false_of_not_eq_true ‹_›
          simp only [hazvf, Bool.false_eq_true, ↓reduceIte]
          by_cases hss : (a.lvlTag u == ltagSucc && a.lvlTag v == ltagSucc) = true
          · simp only [hss, ↓reduceIte]
            have ⟨hsu, hsv⟩ := (Bool.and_eq_true _ _).mp hss
            have htu := (beqU32_eq_true _ _).mp hsu
            have htv := (beqU32_eq_true _ _).mp hsv
            cases hu with
            | succ _ _ ha0 hu0 =>
              cases hv with
              | succ _ _ hb0 hv0 =>
                rw [ha0, hb0]
                cases hrec : ConIxArena.mkLvlMaxCore fuel a _ _ epoch with
                | mk a1 m =>
                  dsimp only
                  by_cases hm : isSentinel32 m = true
                  · simp only [hm, ↓reduceIte]
                    have hih := mkLvlMaxCore_ext fuel a _ _ epoch hi hu0 hv0
                    rw [hrec] at hih; exact hih
                  · have hmf : isSentinel32 m = false := eq_false_of_not_eq_true ‹_›
                    simp only [hmf, Bool.false_eq_true, ↓reduceIte]
                    have hih := mkLvlMaxCore_spec fuel a _ _ epoch hi hu0 hv0
                    rw [hrec] at hih
                    obtain ⟨hext1, hexpr1, hi1, Lm, hmD, _⟩ := hih hmf
                    obtain ⟨hext2, hexpr2, hi2⟩ := mkLvlSucc_ext a1 m epoch hi1 hmD
                    exact ⟨hext1.trans hext2, hexpr2.trans hexpr1, hi2⟩
              | zero _ ht' | max _ ht' _ _ _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
                rw [htv] at ht'; exact absurd ht' (by decide)
            | zero _ ht' | max _ ht' _ _ _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
              rw [htu] at ht'; exact absurd ht' (by decide)
          · have hssf : (a.lvlTag u == ltagSucc && a.lvlTag v == ltagSucc) = false := eq_false_of_not_eq_true ‹_›
            simp only [hssf, Bool.false_eq_true, ↓reduceIte]
            cases hs : isSentinel32 (a.mkLvlRaw ltagMax u v ((a.lvlFlags u ||| a.lvlFlags v) &&& (lflagHasParam ||| lflagNeverZero)) epoch).2 with
            | false =>
              obtain ⟨h1, h2, h3, _⟩ := lvlMax_mkRaw_spec a u v epoch hi hu hv false hs
              exact ⟨h1, h2, h3⟩
            | true =>
              have heq := mkLvlRaw_sentinel a ltagMax u v ((a.lvlFlags u ||| a.lvlFlags v) &&& (lflagHasParam ||| lflagNeverZero)) epoch hi
              cases hr : a.mkLvlRaw ltagMax u v ((a.lvlFlags u ||| a.lvlFlags v) &&& (lflagHasParam ||| lflagNeverZero)) epoch with
              | mk a' id =>
                rw [hr] at hs heq; dsimp only at hs heq ⊢
                rw [heq hs]; exact ⟨ArenaExt.refl a, rfl, hi⟩

theorem mkLvlMax_ext (a : ConIxArena) (u v epoch : UInt32) {Lu Lv : Level}
    (hi : ArenaLvlInv a) (hu : LvlDenotes a u Lu) (hv : LvlDenotes a v Lv) :
    let (a', _) := a.mkLvlMax u v epoch
    ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ArenaLvlInv a' :=
  mkLvlMaxCore_ext 64 a u v epoch hi hu hv

theorem mkLvlIMax_ext (a : ConIxArena) (u v epoch : UInt32) {Lu Lv : Level}
    (hi : ArenaLvlInv a) (hu : LvlDenotes a u Lu) (hv : LvlDenotes a v Lv) :
    let (a', _) := a.mkLvlIMax u v epoch
    ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ArenaLvlInv a' := by
  cases hs : isSentinel32 (a.mkLvlIMax u v epoch).2 with
  | false =>
    obtain ⟨h1, h2, h3, _⟩ := mkLvlIMax_spec a u v epoch hi hu hv hs
    exact ⟨h1, h2, h3⟩
  | true =>
    unfold ConIxArena.mkLvlIMax at hs ⊢
    by_cases hazv : a.lvlIsAlwaysZero v = true
    · simp only [hazv, ↓reduceIte]; exact ⟨ArenaExt.refl a, trivial, hi⟩
    · have hazvf : a.lvlIsAlwaysZero v = false := eq_false_of_not_eq_true ‹_›
      simp only [hazvf, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      by_cases hnzv : a.lvlIsNeverZero v = true
      · simp only [hnzv, ↓reduceIte]; exact mkLvlMax_ext a u v epoch hi hu hv
      · have hnzvf : a.lvlIsNeverZero v = false := eq_false_of_not_eq_true ‹_›
        simp only [hnzvf, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        by_cases hazu : a.lvlIsAlwaysZero u = true
        · simp only [hazu, ↓reduceIte]; exact ⟨ArenaExt.refl a, trivial, hi⟩
        · have hazuf : a.lvlIsAlwaysZero u = false := eq_false_of_not_eq_true ‹_›
          simp only [hazuf, Bool.false_eq_true, ↓reduceIte] at hs ⊢
          by_cases h1 : (a.lvlTag u == ltagSucc && a.lvlIsAlwaysZero (a.lvlArg0 u)) = true
          · simp only [h1, ↓reduceIte]; exact ⟨ArenaExt.refl a, trivial, hi⟩
          · have h1f : (a.lvlTag u == ltagSucc && a.lvlIsAlwaysZero (a.lvlArg0 u)) = false := eq_false_of_not_eq_true ‹_›
            simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hs ⊢
            by_cases huv : (u == v) = true
            · simp only [huv, ↓reduceIte]; exact ⟨ArenaExt.refl a, trivial, hi⟩
            · have huvf : (u == v) = false := eq_false_of_not_eq_true ‹_›
              simp only [huvf, Bool.false_eq_true, ↓reduceIte] at hs ⊢
              have heq := mkLvlRaw_sentinel a ltagIMax u v ((a.lvlFlags u ||| a.lvlFlags v) &&& lflagHasParam) epoch hi
              cases hr : a.mkLvlRaw ltagIMax u v ((a.lvlFlags u ||| a.lvlFlags v) &&& lflagHasParam) epoch with
              | mk a' id =>
                rw [hr] at hs heq; dsimp only at hs heq ⊢
                rw [heq hs]; exact ⟨ArenaExt.refl a, rfl, hi⟩

theorem lvlSubstParamGo_ext (p rep epoch : UInt32) {Lrep : Level} :
    ∀ (fuel : Nat) (a : ConIxArena) (u : LevelId) {Lu : Level},
      ArenaLvlInv a → LvlDenotes a rep Lrep → LvlDenotes a u Lu →
      let (a', _) := lvlSubstParamGo p rep epoch fuel a u
      ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ArenaLvlInv a'
  | 0, a, _, _, hi, _, _ => by unfold lvlSubstParamGo; exact ⟨ArenaExt.refl a, rfl, hi⟩
  | fuel + 1, a, u, Lu, hi, hrep, hu => by
    cases hs : isSentinel32 (lvlSubstParamGo p rep epoch (fuel + 1) a u).2 with
    | false =>
      obtain ⟨h1, h2, h3, _⟩ := lvlSubstParamGo_sound p rep epoch (fuel + 1) a u hi hrep hu hs
      exact ⟨h1, h2, h3⟩
    | true =>
      unfold lvlSubstParamGo
      by_cases hnp : a.lvlHasParam u = false
      · simp only [hnp, Bool.not_false, ↓reduceIte]; exact ⟨ArenaExt.refl a, trivial, hi⟩
      · have hhp : a.lvlHasParam u = true := eq_true_of_not_eq_false ‹_›
        simp only [hhp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases htp : (a.lvlTag u == ltagParam) = true
        · simp only [htp, ↓reduceIte]; split <;> exact ⟨ArenaExt.refl a, rfl, hi⟩
        · have htpf : (a.lvlTag u == ltagParam) = false := eq_false_of_not_eq_true ‹_›
          simp only [htpf, Bool.false_eq_true, ↓reduceIte]
          by_cases hts : (a.lvlTag u == ltagSucc) = true
          · simp only [hts, ↓reduceIte]
            have htseq := (beqU32_eq_true _ _).mp hts
            cases hu with
            | succ _ _ ha0 hu0 =>
              rw [ha0]
              cases hr : lvlSubstParamGo p rep epoch fuel a _ with
              | mk a1 inner =>
                dsimp only
                by_cases hsi : isSentinel32 inner = true
                · simp only [hsi, ↓reduceIte]
                  have hih := lvlSubstParamGo_ext p rep epoch fuel a _ hi hrep hu0
                  rw [hr] at hih; exact hih
                · have hsif : isSentinel32 inner = false := eq_false_of_not_eq_true ‹_›
                  simp only [hsif, Bool.false_eq_true, ↓reduceIte]
                  have hih := lvlSubstParamGo_sound p rep epoch fuel a _ hi hrep hu0
                  rw [hr] at hih
                  obtain ⟨hext1, hexpr1, hi1, L1, hd1, _⟩ := hih hsif
                  obtain ⟨hext2, hexpr2, hi2⟩ := mkLvlSucc_ext a1 inner epoch hi1 hd1
                  exact ⟨hext1.trans hext2, hexpr2.trans hexpr1, hi2⟩
            | zero _ ht' | max _ ht' _ _ _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
              rw [htseq] at ht'; exact absurd ht' (by decide)
          · have htsf : (a.lvlTag u == ltagSucc) = false := eq_false_of_not_eq_true ‹_›
            simp only [htsf, Bool.false_eq_true, ↓reduceIte]
            by_cases htm : (a.lvlTag u == ltagMax) = true
            · simp only [htm, ↓reduceIte]
              have htmeq := (beqU32_eq_true _ _).mp htm
              cases hu with
              | max _ _ ha0 ha1 hu0 hu1 =>
                rw [ha0, ha1]
                cases hr0 : lvlSubstParamGo p rep epoch fuel a _ with
                | mk a1 l0 =>
                  dsimp only
                  by_cases hs0 : isSentinel32 l0 = true
                  · simp only [hs0, ↓reduceIte]
                    have hih := lvlSubstParamGo_ext p rep epoch fuel a _ hi hrep hu0
                    rw [hr0] at hih; exact hih
                  · have hs0f : isSentinel32 l0 = false := eq_false_of_not_eq_true ‹_›
                    simp only [hs0f, Bool.false_eq_true, ↓reduceIte]
                    have hih0 := lvlSubstParamGo_sound p rep epoch fuel a _ hi hrep hu0
                    rw [hr0] at hih0
                    obtain ⟨hext1, hexpr1, hi1, L0, hd0, _⟩ := hih0 hs0f
                    cases hr1 : lvlSubstParamGo p rep epoch fuel a1 _ with
                    | mk a2 l1 =>
                      dsimp only
                      by_cases hs1 : isSentinel32 l1 = true
                      · simp only [hs1, ↓reduceIte]
                        have hih1 := lvlSubstParamGo_ext p rep epoch fuel a1 _ hi1 (hrep.mono hext1) (hu1.mono hext1)
                        rw [hr1] at hih1
                        exact ⟨hext1.trans hih1.1, hih1.2.1.trans hexpr1, hih1.2.2⟩
                      · have hs1f : isSentinel32 l1 = false := eq_false_of_not_eq_true ‹_›
                        simp only [hs1f, Bool.false_eq_true, ↓reduceIte]
                        have hih1 := lvlSubstParamGo_sound p rep epoch fuel a1 _ hi1 (hrep.mono hext1) (hu1.mono hext1)
                        rw [hr1] at hih1
                        obtain ⟨hext2, hexpr2, hi2, L1, hd1, _⟩ := hih1 hs1f
                        obtain ⟨hext3, hexpr3, hi3⟩ := mkLvlMax_ext a2 l0 l1 epoch hi2 (hd0.mono hext2) hd1
                        exact ⟨(hext1.trans hext2).trans hext3, hexpr3.trans (hexpr2.trans hexpr1), hi3⟩
              | zero _ ht' | succ _ ht' _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
                rw [htmeq] at ht'; exact absurd ht' (by decide)
            · have htmf : (a.lvlTag u == ltagMax) = false := eq_false_of_not_eq_true ‹_›
              simp only [htmf, Bool.false_eq_true, ↓reduceIte]
              by_cases hti : (a.lvlTag u == ltagIMax) = true
              · simp only [hti, ↓reduceIte]
                have htieq := (beqU32_eq_true _ _).mp hti
                cases hu with
                | imax _ _ ha0 ha1 hu0 hu1 =>
                  rw [ha0, ha1]
                  cases hr0 : lvlSubstParamGo p rep epoch fuel a _ with
                  | mk a1 l0 =>
                    dsimp only
                    by_cases hs0 : isSentinel32 l0 = true
                    · simp only [hs0, ↓reduceIte]
                      have hih := lvlSubstParamGo_ext p rep epoch fuel a _ hi hrep hu0
                      rw [hr0] at hih; exact hih
                    · have hs0f : isSentinel32 l0 = false := eq_false_of_not_eq_true ‹_›
                      simp only [hs0f, Bool.false_eq_true, ↓reduceIte]
                      have hih0 := lvlSubstParamGo_sound p rep epoch fuel a _ hi hrep hu0
                      rw [hr0] at hih0
                      obtain ⟨hext1, hexpr1, hi1, L0, hd0, _⟩ := hih0 hs0f
                      cases hr1 : lvlSubstParamGo p rep epoch fuel a1 _ with
                      | mk a2 l1 =>
                        dsimp only
                        by_cases hs1 : isSentinel32 l1 = true
                        · simp only [hs1, ↓reduceIte]
                          have hih1 := lvlSubstParamGo_ext p rep epoch fuel a1 _ hi1 (hrep.mono hext1) (hu1.mono hext1)
                          rw [hr1] at hih1
                          exact ⟨hext1.trans hih1.1, hih1.2.1.trans hexpr1, hih1.2.2⟩
                        · have hs1f : isSentinel32 l1 = false := eq_false_of_not_eq_true ‹_›
                          simp only [hs1f, Bool.false_eq_true, ↓reduceIte]
                          have hih1 := lvlSubstParamGo_sound p rep epoch fuel a1 _ hi1 (hrep.mono hext1) (hu1.mono hext1)
                          rw [hr1] at hih1
                          obtain ⟨hext2, hexpr2, hi2, L1, hd1, _⟩ := hih1 hs1f
                          obtain ⟨hext3, hexpr3, hi3⟩ := mkLvlIMax_ext a2 l0 l1 epoch hi2 (hd0.mono hext2) hd1
                          exact ⟨(hext1.trans hext2).trans hext3, hexpr3.trans (hexpr2.trans hexpr1), hi3⟩
                | zero _ ht' | succ _ ht' _ _ | max _ ht' _ _ _ _ | param _ ht' _ =>
                  rw [htieq] at ht'; exact absurd ht' (by decide)
              · have htif : (a.lvlTag u == ltagIMax) = false := eq_false_of_not_eq_true ‹_›
                simp only [htif, Bool.false_eq_true, ↓reduceIte]
                exact ⟨ArenaExt.refl a, trivial, hi⟩

theorem lvlInstFromBufGo_ext (wm : WmArea) (lvlBase lvlLen epoch : UInt32) {us : List Level} :
    ∀ (fuel : Nat) (a : ConIxArena) (u : LevelId) {Lu : Level},
      ArenaLvlInv a → WmLvlSliceDenotes a wm lvlBase lvlLen us → LvlDenotes a u Lu →
      let (a', _) := lvlInstFromBufGo wm lvlBase lvlLen epoch fuel a u
      ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ArenaLvlInv a'
  | 0, a, _, _, hi, _, _ => by unfold lvlInstFromBufGo; exact ⟨ArenaExt.refl a, rfl, hi⟩
  | fuel + 1, a, u, Lu, hi, hus, hu => by
    cases hs : isSentinel32 (lvlInstFromBufGo wm lvlBase lvlLen epoch (fuel + 1) a u).2 with
    | false =>
      obtain ⟨h1, h2, h3, _⟩ := lvlInstFromBufGo_sound wm lvlBase lvlLen epoch (fuel + 1) a u hi hus hu hs
      exact ⟨h1, h2, h3⟩
    | true =>
      unfold lvlInstFromBufGo
      by_cases hnp : a.lvlHasParam u = false
      · simp only [hnp, Bool.not_false, ↓reduceIte]; exact ⟨ArenaExt.refl a, trivial, hi⟩
      · have hhp : a.lvlHasParam u = true := eq_true_of_not_eq_false ‹_›
        simp only [hhp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases htp : (a.lvlTag u == ltagParam) = true
        · simp only [htp, ↓reduceIte]; split <;> exact ⟨ArenaExt.refl a, rfl, hi⟩
        · have htpf : (a.lvlTag u == ltagParam) = false := eq_false_of_not_eq_true ‹_›
          simp only [htpf, Bool.false_eq_true, ↓reduceIte]
          by_cases hts : (a.lvlTag u == ltagSucc) = true
          · simp only [hts, ↓reduceIte]
            have htseq := (beqU32_eq_true _ _).mp hts
            cases hu with
            | succ _ _ ha0 hu0 =>
              rw [ha0]
              cases hr : lvlInstFromBufGo wm lvlBase lvlLen epoch fuel a _ with
              | mk a1 inner =>
                dsimp only
                by_cases hsi : isSentinel32 inner = true
                · simp only [hsi, ↓reduceIte]
                  have hih := lvlInstFromBufGo_ext wm lvlBase lvlLen epoch fuel a _ hi hus hu0
                  rw [hr] at hih; exact hih
                · have hsif : isSentinel32 inner = false := eq_false_of_not_eq_true ‹_›
                  simp only [hsif, Bool.false_eq_true, ↓reduceIte]
                  have hih := lvlInstFromBufGo_sound wm lvlBase lvlLen epoch fuel a _ hi hus hu0
                  rw [hr] at hih
                  obtain ⟨hext1, hexpr1, hi1, L1, hd1, _⟩ := hih hsif
                  obtain ⟨hext2, hexpr2, hi2⟩ := mkLvlSucc_ext a1 inner epoch hi1 hd1
                  exact ⟨hext1.trans hext2, hexpr2.trans hexpr1, hi2⟩
            | zero _ ht' | max _ ht' _ _ _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
              rw [htseq] at ht'; exact absurd ht' (by decide)
          · have htsf : (a.lvlTag u == ltagSucc) = false := eq_false_of_not_eq_true ‹_›
            simp only [htsf, Bool.false_eq_true, ↓reduceIte]
            by_cases htm : (a.lvlTag u == ltagMax) = true
            · simp only [htm, ↓reduceIte]
              have htmeq := (beqU32_eq_true _ _).mp htm
              cases hu with
              | max _ _ ha0 ha1 hu0 hu1 =>
                rw [ha0, ha1]
                cases hr0 : lvlInstFromBufGo wm lvlBase lvlLen epoch fuel a _ with
                | mk a1 l0 =>
                  dsimp only
                  by_cases hs0 : isSentinel32 l0 = true
                  · simp only [hs0, ↓reduceIte]
                    have hih := lvlInstFromBufGo_ext wm lvlBase lvlLen epoch fuel a _ hi hus hu0
                    rw [hr0] at hih; exact hih
                  · have hs0f : isSentinel32 l0 = false := eq_false_of_not_eq_true ‹_›
                    simp only [hs0f, Bool.false_eq_true, ↓reduceIte]
                    have hih0 := lvlInstFromBufGo_sound wm lvlBase lvlLen epoch fuel a _ hi hus hu0
                    rw [hr0] at hih0
                    obtain ⟨hext1, hexpr1, hi1, L0, hd0, _⟩ := hih0 hs0f
                    have hus1 : WmLvlSliceDenotes a1 wm lvlBase lvlLen us :=
                      ⟨hus.1, hus.2.1, fun i hii => (hus.2.2 i hii).mono hext1⟩
                    cases hr1 : lvlInstFromBufGo wm lvlBase lvlLen epoch fuel a1 _ with
                    | mk a2 l1 =>
                      dsimp only
                      by_cases hs1 : isSentinel32 l1 = true
                      · simp only [hs1, ↓reduceIte]
                        have hih1 := lvlInstFromBufGo_ext wm lvlBase lvlLen epoch fuel a1 _ hi1 hus1 (hu1.mono hext1)
                        rw [hr1] at hih1
                        exact ⟨hext1.trans hih1.1, hih1.2.1.trans hexpr1, hih1.2.2⟩
                      · have hs1f : isSentinel32 l1 = false := eq_false_of_not_eq_true ‹_›
                        simp only [hs1f, Bool.false_eq_true, ↓reduceIte]
                        have hih1 := lvlInstFromBufGo_sound wm lvlBase lvlLen epoch fuel a1 _ hi1 hus1 (hu1.mono hext1)
                        rw [hr1] at hih1
                        obtain ⟨hext2, hexpr2, hi2, L1, hd1, _⟩ := hih1 hs1f
                        obtain ⟨hext3, hexpr3, hi3⟩ := mkLvlMax_ext a2 l0 l1 epoch hi2 (hd0.mono hext2) hd1
                        exact ⟨(hext1.trans hext2).trans hext3, hexpr3.trans (hexpr2.trans hexpr1), hi3⟩
              | zero _ ht' | succ _ ht' _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
                rw [htmeq] at ht'; exact absurd ht' (by decide)
            · have htmf : (a.lvlTag u == ltagMax) = false := eq_false_of_not_eq_true ‹_›
              simp only [htmf, Bool.false_eq_true, ↓reduceIte]
              by_cases hti : (a.lvlTag u == ltagIMax) = true
              · simp only [hti, ↓reduceIte]
                have htieq := (beqU32_eq_true _ _).mp hti
                cases hu with
                | imax _ _ ha0 ha1 hu0 hu1 =>
                  rw [ha0, ha1]
                  cases hr0 : lvlInstFromBufGo wm lvlBase lvlLen epoch fuel a _ with
                  | mk a1 l0 =>
                    dsimp only
                    by_cases hs0 : isSentinel32 l0 = true
                    · simp only [hs0, ↓reduceIte]
                      have hih := lvlInstFromBufGo_ext wm lvlBase lvlLen epoch fuel a _ hi hus hu0
                      rw [hr0] at hih; exact hih
                    · have hs0f : isSentinel32 l0 = false := eq_false_of_not_eq_true ‹_›
                      simp only [hs0f, Bool.false_eq_true, ↓reduceIte]
                      have hih0 := lvlInstFromBufGo_sound wm lvlBase lvlLen epoch fuel a _ hi hus hu0
                      rw [hr0] at hih0
                      obtain ⟨hext1, hexpr1, hi1, L0, hd0, _⟩ := hih0 hs0f
                      have hus1 : WmLvlSliceDenotes a1 wm lvlBase lvlLen us :=
                        ⟨hus.1, hus.2.1, fun i hii => (hus.2.2 i hii).mono hext1⟩
                      cases hr1 : lvlInstFromBufGo wm lvlBase lvlLen epoch fuel a1 _ with
                      | mk a2 l1 =>
                        dsimp only
                        by_cases hs1 : isSentinel32 l1 = true
                        · simp only [hs1, ↓reduceIte]
                          have hih1 := lvlInstFromBufGo_ext wm lvlBase lvlLen epoch fuel a1 _ hi1 hus1 (hu1.mono hext1)
                          rw [hr1] at hih1
                          exact ⟨hext1.trans hih1.1, hih1.2.1.trans hexpr1, hih1.2.2⟩
                        · have hs1f : isSentinel32 l1 = false := eq_false_of_not_eq_true ‹_›
                          simp only [hs1f, Bool.false_eq_true, ↓reduceIte]
                          have hih1 := lvlInstFromBufGo_sound wm lvlBase lvlLen epoch fuel a1 _ hi1 hus1 (hu1.mono hext1)
                          rw [hr1] at hih1
                          obtain ⟨hext2, hexpr2, hi2, L1, hd1, _⟩ := hih1 hs1f
                          obtain ⟨hext3, hexpr3, hi3⟩ := mkLvlIMax_ext a2 l0 l1 epoch hi2 (hd0.mono hext2) hd1
                          exact ⟨(hext1.trans hext2).trans hext3, hexpr3.trans (hexpr2.trans hexpr1), hi3⟩
                | zero _ ht' | succ _ ht' _ _ | max _ ht' _ _ _ _ | param _ ht' _ =>
                  rw [htieq] at ht'; exact absurd ht' (by decide)
              · have htif : (a.lvlTag u == ltagIMax) = false := eq_false_of_not_eq_true ‹_›
                simp only [htif, Bool.false_eq_true, ↓reduceIte]
                exact ⟨ArenaExt.refl a, trivial, hi⟩

/-- Level-checker state invariant threaded through `lvlLeqCore` / `lvlLeqSplitParam` / `lvlIsEquiv`. -/
@[expose] def WmLvlStateInv (st : WmState) : Prop :=
  ArenaLvlInv st.arena ∧ LvlLeqCacheInv st.arena st.curEpoch st.lvlLeqC

private theorem wmLvlState_withArena {st : WmState} {a' : ConIxArena}
    (hst : WmLvlStateInv st) (hext : ArenaExt st.arena a') (hi' : ArenaLvlInv a') :
    WmLvlStateInv { st with arena := a' } :=
  ⟨hi', lvlLeqCacheInv_mono hext hst.2⟩

private theorem level_split_param_eval (p : Nat) (Lu Lv : Level) (ku kv : Nat)
    (h0 : ∀ φ, Level.eval φ (Level.subst [p] [.zero] Lu) + ku ≤
               Level.eval φ (Level.subst [p] [.zero] Lv) + kv)
    (h1 : ∀ φ, Level.eval φ (Level.subst [p] [.succ (.param p)] Lu) + ku ≤
               Level.eval φ (Level.subst [p] [.succ (.param p)] Lv) + kv) :
    ∀ φ, Level.eval φ Lu + ku ≤ Level.eval φ Lv + kv := by
  intro φ
  cases hp : φ p with
  | zero =>
    have hfn : Level.substFn φ [p] [.zero] = φ := by
      funext q; unfold Level.substFn
      by_cases hqp : p = q
      · subst hqp; simp [Level.eval, hp]
      · simp [hqp, Level.substFn]
    have := h0 φ
    rw [Level.eval_subst, Level.eval_subst, hfn] at this
    exact this
  | succ k =>
    let φ' : LevelParam → Nat := fun q => if q = p then k else φ q
    have hfn : Level.substFn φ' [p] [.succ (.param p)] = φ := by
      funext q; unfold Level.substFn
      by_cases hqp : p = q
      · subst hqp; simp [Level.eval, φ', hp]
      · have hqp' : q ≠ p := Ne.symm hqp
        simp [hqp, hqp', φ', Level.substFn]
    have := h1 φ'
    rw [Level.eval_subst, Level.eval_subst, hfn] at this
    exact this

private def LvlLeqPost (st : WmState) (Lu Lv : Level) (ku kv : Nat) (res : WmState × Bool) : Prop :=
  ArenaExt st.arena res.1.arena ∧
  res.1.arena.scratchExprs = st.arena.scratchExprs ∧
  res.1.wm = st.wm ∧ res.1.curEpoch = st.curEpoch ∧
  res.1.taskLimit = st.taskLimit ∧ res.1.taskCaps = st.taskCaps ∧
  res.1.maxReadLim = st.maxReadLim ∧
  WmLvlStateInv res.1 ∧
  (res.2 = true → ∀ φ, Level.eval φ Lu + ku ≤ Level.eval φ Lv + kv)

private abbrev LvlLeqSplitSpec (fuel : Nat) : Prop :=
  ∀ (st : WmState) (p u : LevelId) (ku : Nat) (v : LevelId) (kv : Nat) {Lu Lv : Level},
    WmLvlStateInv st → LvlDenotes st.arena u Lu → LvlDenotes st.arena v Lv →
    LvlLeqPost st Lu Lv ku kv (lvlLeqSplitParam fuel st p u ku v kv)

private abbrev LvlLeqCoreSpec (fuel : Nat) : Prop :=
  ∀ (st : WmState) (uIn : LevelId) (kuIn : Nat) (vIn : LevelId) (kvIn : Nat) {Lu Lv : Level},
    WmLvlStateInv st → LvlDenotes st.arena uIn Lu → LvlDenotes st.arena vIn Lv →
    LvlLeqPost st Lu Lv kuIn kvIn (lvlLeqCore fuel st uIn kuIn vIn kvIn)

private theorem brec_succ_fst {α β : Type}
    (f : ∀ t, Nat.below (motive := fun _ => PProd α β) t → α)
    (g : ∀ t, Nat.below (motive := fun _ => PProd α β) t → β)
    (n : Nat) :
    ∃ rest : Nat.below (motive := fun _ => PProd α β) n,
      (Nat.brecOn (motive := fun _ => PProd α β) (n + 1) (fun t h => ⟨f t h, g t h⟩)).1 =
      f (n + 1) ⟨⟨(Nat.brecOn (motive := fun _ => PProd α β) n (fun t h => ⟨f t h, g t h⟩)).1,
                  (Nat.brecOn (motive := fun _ => PProd α β) n (fun t h => ⟨f t h, g t h⟩)).2⟩, rest⟩ := by
  let M : Nat → Type := fun _ => PProd α β
  let F : ∀ t, Nat.below (motive := M) t → M t := fun t h => ⟨f t h, g t h⟩
  have h0 : ∃ rest : Nat.below (motive := M) n,
      Nat.brecOn (motive := M) (n + 1) F = F (n + 1) ⟨Nat.brecOn (motive := M) n F, rest⟩ := ⟨_, rfl⟩
  obtain ⟨rest, hr⟩ := h0
  refine ⟨rest, ?_⟩
  have heta : Nat.brecOn (motive := M) n F = ⟨(Nat.brecOn (motive := M) n F).1, (Nat.brecOn (motive := M) n F).2⟩ := by
    cases Nat.brecOn (motive := M) n F; rfl
  exact congrArg PProd.fst (hr.trans (congrArg (fun p => F (n + 1) ⟨p, rest⟩) heta))

private theorem brec_succ_snd {α β : Type}
    (f : ∀ t, Nat.below (motive := fun _ => PProd α β) t → α)
    (g : ∀ t, Nat.below (motive := fun _ => PProd α β) t → β)
    (n : Nat) :
    ∃ rest : Nat.below (motive := fun _ => PProd α β) n,
      (Nat.brecOn (motive := fun _ => PProd α β) (n + 1) (fun t h => ⟨f t h, g t h⟩)).2 =
      g (n + 1) ⟨⟨(Nat.brecOn (motive := fun _ => PProd α β) n (fun t h => ⟨f t h, g t h⟩)).1,
                  (Nat.brecOn (motive := fun _ => PProd α β) n (fun t h => ⟨f t h, g t h⟩)).2⟩, rest⟩ := by
  let M : Nat → Type := fun _ => PProd α β
  let F : ∀ t, Nat.below (motive := M) t → M t := fun t h => ⟨f t h, g t h⟩
  have h0 : ∃ rest : Nat.below (motive := M) n,
      Nat.brecOn (motive := M) (n + 1) F = F (n + 1) ⟨Nat.brecOn (motive := M) n F, rest⟩ := ⟨_, rfl⟩
  obtain ⟨rest, hr⟩ := h0
  refine ⟨rest, ?_⟩
  have heta : Nat.brecOn (motive := M) n F = ⟨(Nat.brecOn (motive := M) n F).1, (Nat.brecOn (motive := M) n F).2⟩ := by
    cases Nat.brecOn (motive := M) n F; rfl
  exact congrArg PProd.snd (hr.trans (congrArg (fun p => F (n + 1) ⟨p, rest⟩) heta))

private theorem lvlLeqSplitParam_zero (st : WmState) (p u : LevelId) (ku : Nat) (v : LevelId) (kv : Nat) :
    lvlLeqSplitParam 0 st p u ku v kv = (st, false) := by
  delta lvlLeqSplitParam; rfl

private theorem lvlLeqCore_zero (st : WmState) (u : LevelId) (ku : Nat) (v : LevelId) (kv : Nat) :
    lvlLeqCore 0 st u ku v kv = (st, false) := by
  delta lvlLeqCore; rfl

private theorem prod_casesOn_mk {α β γ : Type _} (a : α) (b : β) (k : α → β → γ) :
    Prod.casesOn (motive := fun _ => γ) (a, b) k = k a b := rfl

private theorem if_bool_true {α : Sort _} {b : Bool} {t e : α} (h : b = true) :
    (if b = true then t else e) = t := by rw [h]; rfl

private theorem if_bool_false {α : Sort _} {b : Bool} {t e : α} (h : b = false) :
    (if b = true then t else e) = e := by rw [h]; rfl

private theorem if_not_bool_false {α : Sort _} {b : Bool} {t e : α} (h : b = false) :
    (if (!b) = true then t else e) = t := by rw [h]; rfl

private theorem if_not_bool_true {α : Sort _} {b : Bool} {t e : α} (h : b = true) :
    (if (!b) = true then t else e) = e := by rw [h]; rfl

private theorem lvlLeqSplitParam_succ (fuel : Nat) (st : WmState) (p u : LevelId) (ku : Nat) (v : LevelId) (kv : Nat) :
    lvlLeqSplitParam (fuel + 1) st p u ku v kv =
    (Prod.casesOn (lvlSubstParamGo p (0 : UInt32) st.curEpoch 64 st.arena u) fun a1 uz =>
       if isSentinel32 uz = true then ({ st with arena := a1 }, false)
       else
         Prod.casesOn (lvlSubstParamGo p (0 : UInt32) st.curEpoch 64 a1 v) fun a2 vz =>
           if isSentinel32 vz = true then ({ st with arena := a2 }, false)
           else
             Prod.casesOn (lvlLeqCore fuel { st with arena := a2 } uz ku vz kv) fun st1 okZ =>
               if (!okZ) = true then (st1, false)
               else
                 Prod.casesOn (st1.arena.mkLvlParam p st.curEpoch) fun a3 lp =>
                   if isSentinel32 lp = true then ({ st1 with arena := a3 }, false)
                   else
                     Prod.casesOn (a3.mkLvlSucc lp st.curEpoch) fun a4 lps =>
                       if isSentinel32 lps = true then ({ st1 with arena := a4 }, false)
                       else
                         Prod.casesOn (lvlSubstParamGo p lps st.curEpoch 64 a4 u) fun a5 us =>
                           if isSentinel32 us = true then ({ st1 with arena := a5 }, false)
                           else
                             Prod.casesOn (lvlSubstParamGo p lps st.curEpoch 64 a5 v) fun a6 vs =>
                               if isSentinel32 vs = true then ({ st1 with arena := a6 }, false)
                               else lvlLeqCore fuel { st1 with arena := a6 } us ku vs kv) := by
  obtain ⟨rest, h⟩ := brec_succ_fst lvlLeqSplitParam._f lvlLeqCore._f fuel
  have h1 : (Nat.brecOn (motive := fun _ => PProd _ _) fuel
      (fun t h => ⟨lvlLeqSplitParam._f t h, lvlLeqCore._f t h⟩)).1 = lvlLeqSplitParam fuel := by
    funext a b c d e g; delta lvlLeqSplitParam; rfl
  have h2 : (Nat.brecOn (motive := fun _ => PProd _ _) fuel
      (fun t h => ⟨lvlLeqSplitParam._f t h, lvlLeqCore._f t h⟩)).2 = lvlLeqCore fuel := by
    funext a b c d e; delta lvlLeqCore; rfl
  have hstep : (Nat.brecOn (motive := fun _ => PProd _ _) (fuel + 1)
      (fun t h => ⟨lvlLeqSplitParam._f t h, lvlLeqCore._f t h⟩)).1 =
      lvlLeqSplitParam._f (fuel + 1) ⟨⟨lvlLeqSplitParam fuel, lvlLeqCore fuel⟩, rest⟩ := by
    rw [h, h1, h2]
  have h0 : lvlLeqSplitParam (fuel + 1) st p u ku v kv =
      (Nat.brecOn (motive := fun _ => PProd _ _) (fuel + 1)
        (fun t h => ⟨lvlLeqSplitParam._f t h, lvlLeqCore._f t h⟩)).1 st p u ku v kv := by
    delta lvlLeqSplitParam; rfl
  exact h0.trans (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hstep st) p) u) ku) v) kv)

private def lvlLeqCoreInner (fSplit : WmState → UInt32 → LevelId → Nat → LevelId → Nat → WmState × Bool)
    (fCore : WmState → LevelId → Nat → LevelId → Nat → WmState × Bool)
    (st : WmState) (u : LevelId) (ku : Nat) (v : LevelId) (kv : Nat) : WmState × Bool :=
  if (st.arena.lvlTag u == ltagMax) = true then
    Prod.casesOn (fCore st (st.arena.lvlArg0 u) ku v kv) fun st1 ok1 =>
      if (!ok1) = true then (st1, false) else fCore st1 (st.arena.lvlArg1 u) ku v kv
  else if (st.arena.lvlTag u == ltagIMax) = true then
    if st.arena.lvlIsAlwaysZero (st.arena.lvlArg1 u) = true then
      fCore st (0 : UInt32) ku v kv
    else if st.arena.lvlIsNeverZero (st.arena.lvlArg1 u) = true then
      Prod.casesOn (fCore st (st.arena.lvlArg0 u) ku v kv) fun st1 ok1 =>
        if (!ok1) = true then (st1, false) else fCore st1 (st.arena.lvlArg1 u) ku v kv
    else if (st.arena.lvlTag (st.arena.lvlArg1 u) == ltagParam) = true then
      fSplit st (st.arena.lvlArg0 (st.arena.lvlArg1 u)) u ku v kv
    else if (st.arena.lvlTag (st.arena.lvlArg1 u) == ltagMax) = true then
      Prod.casesOn (st.arena.mkLvlIMax (st.arena.lvlArg0 u) (st.arena.lvlArg0 (st.arena.lvlArg1 u)) st.curEpoch) fun a1 ia =>
        Prod.casesOn (a1.mkLvlIMax (st.arena.lvlArg0 u) (st.arena.lvlArg1 (st.arena.lvlArg1 u)) st.curEpoch) fun a2 ib =>
          if (isSentinel32 ia || isSentinel32 ib) = true then ({ st with arena := a2 }, false)
          else
            Prod.casesOn (fCore { st with arena := a2 } ia ku v kv) fun st1 ok1 =>
              if (!ok1) = true then (st1, false) else fCore st1 ib ku v kv
    else if (st.arena.lvlTag (st.arena.lvlArg1 u) == ltagIMax) = true then
      Prod.casesOn (st.arena.mkLvlIMax (st.arena.lvlArg0 u) (st.arena.lvlArg1 (st.arena.lvlArg1 u)) st.curEpoch) fun a1 ia =>
        if isSentinel32 ia = true then ({ st with arena := a1 }, false)
        else
          Prod.casesOn (fCore { st with arena := a1 } ia ku v kv) fun st1 ok1 =>
            if (!ok1) = true then (st1, false) else fCore st1 (st.arena.lvlArg1 u) ku v kv
    else (st, false)
  else if (st.arena.lvlTag v == ltagMax) = true then
    Prod.casesOn (fCore st u ku (st.arena.lvlArg0 v) kv) fun st1 ok1 =>
      if ok1 = true then (st1, true)
      else
        Prod.casesOn (fCore st1 u ku (st.arena.lvlArg1 v) kv) fun st2 ok2 =>
          if ok2 = true then (st2, true)
          else
            if (findIMaxParam st2.arena 32 v == notFound32) = true then (st2, false)
            else fSplit st2 (findIMaxParam st2.arena 32 v) u ku v kv
  else if (st.arena.lvlTag v == ltagIMax) = true then
    if st.arena.lvlIsAlwaysZero (st.arena.lvlArg1 v) = true then
      fCore st u ku (0 : UInt32) kv
    else if st.arena.lvlIsNeverZero (st.arena.lvlArg1 v) = true then
      Prod.casesOn (fCore st u ku (st.arena.lvlArg0 v) kv) fun st1 ok1 =>
        if ok1 = true then (st1, true) else fCore st1 u ku (st.arena.lvlArg1 v) kv
    else if (st.arena.lvlTag (st.arena.lvlArg1 v) == ltagParam) = true then
      fSplit st (st.arena.lvlArg0 (st.arena.lvlArg1 v)) u ku v kv
    else if (st.arena.lvlTag (st.arena.lvlArg1 v) == ltagMax) = true then
      Prod.casesOn (st.arena.mkLvlIMax (st.arena.lvlArg0 v) (st.arena.lvlArg0 (st.arena.lvlArg1 v)) st.curEpoch) fun a1 ia =>
        Prod.casesOn (a1.mkLvlIMax (st.arena.lvlArg0 v) (st.arena.lvlArg1 (st.arena.lvlArg1 v)) st.curEpoch) fun a2 ib =>
          if (isSentinel32 ia || isSentinel32 ib) = true then ({ st with arena := a2 }, false)
          else
            Prod.casesOn (fCore { st with arena := a2 } u ku ia kv) fun st1 ok1 =>
              if ok1 = true then (st1, true) else fCore st1 u ku ib kv
    else if (st.arena.lvlTag (st.arena.lvlArg1 v) == ltagIMax) = true then
      Prod.casesOn (st.arena.mkLvlIMax (st.arena.lvlArg0 v) (st.arena.lvlArg1 (st.arena.lvlArg1 v)) st.curEpoch) fun a1 ia =>
        if isSentinel32 ia = true then ({ st with arena := a1 }, false)
        else
          Prod.casesOn (fCore { st with arena := a1 } u ku ia kv) fun st1 ok1 =>
            if ok1 = true then (st1, true) else fCore st1 u ku (st.arena.lvlArg1 v) kv
    else (st, false)
  else (st, false)

private theorem lvlLeqCore_succ (fuel : Nat) (st : WmState) (uIn : LevelId) (kuIn : Nat) (vIn : LevelId) (kvIn : Nat) :
    lvlLeqCore (fuel + 1) st uIn kuIn vIn kvIn =
    (Prod.casesOn (peelLvlSucc st.arena uIn) fun u du =>
       Prod.casesOn (peelLvlSucc st.arena vIn) fun v dv =>
         let ku := (kuIn + du) - natMin (kuIn + du) (kvIn + dv)
         let kv := (kvIn + dv) - natMin (kuIn + du) (kvIn + dv)
         if (u == v) = true then (st, Nat.ble ku kv)
         else if (st.arena.lvlIsAlwaysZero u && Nat.ble ku kv) = true then (st, true)
         else if (st.arena.lvlIsAlwaysZero v && Nat.blt kv ku) = true then (st, false)
         else if (lvlLeqCanCache u v ku kv &&
                  (st.lvlLeqC.getSessionRaw (packLvlLeqKey u v ku kv) st.curEpoch == acceptVerdict32)) = true then
           (st, true)
         else
           Prod.casesOn (lvlLeqCoreInner (lvlLeqSplitParam fuel) (lvlLeqCore fuel) st u ku v kv) fun stRes ok =>
             if ok = true then
               if lvlLeqCanCache u v ku kv = true then
                 ({ stRes with lvlLeqC := stRes.lvlLeqC.insertSession (packLvlLeqKey u v ku kv) acceptVerdict32 stRes.curEpoch }, true)
               else (stRes, true)
             else (stRes, false)) := by
  obtain ⟨rest, h⟩ := brec_succ_snd lvlLeqSplitParam._f lvlLeqCore._f fuel
  have h1 : (Nat.brecOn (motive := fun _ => PProd _ _) fuel
      (fun t h => ⟨lvlLeqSplitParam._f t h, lvlLeqCore._f t h⟩)).1 = lvlLeqSplitParam fuel := by
    funext a b c d e g; delta lvlLeqSplitParam; rfl
  have h2 : (Nat.brecOn (motive := fun _ => PProd _ _) fuel
      (fun t h => ⟨lvlLeqSplitParam._f t h, lvlLeqCore._f t h⟩)).2 = lvlLeqCore fuel := by
    funext a b c d e; delta lvlLeqCore; rfl
  have hstep : (Nat.brecOn (motive := fun _ => PProd _ _) (fuel + 1)
      (fun t h => ⟨lvlLeqSplitParam._f t h, lvlLeqCore._f t h⟩)).2 =
      lvlLeqCore._f (fuel + 1) ⟨⟨lvlLeqSplitParam fuel, lvlLeqCore fuel⟩, rest⟩ := by
    rw [h, h1, h2]
  have h0 : lvlLeqCore (fuel + 1) st uIn kuIn vIn kvIn =
      (Nat.brecOn (motive := fun _ => PProd _ _) (fuel + 1)
        (fun t h => ⟨lvlLeqSplitParam._f t h, lvlLeqCore._f t h⟩)).2 st uIn kuIn vIn kvIn := by
    delta lvlLeqCore; rfl
  exact h0.trans (congrFun (congrFun (congrFun (congrFun (congrFun hstep st) uIn) kuIn) vIn) kvIn)

private theorem lvlLeqSplitParam_step {fuel : Nat} (ihCore : LvlLeqCoreSpec fuel) :
    LvlLeqSplitSpec (fuel + 1) := by
  intro st p u ku v kv Lu Lv hst hu hv
  rw [lvlLeqSplitParam_succ]
  rcases h1 : lvlSubstParamGo p (0 : UInt32) st.curEpoch 64 st.arena u with ⟨a1, uz⟩
  rw [prod_casesOn_mk]
  have hex1 := lvlSubstParamGo_ext p (0 : UInt32) st.curEpoch 64 st.arena u hst.1 hst.1.zero_denotes hu
  rw [h1] at hex1
  cases hs1 : isSentinel32 uz with
  | true =>
    rw [if_bool_true rfl]
    exact ⟨hex1.1, hex1.2.1, rfl, rfl, rfl, rfl, rfl, wmLvlState_withArena hst hex1.1 hex1.2.2,
           fun h => Bool.noConfusion h⟩
  | false =>
    rw [if_bool_false rfl]
    have hsp1 := lvlSubstParamGo_sound p (0 : UInt32) st.curEpoch 64 st.arena u hst.1 hst.1.zero_denotes hu
    rw [h1] at hsp1
    obtain ⟨hext1, hexpr1, hi1, Luz, huzD, huzEq⟩ := hsp1 hs1
    rcases h2 : lvlSubstParamGo p (0 : UInt32) st.curEpoch 64 a1 v with ⟨a2, vz⟩
    rw [prod_casesOn_mk]
    have hex2 := lvlSubstParamGo_ext p (0 : UInt32) st.curEpoch 64 a1 v hi1 hi1.zero_denotes (hv.mono hext1)
    rw [h2] at hex2
    cases hs2 : isSentinel32 vz with
    | true =>
      rw [if_bool_true rfl]
      exact ⟨hext1.trans hex2.1, hex2.2.1.trans hexpr1, rfl, rfl, rfl, rfl, rfl,
             wmLvlState_withArena hst (hext1.trans hex2.1) hex2.2.2, fun h => Bool.noConfusion h⟩
    | false =>
      rw [if_bool_false rfl]
      have hsp2 := lvlSubstParamGo_sound p (0 : UInt32) st.curEpoch 64 a1 v hi1 hi1.zero_denotes (hv.mono hext1)
      rw [h2] at hsp2
      obtain ⟨hext2, hexpr2, hi2, Lvz, hvzD, hvzEq⟩ := hsp2 hs2
      have hext12 := hext1.trans hext2
      have hst2 : WmLvlStateInv { st with arena := a2 } := wmLvlState_withArena hst hext12 hi2
      rcases h3 : lvlLeqCore fuel { st with arena := a2 } uz ku vz kv with ⟨st1, okZ⟩
      rw [prod_casesOn_mk]
      have hih1 := ihCore { st with arena := a2 } uz ku vz kv hst2 (huzD.mono hext2) hvzD
      rw [h3] at hih1
      obtain ⟨hext3, hexpr3, hwm3, hep3, htl3, htc3, hmr3, hst3, hokZ⟩ := hih1
      have hext13 := hext12.trans hext3
      have hexpr13 := hexpr3.trans (hexpr2.trans hexpr1)
      cases okZ with
      | false =>
        rw [if_not_bool_false rfl]
        exact ⟨hext13, hexpr13, hwm3, hep3, htl3, htc3, hmr3, hst3, fun h => Bool.noConfusion h⟩
      | true =>
        rw [if_not_bool_true rfl]
        have hzeroLe : ∀ φ, Level.eval φ (Level.subst [p.toNat] [.zero] Lu) + ku ≤
            Level.eval φ (Level.subst [p.toNat] [.zero] Lv) + kv := fun φ => by
          have := hokZ rfl φ; rw [huzEq φ, hvzEq φ] at this; exact this
        rcases h4 : st1.arena.mkLvlParam p st.curEpoch with ⟨a3, lp⟩
        rw [prod_casesOn_mk]
        have hex4 := mkLvlParam_ext st1.arena p st.curEpoch hst3.1
        rw [h4] at hex4
        cases hs4 : isSentinel32 lp with
        | true =>
          rw [if_bool_true rfl]
          exact ⟨hext13.trans hex4.1, hex4.2.1.trans hexpr13, hwm3, hep3, htl3, htc3, hmr3,
                 wmLvlState_withArena hst3 hex4.1 hex4.2.2, fun h => Bool.noConfusion h⟩
        | false =>
          rw [if_bool_false rfl]
          have hsp4 := mkLvlParam_spec st1.arena p st.curEpoch hst3.1
          rw [h4] at hsp4
          obtain ⟨hext4, hexpr4, hi4, hlpD⟩ := hsp4 hs4
          rcases h5 : a3.mkLvlSucc lp st.curEpoch with ⟨a4, lps⟩
          rw [prod_casesOn_mk]
          have hex5 := mkLvlSucc_ext a3 lp st.curEpoch hi4 hlpD
          rw [h5] at hex5
          cases hs5 : isSentinel32 lps with
          | true =>
            rw [if_bool_true rfl]
            exact ⟨(hext13.trans hext4).trans hex5.1, hex5.2.1.trans (hexpr4.trans hexpr13),
                   hwm3, hep3, htl3, htc3, hmr3,
                   wmLvlState_withArena hst3 (hext4.trans hex5.1) hex5.2.2, fun h => Bool.noConfusion h⟩
          | false =>
            rw [if_bool_false rfl]
            have hsp5 := mkLvlSucc_spec a3 lp st.curEpoch hi4 hlpD
            rw [h5] at hsp5
            obtain ⟨hext5, hexpr5, hi5, hlpsD⟩ := hsp5 hs5
            have hext15 := (hext13.trans hext4).trans hext5
            have hexpr15 := hexpr5.trans (hexpr4.trans hexpr13)
            rcases h6 : lvlSubstParamGo p lps st.curEpoch 64 a4 u with ⟨a5, us⟩
            rw [prod_casesOn_mk]
            have hex6 := lvlSubstParamGo_ext p lps st.curEpoch 64 a4 u hi5 hlpsD (hu.mono hext15)
            rw [h6] at hex6
            cases hs6 : isSentinel32 us with
            | true =>
              rw [if_bool_true rfl]
              exact ⟨hext15.trans hex6.1, hex6.2.1.trans hexpr15, hwm3, hep3, htl3, htc3, hmr3,
                     wmLvlState_withArena hst3 ((hext4.trans hext5).trans hex6.1) hex6.2.2,
                     fun h => Bool.noConfusion h⟩
            | false =>
              rw [if_bool_false rfl]
              have hsp6 := lvlSubstParamGo_sound p lps st.curEpoch 64 a4 u hi5 hlpsD (hu.mono hext15)
              rw [h6] at hsp6
              obtain ⟨hext6, hexpr6, hi6, Lus, husD, husEq⟩ := hsp6 hs6
              rcases h7 : lvlSubstParamGo p lps st.curEpoch 64 a5 v with ⟨a6, vs⟩
              rw [prod_casesOn_mk]
              have hex7 := lvlSubstParamGo_ext p lps st.curEpoch 64 a5 v hi6 (hlpsD.mono hext6) (hv.mono (hext15.trans hext6))
              rw [h7] at hex7
              cases hs7 : isSentinel32 vs with
              | true =>
                rw [if_bool_true rfl]
                exact ⟨(hext15.trans hext6).trans hex7.1,
                       hex7.2.1.trans (hexpr6.trans hexpr15), hwm3, hep3, htl3, htc3, hmr3,
                       wmLvlState_withArena hst3 (((hext4.trans hext5).trans hext6).trans hex7.1) hex7.2.2,
                       fun h => Bool.noConfusion h⟩
              | false =>
                rw [if_bool_false rfl]
                have hsp7 := lvlSubstParamGo_sound p lps st.curEpoch 64 a5 v hi6 (hlpsD.mono hext6) (hv.mono (hext15.trans hext6))
                rw [h7] at hsp7
                obtain ⟨hext7, hexpr7, hi7, Lvs, hvsD, hvsEq⟩ := hsp7 hs7
                have hst6 : WmLvlStateInv { st1 with arena := a6 } :=
                  wmLvlState_withArena hst3 (((hext4.trans hext5).trans hext6).trans hext7) hi7
                have hih2 := ihCore { st1 with arena := a6 } us ku vs kv hst6 (husD.mono hext7) hvsD
                obtain ⟨hext8, hexpr8, hwm8, hep8, htl8, htc8, hmr8, hst8, hokS⟩ := hih2
                refine ⟨((hext15.trans hext6).trans hext7).trans hext8,
                        hexpr8.trans (hexpr7.trans (hexpr6.trans hexpr15)),
                        hwm8.trans hwm3, hep8.trans hep3, htl8.trans htl3,
                        htc8.trans htc3, hmr8.trans hmr3, hst8, fun hok => ?_⟩
                exact level_split_param_eval p.toNat Lu Lv ku kv hzeroLe (fun φ => by
                  have := hokS hok φ; rw [husEq φ, hvsEq φ] at this; exact this)

private theorem lvlLeqCore_wrap_cache {st : WmState} {u v : LevelId} {ku kv kuIn kvIn : Nat}
    {Lu Lv Lu' Lv' : Level} {inner : WmState × Bool}
    (hu : LvlDenotes st.arena u Lu') (hv : LvlDenotes st.arena v Lv')
    (hback : (∀ φ, Level.eval φ Lu' + ku ≤ Level.eval φ Lv' + kv) →
      ∀ φ, Level.eval φ Lu + kuIn ≤ Level.eval φ Lv + kvIn)
    (hinner : LvlLeqPost st Lu' Lv' ku kv inner) :
    LvlLeqPost st Lu Lv kuIn kvIn
      (Prod.casesOn inner fun stRes ok =>
         if ok = true then
           if lvlLeqCanCache u v ku kv = true then
             ({ stRes with lvlLeqC := stRes.lvlLeqC.insertSession (packLvlLeqKey u v ku kv) acceptVerdict32 stRes.curEpoch }, true)
           else (stRes, true)
         else (stRes, false)) := by
  rcases inner with ⟨stRes, ok⟩
  rw [prod_casesOn_mk]
  obtain ⟨hextR, hexprR, hwmR, hepR, htlR, htcR, hmrR, hstR, hokR⟩ := hinner
  cases ok with
  | false =>
    rw [if_bool_false rfl]
    exact ⟨hextR, hexprR, hwmR, hepR, htlR, htcR, hmrR, hstR, fun h => Bool.noConfusion h⟩
  | true =>
    rw [if_bool_true rfl]
    cases hcan : lvlLeqCanCache u v ku kv with
    | true =>
      rw [if_bool_true rfl]
      refine ⟨hextR, hexprR, hwmR, hepR, htlR, htcR, hmrR,
              ⟨hstR.1, lvlLeqCacheInv_insert hstR.2 hcan (hu.mono hextR) (hv.mono hextR) (hokR rfl)⟩,
              fun _ => hback (hokR rfl)⟩
    | false =>
      rw [if_bool_false rfl]
      exact ⟨hextR, hexprR, hwmR, hepR, htlR, htcR, hmrR, hstR, fun _ => hback (hokR rfl)⟩

private theorem lvlLeqCore_branch_uMax
    {fCore : WmState → LevelId → Nat → LevelId → Nat → WmState × Bool}
    (ihCore : ∀ st u ku v kv {Lu Lv}, WmLvlStateInv st → LvlDenotes st.arena u Lu → LvlDenotes st.arena v Lv →
      LvlLeqPost st Lu Lv ku kv (fCore st u ku v kv))
    {st : WmState} {u v : LevelId} {ku kv : Nat} {Lu' Lv' : Level}
    (hst : WmLvlStateInv st) (hu : LvlDenotes st.arena u Lu') (hv : LvlDenotes st.arena v Lv')
    (htuEq : st.arena.lvlTag u = ltagMax) :
    LvlLeqPost st Lu' Lv' ku kv
      (Prod.casesOn (fCore st (st.arena.lvlArg0 u) ku v kv) fun st1 ok1 =>
        if (!ok1) = true then (st1, false) else fCore st1 (st.arena.lvlArg1 u) ku v kv) := by
  cases hu with
  | max _ _ ha0 ha1 hu0 hu1 =>
    rw [ha0, ha1]
    rcases hr1 : fCore st _ ku v kv with ⟨st1, ok1⟩
    rw [prod_casesOn_mk]
    have hih1 := ihCore st _ ku v kv hst hu0 hv
    rw [hr1] at hih1
    obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, hok1⟩ := hih1
    cases ok1 with
    | false =>
      rw [if_not_bool_false rfl]
      exact ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, fun h => Bool.noConfusion h⟩
    | true =>
      rw [if_not_bool_true rfl]
      rcases hr2 : fCore st1 _ ku v kv with ⟨st2, ok2⟩
      have hih2 := ihCore st1 _ ku v kv hst1 (hu1.mono hext1) (hv.mono hext1)
      rw [hr2] at hih2
      obtain ⟨hext2, hexpr2, hwm2, hep2, htl2, htc2, hmr2, hst2, hok2⟩ := hih2
      exact ⟨hext1.trans hext2, hexpr2.trans hexpr1,
        hwm2.trans hwm1, hep2.trans hep1, htl2.trans htl1, htc2.trans htc1,
        hmr2.trans hmr1, hst2, fun h2t φ => by
          have a := hok1 rfl φ; have b := hok2 h2t φ
          simp only [Level.eval, Nat.max_def]; split <;> omega⟩
  | zero _ ht' | succ _ ht' _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
    rw [htuEq] at ht'; exact absurd ht' (by decide)

private theorem lvlLeqCore_branch_uIMax
    {fSplit : WmState → UInt32 → LevelId → Nat → LevelId → Nat → WmState × Bool}
    {fCore : WmState → LevelId → Nat → LevelId → Nat → WmState × Bool}
    (ihSplit : ∀ st p u ku v kv {Lu Lv}, WmLvlStateInv st → LvlDenotes st.arena u Lu → LvlDenotes st.arena v Lv →
      LvlLeqPost st Lu Lv ku kv (fSplit st p u ku v kv))
    (ihCore : ∀ st u ku v kv {Lu Lv}, WmLvlStateInv st → LvlDenotes st.arena u Lu → LvlDenotes st.arena v Lv →
      LvlLeqPost st Lu Lv ku kv (fCore st u ku v kv))
    {st : WmState} {u v : LevelId} {ku kv : Nat} {Lu' Lv' : Level}
    (hst : WmLvlStateInv st) (hu : LvlDenotes st.arena u Lu') (hv : LvlDenotes st.arena v Lv')
    (htuEq : st.arena.lvlTag u = ltagIMax) :
    LvlLeqPost st Lu' Lv' ku kv
      (if st.arena.lvlIsAlwaysZero (st.arena.lvlArg1 u) = true then
         fCore st (0 : UInt32) ku v kv
       else if st.arena.lvlIsNeverZero (st.arena.lvlArg1 u) = true then
         Prod.casesOn (fCore st (st.arena.lvlArg0 u) ku v kv) fun st1 ok1 =>
           if (!ok1) = true then (st1, false) else fCore st1 (st.arena.lvlArg1 u) ku v kv
       else if (st.arena.lvlTag (st.arena.lvlArg1 u) == ltagParam) = true then
         fSplit st (st.arena.lvlArg0 (st.arena.lvlArg1 u)) u ku v kv
       else if (st.arena.lvlTag (st.arena.lvlArg1 u) == ltagMax) = true then
         Prod.casesOn (st.arena.mkLvlIMax (st.arena.lvlArg0 u) (st.arena.lvlArg0 (st.arena.lvlArg1 u)) st.curEpoch) fun a1 ia =>
           Prod.casesOn (a1.mkLvlIMax (st.arena.lvlArg0 u) (st.arena.lvlArg1 (st.arena.lvlArg1 u)) st.curEpoch) fun a2 ib =>
             if (isSentinel32 ia || isSentinel32 ib) = true then ({ st with arena := a2 }, false)
             else
               Prod.casesOn (fCore { st with arena := a2 } ia ku v kv) fun st1 ok1 =>
                 if (!ok1) = true then (st1, false) else fCore st1 ib ku v kv
       else if (st.arena.lvlTag (st.arena.lvlArg1 u) == ltagIMax) = true then
         Prod.casesOn (st.arena.mkLvlIMax (st.arena.lvlArg0 u) (st.arena.lvlArg1 (st.arena.lvlArg1 u)) st.curEpoch) fun a1 ia =>
           if isSentinel32 ia = true then ({ st with arena := a1 }, false)
           else
             Prod.casesOn (fCore { st with arena := a1 } ia ku v kv) fun st1 ok1 =>
               if (!ok1) = true then (st1, false) else fCore st1 (st.arena.lvlArg1 u) ku v kv
       else (st, false)) := by
  cases hu with
  | @imax _ u1 u2 L1 L2 hlu _ ha0 ha1 hu1 hu2 =>
    rw [ha0, ha1]
    cases haz2 : st.arena.lvlIsAlwaysZero u2 with
    | true =>
      rw [if_bool_true rfl]
      rcases hr : fCore st (0 : UInt32) ku v kv with ⟨st1, ok1⟩
      have hih := ihCore st (0 : UInt32) ku v kv hst hst.1.zero_denotes hv
      rw [hr] at hih
      obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, hok1⟩ := hih
      exact ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, fun ht φ => by
        have := hok1 ht φ; simp [Level.eval, (hst.1.flagsSound hu2).1 haz2 φ] at this ⊢; exact this⟩
    | false =>
      rw [if_bool_false rfl]
      cases hnz2 : st.arena.lvlIsNeverZero u2 with
      | true =>
        rw [if_bool_true rfl]
        rcases hr1 : fCore st u1 ku v kv with ⟨st1, ok1⟩
        rw [prod_casesOn_mk]
        have hih1 := ihCore st u1 ku v kv hst hu1 hv
        rw [hr1] at hih1
        obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, hok1⟩ := hih1
        cases ok1 with
        | false =>
          rw [if_not_bool_false rfl]
          exact ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, fun h => Bool.noConfusion h⟩
        | true =>
          rw [if_not_bool_true rfl]
          rcases hr2 : fCore st1 u2 ku v kv with ⟨st2, ok2⟩
          have hih2 := ihCore st1 u2 ku v kv hst1 (hu2.mono hext1) (hv.mono hext1)
          rw [hr2] at hih2
          obtain ⟨hext2, hexpr2, hwm2, hep2, htl2, htc2, hmr2, hst2, hok2⟩ := hih2
          exact ⟨hext1.trans hext2, hexpr2.trans hexpr1,
            hwm2.trans hwm1, hep2.trans hep1, htl2.trans htl1, htc2.trans htc1,
            hmr2.trans hmr1, hst2, fun h2t φ => by
              have hpos := (hst.1.flagsSound hu2).2.1 hnz2 φ
              have a := hok1 rfl φ; have b := hok2 h2t φ
              simp only [Level.eval, Nat.ne_of_gt hpos, ↓reduceIte, Nat.max_def]; split <;> omega⟩
      | false =>
        rw [if_bool_false rfl]
        cases htp2 : (st.arena.lvlTag u2 == ltagParam) with
        | true =>
          rw [if_bool_true rfl]
          have huOrig : LvlDenotes st.arena u (.imax L1 L2) := .imax hlu htuEq ha0 ha1 hu1 hu2
          exact ihSplit st (st.arena.lvlArg0 u2) u ku v kv hst huOrig hv
        | false =>
          rw [if_bool_false rfl]
          cases htm2 : (st.arena.lvlTag u2 == ltagMax) with
          | true =>
            rw [if_bool_true rfl]
            have htm2eq := (beqU32_eq_true _ _).mp htm2
            cases hu2 with
            | @max _ u20 u21 L20 L21 _ _ hb0 hb1 hu20 hu21 =>
              rw [hb0, hb1]
              rcases hia : st.arena.mkLvlIMax u1 u20 st.curEpoch with ⟨a1, ia⟩
              rw [prod_casesOn_mk]
              have hexA := mkLvlIMax_ext st.arena u1 u20 st.curEpoch hst.1 hu1 hu20
              rw [hia] at hexA
              rcases hib : a1.mkLvlIMax u1 u21 st.curEpoch with ⟨a2, ib⟩
              rw [prod_casesOn_mk]
              have hexB := mkLvlIMax_ext a1 u1 u21 st.curEpoch hexA.2.2 (hu1.mono hexA.1) (hu21.mono hexA.1)
              rw [hib] at hexB
              cases hsent : (isSentinel32 ia || isSentinel32 ib) with
              | true =>
                rw [if_bool_true rfl]
                exact ⟨hexA.1.trans hexB.1, hexB.2.1.trans hexA.2.1, rfl, rfl, rfl, rfl, rfl,
                  wmLvlState_withArena hst (hexA.1.trans hexB.1) hexB.2.2, fun h => Bool.noConfusion h⟩
              | false =>
                rw [if_bool_false rfl]
                have ⟨hsaf, hsbf⟩ := Bool.or_eq_false_iff.mp hsent
                have hspA := mkLvlIMax_spec st.arena u1 u20 st.curEpoch hst.1 hu1 hu20
                rw [hia] at hspA
                obtain ⟨hextA, hexprA, hiA, Lia, hiaD, hiaEq⟩ := hspA hsaf
                have hspB := mkLvlIMax_spec a1 u1 u21 st.curEpoch hiA (hu1.mono hextA) (hu21.mono hextA)
                rw [hib] at hspB
                obtain ⟨hextB, hexprB, hiB, Lib, hibD, hibEq⟩ := hspB hsbf
                have hextAB := hextA.trans hextB
                have hstAB := wmLvlState_withArena hst hextAB hiB
                rcases hr1 : fCore { st with arena := a2 } ia ku v kv with ⟨st1, ok1⟩
                change LvlLeqPost st (L1.imax (L20.max L21)) Lv' ku kv
                  (if (!ok1) = true then (st1, false) else fCore st1 ib ku v kv)
                have hih1 := ihCore { st with arena := a2 } ia ku v kv hstAB (hiaD.mono hextB) (hv.mono hextAB)
                rw [hr1] at hih1
                obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, hok1⟩ := hih1
                cases ok1 with
                | false =>
                  rw [if_not_bool_false rfl]
                  exact ⟨hextAB.trans hext1, hexpr1.trans (hexprB.trans hexprA),
                    hwm1, hep1, htl1, htc1, hmr1, hst1, fun h => Bool.noConfusion h⟩
                | true =>
                  rw [if_not_bool_true rfl]
                  rcases hr2 : fCore st1 ib ku v kv with ⟨st2, ok2⟩
                  have hih2 := ihCore st1 ib ku v kv hst1 (hibD.mono hext1) (hv.mono (hextAB.trans hext1))
                  rw [hr2] at hih2
                  obtain ⟨hext2, hexpr2, hwm2, hep2, htl2, htc2, hmr2, hst2, hok2⟩ := hih2
                  exact ⟨(hextAB.trans hext1).trans hext2,
                    hexpr2.trans (hexpr1.trans (hexprB.trans hexprA)),
                    hwm2.trans hwm1, hep2.trans hep1, htl2.trans htl1,
                    htc2.trans htc1, hmr2.trans hmr1, hst2, fun h2t φ => by
                      have a := hok1 rfl φ; have b := hok2 h2t φ
                      rw [hiaEq φ] at a; rw [hibEq φ] at b
                      rw [lvl_eval_imax_max]; simp only [Nat.max_def]; split <;> omega⟩
            | zero _ ht' | succ _ ht' _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
              rw [htm2eq] at ht'; exact absurd ht' (by decide)
          | false =>
            rw [if_bool_false rfl]
            cases hti2 : (st.arena.lvlTag u2 == ltagIMax) with
            | true =>
              rw [if_bool_true rfl]
              have hti2eq := (beqU32_eq_true _ _).mp hti2
              cases hu2 with
              | @imax _ u20 u21 L20 L21 hlu2 _ hb0 hb1 hu20 hu21 =>
                rw [hb1]
                rcases hia : st.arena.mkLvlIMax u1 u21 st.curEpoch with ⟨a1, ia⟩
                rw [prod_casesOn_mk]
                have hexA := mkLvlIMax_ext st.arena u1 u21 st.curEpoch hst.1 hu1 hu21
                rw [hia] at hexA
                cases hsa : isSentinel32 ia with
                | true =>
                  rw [if_bool_true rfl]
                  exact ⟨hexA.1, hexA.2.1, rfl, rfl, rfl, rfl, rfl,
                    wmLvlState_withArena hst hexA.1 hexA.2.2, fun h => Bool.noConfusion h⟩
                | false =>
                  rw [if_bool_false rfl]
                  have hspA := mkLvlIMax_spec st.arena u1 u21 st.curEpoch hst.1 hu1 hu21
                  rw [hia] at hspA
                  obtain ⟨hextA, hexprA, hiA, Lia, hiaD, hiaEq⟩ := hspA hsa
                  have hstA := wmLvlState_withArena hst hextA hiA
                  rcases hr1 : fCore { st with arena := a1 } ia ku v kv with ⟨st1, ok1⟩
                  rw [prod_casesOn_mk]
                  have hih1 := ihCore { st with arena := a1 } ia ku v kv hstA hiaD (hv.mono hextA)
                  rw [hr1] at hih1
                  obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, hok1⟩ := hih1
                  cases ok1 with
                  | false =>
                    rw [if_not_bool_false rfl]
                    exact ⟨hextA.trans hext1, hexpr1.trans hexprA,
                      hwm1, hep1, htl1, htc1, hmr1, hst1, fun h => Bool.noConfusion h⟩
                  | true =>
                    rw [if_not_bool_true rfl]
                    rcases hr2 : fCore st1 u2 ku v kv with ⟨st2, ok2⟩
                    have hu2D : LvlDenotes st.arena u2 (.imax L20 L21) :=
                      .imax hlu2 hti2eq hb0 hb1 hu20 hu21
                    have hih2 := ihCore st1 u2 ku v kv hst1 (hu2D.mono (hextA.trans hext1)) (hv.mono (hextA.trans hext1))
                    rw [hr2] at hih2
                    obtain ⟨hext2, hexpr2, hwm2, hep2, htl2, htc2, hmr2, hst2, hok2⟩ := hih2
                    exact ⟨(hextA.trans hext1).trans hext2, hexpr2.trans (hexpr1.trans hexprA),
                      hwm2.trans hwm1, hep2.trans hep1, htl2.trans htl1,
                      htc2.trans htc1, hmr2.trans hmr1, hst2, fun h2t φ => by
                        have a := hok1 rfl φ; have b := hok2 h2t φ
                        rw [hiaEq φ] at a
                        rw [lvl_eval_imax_imax]; simp only [Nat.max_def]; split <;> omega⟩
              | zero _ ht' | succ _ ht' _ _ | max _ ht' _ _ _ _ | param _ ht' _ =>
                rw [hti2eq] at ht'; exact absurd ht' (by decide)
            | false =>
              rw [if_bool_false rfl]
              exact ⟨ArenaExt.refl _, rfl, rfl, rfl, rfl, rfl, rfl, hst, fun h => Bool.noConfusion h⟩
  | zero _ ht' | succ _ ht' _ _ | max _ ht' _ _ _ _ | param _ ht' _ =>
    rw [htuEq] at ht'; exact absurd ht' (by decide)

private theorem lvlLeqCore_branch_vMax
    {fSplit : WmState → UInt32 → LevelId → Nat → LevelId → Nat → WmState × Bool}
    {fCore : WmState → LevelId → Nat → LevelId → Nat → WmState × Bool}
    (ihSplit : ∀ st p u ku v kv {Lu Lv}, WmLvlStateInv st → LvlDenotes st.arena u Lu → LvlDenotes st.arena v Lv →
      LvlLeqPost st Lu Lv ku kv (fSplit st p u ku v kv))
    (ihCore : ∀ st u ku v kv {Lu Lv}, WmLvlStateInv st → LvlDenotes st.arena u Lu → LvlDenotes st.arena v Lv →
      LvlLeqPost st Lu Lv ku kv (fCore st u ku v kv))
    {st : WmState} {u v : LevelId} {ku kv : Nat} {Lu' Lv' : Level}
    (hst : WmLvlStateInv st) (hu : LvlDenotes st.arena u Lu') (hv : LvlDenotes st.arena v Lv')
    (htvEq : st.arena.lvlTag v = ltagMax) :
    LvlLeqPost st Lu' Lv' ku kv
      (Prod.casesOn (fCore st u ku (st.arena.lvlArg0 v) kv) fun st1 ok1 =>
         if ok1 = true then (st1, true)
         else
           Prod.casesOn (fCore st1 u ku (st.arena.lvlArg1 v) kv) fun st2 ok2 =>
             if ok2 = true then (st2, true)
             else
               if (findIMaxParam st2.arena 32 v == notFound32) = true then (st2, false)
               else fSplit st2 (findIMaxParam st2.arena 32 v) u ku v kv) := by
  cases hv with
  | @max _ v0 v1 Lv0 Lv1 hlv _ hb0 hb1 hv0 hv1 =>
    rw [hb0, hb1]
    rcases hr1 : fCore st u ku v0 kv with ⟨st1, ok1⟩
    rw [prod_casesOn_mk]
    have hih1 := ihCore st u ku v0 kv hst hu hv0
    rw [hr1] at hih1
    obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, hok1⟩ := hih1
    cases ok1 with
    | true =>
      rw [if_bool_true rfl]
      exact ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, fun _ φ => by
        have a := hok1 rfl φ; simp only [Level.eval, Nat.max_def]; split <;> omega⟩
    | false =>
      rw [if_bool_false rfl]
      rcases hr2 : fCore st1 u ku v1 kv with ⟨st2, ok2⟩
      rw [prod_casesOn_mk]
      have hih2 := ihCore st1 u ku v1 kv hst1 (hu.mono hext1) (hv1.mono hext1)
      rw [hr2] at hih2
      obtain ⟨hext2, hexpr2, hwm2, hep2, htl2, htc2, hmr2, hst2, hok2⟩ := hih2
      cases ok2 with
      | true =>
        rw [if_bool_true rfl]
        exact ⟨hext1.trans hext2, hexpr2.trans hexpr1,
          hwm2.trans hwm1, hep2.trans hep1, htl2.trans htl1, htc2.trans htc1,
          hmr2.trans hmr1, hst2, fun _ φ => by
            have b := hok2 rfl φ; simp only [Level.eval, Nat.max_def]; split <;> omega⟩
      | false =>
        rw [if_bool_false rfl]
        cases hnf : (findIMaxParam st2.arena 32 v == notFound32) with
        | true =>
          rw [if_bool_true rfl]
          exact ⟨hext1.trans hext2, hexpr2.trans hexpr1,
            hwm2.trans hwm1, hep2.trans hep1, htl2.trans htl1, htc2.trans htc1,
            hmr2.trans hmr1, hst2, fun h => Bool.noConfusion h⟩
        | false =>
          rw [if_bool_false rfl]
          rcases hr3 : fSplit st2 (findIMaxParam st2.arena 32 v) u ku v kv with ⟨st3, ok3⟩
          have hvOrig : LvlDenotes st.arena v (.max Lv0 Lv1) :=
            .max hlv htvEq hb0 hb1 hv0 hv1
          have hih3 := ihSplit st2 (findIMaxParam st2.arena 32 v) u ku v kv hst2
            (hu.mono (hext1.trans hext2)) (hvOrig.mono (hext1.trans hext2))
          rw [hr3] at hih3
          obtain ⟨hext3, hexpr3, hwm3, hep3, htl3, htc3, hmr3, hst3, hok3⟩ := hih3
          exact ⟨(hext1.trans hext2).trans hext3, hexpr3.trans (hexpr2.trans hexpr1),
            hwm3.trans (hwm2.trans hwm1), hep3.trans (hep2.trans hep1),
            htl3.trans (htl2.trans htl1), htc3.trans (htc2.trans htc1),
            hmr3.trans (hmr2.trans hmr1), hst3, hok3⟩
  | zero _ ht' | succ _ ht' _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
    rw [htvEq] at ht'; exact absurd ht' (by decide)

private theorem lvlLeqCore_branch_vIMax
    {fSplit : WmState → UInt32 → LevelId → Nat → LevelId → Nat → WmState × Bool}
    {fCore : WmState → LevelId → Nat → LevelId → Nat → WmState × Bool}
    (ihSplit : ∀ st p u ku v kv {Lu Lv}, WmLvlStateInv st → LvlDenotes st.arena u Lu → LvlDenotes st.arena v Lv →
      LvlLeqPost st Lu Lv ku kv (fSplit st p u ku v kv))
    (ihCore : ∀ st u ku v kv {Lu Lv}, WmLvlStateInv st → LvlDenotes st.arena u Lu → LvlDenotes st.arena v Lv →
      LvlLeqPost st Lu Lv ku kv (fCore st u ku v kv))
    {st : WmState} {u v : LevelId} {ku kv : Nat} {Lu' Lv' : Level}
    (hst : WmLvlStateInv st) (hu : LvlDenotes st.arena u Lu') (hv : LvlDenotes st.arena v Lv')
    (htvEq : st.arena.lvlTag v = ltagIMax) :
    LvlLeqPost st Lu' Lv' ku kv
      (if st.arena.lvlIsAlwaysZero (st.arena.lvlArg1 v) = true then
         fCore st u ku (0 : UInt32) kv
       else if st.arena.lvlIsNeverZero (st.arena.lvlArg1 v) = true then
         Prod.casesOn (fCore st u ku (st.arena.lvlArg0 v) kv) fun st1 ok1 =>
           if ok1 = true then (st1, true) else fCore st1 u ku (st.arena.lvlArg1 v) kv
       else if (st.arena.lvlTag (st.arena.lvlArg1 v) == ltagParam) = true then
         fSplit st (st.arena.lvlArg0 (st.arena.lvlArg1 v)) u ku v kv
       else if (st.arena.lvlTag (st.arena.lvlArg1 v) == ltagMax) = true then
         Prod.casesOn (st.arena.mkLvlIMax (st.arena.lvlArg0 v) (st.arena.lvlArg0 (st.arena.lvlArg1 v)) st.curEpoch) fun a1 ia =>
           Prod.casesOn (a1.mkLvlIMax (st.arena.lvlArg0 v) (st.arena.lvlArg1 (st.arena.lvlArg1 v)) st.curEpoch) fun a2 ib =>
             if (isSentinel32 ia || isSentinel32 ib) = true then ({ st with arena := a2 }, false)
             else
               Prod.casesOn (fCore { st with arena := a2 } u ku ia kv) fun st1 ok1 =>
                 if ok1 = true then (st1, true) else fCore st1 u ku ib kv
       else if (st.arena.lvlTag (st.arena.lvlArg1 v) == ltagIMax) = true then
         Prod.casesOn (st.arena.mkLvlIMax (st.arena.lvlArg0 v) (st.arena.lvlArg1 (st.arena.lvlArg1 v)) st.curEpoch) fun a1 ia =>
           if isSentinel32 ia = true then ({ st with arena := a1 }, false)
           else
             Prod.casesOn (fCore { st with arena := a1 } u ku ia kv) fun st1 ok1 =>
               if ok1 = true then (st1, true) else fCore st1 u ku (st.arena.lvlArg1 v) kv
       else (st, false)) := by
  cases hv with
  | @imax _ v1 v2 Lv1 Lv2 hlv _ hb0 hb1 hv1 hv2 =>
    rw [hb0, hb1]
    cases haz2 : st.arena.lvlIsAlwaysZero v2 with
    | true =>
      rw [if_bool_true rfl]
      rcases hr : fCore st u ku (0 : UInt32) kv with ⟨st1, ok1⟩
      have hih := ihCore st u ku (0 : UInt32) kv hst hu hst.1.zero_denotes
      rw [hr] at hih
      obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, hok1⟩ := hih
      exact ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, fun ht φ => by
        have := hok1 ht φ; simp [Level.eval, (hst.1.flagsSound hv2).1 haz2 φ] at this ⊢; exact this⟩
    | false =>
      rw [if_bool_false rfl]
      cases hnz2 : st.arena.lvlIsNeverZero v2 with
      | true =>
        rw [if_bool_true rfl]
        rcases hr1 : fCore st u ku v1 kv with ⟨st1, ok1⟩
        rw [prod_casesOn_mk]
        have hih1 := ihCore st u ku v1 kv hst hu hv1
        rw [hr1] at hih1
        obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, hok1⟩ := hih1
        cases ok1 with
        | true =>
          rw [if_bool_true rfl]
          exact ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, fun _ φ => by
            have hpos := (hst.1.flagsSound hv2).2.1 hnz2 φ
            have a := hok1 rfl φ; simp only [Level.eval, Nat.ne_of_gt hpos, ↓reduceIte, Nat.max_def]; split <;> omega⟩
        | false =>
          rw [if_bool_false rfl]
          rcases hr2 : fCore st1 u ku v2 kv with ⟨st2, ok2⟩
          have hih2 := ihCore st1 u ku v2 kv hst1 (hu.mono hext1) (hv2.mono hext1)
          rw [hr2] at hih2
          obtain ⟨hext2, hexpr2, hwm2, hep2, htl2, htc2, hmr2, hst2, hok2⟩ := hih2
          exact ⟨hext1.trans hext2, hexpr2.trans hexpr1,
            hwm2.trans hwm1, hep2.trans hep1, htl2.trans htl1, htc2.trans htc1,
            hmr2.trans hmr1, hst2, fun h2t φ => by
              have hpos := (hst.1.flagsSound hv2).2.1 hnz2 φ
              have b := hok2 h2t φ; simp only [Level.eval, Nat.ne_of_gt hpos, ↓reduceIte, Nat.max_def]; split <;> omega⟩
      | false =>
        rw [if_bool_false rfl]
        cases htp2 : (st.arena.lvlTag v2 == ltagParam) with
        | true =>
          rw [if_bool_true rfl]
          have hvOrig : LvlDenotes st.arena v (.imax Lv1 Lv2) := .imax hlv htvEq hb0 hb1 hv1 hv2
          exact ihSplit st (st.arena.lvlArg0 v2) u ku v kv hst hu hvOrig
        | false =>
          rw [if_bool_false rfl]
          cases htm2 : (st.arena.lvlTag v2 == ltagMax) with
          | true =>
            rw [if_bool_true rfl]
            have htm2eq := (beqU32_eq_true _ _).mp htm2
            cases hv2 with
            | @max _ v20 v21 Lv20 Lv21 _ _ hc0 hc1 hv20 hv21 =>
              rw [hc0, hc1]
              rcases hia : st.arena.mkLvlIMax v1 v20 st.curEpoch with ⟨a1, ia⟩
              rw [prod_casesOn_mk]
              have hexA := mkLvlIMax_ext st.arena v1 v20 st.curEpoch hst.1 hv1 hv20
              rw [hia] at hexA
              rcases hib : a1.mkLvlIMax v1 v21 st.curEpoch with ⟨a2, ib⟩
              rw [prod_casesOn_mk]
              have hexB := mkLvlIMax_ext a1 v1 v21 st.curEpoch hexA.2.2 (hv1.mono hexA.1) (hv21.mono hexA.1)
              rw [hib] at hexB
              cases hsent : (isSentinel32 ia || isSentinel32 ib) with
              | true =>
                rw [if_bool_true rfl]
                exact ⟨hexA.1.trans hexB.1, hexB.2.1.trans hexA.2.1, rfl, rfl, rfl, rfl, rfl,
                  wmLvlState_withArena hst (hexA.1.trans hexB.1) hexB.2.2, fun h => Bool.noConfusion h⟩
              | false =>
                rw [if_bool_false rfl]
                have ⟨hsaf, hsbf⟩ := Bool.or_eq_false_iff.mp hsent
                have hspA := mkLvlIMax_spec st.arena v1 v20 st.curEpoch hst.1 hv1 hv20
                rw [hia] at hspA
                obtain ⟨hextA, hexprA, hiA, Lia, hiaD, hiaEq⟩ := hspA hsaf
                have hspB := mkLvlIMax_spec a1 v1 v21 st.curEpoch hiA (hv1.mono hextA) (hv21.mono hextA)
                rw [hib] at hspB
                obtain ⟨hextB, hexprB, hiB, Lib, hibD, hibEq⟩ := hspB hsbf
                have hextAB := hextA.trans hextB
                have hstAB := wmLvlState_withArena hst hextAB hiB
                rcases hr1 : fCore { st with arena := a2 } u ku ia kv with ⟨st1, ok1⟩
                change LvlLeqPost st Lu' (Lv1.imax (Lv20.max Lv21)) ku kv
                  (if ok1 = true then (st1, true) else fCore st1 u ku ib kv)
                have hih1 := ihCore { st with arena := a2 } u ku ia kv hstAB (hu.mono hextAB) (hiaD.mono hextB)
                rw [hr1] at hih1
                obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, hok1⟩ := hih1
                cases ok1 with
                | true =>
                  rw [if_bool_true rfl]
                  exact ⟨hextAB.trans hext1, hexpr1.trans (hexprB.trans hexprA),
                    hwm1, hep1, htl1, htc1, hmr1, hst1, fun _ φ => by
                      have a := hok1 rfl φ; rw [hiaEq φ] at a
                      rw [lvl_eval_imax_max]; simp only [Nat.max_def]; split <;> omega⟩
                | false =>
                  rw [if_bool_false rfl]
                  rcases hr2 : fCore st1 u ku ib kv with ⟨st2, ok2⟩
                  have hih2 := ihCore st1 u ku ib kv hst1 (hu.mono (hextAB.trans hext1)) (hibD.mono hext1)
                  rw [hr2] at hih2
                  obtain ⟨hext2, hexpr2, hwm2, hep2, htl2, htc2, hmr2, hst2, hok2⟩ := hih2
                  exact ⟨(hextAB.trans hext1).trans hext2,
                    hexpr2.trans (hexpr1.trans (hexprB.trans hexprA)),
                    hwm2.trans hwm1, hep2.trans hep1, htl2.trans htl1,
                    htc2.trans htc1, hmr2.trans hmr1, hst2, fun h2t φ => by
                      have b := hok2 h2t φ; rw [hibEq φ] at b
                      rw [lvl_eval_imax_max]; simp only [Nat.max_def]; split <;> omega⟩
            | zero _ ht' | succ _ ht' _ _ | imax _ ht' _ _ _ _ | param _ ht' _ =>
              rw [htm2eq] at ht'; exact absurd ht' (by decide)
          | false =>
            rw [if_bool_false rfl]
            cases hti2 : (st.arena.lvlTag v2 == ltagIMax) with
            | true =>
              rw [if_bool_true rfl]
              have hti2eq := (beqU32_eq_true _ _).mp hti2
              cases hv2 with
              | @imax _ v20 v21 Lv20 Lv21 hlv2 _ hc0 hc1 hv20 hv21 =>
                rw [hc1]
                rcases hia : st.arena.mkLvlIMax v1 v21 st.curEpoch with ⟨a1, ia⟩
                rw [prod_casesOn_mk]
                have hexA := mkLvlIMax_ext st.arena v1 v21 st.curEpoch hst.1 hv1 hv21
                rw [hia] at hexA
                cases hsa : isSentinel32 ia with
                | true =>
                  rw [if_bool_true rfl]
                  exact ⟨hexA.1, hexA.2.1, rfl, rfl, rfl, rfl, rfl,
                    wmLvlState_withArena hst hexA.1 hexA.2.2, fun h => Bool.noConfusion h⟩
                | false =>
                  rw [if_bool_false rfl]
                  have hspA := mkLvlIMax_spec st.arena v1 v21 st.curEpoch hst.1 hv1 hv21
                  rw [hia] at hspA
                  obtain ⟨hextA, hexprA, hiA, Lia, hiaD, hiaEq⟩ := hspA hsa
                  have hstA := wmLvlState_withArena hst hextA hiA
                  rcases hr1 : fCore { st with arena := a1 } u ku ia kv with ⟨st1, ok1⟩
                  rw [prod_casesOn_mk]
                  have hih1 := ihCore { st with arena := a1 } u ku ia kv hstA (hu.mono hextA) hiaD
                  rw [hr1] at hih1
                  obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, hok1⟩ := hih1
                  cases ok1 with
                  | true =>
                    rw [if_bool_true rfl]
                    exact ⟨hextA.trans hext1, hexpr1.trans hexprA,
                      hwm1, hep1, htl1, htc1, hmr1, hst1, fun _ φ => by
                        have a := hok1 rfl φ; rw [hiaEq φ] at a
                        rw [lvl_eval_imax_imax]; simp only [Nat.max_def]; split <;> omega⟩
                  | false =>
                    rw [if_bool_false rfl]
                    rcases hr2 : fCore st1 u ku v2 kv with ⟨st2, ok2⟩
                    have hv2D : LvlDenotes st.arena v2 (.imax Lv20 Lv21) :=
                      .imax hlv2 hti2eq hc0 hc1 hv20 hv21
                    have hih2 := ihCore st1 u ku v2 kv hst1 (hu.mono (hextA.trans hext1)) (hv2D.mono (hextA.trans hext1))
                    rw [hr2] at hih2
                    obtain ⟨hext2, hexpr2, hwm2, hep2, htl2, htc2, hmr2, hst2, hok2⟩ := hih2
                    exact ⟨(hextA.trans hext1).trans hext2, hexpr2.trans (hexpr1.trans hexprA),
                      hwm2.trans hwm1, hep2.trans hep1, htl2.trans htl1,
                      htc2.trans htc1, hmr2.trans hmr1, hst2, fun h2t φ => by
                        have b := hok2 h2t φ; rw [lvl_eval_imax_imax]; simp only [Nat.max_def]; split <;> omega⟩
              | zero _ ht' | succ _ ht' _ _ | max _ ht' _ _ _ _ | param _ ht' _ =>
                rw [hti2eq] at ht'; exact absurd ht' (by decide)
            | false =>
              rw [if_bool_false rfl]
              exact ⟨ArenaExt.refl _, rfl, rfl, rfl, rfl, rfl, rfl, hst, fun h => Bool.noConfusion h⟩
  | zero _ ht' | succ _ ht' _ _ | max _ ht' _ _ _ _ | param _ ht' _ =>
    rw [htvEq] at ht'; exact absurd ht' (by decide)

private theorem lvlLeqCoreInner_sound
    {fSplit : WmState → UInt32 → LevelId → Nat → LevelId → Nat → WmState × Bool}
    {fCore : WmState → LevelId → Nat → LevelId → Nat → WmState × Bool}
    (ihSplit : ∀ st p u ku v kv {Lu Lv}, WmLvlStateInv st → LvlDenotes st.arena u Lu → LvlDenotes st.arena v Lv →
      LvlLeqPost st Lu Lv ku kv (fSplit st p u ku v kv))
    (ihCore : ∀ st u ku v kv {Lu Lv}, WmLvlStateInv st → LvlDenotes st.arena u Lu → LvlDenotes st.arena v Lv →
      LvlLeqPost st Lu Lv ku kv (fCore st u ku v kv))
    {st : WmState} {u v : LevelId} {ku kv : Nat} {Lu' Lv' : Level}
    (hst : WmLvlStateInv st) (hu : LvlDenotes st.arena u Lu') (hv : LvlDenotes st.arena v Lv') :
    LvlLeqPost st Lu' Lv' ku kv (lvlLeqCoreInner fSplit fCore st u ku v kv) := by
  unfold lvlLeqCoreInner
  cases htuM : (st.arena.lvlTag u == ltagMax) with
  | true =>
    rw [if_bool_true rfl]
    exact lvlLeqCore_branch_uMax ihCore hst hu hv ((beqU32_eq_true _ _).mp htuM)
  | false =>
    rw [if_bool_false rfl]
    cases htuI : (st.arena.lvlTag u == ltagIMax) with
    | true =>
      rw [if_bool_true rfl]
      exact lvlLeqCore_branch_uIMax ihSplit ihCore hst hu hv ((beqU32_eq_true _ _).mp htuI)
    | false =>
      rw [if_bool_false rfl]
      cases htvM : (st.arena.lvlTag v == ltagMax) with
      | true =>
        rw [if_bool_true rfl]
        exact lvlLeqCore_branch_vMax ihSplit ihCore hst hu hv ((beqU32_eq_true _ _).mp htvM)
      | false =>
        rw [if_bool_false rfl]
        cases htvI : (st.arena.lvlTag v == ltagIMax) with
        | true =>
          rw [if_bool_true rfl]
          exact lvlLeqCore_branch_vIMax ihSplit ihCore hst hu hv ((beqU32_eq_true _ _).mp htvI)
        | false =>
          rw [if_bool_false rfl]
          exact ⟨ArenaExt.refl _, rfl, rfl, rfl, rfl, rfl, rfl, hst, fun h => Bool.noConfusion h⟩

private theorem lvlLeqCore_step {fuel : Nat} (ihSplit : LvlLeqSplitSpec fuel) (ihCore : LvlLeqCoreSpec fuel) :
    LvlLeqCoreSpec (fuel + 1) := by
  intro st uIn kuIn vIn kvIn Lu Lv hst huIn hvIn
  rw [lvlLeqCore_succ]
  have hpu := peelLvlSucc_sound st.arena uIn huIn
  have hpv := peelLvlSucc_sound st.arena vIn hvIn
  rcases hpuEq : peelLvlSucc st.arena uIn with ⟨u, du⟩
  rw [prod_casesOn_mk]
  rw [hpuEq] at hpu; obtain ⟨Lu', hu, hdu⟩ := hpu
  rcases hpvEq : peelLvlSucc st.arena vIn with ⟨v, dv⟩
  rw [prod_casesOn_mk]
  rw [hpvEq] at hpv; obtain ⟨Lv', hv, hdv⟩ := hpv
  let ku := (kuIn + du) - natMin (kuIn + du) (kvIn + dv)
  let kv := (kvIn + dv) - natMin (kuIn + du) (kvIn + dv)
  have hback : (∀ φ, Level.eval φ Lu' + ku ≤ Level.eval φ Lv' + kv) →
      ∀ φ, Level.eval φ Lu + kuIn ≤ Level.eval φ Lv + kvIn := by
    intro h φ
    have h1 := h φ; have h2 := hdu φ; have h3 := hdv φ
    have hcm : natMin (kuIn + du) (kvIn + dv) ≤ kuIn + du ∧ natMin (kuIn + du) (kvIn + dv) ≤ kvIn + dv := by
      unfold natMin; split
      · rename_i hle; exact ⟨Nat.le_refl _, (nat_ble_eq_true _ _).mp hle⟩
      · rename_i hgt
        have : ¬(kuIn + du ≤ kvIn + dv) := fun hc => hgt ((nat_ble_eq_true _ _).mpr hc)
        exact ⟨by omega, Nat.le_refl _⟩
    omega
  change LvlLeqPost st Lu Lv kuIn kvIn
    (if (u == v) = true then (st, Nat.ble ku kv)
     else if (st.arena.lvlIsAlwaysZero u && Nat.ble ku kv) = true then (st, true)
     else if (st.arena.lvlIsAlwaysZero v && Nat.blt kv ku) = true then (st, false)
     else if (lvlLeqCanCache u v ku kv &&
              (st.lvlLeqC.getSessionRaw (packLvlLeqKey u v ku kv) st.curEpoch == acceptVerdict32)) = true then
       (st, true)
     else
         Prod.casesOn (lvlLeqCoreInner (lvlLeqSplitParam fuel) (lvlLeqCore fuel) st u ku v kv) fun stRes ok =>
           if ok = true then
             if lvlLeqCanCache u v ku kv = true then
               ({ stRes with lvlLeqC := stRes.lvlLeqC.insertSession (packLvlLeqKey u v ku kv) acceptVerdict32 stRes.curEpoch }, true)
             else (stRes, true)
           else (stRes, false))
  cases huv : (u == v) with
  | true =>
    rw [if_bool_true rfl]
    obtain rfl := (beqU32_eq_true _ _).mp huv
    obtain rfl := hu.det hv
    exact ⟨ArenaExt.refl _, rfl, rfl, rfl, rfl, rfl, rfl, hst, fun hok =>
      hback (fun φ => by have := (nat_ble_eq_true ku kv).mp hok; omega)⟩
  | false =>
    rw [if_bool_false rfl]
    cases hazu : (st.arena.lvlIsAlwaysZero u && Nat.ble ku kv) with
    | true =>
      rw [if_bool_true rfl]
      have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hazu
      exact ⟨ArenaExt.refl _, rfl, rfl, rfl, rfl, rfl, rfl, hst, fun _ =>
        hback (fun φ => by
          have := (hst.1.flagsSound hu).1 h1 φ
          have := (nat_ble_eq_true ku kv).mp h2; omega)⟩
    | false =>
      rw [if_bool_false rfl]
      cases hazv : (st.arena.lvlIsAlwaysZero v && Nat.blt kv ku) with
      | true =>
        rw [if_bool_true rfl]
        exact ⟨ArenaExt.refl _, rfl, rfl, rfl, rfl, rfl, rfl, hst, fun h => Bool.noConfusion h⟩
      | false =>
        rw [if_bool_false rfl]
        cases hhit : (lvlLeqCanCache u v ku kv &&
            (st.lvlLeqC.getSessionRaw (packLvlLeqKey u v ku kv) st.curEpoch == acceptVerdict32)) with
        | true =>
          rw [if_bool_true rfl]
          have ⟨hcan, hget⟩ := (Bool.and_eq_true _ _).mp hhit
          exact ⟨ArenaExt.refl _, rfl, rfl, rfl, rfl, rfl, rfl, hst, fun _ =>
            hback (lvlLeqCacheInv_hit hst.2 hcan hu hv ((beqU32_eq_true _ _).mp hget))⟩
        | false =>
          rw [if_bool_false rfl]
          exact lvlLeqCore_wrap_cache hu hv hback (lvlLeqCoreInner_sound ihSplit ihCore hst hu hv)

private theorem lvlLeq_mutual_sound (fuel : Nat) :
    LvlLeqSplitSpec fuel ∧ LvlLeqCoreSpec fuel := by
  induction fuel with
  | zero =>
    refine ⟨fun st _ _ _ _ _ _ _ hst _ _ => ?_, fun st _ _ _ _ _ _ hst _ _ => ?_⟩
    · rw [lvlLeqSplitParam_zero]
      exact ⟨ArenaExt.refl _, rfl, rfl, rfl, rfl, rfl, rfl, hst, fun h => Bool.noConfusion h⟩
    · rw [lvlLeqCore_zero]
      exact ⟨ArenaExt.refl _, rfl, rfl, rfl, rfl, rfl, rfl, hst, fun h => Bool.noConfusion h⟩
  | succ fuel ih =>
    exact ⟨lvlLeqSplitParam_step ih.2, lvlLeqCore_step ih.1 ih.2⟩

theorem lvlLeqSplitParam_sound (fuel : Nat) (st : WmState) (p u : LevelId) (ku : Nat)
    (v : LevelId) (kv : Nat) {Lu Lv : Level}
    (hst : WmLvlStateInv st) (hu : LvlDenotes st.arena u Lu) (hv : LvlDenotes st.arena v Lv) :
    let (st', ok) := lvlLeqSplitParam fuel st p u ku v kv
    ArenaExt st.arena st'.arena ∧
    st'.arena.scratchExprs = st.arena.scratchExprs ∧
    st'.wm = st.wm ∧ st'.curEpoch = st.curEpoch ∧
    st'.taskLimit = st.taskLimit ∧ st'.taskCaps = st.taskCaps ∧
    st'.maxReadLim = st.maxReadLim ∧
    WmLvlStateInv st' ∧
    (ok = true → ∀ φ, Level.eval φ Lu + ku ≤ Level.eval φ Lv + kv) :=
  (lvlLeq_mutual_sound fuel).1 st p u ku v kv hst hu hv

theorem lvlLeqCore_sound (fuel : Nat) (st : WmState) (uIn : LevelId) (kuIn : Nat)
    (vIn : LevelId) (kvIn : Nat) {Lu Lv : Level}
    (hst : WmLvlStateInv st) (hu : LvlDenotes st.arena uIn Lu) (hv : LvlDenotes st.arena vIn Lv) :
    let (st', ok) := lvlLeqCore fuel st uIn kuIn vIn kvIn
    ArenaExt st.arena st'.arena ∧
    st'.arena.scratchExprs = st.arena.scratchExprs ∧
    st'.wm = st.wm ∧ st'.curEpoch = st.curEpoch ∧
    st'.taskLimit = st.taskLimit ∧ st'.taskCaps = st.taskCaps ∧
    st'.maxReadLim = st.maxReadLim ∧
    WmLvlStateInv st' ∧
    (ok = true → ∀ φ, Level.eval φ Lu + kuIn ≤ Level.eval φ Lv + kvIn) :=
  (lvlLeq_mutual_sound fuel).2 st uIn kuIn vIn kvIn hst hu hv

theorem lvlIsEquiv_sound (st : WmState) (u v : LevelId) (fuel : Nat) {Lu Lv : Level}
    (hst : WmLvlStateInv st) (hu : LvlDenotes st.arena u Lu) (hv : LvlDenotes st.arena v Lv) :
    let (st', ok) := lvlIsEquiv st u v fuel
    ArenaExt st.arena st'.arena ∧
    st'.arena.scratchExprs = st.arena.scratchExprs ∧
    st'.wm = st.wm ∧ st'.curEpoch = st.curEpoch ∧
    st'.taskLimit = st.taskLimit ∧ st'.taskCaps = st.taskCaps ∧
    st'.maxReadLim = st.maxReadLim ∧
    WmLvlStateInv st' ∧
    (ok = true → LevelEquiv Lu Lv) := by
  unfold lvlIsEquiv
  by_cases huv : (u == v) = true
  · simp only [huv, ↓reduceIte]
    obtain rfl := (beqU32_eq_true _ _).mp huv
    obtain rfl := hu.det hv
    exact ⟨ArenaExt.refl _, trivial, trivial, trivial, trivial, trivial, trivial, hst, fun _ _ => rfl⟩
  · have huvf : (u == v) = false := eq_false_of_not_eq_true ‹_›
    simp only [huvf, Bool.false_eq_true, ↓reduceIte]
    cases h1 : lvlLeqCore fuel st u 0 v 0 with
    | mk st1 ok1 =>
      dsimp only
      have hsp1 := lvlLeqCore_sound fuel st u 0 v 0 hst hu hv
      rw [h1] at hsp1
      obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, hok1⟩ := hsp1
      by_cases h1f : ok1 = false
      · simp only [h1f, Bool.not_false, ↓reduceIte]
        exact ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, fun h => Bool.noConfusion h⟩
      · have h1t : ok1 = true := eq_true_of_not_eq_false ‹_›
        simp only [h1t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases h2 : lvlLeqCore fuel st1 v 0 u 0 with
        | mk st2 ok2 =>
          dsimp only
          have hsp2 := lvlLeqCore_sound fuel st1 v 0 u 0 hst1 (hv.mono hext1) (hu.mono hext1)
          rw [h2] at hsp2
          obtain ⟨hext2, hexpr2, hwm2, hep2, htl2, htc2, hmr2, hst2, hok2⟩ := hsp2
          exact ⟨hext1.trans hext2, hexpr2.trans hexpr1, hwm2.trans hwm1, hep2.trans hep1,
                 htl2.trans htl1, htc2.trans htc1, hmr2.trans hmr1, hst2, fun h2t φ => by
                   have a := hok1 h1t φ; have b := hok2 h2t φ; omega⟩

/-! ## 5. Expression Arena Denotation (`ExprDenotes`), `ArenaInv`, & Constructor Soundness -/

/-- A real expression handle in `ConIxArena`: PhaseA `[1 .. totalSize)` or PhaseB scratch `[2 .. exprCount)`. -/
@[expose] def RealExprHandle (a : ConIxArena) (e : ExprId) : Prop :=
  if isScratchHandle e then
    2 ≤ scratchIndex e ∧ scratchIndex e < a.scratchExprs.exprCount.toNat
  else
    1 ≤ e.toNat ∧ e.toNat < a.env.exprs.totalSize.toNat

theorem RealExprHandle.toLive {a : ConIxArena} {e : ExprId} (h : RealExprHandle a e) :
    LiveExprHandle a e := by
  unfold LiveExprHandle; unfold RealExprHandle at h
  cases hs : isScratchHandle e with
  | true => simp only [hs, ↓reduceIte] at h ⊢; exact h.2
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h.2

theorem ArenaExt.realExpr_mono {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : RealExprHandle a e) : RealExprHandle a' e := by
  unfold RealExprHandle at he ⊢
  cases hs : isScratchHandle e with
  | true =>
    simp only [hs, ↓reduceIte] at he ⊢
    exact ⟨he.1, Nat.lt_of_lt_of_le he.2 h.exprExt.exprCount_le⟩
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at he ⊢
    rw [h.env_eq_get]; exact he

/-- Live `extra0`/`extra1` handle (PhaseA or PhaseB scratch). -/
@[expose] def LiveExtraHandle (a : ConIxArena) (h : UInt32) : Prop :=
  if isScratchHandle h then scratchIndex h < a.scratchExprs.extraCount.toNat
  else h.toNat < a.env.exprs.extra0.size ∧ h.toNat < a.env.exprs.extra1.size

/-- Live `natPool` handle (PhaseA or PhaseB scratch). -/
@[expose] def LiveNatHandle (a : ConIxArena) (h : UInt32) : Prop :=
  if isScratchHandle h then scratchIndex h < a.scratchExprs.natCount.toNat
  else h.toNat < a.env.exprs.natPool.size

/-- Live packed `lvlSlices` descriptor (PhaseA or PhaseB scratch). -/
@[expose] def LiveLvlSlice (a : ConIxArena) (packed : UInt32) : Prop :=
  let rawStart := lvlSliceStart packed
  let len := lvlSliceLen packed
  if Nat.ble 0x02000000 rawStart then
    (rawStart - 0x02000000) + len ≤ a.scratchExprs.lvlSliceCount.toNat
  else
    rawStart + len ≤ a.env.exprs.lvlSlices.size

/-- Live `strOff`/`strBytes` handle with byte length `len` (PhaseA or PhaseB scratch). -/
@[expose] def LiveStrHandle (a : ConIxArena) (h : UInt32) (len : Nat) : Prop :=
  if isScratchHandle h then
    scratchIndex h < a.scratchExprs.strOffCount.toNat ∧
    (a.strOffAt h).toNat + len ≤ a.scratchExprs.strByteCount.toNat
  else
    h.toNat < a.env.exprs.strOff.size ∧
    (a.strOffAt h).toNat + len ≤ a.env.exprs.strBytes.size

theorem ArenaExt.liveExtra_mono {a a' : ConIxArena} (hext : ArenaExt a a') {h : UInt32}
    (hl : LiveExtraHandle a h) : LiveExtraHandle a' h := by
  unfold LiveExtraHandle at hl ⊢
  cases hs : isScratchHandle h with
  | true => simp only [hs, ↓reduceIte] at hl ⊢; exact Nat.lt_of_lt_of_le hl hext.exprExt.extraCount_le
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢; rw [hext.env_eq_get]; exact hl

theorem ArenaExt.liveNat_mono {a a' : ConIxArena} (hext : ArenaExt a a') {h : UInt32}
    (hl : LiveNatHandle a h) : LiveNatHandle a' h := by
  unfold LiveNatHandle at hl ⊢
  cases hs : isScratchHandle h with
  | true => simp only [hs, ↓reduceIte] at hl ⊢; exact Nat.lt_of_lt_of_le hl hext.exprExt.natCount_le
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢; rw [hext.env_eq_get]; exact hl

theorem ArenaExt.liveLvlSlice_mono {a a' : ConIxArena} (hext : ArenaExt a a') {p : UInt32}
    (hl : LiveLvlSlice a p) : LiveLvlSlice a' p := by
  unfold LiveLvlSlice at hl ⊢
  dsimp only at hl ⊢
  cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
  | true => simp only [hb, ↓reduceIte] at hl ⊢; exact Nat.le_trans hl hext.exprExt.lvlSlice_le
  | false => simp only [hb, Bool.false_eq_true, ↓reduceIte] at hl ⊢; rw [hext.env_eq_get]; exact hl

theorem ArenaExt.extra0At_eq {a a' : ConIxArena} (hext : ArenaExt a a') {h : UInt32}
    (hl : LiveExtraHandle a h) : a'.extra0At h = a.extra0At h := by
  unfold ConIxArena.extra0At; unfold LiveExtraHandle at hl
  cases hs : isScratchHandle h with
  | true => simp only [hs, ↓reduceIte] at hl ⊢; rw [hext.exprExt.extra0_agree _ hl]
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢; rw [hext.env_eq_get]

theorem ArenaExt.extra1At_eq {a a' : ConIxArena} (hext : ArenaExt a a') {h : UInt32}
    (hl : LiveExtraHandle a h) : a'.extra1At h = a.extra1At h := by
  unfold ConIxArena.extra1At; unfold LiveExtraHandle at hl
  cases hs : isScratchHandle h with
  | true => simp only [hs, ↓reduceIte] at hl ⊢; rw [hext.exprExt.extra1_agree _ hl]
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢; rw [hext.env_eq_get]

theorem ArenaExt.natPoolAt_eq {a a' : ConIxArena} (hext : ArenaExt a a') {h : UInt32}
    (hl : LiveNatHandle a h) : a'.natPoolAt h = a.natPoolAt h := by
  unfold ConIxArena.natPoolAt; unfold LiveNatHandle at hl
  cases hs : isScratchHandle h with
  | true => simp only [hs, ↓reduceIte] at hl ⊢; exact hext.exprExt.nat_agree _ hl
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢; rw [hext.env_eq_get]

theorem ArenaExt.lvlSliceElemAt_eq {a a' : ConIxArena} (hext : ArenaExt a a') {p : UInt32}
    (hl : LiveLvlSlice a p) {i : Nat} (hi : i < lvlSliceLen p) :
    a'.lvlSliceElemAt p i = a.lvlSliceElemAt p i := by
  unfold ConIxArena.lvlSliceElemAt; unfold LiveLvlSlice at hl; dsimp only at hl ⊢
  cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
  | true =>
    simp only [hb, ↓reduceIte] at hl ⊢
    rw [hext.exprExt.lvl_agree _ (by omega)]
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hl ⊢
    rw [hext.env_eq_get]

theorem ArenaExt.strOffAt_eq {a a' : ConIxArena} (hext : ArenaExt a a') {h : UInt32} {len : Nat}
    (hl : LiveStrHandle a h len) : a'.strOffAt h = a.strOffAt h := by
  unfold ConIxArena.strOffAt; unfold LiveStrHandle at hl
  cases hs : isScratchHandle h with
  | true => simp only [hs, ↓reduceIte] at hl ⊢; rw [hext.exprExt.strOff_agree _ hl.1]
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢; rw [hext.env_eq_get]

theorem ArenaExt.liveStr_mono {a a' : ConIxArena} (hext : ArenaExt a a') {h : UInt32} {len : Nat}
    (hl : LiveStrHandle a h len) : LiveStrHandle a' h len := by
  have hoff := hext.strOffAt_eq hl
  unfold LiveStrHandle at hl ⊢
  cases hs : isScratchHandle h with
  | true =>
    simp only [hs, ↓reduceIte] at hl ⊢
    exact ⟨Nat.lt_of_lt_of_le hl.1 hext.exprExt.strOff_le,
           by rw [hoff]; exact Nat.le_trans hl.2 hext.exprExt.strByte_le⟩
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢
    rw [hoff, hext.env_eq_get]; exact hl

theorem ArenaExt.strByteAt_eq {a a' : ConIxArena} (hext : ArenaExt a a') {isScr : Bool} {idx : Nat}
    (hidx : isScr = true → idx < a.scratchExprs.strByteCount.toNat) :
    a'.strByteAt isScr idx = a.strByteAt isScr idx := by
  unfold ConIxArena.strByteAt
  cases isScr with
  | true => simp only [↓reduceIte]; rw [hext.exprExt.strByte_agree idx (hidx rfl)]
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [hext.env_eq_get]

theorem ArenaExt.strLitBytesLoop_eq {a a' : ConIxArena} (hext : ArenaExt a a')
    (isScr : Bool) (off len : Nat)
    (hbound : isScr = true → off + len ≤ a.scratchExprs.strByteCount.toNat) :
    ∀ (rem i : Nat) (acc : ByteArray),
      ConIxArena.strLitBytesLoop a' isScr off len rem i acc =
      ConIxArena.strLitBytesLoop a isScr off len rem i acc
  | 0, _, _ => rfl
  | rem + 1, i, acc => by
    unfold ConIxArena.strLitBytesLoop
    cases hb : Nat.ble len i with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hilt : i < len := by
        by_cases h : i < len
        · exact h
        · exfalso; have := (nat_ble_eq_true len i).mpr (by omega); rw [this] at hb; exact Bool.noConfusion hb
      rw [hext.strByteAt_eq (fun ht => by have := hbound ht; omega)]
      exact hext.strLitBytesLoop_eq isScr off len hbound rem (i + 1) _

theorem ArenaExt.exprHasFVar_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprHasFVar e = a.exprHasFVar e := by
  unfold ConIxArena.exprHasFVar; rw [h.exprInfo_eq he]

theorem ArenaExt.exprHasLP_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprHasLP e = a.exprHasLP e := by
  unfold ConIxArena.exprHasLP; rw [h.exprInfo_eq he]

theorem ArenaExt.exprIsProofFast_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprIsProofFast e = a.exprIsProofFast e := by
  unfold ConIxArena.exprIsProofFast; rw [h.exprInfo_eq he]

theorem ArenaExt.exprPwCode_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprPwCode e = a.exprPwCode e := by
  unfold ConIxArena.exprPwCode; rw [h.exprInfo_eq he]

theorem ArenaExt.exprBVarBound_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprBVarBound e = a.exprBVarBound e := by
  unfold ConIxArena.exprBVarBound; rw [h.exprInfo_eq he]

theorem ArenaExt.exprConstLvlCount_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprConstLvlCount e = a.exprConstLvlCount e := by
  unfold ConIxArena.exprConstLvlCount; rw [h.exprTag_eq he, h.exprArg1_eq he]

/-- Fuel-independent DAG denotation of an `ExprId` in `ConIxArena`. -/
inductive ExprDenotes (a : ConIxArena) : ExprId → Expr .anon → Prop where
  | bvar {e idx : UInt32} :
      RealExprHandle a e → a.exprTag e = etagBVar → a.exprArg0 e = idx →
      ExprDenotes a e (.bvar idx.toNat)
  | fvar {e fid ty : UInt32} {Ty : Expr .anon} :
      RealExprHandle a e → a.exprTag e = etagFVar → a.exprArg0 e = fid → a.exprArg1 e = ty →
      ExprDenotes a ty Ty → ExprDenotes a e (.fvar fid.toNat Ty)
  | sort {e u : UInt32} {L : Level} :
      RealExprHandle a e → a.exprTag e = etagSort → a.exprArg0 e = u →
      LvlDenotes a u L → ExprDenotes a e (.sort L)
  | const0 {e cid : UInt32} :
      RealExprHandle a e → a.exprTag e = etagConst0 → a.exprArg0 e = cid →
      ExprDenotes a e (.const (a.env.keyOfCid cid) [])
  | const1 {e cid u : UInt32} {L : Level} :
      RealExprHandle a e → a.exprTag e = etagConst1 → a.exprArg0 e = cid → a.exprArg1 e = u →
      LvlDenotes a u L → ExprDenotes a e (.const (a.env.keyOfCid cid) [L])
  | const {e cid p : UInt32} {us : List Level} :
      RealExprHandle a e → a.exprTag e = etagConst → a.exprArg0 e = cid → a.exprArg1 e = p →
      LiveLvlSlice a p → us.length = lvlSliceLen p →
      (∀ (i : Nat) (hi : i < us.length), LvlDenotes a (a.lvlSliceElemAt p i) us[i]) →
      ExprDenotes a e (.const (a.env.keyOfCid cid) us)
  | app {e f x : UInt32} {F X : Expr .anon} :
      RealExprHandle a e → a.exprTag e = etagApp → a.exprArg0 e = f → a.exprArg1 e = x →
      ExprDenotes a f F → ExprDenotes a x X → ExprDenotes a e (.app F X)
  | lam {e dom body : UInt32} {Dom Body : Expr .anon} :
      RealExprHandle a e → a.exprTag e = etagLam → a.exprArg0 e = dom → a.exprArg1 e = body →
      ExprDenotes a dom Dom → ExprDenotes a body Body →
      ExprDenotes a e (.lam Dom Body { pw := decodePwCode8 (a.exprPwCode e) })
  | forallE {e dom body : UInt32} {Dom Body : Expr .anon} :
      RealExprHandle a e → a.exprTag e = etagForallE → a.exprArg0 e = dom → a.exprArg1 e = body →
      ExprDenotes a dom Dom → ExprDenotes a body Body →
      ExprDenotes a e (.forallE Dom Body { pw := decodePwCode8 (a.exprPwCode e) })
  | letE {e ty ex v b : UInt32} {Ty V B : Expr .anon} :
      RealExprHandle a e → a.exprTag e = etagLetE → a.exprArg0 e = ty → a.exprArg1 e = ex →
      LiveExtraHandle a ex → a.extra0At ex = v → a.extra1At ex = b →
      ExprDenotes a ty Ty → ExprDenotes a v V → ExprDenotes a b B →
      ExprDenotes a e (.letE Ty V B { nonDep := false })
  | natImm {e lo hi : UInt32} :
      RealExprHandle a e → a.exprTag e = etagNatImm → a.exprArg0 e = lo → a.exprArg1 e = hi →
      ExprDenotes a e (.lit (.natVal (lo.toNat + (hi.toNat <<< 32))))
  | natBig {e nh : UInt32} :
      RealExprHandle a e → a.exprTag e = etagNatBig → a.exprArg0 e = nh →
      LiveNatHandle a nh → ExprDenotes a e (.lit (.natVal (a.natPoolAt nh)))
  | strLit {e sh len : UInt32} :
      RealExprHandle a e → a.exprTag e = etagStrLit → a.exprArg0 e = sh → a.exprArg1 e = len →
      LiveStrHandle a sh len.toNat → ExprDenotes a e (.lit (.strVal (a.strLitToString e)))
  | proj {e scid ex fidx sub : UInt32} {Sub : Expr .anon} :
      RealExprHandle a e → a.exprTag e = etagProj → a.exprArg0 e = scid → a.exprArg1 e = ex →
      LiveExtraHandle a ex → a.extra0At ex = fidx → a.extra1At ex = sub →
      ExprDenotes a sub Sub → ExprDenotes a e (.proj (a.env.keyOfCid scid) fidx.toNat Sub)

theorem ExprDenotes.real {a : ConIxArena} {e : ExprId} {E : Expr .anon}
    (h : ExprDenotes a e E) : RealExprHandle a e := by
  cases h <;> assumption

theorem ExprDenotes.live {a : ConIxArena} {e : ExprId} {E : Expr .anon}
    (h : ExprDenotes a e E) : LiveExprHandle a e :=
  h.real.toLive

theorem ExprDenotes.det {a : ConIxArena} {e : ExprId} {E₁ E₂ : Expr .anon}
    (h1 : ExprDenotes a e E₁) (h2 : ExprDenotes a e E₂) : E₁ = E₂ := by
  induction h1 generalizing E₂ with
  | bvar _ ht ha0 =>
    cases h2 with
    | bvar _ _ ha0' => rw [← ha0, ha0']
    | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | fvar _ ht ha0 ha1 _ ih =>
    cases h2 with
    | fvar _ _ ha0' ha1' h2' =>
      subst ha0; subst ha1; subst ha0'; subst ha1'; rw [ih h2']
    | bvar _ ht' _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | sort _ ht ha0 hu =>
    cases h2 with
    | sort _ _ ha0' hu' => subst ha0; subst ha0'; rw [hu.det hu']
    | bvar _ ht' _ | fvar _ ht' _ _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | const0 _ ht ha0 =>
    cases h2 with
    | const0 _ _ ha0' => rw [← ha0, ha0']
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | const1 _ ht ha0 ha1 hu =>
    cases h2 with
    | const1 _ _ ha0' ha1' hu' =>
      subst ha0; subst ha1; subst ha0'; subst ha1'; rw [hu.det hu']
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | const _ ht ha0 ha1 _ hlen hus =>
    cases h2 with
    | const _ _ ha0' ha1' _ hlen' hus' =>
      subst ha0; subst ha1; subst ha0'; subst ha1'
      congr 1; apply List.ext_getElem (hlen.trans hlen'.symm)
      intro i hi1 hi2; exact (hus i hi1).det (hus' i hi2)
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | app _ ht ha0 ha1 _ _ ih0 ih1 =>
    cases h2 with
    | app _ _ ha0' ha1' h20 h21 =>
      subst ha0; subst ha1; subst ha0'; subst ha1'; rw [ih0 h20, ih1 h21]
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | lam _ ht ha0 ha1 _ _ ih0 ih1 =>
    cases h2 with
    | lam _ _ ha0' ha1' h20 h21 =>
      subst ha0; subst ha1; subst ha0'; subst ha1'; rw [ih0 h20, ih1 h21]
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | forallE _ ht ha0 ha1 _ _ ih0 ih1 =>
    cases h2 with
    | forallE _ _ ha0' ha1' h20 h21 =>
      subst ha0; subst ha1; subst ha0'; subst ha1'; rw [ih0 h20, ih1 h21]
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | letE _ ht ha0 ha1 _ hx0 hx1 _ _ _ iht ihv ihb =>
    cases h2 with
    | letE _ _ ha0' ha1' _ hx0' hx1' ht2 hv2 hb2 =>
      subst ha0; subst ha1; subst ha0'; subst ha1'; subst hx0; subst hx1; subst hx0'; subst hx1'
      rw [iht ht2, ihv hv2, ihb hb2]
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | natImm _ ht ha0 ha1 =>
    cases h2 with
    | natImm _ _ ha0' ha1' => rw [← ha0, ← ha1, ha0', ha1']
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | natBig _ ht ha0 _ =>
    cases h2 with
    | natBig _ _ ha0' _ => rw [← ha0, ha0']
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | strLit _ ht _ _ _ =>
    cases h2 with
    | strLit _ _ _ _ _ => rfl
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | proj _ ht ha0 ha1 _ hx0 hx1 _ ih =>
    cases h2 with
    | proj _ _ ha0' ha1' _ hx0' hx1' hs2 =>
      subst ha0; subst ha1; subst ha0'; subst ha1'; subst hx0; subst hx1; subst hx0'; subst hx1'
      rw [ih hs2]
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _ =>
      rw [ht] at ht'; exact absurd ht' (by decide)

theorem ExprDenotes.mono {a a' : ConIxArena} (hext : ArenaExt a a') {e : ExprId} {E : Expr .anon}
    (h : ExprDenotes a e E) : ExprDenotes a' e E := by
  induction h with
  | bvar hr ht ha0 =>
    exact .bvar (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0])
  | fvar hr ht ha0 ha1 _ ih =>
    exact .fvar (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1]) ih
  | sort hr ht ha0 hu =>
    exact .sort (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (hu.mono hext)
  | const0 hr ht ha0 =>
    rw [← hext.env_eq_get]
    exact .const0 (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0])
  | const1 hr ht ha0 ha1 hu =>
    rw [← hext.env_eq_get]
    exact .const1 (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1])
      (hu.mono hext)
  | const hr ht ha0 ha1 hsl hlen hus =>
    rw [← hext.env_eq_get]
    refine .const (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1])
      (hext.liveLvlSlice_mono hsl) hlen ?_
    intro i hi
    rw [hext.lvlSliceElemAt_eq hsl (hlen ▸ hi)]
    exact (hus i hi).mono hext
  | app hr ht ha0 ha1 _ _ ih0 ih1 =>
    exact .app (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1]) ih0 ih1
  | lam hr ht ha0 ha1 _ _ ih0 ih1 =>
    rw [← hext.exprPwCode_eq hr.toLive]
    exact .lam (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1]) ih0 ih1
  | forallE hr ht ha0 ha1 _ _ ih0 ih1 =>
    rw [← hext.exprPwCode_eq hr.toLive]
    exact .forallE (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1]) ih0 ih1
  | letE hr ht ha0 ha1 hex hx0 hx1 _ _ _ iht ihv ihb =>
    exact .letE (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1])
      (hext.liveExtra_mono hex) (by rw [hext.extra0At_eq hex, hx0])
      (by rw [hext.extra1At_eq hex, hx1]) iht ihv ihb
  | natImm hr ht ha0 ha1 =>
    exact .natImm (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1])
  | natBig hr ht ha0 hnat =>
    rw [← hext.natPoolAt_eq hnat]
    exact .natBig (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (hext.liveNat_mono hnat)
  | @strLit e sh len hr ht ha0 ha1 hstr =>
    have hstreq : a'.strLitToString e = a.strLitToString e := by
      unfold ConIxArena.strLitToString; dsimp only
      rw [hext.exprArg0_eq hr.toLive, hext.exprArg1_eq hr.toLive, ha0, ha1, hext.strOffAt_eq hstr]
      rw [hext.strLitBytesLoop_eq (isScratchHandle sh) (a.strOffAt sh).toNat len.toNat (fun hs => by
        unfold LiveStrHandle at hstr; rw [hs] at hstr; exact hstr.2)]
    rw [← hstreq]
    exact .strLit (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1])
      (hext.liveStr_mono hstr)
  | proj hr ht ha0 ha1 hex hx0 hx1 _ ih =>
    rw [← hext.env_eq_get]
    exact .proj (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1])
      (hext.liveExtra_mono hex) (by rw [hext.extra0At_eq hex, hx0])
      (by rw [hext.extra1At_eq hex, hx1]) ih

/-- Constant-level readout for any `isConstTag` handle. -/
theorem ExprDenotes.const_inv {a : ConIxArena} {e : ExprId} {E : Expr .anon}
    (hd : ExprDenotes a e E) (hct : isConstTag (a.exprTag e) = true) :
    ∃ us : List Level,
      E = .const (a.env.keyOfCid (a.exprArg0 e)) us ∧
      us.length = a.exprConstLvlCount e ∧
      ∀ (i : Nat) (hi : i < us.length), LvlDenotes a (a.exprConstLvlAt e i) us[i] := by
  cases hd with
  | const0 _ ht ha0 =>
    refine ⟨[], by rw [ha0], ?_, fun i hi => by simp at hi⟩
    unfold ConIxArena.exprConstLvlCount; rw [ht]; rfl
  | const1 _ ht ha0 ha1 hu =>
    refine ⟨[_], by rw [ha0], ?_, fun i hi => ?_⟩
    · unfold ConIxArena.exprConstLvlCount; rw [ht]; rfl
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      unfold ConIxArena.exprConstLvlAt; rw [ht, ha1]; simpa [show (etagConst1 == etagConst1) = true by decide] using hu
  | const _ ht ha0 ha1 _ hlen hus =>
    refine ⟨_, by rw [ha0], ?_, fun i hi => ?_⟩
    · unfold ConIxArena.exprConstLvlCount; rw [ht, ha1]
      simp only [show (etagConst == etagConst0) = false by decide,
        show (etagConst == etagConst1) = false by decide,
        show (etagConst == etagConst) = true by decide, Bool.false_eq_true, ↓reduceIte]
      exact hlen
    · unfold ConIxArena.exprConstLvlAt; rw [ht, ha1]
      simp only [show (etagConst == etagConst1) = false by decide,
        show (etagConst == etagConst) = true by decide, Bool.false_eq_true, ↓reduceIte]
      exact hus i hi
  | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
  | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
  | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
    rw [ht] at hct; exact absurd hct (by decide)

theorem ExprDenotes.nat_inv {a : ConIxArena} {e : ExprId} {E : Expr .anon}
    (hd : ExprDenotes a e E) (hnt : isNatTag (a.exprTag e) = true) :
    E = .lit (.natVal (a.exprNatVal e)) := by
  cases hd with
  | natImm _ ht ha0 ha1 =>
    unfold ConIxArena.exprNatVal; rw [ht, ha0, ha1]
    simp only [show (etagNatImm == etagNatImm) = true by decide, ↓reduceIte]
  | natBig _ ht ha0 _ =>
    unfold ConIxArena.exprNatVal; rw [ht, ha0]
    simp only [show (etagNatBig == etagNatImm) = false by decide,
      show (etagNatBig == etagNatBig) = true by decide, Bool.false_eq_true, ↓reduceIte]
  | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
  | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
  | letE _ ht _ _ _ _ _ _ _ _ | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
    rw [ht] at hnt; exact absurd hnt (by decide)

/-- `strLitEq` soundness: equal UTF-8 byte slices decode to equal `String`s! -/
private theorem strBytesEqLoop_sound (a : ConIxArena) (s1Scr s2Scr : Bool) (o1 o2 len : Nat) :
    ∀ (rem i : Nat), i + rem = len →
      ConIxArena.strBytesEqLoop a s1Scr s2Scr o1 o2 len rem i = true →
      ∀ j, i ≤ j → j < len → a.strByteAt s1Scr (o1 + j) = a.strByteAt s2Scr (o2 + j)
  | 0, i, heq, _, j, hij, hjl => by omega
  | rem + 1, i, heq, hok, j, hij, hjl => by
    unfold ConIxArena.strBytesEqLoop at hok
    have hnf : Nat.ble len i = false := by
      cases hb : Nat.ble len i with
      | false => rfl | true => have := (nat_ble_eq_true _ _).mp hb; omega
    simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hok
    cases hne : (a.strByteAt s1Scr (o1 + i) != a.strByteAt s2Scr (o2 + i)) with
    | true => simp only [hne, ↓reduceIte] at hok; exact Bool.noConfusion hok
    | false =>
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok
      have heqi : a.strByteAt s1Scr (o1 + i) = a.strByteAt s2Scr (o2 + i) := by
        cases hbeq : beqU8 (a.strByteAt s1Scr (o1 + i)) (a.strByteAt s2Scr (o2 + i)) with
        | true =>
          unfold beqU8 at hbeq
          exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hbeq))
        | false =>
          have : (a.strByteAt s1Scr (o1 + i) != a.strByteAt s2Scr (o2 + i)) = true := by
            show (!beqU8 _ _) = true; rw [hbeq]; rfl
          rw [this] at hne; exact Bool.noConfusion hne
      by_cases hji : j = i
      · subst hji; exact heqi
      · exact strBytesEqLoop_sound a s1Scr s2Scr o1 o2 len rem (i + 1) (by omega) hok j (by omega) hjl

private theorem strLitBytesLoop_congr (a : ConIxArena) (s1Scr s2Scr : Bool) (o1 o2 len : Nat)
    (heq : ∀ j < len, a.strByteAt s1Scr (o1 + j) = a.strByteAt s2Scr (o2 + j)) :
    ∀ (rem i : Nat) (acc : ByteArray),
      ConIxArena.strLitBytesLoop a s1Scr o1 len rem i acc =
      ConIxArena.strLitBytesLoop a s2Scr o2 len rem i acc
  | 0, _, _ => rfl
  | rem + 1, i, acc => by
    unfold ConIxArena.strLitBytesLoop
    cases hb : Nat.ble len i with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hilt : i < len := by
        by_cases h : i < len
        · exact h
        · exfalso; have := (nat_ble_eq_true len i).mpr (by omega); rw [this] at hb; exact Bool.noConfusion hb
      rw [heq i hilt]
      exact strLitBytesLoop_congr a s1Scr s2Scr o1 o2 len heq rem (i + 1) _

theorem strLitEq_sound (a : ConIxArena) (e1 e2 : ExprId) {E1 E2 : Expr .anon}
    (h1 : ExprDenotes a e1 E1) (h2 : ExprDenotes a e2 E2)
    (heq : a.strLitEq e1 e2 = true) : E1 = E2 := by
  unfold ConIxArena.strLitEq at heq
  cases htags : (a.exprTag e1 != etagStrLit || a.exprTag e2 != etagStrLit) with
  | true => simp only [htags, ↓reduceIte] at heq; exact Bool.noConfusion heq
  | false =>
    simp only [htags, Bool.false_eq_true, ↓reduceIte] at heq
    have ht1 : a.exprTag e1 = etagStrLit := by
      cases h : (a.exprTag e1 == etagStrLit) with
      | true => exact (beqU32_eq_true _ _).mp h
      | false =>
        have : (a.exprTag e1 != etagStrLit) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) h
        rw [this, Bool.true_or] at htags; exact Bool.noConfusion htags
    have ht2 : a.exprTag e2 = etagStrLit := by
      cases h : (a.exprTag e2 == etagStrLit) with
      | true => exact (beqU32_eq_true _ _).mp h
      | false =>
        have : (a.exprTag e2 != etagStrLit) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) h
        rw [this, Bool.or_true] at htags; exact Bool.noConfusion htags
    cases hlen : (a.exprArg1 e1 != a.exprArg1 e2) with
    | true => simp only [hlen, ↓reduceIte] at heq; exact Bool.noConfusion heq
    | false =>
      simp only [hlen, Bool.false_eq_true, ↓reduceIte] at heq
      have hlenEq : a.exprArg1 e1 = a.exprArg1 e2 := by
        cases h : (a.exprArg1 e1 == a.exprArg1 e2) with
        | true => exact (beqU32_eq_true _ _).mp h
        | false =>
          have : (a.exprArg1 e1 != a.exprArg1 e2) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) h
          rw [this] at hlen; exact Bool.noConfusion hlen
      have hbytes := strBytesEqLoop_sound a (isScratchHandle (a.exprArg0 e1))
        (isScratchHandle (a.exprArg0 e2)) (a.strOffAt (a.exprArg0 e1)).toNat
        (a.strOffAt (a.exprArg0 e2)).toNat (a.exprArg1 e1).toNat (a.exprArg1 e1).toNat 0
        (Nat.zero_add _) heq
      cases h1 with
      | strLit _ _ _ _ _ =>
        cases h2 with
        | strLit _ _ _ _ _ =>
          congr 2; unfold ConIxArena.strLitToString
          rw [← hlenEq]
          exact congrArg (fun bs => match String.fromUTF8? bs with | some s => s | none => "")
            (strLitBytesLoop_congr a _ _ _ _ (a.exprArg1 e1).toNat
              (fun j hj => hbytes j (Nat.zero_le _) hj) (a.exprArg1 e1).toNat 0 ByteArray.empty)
        | bvar _ ht2' _ | fvar _ ht2' _ _ _ | sort _ ht2' _ _ | const0 _ ht2' _ | const1 _ ht2' _ _ _
        | const _ ht2' _ _ _ _ _ | app _ ht2' _ _ _ _ | lam _ ht2' _ _ _ _ | forallE _ ht2' _ _ _ _
        | letE _ ht2' _ _ _ _ _ _ _ _ | natImm _ ht2' _ _ | natBig _ ht2' _ _ | proj _ ht2' _ _ _ _ _ _ =>
          rw [ht2] at ht2'; exact absurd ht2' (by decide)
      | bvar _ ht1' _ | fvar _ ht1' _ _ _ | sort _ ht1' _ _ | const0 _ ht1' _ | const1 _ ht1' _ _ _
      | const _ ht1' _ _ _ _ _ | app _ ht1' _ _ _ _ | lam _ ht1' _ _ _ _ | forallE _ ht1' _ _ _ _
      | letE _ ht1' _ _ _ _ _ _ _ _ | natImm _ ht1' _ _ | natBig _ ht1' _ _ | proj _ ht1' _ _ _ _ _ _ =>
        rw [ht1] at ht1'; exact absurd ht1' (by decide)

/-! ### Expression Metadata Invariants (`ExprNoLP`, `ProofFastSpec`, `ExprMetaOk`, `ArenaInv`) -/

/-- Semantic level-parameter independence of an expression (justifies `!exprHasLP` O(1) skip). -/
@[expose] def ExprNoLP : Expr .anon → Prop
  | .bvar _ | .lit _ => True
  | .fvar _ ty => ExprNoLP ty
  | .sort u => ∀ φ₁ φ₂, Level.eval φ₁ u = Level.eval φ₂ u
  | .const _ us => ∀ u ∈ us, ∀ φ₁ φ₂, Level.eval φ₁ u = Level.eval φ₂ u
  | .app f x => ExprNoLP f ∧ ExprNoLP x
  | .lam ty b mb | .forallE ty b mb =>
      ExprNoLP ty ∧ ExprNoLP b ∧ (mb.pw = .never ∨ mb.pw = .ifAllZero [])
  | .letE ty v b _ => ExprNoLP ty ∧ ExprNoLP v ∧ ExprNoLP b
  | .proj _ _ s => ExprNoLP s

/-- Structural type-former `Prop` specification matching `isTypeSortPropArena` and `PropRead.typeSortPW`. -/
@[expose] def TypeSortPropSpec (cenv : ConIxEnv) (E : Expr .anon) : Prop :=
  (∃ d b, E = .forallE d b { pw := .ifAllZero [] }) ∨
  (∃ (dcid : ConstId) (dus : List Level),
    E.getAppFn = .const (cenv.keyOfCid dcid) dus ∧
    dcid.toNat < cenv.consts.size ∧
    (cmetaPropFlags (cenv.consts.meta0At dcid) &&& pflagTypeAlwaysZero) ≠ (0 : UInt32) ∧
    cmetaTypeArity (cenv.consts.meta0At dcid) ≠ (0xFFFF : UInt32) ∧
    E.numArgs = (cmetaTypeArity (cenv.consts.meta0At dcid)).toNat ∧
    dus.length = (cmetaNumLvls (cenv.consts.meta0At dcid)).toNat)

/-- Structural `infoIsProofFast` specification (independent of task limit; checked for visibility
by `checkProofFastVisible` at read time). Includes `E.getAppFn = .sort .zero` so `blankHandle`
and any `mkApp` over it satisfy the invariant trivially while `checkProofFastVisible` rejects them. -/
@[expose] def ProofFastSpec (cenv : ConIxEnv) (E : Expr .anon) : Prop :=
  E.getAppFn = .sort .zero ∨
  (∃ (cid : ConstId) (us : List Level),
    E.getAppFn = .const (cenv.keyOfCid cid) us ∧
    cid.toNat < cenv.consts.size ∧
    (cmetaPropFlags (cenv.consts.meta0At cid) &&& pflagAlwaysProp) ≠ (0 : UInt32) ∧
    us.length = (cmetaNumLvls (cenv.consts.meta0At cid)).toNat) ∨
  (∃ (fid : Nat) (dom : Expr .anon),
    E.getAppFn = .fvar fid dom ∧ TypeSortPropSpec cenv dom)

/-- Cached metadata soundness for a denoted expression node. -/
structure ExprMetaOk (a : ConIxArena) (e : ExprId) (E : Expr .anon) : Prop where
  mask      : BVarMaskInv E (a.exprMaskLo e) (a.exprMaskHi e)
  bvb       : a.exprBVarBound e ≠ bvarSat16 → E.bvarBound ≤ (a.exprBVarBound e).toNat
  noFVar    : a.exprHasFVar e = false → E.hasFvar = false
  noLP      : a.exprHasLP e = false → ExprNoLP E
  proofFast : a.exprIsProofFast e = true → ProofFastSpec a.env E

/-- DAG child-closure invariant for real expression nodes in `ConIxArena`. -/
@[expose] def ArenaExprClosed (a : ConIxArena) : Prop :=
  ∀ e : ExprId, RealExprHandle a e →
    (a.exprTag e = etagFVar → RealExprHandle a (a.exprArg1 e)) ∧
    (a.exprTag e = etagSort → LiveLvlHandle a (a.exprArg0 e)) ∧
    (a.exprTag e = etagConst1 → LiveLvlHandle a (a.exprArg1 e)) ∧
    (a.exprTag e = etagConst → LiveLvlSlice a (a.exprArg1 e) ∧
      ∀ i < lvlSliceLen (a.exprArg1 e), LiveLvlHandle a (a.lvlSliceElemAt (a.exprArg1 e) i)) ∧
    ((a.exprTag e = etagApp ∨ a.exprTag e = etagLam ∨ a.exprTag e = etagForallE) →
      RealExprHandle a (a.exprArg0 e) ∧ RealExprHandle a (a.exprArg1 e)) ∧
    (a.exprTag e = etagLetE →
      RealExprHandle a (a.exprArg0 e) ∧ LiveExtraHandle a (a.exprArg1 e) ∧
      RealExprHandle a (a.extra0At (a.exprArg1 e)) ∧ RealExprHandle a (a.extra1At (a.exprArg1 e))) ∧
    (a.exprTag e = etagNatBig → LiveNatHandle a (a.exprArg0 e)) ∧
    (a.exprTag e = etagStrLit → LiveStrHandle a (a.exprArg0 e) (a.exprArg1 e).toNat) ∧
    (a.exprTag e = etagProj →
      LiveExtraHandle a (a.exprArg1 e) ∧ RealExprHandle a (a.extra1At (a.exprArg1 e)))

/-- Complete level + expression arena soundness invariant. -/
structure ArenaInv (a : ConIxArena) : Prop where
  lvlInv       : ArenaLvlInv a
  envMax       : a.env.exprs.totalSize.toNat < maxPhaseAHandles
  envNullZero  : a.env.exprs.infoAt (0 : UInt32) = (0 : UInt32)
  scrCountGe2  : 2 ≤ a.scratchExprs.exprCount.toNat
  scrSlot0Zero : a.scratchExprs.infoAt 0 = (0 : UInt32)
  scrSlot1Zero : a.scratchExprs.infoAt 1 = (0 : UInt32)
  sizesOk      : ScratchExprSizesOk a.scratchExprs
  envWF        : a.env.wellFormed
  exprClosed   : ArenaExprClosed a
  metaOk       : ∀ {e E}, ExprDenotes a e E → ExprMetaOk a e E

private theorem realExprHandle_of_live_info_ne_zero {a : ConIxArena} (hi : ArenaInv a)
    {e : ExprId} (hl : LiveExprHandle a e) (hne : a.exprInfo e ≠ (0 : UInt32)) :
    RealExprHandle a e := by
  unfold LiveExprHandle at hl; unfold RealExprHandle
  cases hs : isScratchHandle e with
  | true =>
    simp only [hs, ↓reduceIte] at hl ⊢
    refine ⟨?_, hl⟩
    by_cases h0 : scratchIndex e = 0
    · exfalso; apply hne; unfold ConIxArena.exprInfo; simp [hs, h0, hi.scrSlot0Zero]
    · by_cases h1 : scratchIndex e = 1
      · exfalso; apply hne; unfold ConIxArena.exprInfo; simp [hs, h1, hi.scrSlot1Zero]
      · omega
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢
    refine ⟨?_, hl⟩
    by_cases h0 : e.toNat = 0
    · exfalso; apply hne
      have he0 : e = (0 : UInt32) := u32_eq_of_toNat_eq h0
      subst he0; unfold ConIxArena.exprInfo; simp [hs, hi.envNullZero]
    · omega

private theorem exprDenotes_of_same_slot {a : ConIxArena} {e f : ExprId} {E : Expr .anon}
    (hf : RealExprHandle a f)
    (hi : a.exprInfo f = a.exprInfo e) (h0 : a.exprArg0 f = a.exprArg0 e) (h1 : a.exprArg1 f = a.exprArg1 e)
    (hd : ExprDenotes a e E) : ExprDenotes a f E := by
  have ht : a.exprTag f = a.exprTag e := by unfold ConIxArena.exprTag; rw [hi]
  have hpw : a.exprPwCode f = a.exprPwCode e := by unfold ConIxArena.exprPwCode; rw [hi]
  cases hd with
  | bvar _ ht' ha0' => exact .bvar hf (ht.trans ht') (h0.trans ha0')
  | fvar _ ht' ha0' ha1' hty => exact .fvar hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hty
  | sort _ ht' ha0' hu => exact .sort hf (ht.trans ht') (h0.trans ha0') hu
  | const0 _ ht' ha0' => exact .const0 hf (ht.trans ht') (h0.trans ha0')
  | const1 _ ht' ha0' ha1' hu => exact .const1 hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hu
  | const _ ht' ha0' ha1' hsl hlen hus =>
    exact .const hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hsl hlen hus
  | app _ ht' ha0' ha1' hF hX => exact .app hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hF hX
  | lam _ ht' ha0' ha1' hD hB =>
    rw [← hpw]; exact .lam hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hD hB
  | forallE _ ht' ha0' ha1' hD hB =>
    rw [← hpw]; exact .forallE hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hD hB
  | letE _ ht' ha0' ha1' hex hx0 hx1 hT hV hB =>
    exact .letE hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hex hx0 hx1 hT hV hB
  | natImm _ ht' ha0' ha1' => exact .natImm hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1')
  | natBig _ ht' ha0' hnat => exact .natBig hf (ht.trans ht') (h0.trans ha0') hnat
  | strLit _ ht' ha0' ha1' hstr =>
    have hs : a.strLitToString f = a.strLitToString e := by
      unfold ConIxArena.strLitToString; rw [h0, h1]
    rw [← hs]; exact .strLit hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hstr
  | proj _ ht' ha0' ha1' hex hx0 hx1 hS =>
    exact .proj hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hex hx0 hx1 hS

private theorem exprDenotes_restrict {a a' : ConIxArena} (hext : ArenaExt a a')
    (hlcl : ArenaLvlClosed a) (hecl : ArenaExprClosed a) :
    ∀ {e : ExprId} {E : Expr .anon}, ExprDenotes a' e E → RealExprHandle a e → ExprDenotes a e E := by
  intro e E hd
  induction hd with
  | @bvar e idx _ ht ha0 =>
    intro hr
    exact .bvar hr (by rw [← hext.exprTag_eq hr.toLive]; exact ht)
      (by rw [← hext.exprArg0_eq hr.toLive]; exact ha0)
  | @fvar e fid ty Ty _ ht ha0 ha1 _ ih =>
    intro hr
    have ht' : a.exprTag e = etagFVar := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = fid := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = ty := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    exact .fvar hr ht' ha0' ha1' (ih (ha1' ▸ (hecl e hr).1 ht'))
  | @sort e u L _ ht ha0 hu =>
    intro hr
    have ht' : a.exprTag e = etagSort := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = u := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    exact .sort hr ht' ha0' (lvlDenotes_restrict hext hlcl hu (ha0' ▸ (hecl e hr).2.1 ht'))
  | @const0 e cid _ ht ha0 =>
    intro hr
    rw [hext.env_eq_get]
    exact .const0 hr (by rw [← hext.exprTag_eq hr.toLive]; exact ht)
      (by rw [← hext.exprArg0_eq hr.toLive]; exact ha0)
  | @const1 e cid u L _ ht ha0 ha1 hu =>
    intro hr
    have ht' : a.exprTag e = etagConst1 := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = cid := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = u := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    rw [hext.env_eq_get]
    exact .const1 hr ht' ha0' ha1' (lvlDenotes_restrict hext hlcl hu (ha1' ▸ (hecl e hr).2.2.1 ht'))
  | @const e cid p us _ ht ha0 ha1 _ hlen hus =>
    intro hr
    have ht' : a.exprTag e = etagConst := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = cid := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = p := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have ⟨hsl, hlvs⟩ := (hecl e hr).2.2.2.1 ht'
    rw [ha1'] at hsl hlvs
    rw [hext.env_eq_get]
    refine .const hr ht' ha0' ha1' hsl hlen ?_
    intro i hi
    have h1 := hus i hi
    rw [hext.lvlSliceElemAt_eq hsl (hlen ▸ hi)] at h1
    exact lvlDenotes_restrict hext hlcl h1 (hlvs i (hlen ▸ hi))
  | @app e f x F X _ ht ha0 ha1 _ _ ih0 ih1 =>
    intro hr
    have ht' : a.exprTag e = etagApp := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = f := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = x := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have ⟨hf, hx⟩ := (hecl e hr).2.2.2.2.1 (Or.inl ht')
    exact .app hr ht' ha0' ha1' (ih0 (ha0' ▸ hf)) (ih1 (ha1' ▸ hx))
  | @lam e dom body Dom Body _ ht ha0 ha1 _ _ ih0 ih1 =>
    intro hr
    have ht' : a.exprTag e = etagLam := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = dom := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = body := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have ⟨hd, hb⟩ := (hecl e hr).2.2.2.2.1 (Or.inr (Or.inl ht'))
    rw [hext.exprPwCode_eq hr.toLive]
    exact .lam hr ht' ha0' ha1' (ih0 (ha0' ▸ hd)) (ih1 (ha1' ▸ hb))
  | @forallE e dom body Dom Body _ ht ha0 ha1 _ _ ih0 ih1 =>
    intro hr
    have ht' : a.exprTag e = etagForallE := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = dom := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = body := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have ⟨hd, hb⟩ := (hecl e hr).2.2.2.2.1 (Or.inr (Or.inr ht'))
    rw [hext.exprPwCode_eq hr.toLive]
    exact .forallE hr ht' ha0' ha1' (ih0 (ha0' ▸ hd)) (ih1 (ha1' ▸ hb))
  | @letE e ty ex v b Ty V B _ ht ha0 ha1 _ hx0 hx1 _ _ _ iht ihv ihb =>
    intro hr
    have ht' : a.exprTag e = etagLetE := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = ty := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = ex := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have ⟨hty, hex, hv, hb⟩ := (hecl e hr).2.2.2.2.2.1 ht'
    rw [ha1'] at hex hv hb
    have hx0' : a.extra0At ex = v := by rw [← hext.extra0At_eq hex]; exact hx0
    have hx1' : a.extra1At ex = b := by rw [← hext.extra1At_eq hex]; exact hx1
    exact .letE hr ht' ha0' ha1' hex hx0' hx1'
      (iht (ha0' ▸ hty)) (ihv (hx0' ▸ hv)) (ihb (hx1' ▸ hb))
  | @natImm e lo hi _ ht ha0 ha1 =>
    intro hr
    exact .natImm hr (by rw [← hext.exprTag_eq hr.toLive]; exact ht)
      (by rw [← hext.exprArg0_eq hr.toLive]; exact ha0)
      (by rw [← hext.exprArg1_eq hr.toLive]; exact ha1)
  | @natBig e nh _ ht ha0 _ =>
    intro hr
    have ht' : a.exprTag e = etagNatBig := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = nh := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have hnat : LiveNatHandle a nh := ha0' ▸ (hecl e hr).2.2.2.2.2.2.1 ht'
    rw [hext.natPoolAt_eq hnat]
    exact .natBig hr ht' ha0' hnat
  | @strLit e sh len _ ht ha0 ha1 _ =>
    intro hr
    have ht' : a.exprTag e = etagStrLit := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = sh := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = len := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have hstr : LiveStrHandle a sh len.toNat := by
      have := (hecl e hr).2.2.2.2.2.2.2.1 ht'; rwa [ha0', ha1'] at this
    have hstreq : a'.strLitToString e = a.strLitToString e := by
      unfold ConIxArena.strLitToString; dsimp only
      rw [hext.exprArg0_eq hr.toLive, hext.exprArg1_eq hr.toLive, ha0', ha1', hext.strOffAt_eq hstr]
      rw [hext.strLitBytesLoop_eq (isScratchHandle sh) (a.strOffAt sh).toNat len.toNat (fun hs => by
        unfold LiveStrHandle at hstr; rw [hs] at hstr; exact hstr.2)]
    rw [hstreq]
    exact .strLit hr ht' ha0' ha1' hstr
  | @proj e scid ex fidx sub Sub _ ht ha0 ha1 _ hx0 hx1 _ ih =>
    intro hr
    have ht' : a.exprTag e = etagProj := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = scid := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = ex := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have ⟨hex, hsub⟩ := (hecl e hr).2.2.2.2.2.2.2.2 ht'
    rw [ha1'] at hex hsub
    have hx0' : a.extra0At ex = fidx := by rw [← hext.extra0At_eq hex]; exact hx0
    have hx1' : a.extra1At ex = sub := by rw [← hext.extra1At_eq hex]; exact hx1
    rw [hext.env_eq_get]
    exact .proj hr ht' ha0' ha1' hex hx0' hx1' (ih (hx1' ▸ hsub))

/-- Lifting `ArenaInv` across any `ArenaExt` that preserves `exprCount` (e.g., level allocations,
`allocExtra`, `allocLvlSlice`, `allocNat`, `strOff`/`strBytes` writes). -/
theorem arenaInv_of_same_exprCount {a a' : ConIxArena} (hi : ArenaInv a)
    (hext : ArenaExt a a') (hlvl : ArenaLvlInv a') (hsz : ScratchExprSizesOk a'.scratchExprs)
    (hcnt : a'.scratchExprs.exprCount = a.scratchExprs.exprCount) :
    ArenaInv a' := by
  have hreal_iff : ∀ e, RealExprHandle a' e → RealExprHandle a e := by
    intro e hr; unfold RealExprHandle at hr ⊢
    cases hs : isScratchHandle e with
    | true => simp only [hs, ↓reduceIte] at hr ⊢; rwa [← hcnt]
    | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hr ⊢; rw [← hext.env_eq_get]; exact hr
  refine ⟨hlvl, by rw [hext.env_eq_get]; exact hi.envMax,
          by rw [hext.env_eq_get]; exact hi.envNullZero,
          by rw [hcnt]; exact hi.scrCountGe2,
          by rw [hext.exprExt.info_agree 0 (by have := hi.scrCountGe2; omega)]; exact hi.scrSlot0Zero,
          by rw [hext.exprExt.info_agree 1 (by have := hi.scrCountGe2; omega)]; exact hi.scrSlot1Zero,
          hsz, by rw [hext.env_eq_get]; exact hi.envWF, ?_, ?_⟩
  · intro e hr'
    have hr := hreal_iff e hr'
    have hcl := hi.exprClosed e hr
    have htEq := hext.exprTag_eq hr.toLive
    have ha0Eq := hext.exprArg0_eq hr.toLive
    have ha1Eq := hext.exprArg1_eq hr.toLive
    refine ⟨fun ht => by rw [ha1Eq]; exact hext.realExpr_mono (hcl.1 (htEq.symm.trans ht)),
            fun ht => by rw [ha0Eq]; exact hext.liveLvl_mono (hcl.2.1 (htEq.symm.trans ht)),
            fun ht => by rw [ha1Eq]; exact hext.liveLvl_mono (hcl.2.2.1 (htEq.symm.trans ht)),
            fun ht => by
              have ⟨hsl, hlvs⟩ := hcl.2.2.2.1 (htEq.symm.trans ht)
              rw [ha1Eq]; refine ⟨hext.liveLvlSlice_mono hsl, fun i hii => ?_⟩
              rw [hext.lvlSliceElemAt_eq hsl hii]; exact hext.liveLvl_mono (hlvs i hii),
            fun ht => by
              have ⟨c0, c1⟩ := hcl.2.2.2.2.1 (by rcases ht with h | h | h <;> rw [htEq] at h <;> simp [h])
              rw [ha0Eq, ha1Eq]; exact ⟨hext.realExpr_mono c0, hext.realExpr_mono c1⟩,
            fun ht => by
              have ⟨c0, hex, cx0, cx1⟩ := hcl.2.2.2.2.2.1 (htEq.symm.trans ht)
              rw [ha0Eq, ha1Eq, hext.extra0At_eq hex, hext.extra1At_eq hex]
              exact ⟨hext.realExpr_mono c0, hext.liveExtra_mono hex, hext.realExpr_mono cx0, hext.realExpr_mono cx1⟩,
            fun ht => by rw [ha0Eq]; exact hext.liveNat_mono (hcl.2.2.2.2.2.2.1 (htEq.symm.trans ht)),
            fun ht => by rw [ha0Eq, ha1Eq]; exact hext.liveStr_mono (hcl.2.2.2.2.2.2.2.1 (htEq.symm.trans ht)),
            fun ht => by
              have ⟨hex, cx1⟩ := hcl.2.2.2.2.2.2.2.2 (htEq.symm.trans ht)
              rw [ha1Eq, hext.extra1At_eq hex]
              exact ⟨hext.liveExtra_mono hex, hext.realExpr_mono cx1⟩⟩
  · intro e E hd'
    have hr := hreal_iff e hd'.real
    have hd := exprDenotes_restrict hext hi.lvlInv.closed hi.exprClosed hd' hr
    have hm := hi.metaOk hd
    exact ⟨by rw [hext.exprMaskLo_eq hr.toLive, hext.exprMaskHi_eq hr.toLive]; exact hm.mask,
           by rw [hext.exprBVarBound_eq hr.toLive]; exact hm.bvb,
           by rw [hext.exprHasFVar_eq hr.toLive]; exact hm.noFVar,
           by rw [hext.exprHasLP_eq hr.toLive]; exact hm.noLP,
           by rw [hext.exprIsProofFast_eq hr.toLive, hext.env_eq_get]; exact hm.proofFast⟩

/-- Lifting `ArenaInv` across adding one new scratch expression node `id = mkScratchHandle a.scratchExprs.exprCount`. -/
private theorem arenaInv_extend_one {a a' : ConIxArena} {id : ExprId} {Enew : Expr .anon}
    (hi : ArenaInv a) (hext : ArenaExt a a') (hlvl : ArenaLvlInv a') (hsz : ScratchExprSizesOk a'.scratchExprs)
    (hid : id = mkScratchHandle a.scratchExprs.exprCount.toNat)
    (hcnt : a'.scratchExprs.exprCount.toNat = a.scratchExprs.exprCount.toNat + 1)
    (hden : ExprDenotes a' id Enew)
    (hmeta : ExprMetaOk a' id Enew)
    (hchFVar : a'.exprTag id = etagFVar → RealExprHandle a' (a'.exprArg1 id))
    (hchSort : a'.exprTag id = etagSort → LiveLvlHandle a' (a'.exprArg0 id))
    (hchC1 : a'.exprTag id = etagConst1 → LiveLvlHandle a' (a'.exprArg1 id))
    (hchC : a'.exprTag id = etagConst → LiveLvlSlice a' (a'.exprArg1 id) ∧
      ∀ i < lvlSliceLen (a'.exprArg1 id), LiveLvlHandle a' (a'.lvlSliceElemAt (a'.exprArg1 id) i))
    (hchBin : (a'.exprTag id = etagApp ∨ a'.exprTag id = etagLam ∨ a'.exprTag id = etagForallE) →
      RealExprHandle a' (a'.exprArg0 id) ∧ RealExprHandle a' (a'.exprArg1 id))
    (hchLet : a'.exprTag id = etagLetE →
      RealExprHandle a' (a'.exprArg0 id) ∧ LiveExtraHandle a' (a'.exprArg1 id) ∧
      RealExprHandle a' (a'.extra0At (a'.exprArg1 id)) ∧ RealExprHandle a' (a'.extra1At (a'.exprArg1 id)))
    (hchNat : a'.exprTag id = etagNatBig → LiveNatHandle a' (a'.exprArg0 id))
    (hchStr : a'.exprTag id = etagStrLit → LiveStrHandle a' (a'.exprArg0 id) (a'.exprArg1 id).toNat)
    (hchProj : a'.exprTag id = etagProj →
      LiveExtraHandle a' (a'.exprArg1 id) ∧ RealExprHandle a' (a'.extra1At (a'.exprArg1 id))) :
    ArenaInv a' := by
  have hclt : a.scratchExprs.exprCount.toNat < a.scratchExprs.exprCap.toNat := by
    have := hsz.2.1; rw [hext.exprExt.exprCap_eq] at this; omega
  have hsi : scratchIndex id = a.scratchExprs.exprCount.toNat := by
    rw [hid]; exact scratchIndex_mkScratchHandle (by have := hi.sizesOk.1; omega)
  have hscrId : isScratchHandle id = true := by rw [hid]; exact isScratchHandle_mkScratchHandle _
  have hsame : ∀ e : ExprId, isScratchHandle e = true → scratchIndex e = a.scratchExprs.exprCount.toNat →
      a'.exprInfo e = a'.exprInfo id ∧ a'.exprTag e = a'.exprTag id ∧
      a'.exprArg0 e = a'.exprArg0 id ∧ a'.exprArg1 e = a'.exprArg1 id ∧
      a'.exprMaskLo e = a'.exprMaskLo id ∧ a'.exprMaskHi e = a'.exprMaskHi id ∧
      a'.exprBVarBound e = a'.exprBVarBound id ∧ a'.exprHasFVar e = a'.exprHasFVar id ∧
      a'.exprHasLP e = a'.exprHasLP id ∧ a'.exprIsProofFast e = a'.exprIsProofFast id := by
    intro e hse hie
    have hiEq : a'.exprInfo e = a'.exprInfo id := by
      unfold ConIxArena.exprInfo; simp [hse, hscrId, hie, hsi]
    refine ⟨hiEq, by unfold ConIxArena.exprTag; rw [hiEq],
            by unfold ConIxArena.exprArg0; simp [hse, hscrId, hie, hsi],
            by unfold ConIxArena.exprArg1; simp [hse, hscrId, hie, hsi],
            by unfold ConIxArena.exprMaskLo; simp [hse, hscrId, hie, hsi],
            by unfold ConIxArena.exprMaskHi; simp [hse, hscrId, hie, hsi],
            by unfold ConIxArena.exprBVarBound; rw [hiEq],
            by unfold ConIxArena.exprHasFVar; rw [hiEq],
            by unfold ConIxArena.exprHasLP; rw [hiEq],
            by unfold ConIxArena.exprIsProofFast; rw [hiEq]⟩
  have hrealCases : ∀ e : ExprId, RealExprHandle a' e →
      RealExprHandle a e ∨ (isScratchHandle e = true ∧ scratchIndex e = a.scratchExprs.exprCount.toNat) := by
    intro e hr
    unfold RealExprHandle at hr ⊢
    cases hs : isScratchHandle e with
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      left; rw [← hext.env_eq_get]; exact hr
    | true =>
      simp only [hs, ↓reduceIte] at hr ⊢
      by_cases heq : scratchIndex e = a.scratchExprs.exprCount.toNat
      · exact Or.inr ⟨trivial, heq⟩
      · exact Or.inl ⟨hr.1, by omega⟩
  refine ⟨hlvl, by rw [hext.env_eq_get]; exact hi.envMax,
          by rw [hext.env_eq_get]; exact hi.envNullZero,
          by have := hi.scrCountGe2; omega,
          by rw [hext.exprExt.info_agree 0 (by have := hi.scrCountGe2; omega)]; exact hi.scrSlot0Zero,
          by rw [hext.exprExt.info_agree 1 (by have := hi.scrCountGe2; omega)]; exact hi.scrSlot1Zero,
          hsz, by rw [hext.env_eq_get]; exact hi.envWF, ?_, ?_⟩
  · intro e hr'
    rcases hrealCases e hr' with hr | ⟨hse, hie⟩
    · have hcl := hi.exprClosed e hr
      have htEq := hext.exprTag_eq hr.toLive
      have ha0Eq := hext.exprArg0_eq hr.toLive
      have ha1Eq := hext.exprArg1_eq hr.toLive
      refine ⟨fun ht => by rw [ha1Eq]; exact hext.realExpr_mono (hcl.1 (htEq.symm.trans ht)),
              fun ht => by rw [ha0Eq]; exact hext.liveLvl_mono (hcl.2.1 (htEq.symm.trans ht)),
              fun ht => by rw [ha1Eq]; exact hext.liveLvl_mono (hcl.2.2.1 (htEq.symm.trans ht)),
              fun ht => by
                have ⟨hsl, hlvs⟩ := hcl.2.2.2.1 (htEq.symm.trans ht)
                rw [ha1Eq]; refine ⟨hext.liveLvlSlice_mono hsl, fun i hii => ?_⟩
                rw [hext.lvlSliceElemAt_eq hsl hii]; exact hext.liveLvl_mono (hlvs i hii),
              fun ht => by
                have ⟨c0, c1⟩ := hcl.2.2.2.2.1 (by rcases ht with h | h | h <;> rw [htEq] at h <;> simp [h])
                rw [ha0Eq, ha1Eq]; exact ⟨hext.realExpr_mono c0, hext.realExpr_mono c1⟩,
              fun ht => by
                have ⟨c0, hex, cx0, cx1⟩ := hcl.2.2.2.2.2.1 (htEq.symm.trans ht)
                rw [ha0Eq, ha1Eq, hext.extra0At_eq hex, hext.extra1At_eq hex]
                exact ⟨hext.realExpr_mono c0, hext.liveExtra_mono hex, hext.realExpr_mono cx0, hext.realExpr_mono cx1⟩,
              fun ht => by rw [ha0Eq]; exact hext.liveNat_mono (hcl.2.2.2.2.2.2.1 (htEq.symm.trans ht)),
              fun ht => by rw [ha0Eq, ha1Eq]; exact hext.liveStr_mono (hcl.2.2.2.2.2.2.2.1 (htEq.symm.trans ht)),
              fun ht => by
                have ⟨hex, cx1⟩ := hcl.2.2.2.2.2.2.2.2 (htEq.symm.trans ht)
                rw [ha1Eq, hext.extra1At_eq hex]
                exact ⟨hext.liveExtra_mono hex, hext.realExpr_mono cx1⟩⟩
    · obtain ⟨_, ht, h0, h1, _⟩ := hsame e hse hie
      rw [ht, h0, h1]
      exact ⟨hchFVar, hchSort, hchC1, hchC, hchBin, hchLet, hchNat, hchStr, hchProj⟩
  · intro e E hd'
    rcases hrealCases e hd'.real with hr | ⟨hse, hie⟩
    · have hd := exprDenotes_restrict hext hi.lvlInv.closed hi.exprClosed hd' hr
      have hm := hi.metaOk hd
      exact ⟨by rw [hext.exprMaskLo_eq hr.toLive, hext.exprMaskHi_eq hr.toLive]; exact hm.mask,
             by rw [hext.exprBVarBound_eq hr.toLive]; exact hm.bvb,
             by rw [hext.exprHasFVar_eq hr.toLive]; exact hm.noFVar,
             by rw [hext.exprHasLP_eq hr.toLive]; exact hm.noLP,
             by rw [hext.exprIsProofFast_eq hr.toLive, hext.env_eq_get]; exact hm.proofFast⟩
    · obtain ⟨hiEq, _, h0, h1, hlo, hhi, hbvb, hfv, hlp, hpf⟩ := hsame e hse hie
      have hd'' := exprDenotes_of_same_slot hden.real hiEq.symm h0.symm h1.symm hd'
      obtain rfl := hd''.det hden
      exact ⟨by rw [hlo, hhi]; exact hmeta.mask,
             by rw [hbvb]; exact hmeta.bvb,
             by rw [hfv]; exact hmeta.noFVar,
             by rw [hlp]; exact hmeta.noLP,
             by rw [hpf]; exact hmeta.proofFast⟩

/-! ### Auxiliary Arena Helper Lemmas (`satSucc16`, `satPred16`, `allocNat`, `allocLvlSlice`, `mkScratchExpr2`) -/

private theorem u32_and_0xffff {x : UInt32} (hx : x.toNat < 2 ^ 16) :
    x &&& (0xFFFF : UInt32) = x :=
  u32_and_mask_lt_m (k := 16) (by decide) hx

private theorem u32_and_0xff {x : UInt32} (hx : x.toNat < 2 ^ 8) :
    x &&& (0xFF : UInt32) = x :=
  u32_and_mask_lt_m (k := 8) (by decide) hx

private theorem bvb_lt_2_16 (a : ConIxArena) (e : ExprId) :
    (a.exprBVarBound e).toNat < 2 ^ 16 := by
  unfold ConIxArena.exprBVarBound infoBVarBound
  rw [UInt32.toNat_shiftRight]
  have hlt := UInt32.toNat_lt (a.exprInfo e)
  change (a.exprInfo e).toNat >>> 16 < 2 ^ 16
  rw [Nat.shiftRight_eq_div_pow]; omega

private theorem u32Max_lt_2_16 {x y : UInt32} (hx : x.toNat < 2 ^ 16) (hy : y.toNat < 2 ^ 16) :
    (u32Max x y).toNat < 2 ^ 16 := by
  unfold u32Max; split <;> assumption

private theorem satSucc16_lt_2_16 (n : Nat) : (satSucc16 n).toNat < 2 ^ 16 := by
  unfold satSucc16 bvarSat16
  cases hb : Nat.ble 65535 (n + 1) with
  | true => simp only [↓reduceIte]; decide
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : n + 1 < 65535 := by
      by_cases h : n + 1 < 65535
      · exact h
      · exfalso; have := (nat_ble_eq_true 65535 (n + 1)).mpr (by omega); rw [this] at hb; exact Bool.noConfusion hb
    rw [u32_ofNat_toNat (by omega)]; omega

private theorem satSucc16_ge (n : Nat) (h : satSucc16 n ≠ bvarSat16) :
    n + 1 ≤ (satSucc16 n).toNat := by
  unfold satSucc16 at h ⊢
  cases hb : Nat.ble 65535 (n + 1) with
  | true => simp only [hb, ↓reduceIte] at h; exact absurd rfl h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : n + 1 < 65535 := by
      by_cases h0 : n + 1 < 65535
      · exact h0
      · exfalso; have := (nat_ble_eq_true 65535 (n + 1)).mpr (by omega); rw [this] at hb; exact Bool.noConfusion hb
    rw [u32_ofNat_toNat (by omega)]; omega

private theorem satPred16_lt_2_16 {b : UInt32} (hb : b.toNat < 2 ^ 16) :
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

private theorem satPred16_sound {b : UInt32} {n : Nat}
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

private theorem u32Max_ne_sat {x y : UInt32} (h : u32Max x y ≠ bvarSat16)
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

private theorem decodePwCode8_lt_oneBase {pw : UInt32} (h : u32Le pwCodeOneBase pw = false) :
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

private theorem isSentinel32_mkScratchHandle_any (idx : Nat) :
    isSentinel32 (mkScratchHandle idx) = false := by
  unfold isSentinel32 mkScratchHandle scratchFlag32 scratchIdxMask32
  have hlt : ((0x20000000 : UInt32) ||| (UInt32.ofNat idx &&& (0x1FFFFFFF : UInt32))).toNat <
      falseSentinel32.toNat := by
    have hf : falseSentinel32.toNat = 0xFFFFFFFC := by decide
    rw [hf]
    have hlt30 : ((0x20000000 : UInt32) ||| (UInt32.ofNat idx &&& (0x1FFFFFFF : UInt32))).toNat < 2 ^ 30 := by
      have h1 : (0x20000000 : UInt32).toNat < 2 ^ 30 := by decide
      have h2 : (UInt32.ofNat idx &&& (0x1FFFFFFF : UInt32)).toNat < 2 ^ 30 := by
        have := Nat.and_le_right (n := (UInt32.ofNat idx).toNat) (m := (0x1FFFFFFF : UInt32).toNat)
        have hmask : (0x1FFFFFFF : UInt32).toNat = 2 ^ 29 - 1 := by decide
        rw [UInt32.toNat_and]; omega
      rw [UInt32.toNat_or]; exact Nat.or_lt_two_pow h1 h2
    omega
  cases hb : u32Le falseSentinel32 ((0x20000000 : UInt32) ||| (UInt32.ofNat idx &&& (0x1FFFFFFF : UInt32))) with
  | false => rfl
  | true => have := (u32Le_eq_true _ _).mp hb; omega

private theorem lvlDenotes_with_exprs {eb : ConIxEnvBox} {sl : ScratchLevelSoA}
    {se1 se2 : ScratchExprSoA} {u : LevelId} {L : Level}
    (h : LvlDenotes ⟨eb, sl, se1⟩ u L) : LvlDenotes ⟨eb, sl, se2⟩ u L := by
  induction h with
  | zero hl ht => exact .zero hl ht
  | succ hl ht ha _ ih => exact .succ hl ht ha ih
  | max hl ht ha0 ha1 _ _ ih0 ih1 => exact .max hl ht ha0 ha1 ih0 ih1
  | imax hl ht ha0 ha1 _ _ ih0 ih1 => exact .imax hl ht ha0 ha1 ih0 ih1
  | param hl ht ha => exact .param hl ht ha

private theorem arenaLvlInv_of_eq {a a' : ConIxArena} (h : ArenaLvlInv a)
    (heb : a'.envBox = a.envBox) (hsl : a'.scratchLvls = a.scratchLvls) :
    ArenaLvlInv a' := by
  rcases a with ⟨eb, sl, se⟩; rcases a' with ⟨eb', sl', se'⟩
  dsimp only at heb hsl; subst heb; subst hsl
  exact ⟨h.envZeroPos, h.envMax, h.envTag0, h.sizesOk, h.closed,
    fun hd => h.flagsSound (lvlDenotes_with_exprs hd)⟩

private theorem packInfo_ne_zero_of_tag (etag : UInt32) (hf hl hlp hp : Bool) (pw bvb : UInt32)
    (ht : etag.toNat < 16) (hne : etag ≠ (0 : UInt32)) :
    packInfo etag hf hl hlp hp pw bvb ≠ (0 : UInt32) := by
  intro hz
  have := congrArg infoTag hz
  rw [infoTag_packInfo _ _ _ _ _ _ _ ht] at this
  exact hne (this.trans (by decide))

private theorem packInfo_ne_zero_of_bvb (etag : UInt32) (hf hl hlp hp : Bool) (pw bvb : UInt32)
    (hb : bvb.toNat < 2 ^ 16) (hne : bvb ≠ (0 : UInt32)) :
    packInfo etag hf hl hlp hp pw bvb ≠ (0 : UInt32) := by
  intro hz
  have := congrArg infoBVarBound hz
  rw [infoBVarBound_packInfo, u32_and_0xffff hb] at this
  exact hne (this.trans (by decide))

/-- Unconditional `ArenaExt` preservation of `mkScratchExpr2` (even on `fallbackSentinel32`). -/
private theorem mkScratchExpr2_ext (a : ConIxArena) (etag a0 a1 info h mLo mHi epoch : UInt32)
    (hi : ArenaInv a) :
    let (a', id) := a.mkScratchExpr2 etag a0 a1 info h mLo mHi epoch
    (isSentinel32 id = true → ArenaExt a a' ∧ ArenaInv a') := by
  rcases hres : a.mkScratchExpr2 etag a0 a1 info h mLo mHi epoch with ⟨a', id⟩
  dsimp only
  intro hsent
  have hAllocSent : ∀ (se : ScratchExprSoA),
      isSentinel32 (se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi).2 = true →
      (se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi).1 = se := by
    intro se hfs; unfold ScratchExprSoA.allocNode at hfs ⊢
    cases hle : u32Le se.exprCap se.exprCount with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [hle, Bool.false_eq_true, ↓reduceIte] at hfs
      rw [isSentinel32_mkScratchHandle_any] at hfs
      exact Bool.noConfusion hfs
  have hSentEq : a' = a := by
    unfold ConIxArena.mkScratchExpr2 at hres
    dsimp only at hres
    split at hres
    · split at hres
      · cases hres; rfl
      · split at hres
        · split at hres
          · cases hres; rfl
          · have h2 : (a.scratchExprs.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi).2 = id :=
              (Prod.mk.inj hres).2
            have h1 := hAllocSent a.scratchExprs (h2 ▸ hsent)
            rcases a with ⟨eb, sl, se⟩; dsimp only at hres h1 ⊢
            cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
            | mk se1 id1 => rw [hal] at hres h1; cases hres; rw [h1]
        · split at hres
          · rename_i hsb
            have h1 := hAllocSent a.scratchExprs hsb
            rcases a with ⟨eb, sl, se⟩; dsimp only at hres h1 ⊢
            cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
            | mk se1 id1 => rw [hal] at hres h1; cases hres; rw [h1]
          · rename_i hnsb
            exfalso; rcases a with ⟨eb, sl, se⟩; dsimp only at hres hnsb
            cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
            | mk se1 id1 => rw [hal] at hres hnsb; cases hres; exact hnsb hsent
    · split at hres
      · split at hres
        · cases hres; rfl
        · have h2 : (a.scratchExprs.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi).2 = id :=
            (Prod.mk.inj hres).2
          have h1 := hAllocSent a.scratchExprs (h2 ▸ hsent)
          rcases a with ⟨eb, sl, se⟩; dsimp only at hres h1 ⊢
          cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
          | mk se1 id1 => rw [hal] at hres h1; cases hres; rw [h1]
      · split at hres
        · rename_i hsb
          have h1 := hAllocSent a.scratchExprs hsb
          rcases a with ⟨eb, sl, se⟩; dsimp only at hres h1 ⊢
          cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
          | mk se1 id1 => rw [hal] at hres h1; cases hres; rw [h1]
        · rename_i hnsb
          exfalso; rcases a with ⟨eb, sl, se⟩; dsimp only at hres hnsb
          cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
          | mk se1 id1 => rw [hal] at hres hnsb; cases hres; exact hnsb hsent
  rw [hSentEq]; exact ⟨ArenaExt.refl a, hi⟩

/-- Master `mkScratchExpr2` → `ArenaInv` + `ExprDenotes` builder (covers both hash-cons hit and fresh alloc!). -/
private theorem mkScratchExpr2_arenaInv (a : ConIxArena) (etag a0 a1 info h mLo mHi epoch : UInt32)
    {Enew : Expr .anon} (hi : ArenaInv a) (hne0 : info ≠ (0 : UInt32))
    (hdenMake : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.scratchLvls = a.scratchLvls → RealExprHandle a' id →
      a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      ExprDenotes a' id Enew)
    (hmetaFresh : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.scratchLvls = a.scratchLvls → RealExprHandle a' id →
      a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprMaskLo id = mLo → a'.exprMaskHi id = mHi →
      ExprMetaOk a' id Enew)
    (hchFVar : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprTag id = etagFVar → RealExprHandle a' (a'.exprArg1 id))
    (hchSort : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprTag id = etagSort → LiveLvlHandle a' (a'.exprArg0 id))
    (hchC1 : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprTag id = etagConst1 → LiveLvlHandle a' (a'.exprArg1 id))
    (hchC : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprTag id = etagConst → LiveLvlSlice a' (a'.exprArg1 id) ∧
      ∀ i < lvlSliceLen (a'.exprArg1 id), LiveLvlHandle a' (a'.lvlSliceElemAt (a'.exprArg1 id) i))
    (hchBin : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      (a'.exprTag id = etagApp ∨ a'.exprTag id = etagLam ∨ a'.exprTag id = etagForallE) →
      RealExprHandle a' (a'.exprArg0 id) ∧ RealExprHandle a' (a'.exprArg1 id))
    (hchLet : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprTag id = etagLetE →
      RealExprHandle a' (a'.exprArg0 id) ∧ LiveExtraHandle a' (a'.exprArg1 id) ∧
      RealExprHandle a' (a'.extra0At (a'.exprArg1 id)) ∧ RealExprHandle a' (a'.extra1At (a'.exprArg1 id)))
    (hchNat : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprTag id = etagNatBig → LiveNatHandle a' (a'.exprArg0 id))
    (hchStr : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprTag id = etagStrLit → LiveStrHandle a' (a'.exprArg0 id) (a'.exprArg1 id).toNat)
    (hchProj : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprTag id = etagProj →
      LiveExtraHandle a' (a'.exprArg1 id) ∧ RealExprHandle a' (a'.extra1At (a'.exprArg1 id))) :
    let (a', id) := a.mkScratchExpr2 etag a0 a1 info h mLo mHi epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id Enew) := by
  have hextS := mkScratchExpr2_ext a etag a0 a1 info h mLo mHi epoch hi
  have hsp := mkScratchExpr2_spec a etag a0 a1 info h mLo mHi epoch hi.envMax hi.sizesOk
  rcases hres : a.mkScratchExpr2 etag a0 a1 info h mLo mHi epoch with ⟨a', id⟩
  simp only [hres] at hextS hsp ⊢
  cases hsent : isSentinel32 id with
  | true =>
    obtain ⟨he, hi'⟩ := hextS hsent
    exact ⟨he, hi', fun h => Bool.noConfusion h⟩
  | false =>
    obtain ⟨heb, hsl, hsz', hexExt, hlive, hinfo, ha0, ha1, hdisj⟩ := hsp hsent
    have hext : ArenaExt a a' := ⟨heb, hsl ▸ ScratchLvlExt.refl _, hexExt⟩
    have hlvl' : ArenaLvlInv a' := arenaLvlInv_of_eq hi.lvlInv heb hsl
    rcases hdisj with ⟨rfl, hlive0⟩ | ⟨hlo, hhi, hid, hcnt⟩
    · have hr := realExprHandle_of_live_info_ne_zero hi hlive0 (by rw [hinfo]; exact hne0)
      exact ⟨ArenaExt.refl _, hi, fun _ => hdenMake a' id (ArenaExt.refl _) rfl hr hinfo ha0 ha1⟩
    · have hr : RealExprHandle a' id := by
        unfold RealExprHandle
        rw [hid, isScratchHandle_mkScratchHandle, scratchIndex_mkScratchHandle (by have := hi.sizesOk.1; have := hi.sizesOk.2.1; omega)]
        simp only [↓reduceIte, hcnt]
        exact ⟨hi.scrCountGe2, by omega⟩
      have hden := hdenMake a' id hext hsl hr hinfo ha0 ha1
      have hmeta := hmetaFresh a' id hext hsl hr hinfo ha0 ha1 hlo hhi
      have hi' := arenaInv_extend_one hi hext hlvl' hsz' hid hcnt hden hmeta
        (hchFVar a' id hext hinfo ha0 ha1) (hchSort a' id hext hinfo ha0 ha1)
        (hchC1 a' id hext hinfo ha0 ha1) (hchC a' id hext hinfo ha0 ha1)
        (hchBin a' id hext hinfo ha0 ha1) (hchLet a' id hext hinfo ha0 ha1)
        (hchNat a' id hext hinfo ha0 ha1) (hchStr a' id hext hinfo ha0 ha1)
        (hchProj a' id hext hinfo ha0 ha1)
      exact ⟨hext, hi', fun _ => hden⟩

/-! ### Soundness of All `ConIxArena.mk*` Expression Constructors -/

theorem mkBVar_spec (a : ConIxArena) (idx epoch : UInt32) (hi : ArenaInv a) :
    let (a', id) := a.mkBVar idx epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id (.bvar idx.toNat)) := by
  unfold ConIxArena.mkBVar; dsimp only
  have hne0 : packInfo etagBVar false false false false pwCodeUnknown (satSucc16 idx.toNat) ≠ (0 : UInt32) :=
    packInfo_ne_zero_of_bvb etagBVar false false false false pwCodeUnknown (satSucc16 idx.toNat)
      (satSucc16_lt_2_16 _) (fun hz => by
        unfold satSucc16 bvarSat16 at hz
        cases hb : Nat.ble 65535 (idx.toNat + 1) with
        | true => simp only [hb, ↓reduceIte] at hz; exact absurd hz (by decide)
        | false =>
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hz
          have hlt : idx.toNat + 1 < 65535 := by
            by_cases h : idx.toNat + 1 < 65535
            · exact h
            · exfalso; have := (nat_ble_eq_true 65535 (idx.toNat + 1)).mpr (by omega); rw [this] at hb; exact Bool.noConfusion hb
          have := congrArg UInt32.toNat hz; rw [u32_ofNat_toNat (by omega)] at this
          change idx.toNat + 1 = 0 at this; omega)
  have htagEq : infoTag (packInfo etagBVar false false false false pwCodeUnknown (satSucc16 idx.toNat)) = etagBVar :=
    infoTag_packInfo _ _ _ _ _ _ _ (by decide)
  refine mkScratchExpr2_arenaInv a etagBVar idx 0 _ _ _ _ epoch hi hne0
    (fun a' id _ _ hr hinfo ha0 _ => .bvar hr (by unfold ConIxArena.exprTag; rw [hinfo, htagEq]) ha0)
    (fun a' id _ _ _ hinfo _ _ hlo hhi =>
      ⟨by rw [hlo, hhi]; exact bVarMaskInv_bvar idx.toNat,
       fun hne => by
         unfold ConIxArena.exprBVarBound at hne ⊢
         rw [hinfo, infoBVarBound_packInfo, u32_and_0xffff (satSucc16_lt_2_16 _)] at hne ⊢
         exact satSucc16_ge idx.toNat hne,
       fun _ => rfl,
       fun _ => trivial,
       fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))

theorem mkFVar_spec (a : ConIxArena) (fvarId domTy epoch : UInt32) (isPrf : Bool) {Dom : Expr .anon}
    (hi : ArenaInv a) (hdom : ExprDenotes a domTy Dom)
    (hprf : isPrf = true → TypeSortPropSpec a.env Dom) :
    let (a', id) := a.mkFVar fvarId domTy epoch isPrf
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id (.fvar fvarId.toNat Dom)) := by
  unfold ConIxArena.mkFVar; dsimp only
  have hne0 := packInfo_ne_zero_of_tag etagFVar true (infoHasLP (a.exprInfo domTy)) false isPrf pwCodeUnknown 0 (by decide) (by decide)
  have htagEq := infoTag_packInfo etagFVar true (infoHasLP (a.exprInfo domTy)) false isPrf pwCodeUnknown 0 (by decide)
  have hmd := hi.metaOk hdom
  refine mkScratchExpr2_arenaInv a etagFVar fvarId domTy _ _ 0 0 epoch hi hne0
    (fun a' id hext _ hr hinfo ha0 ha1 =>
      .fvar hr (by unfold ConIxArena.exprTag; rw [hinfo, htagEq]) ha0 ha1 (hdom.mono hext))
    (fun a' id hext _ _ hinfo _ _ hlo hhi =>
      ⟨by rw [hlo, hhi]; exact bVarMaskInv_fvar fvarId.toNat Dom,
       fun _ => Nat.zero_le _,
       fun hf => by unfold ConIxArena.exprHasFVar at hf; rw [hinfo, infoHasFVar_packInfo] at hf; exact Bool.noConfusion hf,
       fun hlp => by
         unfold ConIxArena.exprHasLP at hlp; rw [hinfo, infoHasLP_packInfo] at hlp
         exact hmd.noLP hlp,
       fun hpf => by
         unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf
         rw [hext.env_eq_get]
         exact Or.inr (Or.inr ⟨fvarId.toNat, Dom, rfl, hprf hpf⟩)⟩)
    (fun a' id hext _ _ ha1 _ => by rw [ha1]; exact hext.realExpr_mono hdom.real)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))

theorem mkSort_spec (a : ConIxArena) (u epoch : UInt32) {L : Level}
    (hi : ArenaInv a) (hu : LvlDenotes a u L) :
    let (a', id) := a.mkSort u epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id (.sort L)) := by
  unfold ConIxArena.mkSort; dsimp only
  have hne0 := packInfo_ne_zero_of_tag etagSort false (a.lvlHasParam u) false false pwCodeUnknown 0 (by decide) (by decide)
  have htagEq := infoTag_packInfo etagSort false (a.lvlHasParam u) false false pwCodeUnknown 0 (by decide)
  refine mkScratchExpr2_arenaInv a etagSort u 0 _ _ 0 0 epoch hi hne0
    (fun a' id hext _ hr hinfo ha0 _ =>
      .sort hr (by unfold ConIxArena.exprTag; rw [hinfo, htagEq]) ha0 (hu.mono hext))
    (fun a' id _ _ _ hinfo _ _ hlo hhi =>
      ⟨by rw [hlo, hhi]; exact bVarMaskInv_sort L,
       fun _ => Nat.zero_le _,
       fun _ => rfl,
       fun hlp => by
         unfold ConIxArena.exprHasLP at hlp; rw [hinfo, infoHasLP_packInfo] at hlp
         exact (hi.lvlInv.flagsSound hu).2.2 hlp,
       fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id hext _ ha0 _ _ => by rw [ha0]; exact hext.liveLvl_mono hu.live)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))

private theorem cid_lt_size_of_pflag_ne_zero (cs : ConstSoA) (cid mask : UInt32)
    (h : (cmetaPropFlags (cs.meta0At cid) &&& mask) ≠ (0 : UInt32)) :
    cid.toNat < cs.size := by
  by_cases hlt : cid.toNat < cs.size
  · exact hlt
  · exfalso; apply h
    unfold ConstSoA.size at hlt
    unfold ConstSoA.meta0At
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    show (cmetaPropFlags ((0 : UInt32) ||| (0 : UInt32)) &&& mask) = (0 : UInt32)
    unfold cmetaPropFlags
    have : (((((0 : UInt32) ||| (0 : UInt32)) >>> (6 : UInt32)) &&& (0x0F : UInt32))) = (0 : UInt32) := by decide
    rw [this]; exact UInt32.zero_and

theorem mkConst0_spec (a : ConIxArena) (cid epoch : UInt32) (hi : ArenaInv a) :
    let (a', id) := a.mkConst0 cid epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id (.const (a.env.keyOfCid cid) [])) := by
  unfold ConIxArena.mkConst0; dsimp only
  refine mkScratchExpr2_arenaInv a etagConst0 cid 0 _ _ 0 0 epoch hi
    (packInfo_ne_zero_of_tag etagConst0 false false false _ pwCodeUnknown 0 (by decide) (by decide))
    (fun a' id hext _ hr hinfo ha0 _ => by
      rw [← hext.env_eq_get]
      exact .const0 hr (by unfold ConIxArena.exprTag; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)]) ha0)
    (fun a' id hext _ _ hinfo _ _ hlo hhi =>
      ⟨by rw [hlo, hhi]; exact bVarMaskInv_const _ _,
       fun _ => Nat.zero_le _,
       fun _ => rfl,
       (fun _ u hu => nomatch hu),
       fun hpf => by
         unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf
         have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hpf
         have h1' := (bneU32_eq_true _ _).mp h1
         have h2' := (beqU32_eq_true _ _).mp h2
         rw [hext.env_eq_get]
         exact Or.inr (Or.inl ⟨cid, [], rfl, cid_lt_size_of_pflag_ne_zero _ _ _ h1', h1',
           by rw [h2']; rfl⟩)⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))

theorem mkConst1_spec (a : ConIxArena) (cid u epoch : UInt32) {L : Level}
    (hi : ArenaInv a) (hu : LvlDenotes a u L) :
    let (a', id) := a.mkConst1 cid u epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id (.const (a.env.keyOfCid cid) [L])) := by
  unfold ConIxArena.mkConst1; dsimp only
  refine mkScratchExpr2_arenaInv a etagConst1 cid u _ _ 0 0 epoch hi
    (packInfo_ne_zero_of_tag etagConst1 false (a.lvlHasParam u) false _ pwCodeUnknown 0 (by decide) (by decide))
    (fun a' id hext _ hr hinfo ha0 ha1 => by
      rw [← hext.env_eq_get]
      exact .const1 hr (by unfold ConIxArena.exprTag; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)]) ha0 ha1 (hu.mono hext))
    (fun a' id hext _ _ hinfo _ _ hlo hhi =>
      ⟨by rw [hlo, hhi]; exact bVarMaskInv_const _ _,
       fun _ => Nat.zero_le _,
       fun _ => rfl,
       fun hlp x hx => by
         unfold ConIxArena.exprHasLP at hlp; rw [hinfo, infoHasLP_packInfo] at hlp
         simp only [List.mem_singleton] at hx; subst hx
         exact (hi.lvlInv.flagsSound hu).2.2 hlp,
       fun hpf => by
         unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf
         have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hpf
         have h1' := (bneU32_eq_true _ _).mp h1
         have h2' := (beqU32_eq_true _ _).mp h2
         rw [hext.env_eq_get]
         exact Or.inr (Or.inl ⟨cid, [L], rfl, cid_lt_size_of_pflag_ne_zero _ _ _ h1', h1',
           by rw [h2']; rfl⟩)⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id hext _ _ ha1 _ => by rw [ha1]; exact hext.liveLvl_mono hu.live)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))

private theorem writeSliceLoop_size (src : Array UInt32) (dstBase : Nat) :
    ∀ (rem i : Nat) (dst : Array UInt32),
      (ScratchExprSoA.writeSliceLoop src dstBase rem i dst).size = dst.size
  | 0, _, _ => rfl
  | rem + 1, i, dst => by
    unfold ScratchExprSoA.writeSliceLoop
    split
    · rfl
    · rw [writeSliceLoop_size src dstBase rem (i + 1), Array.size_setIfInBounds]

private theorem writeSliceLoop_getD (src : Array UInt32) (dstBase : Nat) :
    ∀ (rem i : Nat) (dst : Array UInt32),
      dstBase + i + rem ≤ dst.size → i + rem ≤ src.size →
      (∀ k, k < dstBase → (ScratchExprSoA.writeSliceLoop src dstBase rem i dst).getD k 0 = dst.getD k 0) ∧
      (∀ k, i ≤ k → k < i + rem →
        (ScratchExprSoA.writeSliceLoop src dstBase rem i dst).getD (dstBase + k) 0 = src.getD k 0)
  | 0, i, dst, _, _ => ⟨fun _ _ => rfl, fun _ h1 h2 => by omega⟩
  | rem + 1, i, dst, hdst, hsrc => by
    unfold ScratchExprSoA.writeSliceLoop
    have hnf : Nat.ble src.size i = false := by
      cases hb : Nat.ble src.size i with
      | false => rfl | true => have := (nat_ble_eq_true _ _).mp hb; omega
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    have hih := writeSliceLoop_getD src dstBase rem (i + 1)
      (dst.setIfInBounds (dstBase + i) (src.getD i 0 ||| 0))
      (by rw [Array.size_setIfInBounds]; omega) (by omega)
    constructor
    · intro k hk
      rw [hih.1 k hk]
      rw [array_getD_eq_getElem! _ k _ (by rw [Array.size_setIfInBounds]; omega),
          array_getD_eq_getElem! _ k _ (by omega),
          array_setIfInBounds_getElem! dst (dstBase + i) k _ (by omega)]
      simp [show k ≠ dstBase + i by omega]
    · intro k hk1 hk2
      by_cases hki : k = i
      · rw [hki]
        have hkeep : ∀ (r j : Nat) (d : Array UInt32), j > i → dstBase + i < d.size →
            (ScratchExprSoA.writeSliceLoop src dstBase r j d).getD (dstBase + i) 0 = d.getD (dstBase + i) 0 := by
          intro r; induction r with
          | zero => intro _ _ _ _; rfl
          | succ r ih =>
            intro j d hj hd; unfold ScratchExprSoA.writeSliceLoop; split
            · rfl
            · rw [ih (j + 1) _ (by omega) (by rw [Array.size_setIfInBounds]; omega)]
              rw [array_getD_eq_getElem! (d.setIfInBounds (dstBase + j) (src.getD j 0 ||| 0)) (dstBase + i) 0
                    (by rw [Array.size_setIfInBounds]; exact hd),
                  array_setIfInBounds_getElem! d (dstBase + j) (dstBase + i) _ hd,
                  ite_eq_right (fun h => absurd h (by omega)), getElem!_pos d (dstBase + i) hd]
              rfl
        rw [hkeep rem (i + 1) _ (by omega) (by rw [Array.size_setIfInBounds]; omega)]
        rw [array_getD_eq_getElem! _ _ _ (by rw [Array.size_setIfInBounds]; omega),
            array_setIfInBounds_getElem! dst (dstBase + i) (dstBase + i) _ (by omega)]
        simp
      · exact hih.2 k (by omega) (by omega)

private theorem packLvlSlice_decode {start len : Nat} (hs : start < 0x03FFFFFF) (hl : len < 64) :
    lvlSliceStart (packLvlSlice start len) = start ∧
    lvlSliceLen (packLvlSlice start len) = len := by
  unfold packLvlSlice lvlSliceStart lvlSliceLen
  have h1 : Nat.blt start 0x03FFFFFF = true := (nat_blt_eq_true _ _).mpr hs
  have h2 : Nat.blt len 64 = true := (nat_blt_eq_true _ _).mpr hl
  simp only [h1, h2, Bool.and_self, ↓reduceIte]
  have hstartLt : start < 2 ^ 26 := by omega
  have hlenLt : len < 2 ^ 6 := by omega
  constructor
  · have hbv : ((((UInt32.ofNat len) <<< (26 : UInt32)) ||| UInt32.ofNat start) &&& (0x03FFFFFF : UInt32)) =
        UInt32.ofNat start := by
      apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi32
      simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
      have hm : (0x03FFFFFF : UInt32).toBitVec.getLsbD i = decide (i < 26) := by
        rw [u32_testBit_iff_getLsbD]; change Nat.testBit (2 ^ 26 - 1) i = _; rw [Nat.testBit_two_pow_sub_one]
      rw [hm]
      by_cases h26 : i < 26
      · rw [decide_eq_true h26, Bool.and_true, u32_shiftLeft_getLsbD _ _ hi32]
        have h26m : (26 : UInt32).toNat % 32 = 26 := by decide
        rw [h26m, decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false h26, Bool.and_false]
        rw [u32_testBit_iff_getLsbD, u32_ofNat_toNat (by omega)]
        exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hstartLt (Nat.pow_le_pow_right (by omega) (by omega)))).symm
    rw [hbv, u32_ofNat_toNat (by omega)]
  · have hbv : ((((UInt32.ofNat len) <<< (26 : UInt32)) ||| UInt32.ofNat start) >>> (26 : UInt32)) =
        UInt32.ofNat len := by
      apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi32
      rw [u32_testBit_iff_getLsbD, u32_testBit_iff_getLsbD, UInt32.toNat_shiftRight,
          Nat.testBit_shiftRight, UInt32.toNat_or, Nat.testBit_or]
      have h26m : (26 : UInt32).toNat % 32 = 26 := by decide
      rw [h26m]
      by_cases h6 : i < 6
      · have hs0 : Nat.testBit (UInt32.ofNat start).toNat (26 + i) = false := by
          rw [u32_ofNat_toNat (by omega)]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hstartLt (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hs0, Bool.or_false, ← u32_testBit_iff_getLsbD, u32_shiftLeft_getLsbD _ _ (by omega),
            h26m, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel_left,
            u32_testBit_iff_getLsbD]
      · have hge : 32 ≤ 26 + i := by omega
        have hl0 : Nat.testBit ((UInt32.ofNat len) <<< (26 : UInt32)).toNat (26 + i) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt32.toNat_lt _) (Nat.pow_le_pow_right (by omega) hge))
        have hs0 : Nat.testBit (UInt32.ofNat start).toNat (26 + i) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt32.toNat_lt _) (Nat.pow_le_pow_right (by omega) hge))
        have hr0 : Nat.testBit (UInt32.ofNat len).toNat i = false := by
          rw [u32_ofNat_toNat (by omega)]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlenLt (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hl0, hs0, hr0]; rfl
    rw [hbv, u32_ofNat_toNat (by omega)]

private theorem allocLvlSlice_spec (s : ScratchExprSoA) (us : Array LevelId)
    (hsz : ScratchExprSizesOk s) :
    let (s', p) := s.allocLvlSlice us
    ScratchExprSizesOk s' ∧
    ScratchExprExt s s' ∧
    s'.exprCount = s.exprCount ∧
    (isSentinel32 p = false →
      Nat.ble 0x02000000 (lvlSliceStart p) = true ∧
      lvlSliceStart p - 0x02000000 = s.lvlSliceCount.toNat ∧
      lvlSliceLen p = us.size ∧
      (lvlSliceStart p - 0x02000000) + us.size ≤ s'.lvlSliceCount.toNat ∧
      ∀ i < us.size, (s'.lvlSlices.getD (s.lvlSliceCount.toNat + i) 0 ||| 0) = us.getD i 0) := by
  rcases s with ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
    ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc⟩
  unfold ScratchExprSoA.allocLvlSlice
  dsimp only
  by_cases hc1 : (!Nat.ble (slc.toNat + us.size) slcap.toNat || !Nat.blt us.size 64) = true
  · simp only [hc1, ↓reduceIte]
    exact ⟨hsz, ScratchExprExt.refl _, trivial, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    by_cases hc2 : (!Nat.blt slc.toNat 0x02000000) = true
    · simp only [hc2, ↓reduceIte]
      exact ⟨hsz, ScratchExprExt.refl _, trivial, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
    · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
      have hfit : slc.toNat + us.size ≤ slcap.toNat := by
        have h1 : Nat.ble (slc.toNat + us.size) slcap.toNat = true := by
          cases hb : Nat.ble (slc.toNat + us.size) slcap.toNat with
          | true => rfl | false => rw [hb] at hc1; simp at hc1
        exact (nat_ble_eq_true _ _).mp h1
      have husLt : us.size < 64 := by
        have h2 : Nat.blt us.size 64 = true := by
          cases hb : Nat.blt us.size 64 with
          | true => rfl | false => rw [hb] at hc1; simp at hc1
        exact (nat_blt_eq_true _ _).mp h2
      have hslcLt : slc.toNat < 0x02000000 := by
        have h3 : Nat.blt slc.toNat 0x02000000 = true := by
          cases hb : Nat.blt slc.toNat 0x02000000 with
          | true => rfl | false => rw [hb] at hc2; simp at hc2
        exact (nat_blt_eq_true _ _).mp h3
      dsimp only [ScratchExprSizesOk] at hsz
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hrest⟩ := hsz
      have hadd : (slc + UInt32.ofNat us.size).toNat = slc.toNat + us.size := by
        rw [UInt32.toNat_add, u32_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
      have hws := writeSliceLoop_getD us slc.toNat us.size 0 sl (by omega) (by omega)
      refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, by dsimp only; rw [hadd]; exact hfit,
               by dsimp only; rw [writeSliceLoop_size, h14], hrest⟩,
              ⟨rfl, Nat.le_refl _, Nat.le_refl _, by dsimp only; rw [hadd]; omega, Nat.le_refl _,
               Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
               fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
               fun i hii => hws.1 i hii, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
              trivial, fun hns => ?_⟩
      have horEq : slc.toNat ||| 0x02000000 = slc.toNat + 0x02000000 := by
        have h25 : 0x02000000 = 2 ^ 25 := by decide
        rw [h25]
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_or, Nat.testBit_two_pow]
        by_cases hlt25 : i < 25
        · rw [decide_eq_false (by omega), Bool.or_false]
          have hdiv : (slc.toNat + 2 ^ 25) / 2 ^ i = slc.toNat / 2 ^ i + 2 ^ (25 - i) := by
            have hpow : 2 ^ 25 = 2 ^ (25 - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
            rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
          have heven : 2 ^ (25 - i) % 2 = 0 := by
            obtain ⟨k, hk⟩ : ∃ k, 25 - i = k + 1 := ⟨25 - i - 1, by omega⟩
            rw [hk, Nat.pow_succ]; omega
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
          have : (slc.toNat / 2 ^ i + 2 ^ (25 - i)) % 2 = (slc.toNat / 2 ^ i) % 2 := by omega
          rw [Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two, this]
        · by_cases heq25 : i = 25
          · subst heq25
            rw [decide_eq_true rfl, Bool.or_true]
            have hdiv : (slc.toNat + 2 ^ 25) / 2 ^ 25 = 1 := by
              rw [Nat.add_div_right _ (Nat.two_pow_pos 25), Nat.div_eq_of_lt (by omega)]
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; decide
          · have hgt25 : 25 < i := by omega
            rw [decide_eq_false (by omega), Bool.or_false]
            have hl : Nat.testBit slc.toNat i = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : slc.toNat < 2 ^ 25)
                (Nat.pow_le_pow_right (by omega) (by omega)))
            have hr : Nat.testBit (slc.toNat + 2 ^ 25) i = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : slc.toNat + 2 ^ 25 < 2 ^ 26)
                (Nat.pow_le_pow_right (by omega) (by omega)))
            rw [hl, hr]
      have horLt : (slc.toNat ||| 0x02000000) < 0x03FFFFFF := by
        by_cases h : (slc.toNat ||| 0x02000000) < 0x03FFFFFF
        · exact h
        · exfalso; unfold packLvlSlice at hns
          have hbf : Nat.blt (slc.toNat ||| 0x02000000) 0x03FFFFFF = false := by
            cases hb : Nat.blt (slc.toNat ||| 0x02000000) 0x03FFFFFF with
            | false => rfl | true => exact absurd ((nat_blt_eq_true _ _).mp hb) h
          simp only [hbf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, isSentinel32_fallback] at hns
          exact Bool.noConfusion hns
      have ⟨hdecS, hdecL⟩ := packLvlSlice_decode horLt husLt
      refine ⟨(nat_ble_eq_true _ _).mpr (by omega), by omega, hdecL, by rw [hadd]; omega,
              fun i hii => by rw [hws.2 i (Nat.zero_le _) (by omega), u32_or_zero]⟩

private theorem mkConst_anyLP_false (a : ConIxArena) (us : Array LevelId) :
    ∀ (rem i : Nat), i + rem = us.size →
      ConIxArena.mkConst.anyLP us a rem i = false →
      ∀ j, i ≤ j → j < us.size → a.lvlHasParam (us.getD j 0) = false
  | 0, i, heq, _, j, hj1, hj2 => by omega
  | rem + 1, i, heq, hf, j, hj1, hj2 => by
    unfold ConIxArena.mkConst.anyLP at hf
    have hnf : Nat.ble us.size i = false := by
      cases hb : Nat.ble us.size i with
      | false => rfl | true => have := (nat_ble_eq_true _ _).mp hb; omega
    simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hf
    cases hhp : a.lvlHasParam (us.getD i 0) with
    | true => simp only [hhp, ↓reduceIte] at hf; exact Bool.noConfusion hf
    | false =>
      simp only [hhp, Bool.false_eq_true, ↓reduceIte] at hf
      by_cases hji : j = i
      · subst hji; exact hhp
      · exact mkConst_anyLP_false a us rem (i + 1) (by omega) hf j (by omega) hj2

theorem mkConst_spec (a : ConIxArena) (cid : ConstId) (us : Array LevelId) (epoch : UInt32)
    {Ls : List Level} (hi : ArenaInv a) (hlen : Ls.length = us.size)
    (hus : ∀ (i : Nat) (h : i < Ls.length), LvlDenotes a (us.getD i 0) Ls[i]) :
    let (a', id) := a.mkConst cid us epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id (.const (a.env.keyOfCid cid) Ls)) := by
  unfold ConIxArena.mkConst
  cases h0 : Nat.beq us.size 0 with
  | true =>
    simp only [↓reduceIte]
    have hsz0 : us.size = 0 := Nat.eq_of_beq_eq_true h0
    have hLs0 : Ls = [] := List.eq_nil_of_length_eq_zero (hlen.trans hsz0)
    subst hLs0; exact mkConst0_spec a cid epoch hi
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h1 : Nat.beq us.size 1 with
    | true =>
      simp only [↓reduceIte]
      have hsz1 : us.size = 1 := Nat.eq_of_beq_eq_true h1
      cases Ls with
      | nil => simp at hlen; omega
      | cons L Ls' =>
        cases Ls' with
        | cons _ _ => simp at hlen; omega
        | nil => exact mkConst1_spec a cid (us.getD 0 0) epoch hi (hus 0 (by simp))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsl := allocLvlSlice_spec a.scratchExprs us hi.sizesOk
      rcases a with ⟨eb, sl, se⟩
      rcases hal : se.allocLvlSlice us with ⟨se1, packed⟩
      simp only [hal] at hsl ⊢
      obtain ⟨hsz1, hext1, hcnt1, hslOk⟩ := hsl
      let a1 : ConIxArena := ⟨eb, sl, se1⟩
      have hextA1 : ArenaExt ⟨eb, sl, se⟩ a1 := ⟨rfl, ScratchLvlExt.refl _, hext1⟩
      have hi1 : ArenaInv a1 := arenaInv_of_same_exprCount hi hextA1 (arenaLvlInv_of_eq hi.lvlInv rfl rfl) hsz1 hcnt1
      cases hps : isSentinel32 packed with
      | true =>
        simp only [↓reduceIte]
        exact ⟨hextA1, hi1, fun h => Bool.noConfusion (hps.symm.trans h)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hble, hloc, hplen, hple, hread⟩ := hslOk hps
        have hliveSlice : LiveLvlSlice a1 packed := by
          unfold LiveLvlSlice; dsimp only [a1]; rw [hble]; simp only [↓reduceIte, hplen]; exact hple
        by_cases hfull : se1.exprCount.toNat < se1.exprCap.toNat
        · let infoC := packInfo etagConst false (ConIxArena.mkConst.anyLP us ⟨eb, sl, se1⟩ us.size 0) false
              (((cmetaPropFlags (ConIxArena.env ⟨eb, sl, se1⟩ |>.consts.meta0At cid) &&& pflagAlwaysProp) != (0 : UInt32)) &&
                Nat.beq us.size (cmetaNumLvls (ConIxArena.env ⟨eb, sl, se1⟩ |>.consts.meta0At cid)).toNat)
              pwCodeUnknown (0 : UInt32)
          let hashC := ConIxArena.mkConst.hashUs us us.size 0 (mixHash32 (17 : UInt32) cid)
          have halN := allocNode_spec se1 infoC cid packed hashC (0 : UInt32) (0 : UInt32) hsz1 hfull
          rcases hn : se1.allocNode infoC cid packed hashC (0 : UInt32) (0 : UInt32) with ⟨se3, id⟩
          simp only [hn] at halN
          change ArenaExt ⟨eb, sl, se⟩ ⟨eb, sl, se3⟩ ∧ ArenaInv ⟨eb, sl, se3⟩ ∧
            (isSentinel32 id = false → ExprDenotes ⟨eb, sl, se3⟩ id (.const (ConIxArena.env ⟨eb, sl, se⟩ |>.keyOfCid cid) Ls))
          obtain ⟨hid, hcnt3, hsz3, hext3, hinf3, ha03, ha13, hlo3, hhi3⟩ := halN
          let a3 : ConIxArena := ⟨eb, sl, se3⟩
          have hext13 : ArenaExt a1 a3 := ⟨rfl, ScratchLvlExt.refl _, hext3⟩
          have hext03 : ArenaExt ⟨eb, sl, se⟩ a3 := hextA1.trans hext13
          have hscrId : isScratchHandle id = true := hid ▸ isScratchHandle_mkScratchHandle _
          have hsi : scratchIndex id = se1.exprCount.toNat :=
            hid ▸ scratchIndex_mkScratchHandle (by have := hsz1.1; omega)
          have hrId : RealExprHandle a3 id := by
            unfold RealExprHandle; simp only [hscrId, ↓reduceIte, hsi]; change 2 ≤ se1.exprCount.toNat ∧ se1.exprCount.toNat < se3.exprCount.toNat
            exact ⟨hi1.scrCountGe2, by omega⟩
          have hinfoId : a3.exprInfo id = infoC := by
            unfold ConIxArena.exprInfo; simp only [hscrId, ↓reduceIte, u32_or_zero]; exact hinf3
          have htagId : a3.exprTag id = etagConst := by
            unfold ConIxArena.exprTag; rw [hinfoId]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
          have ha0Id : a3.exprArg0 id = cid := by
            unfold ConIxArena.exprArg0; simp only [hscrId, ↓reduceIte, u32_or_zero]; exact ha03
          have ha1Id : a3.exprArg1 id = packed := by
            unfold ConIxArena.exprArg1; simp only [hscrId, ↓reduceIte, u32_or_zero]; exact ha13
          have hlvsDen : ∀ (i : Nat) (hii : i < Ls.length),
              LvlDenotes a3 (a3.lvlSliceElemAt packed i) Ls[i] := by
            intro i hii
            rw [hext13.lvlSliceElemAt_eq hliveSlice (by omega)]
            unfold ConIxArena.lvlSliceElemAt; dsimp only [a1]; rw [hble]
            simp only [↓reduceIte, hloc]
            rw [hread i (by omega)]
            exact (hus i hii).mono hext03
          have hden : ExprDenotes a3 id (.const (a3.env.keyOfCid cid) Ls) :=
            .const hrId htagId ha0Id ha1Id (hext13.liveLvlSlice_mono hliveSlice) (hlen.trans hplen.symm) hlvsDen
          have hmeta : ExprMetaOk a3 id (.const (a3.env.keyOfCid cid) Ls) :=
            ⟨by unfold ConIxArena.exprMaskLo ConIxArena.exprMaskHi
                simp only [hscrId, ↓reduceIte, u32_or_zero]; rw [hlo3, hhi3]
                exact bVarMaskInv_const _ _,
             fun _ => Nat.zero_le _,
             fun _ => rfl,
             fun hlp L hL => by
               unfold ConIxArena.exprHasLP at hlp; rw [hinfoId] at hlp
               dsimp only [infoC] at hlp; rw [infoHasLP_packInfo] at hlp
               obtain ⟨i, hii, rfl⟩ := List.getElem_of_mem hL
               have hno := mkConst_anyLP_false a1 us us.size 0 (Nat.zero_add _) hlp i (Nat.zero_le _) (by omega)
               exact (hi1.lvlInv.flagsSound ((hus i hii).mono hextA1)).2.2 hno,
             fun hpf => by
               unfold ConIxArena.exprIsProofFast at hpf; rw [hinfoId] at hpf
               dsimp only [infoC] at hpf; rw [infoIsProofFast_packInfo] at hpf
               have ⟨hpf1, hpf2⟩ := (Bool.and_eq_true _ _).mp hpf
               have hpf1' := (bneU32_eq_true _ _).mp hpf1
               have hpf2' := Nat.eq_of_beq_eq_true hpf2
               exact Or.inr (Or.inl ⟨cid, Ls, rfl, cid_lt_size_of_pflag_ne_zero _ _ _ hpf1', hpf1',
                 hlen.trans hpf2'⟩)⟩
          have hi3 := arenaInv_extend_one hi1 hext13 (arenaLvlInv_of_eq hi.lvlInv rfl rfl) hsz3 hid hcnt3 hden hmeta
            (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
            (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
            (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
            (fun _ => by
              rw [ha1Id]; refine ⟨hext13.liveLvlSlice_mono hliveSlice, fun i hii => ?_⟩
              exact (hlvsDen i (by omega)).live)
            (fun ht => by rw [htagId] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
            (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
            (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
            (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
            (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          exact ⟨hext03, hi3, fun _ => hden⟩
        · have hle : u32Le se1.exprCap se1.exprCount = true := (u32Le_eq_true _ _).mpr (by omega)
          simp only [ScratchExprSoA.allocNode, hle, ↓reduceIte]
          exact ⟨hextA1, hi1, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩

theorem mkApp_spec (a : ConIxArena) (fn arg epoch : UInt32) {F X : Expr .anon}
    (hi : ArenaInv a) (hf : ExprDenotes a fn F) (hx : ExprDenotes a arg X) :
    let (a', id) := a.mkApp fn arg epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id (.app F X)) := by
  unfold ConIxArena.mkApp; dsimp only
  have hmf := hi.metaOk hf; have hmx := hi.metaOk hx
  have hbvbLt : (u32Max (infoBVarBound (a.exprInfo fn)) (infoBVarBound (a.exprInfo arg))).toNat < 2 ^ 16 :=
    u32Max_lt_2_16 (bvb_lt_2_16 a fn) (bvb_lt_2_16 a arg)
  refine mkScratchExpr2_arenaInv a etagApp fn arg _ _ _ _ epoch hi
    (packInfo_ne_zero_of_tag etagApp _ _ _ _ pwCodeUnknown _ (by decide) (by decide))
    (fun a' id hext _ hr hinfo ha0 ha1 =>
      .app hr (by unfold ConIxArena.exprTag; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)]) ha0 ha1 (hf.mono hext) (hx.mono hext))
    (fun a' id hext _ _ hinfo _ _ hlo hhi =>
      ⟨by rw [hlo, hhi]; exact bVarMaskInv_app hmf.mask hmx.mask,
       fun hne => by
         unfold ConIxArena.exprBVarBound at hne ⊢
         rw [hinfo, infoBVarBound_packInfo, u32_and_0xffff hbvbLt] at hne ⊢
         have ⟨h1, h2, h3, h4⟩ := u32Max_ne_sat hne (bvb_lt_2_16 a fn) (bvb_lt_2_16 a arg)
         have bf := hmf.bvb h1; have bx := hmx.bvb h2
         simp only [Expr.bvarBound, Nat.max_le]; exact ⟨Nat.le_trans bf h3, Nat.le_trans bx h4⟩,
       fun hfv => by
         unfold ConIxArena.exprHasFVar at hfv; rw [hinfo, infoHasFVar_packInfo] at hfv
         have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hfv
         simp [Expr.hasFvar, hmf.noFVar h1, hmx.noFVar h2],
       fun hlp => by
         unfold ConIxArena.exprHasLP at hlp; rw [hinfo, infoHasLP_packInfo] at hlp
         have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hlp
         exact ⟨hmf.noLP h1, hmx.noLP h2⟩,
       fun hpf => by
         unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf
         rw [hext.env_eq_get]; exact hmf.proofFast hpf⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id hext _ ha0 ha1 _ => by rw [ha0, ha1]; exact ⟨hext.realExpr_mono hf.real, hext.realExpr_mono hx.real⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))

theorem mkLam_spec (a : ConIxArena) (domTy body pwCode epoch : UInt32) {Dom Body : Expr .anon}
    (hi : ArenaInv a) (hdom : ExprDenotes a domTy Dom) (hbody : ExprDenotes a body Body)
    (hpwLt : pwCode.toNat < 256) :
    let (a', id) := a.mkLam domTy body pwCode epoch
    ArenaExt a a' ∧ ArenaInv a' ∧
    (isSentinel32 id = false → ExprDenotes a' id (.lam Dom Body { pw := decodePwCode8 pwCode })) := by
  unfold ConIxArena.mkLam; dsimp only
  have hmd := hi.metaOk hdom; have hmb := hi.metaOk hbody
  have hbvbLt : (u32Max (infoBVarBound (a.exprInfo domTy)) (satPred16 (infoBVarBound (a.exprInfo body)))).toNat < 2 ^ 16 :=
    u32Max_lt_2_16 (bvb_lt_2_16 a domTy) (satPred16_lt_2_16 (bvb_lt_2_16 a body))
  refine mkScratchExpr2_arenaInv a etagLam domTy body _ _ _ _ epoch hi
    (packInfo_ne_zero_of_tag etagLam _ _ _ false pwCode _ (by decide) (by decide))
    (fun a' id hext _ hr hinfo ha0 ha1 => by
      have hpwEq : a'.exprPwCode id = pwCode := by
        unfold ConIxArena.exprPwCode; rw [hinfo, infoPwCode_packInfo, u32_and_0xff hpwLt]
      rw [← hpwEq]
      exact .lam hr (by unfold ConIxArena.exprTag; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)]) ha0 ha1 (hdom.mono hext) (hbody.mono hext))
    (fun a' id _ _ _ hinfo _ _ hlo hhi =>
      ⟨by rw [hlo, hhi]; exact bVarMaskInv_lam hmd.mask hmb.mask,
       fun hne => by
         unfold ConIxArena.exprBVarBound at hne ⊢
         rw [hinfo, infoBVarBound_packInfo, u32_and_0xffff hbvbLt] at hne ⊢
         have ⟨h1, h2, h3, h4⟩ := u32Max_ne_sat hne (bvb_lt_2_16 a domTy) (satPred16_lt_2_16 (bvb_lt_2_16 a body))
         simp only [Expr.bvarBound, Nat.max_le]
         exact ⟨Nat.le_trans (hmd.bvb h1) h3, Nat.le_trans (satPred16_sound hmb.bvb h2) h4⟩,
       fun hfv => by
         unfold ConIxArena.exprHasFVar at hfv; rw [hinfo, infoHasFVar_packInfo] at hfv
         have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hfv
         simp [Expr.hasFvar, hmd.noFVar h1, hmb.noFVar h2],
       fun hlp => by
         unfold ConIxArena.exprHasLP at hlp; rw [hinfo, infoHasLP_packInfo] at hlp
         have ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp hlp
         have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
         exact ⟨hmd.noLP h1, hmb.noLP h2, decodePwCode8_lt_oneBase h3⟩,
       fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id hext _ ha0 ha1 _ => by rw [ha0, ha1]; exact ⟨hext.realExpr_mono hdom.real, hext.realExpr_mono hbody.real⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))

theorem mkForallE_spec (a : ConIxArena) (domTy body pwCode epoch : UInt32) {Dom Body : Expr .anon}
    (hi : ArenaInv a) (hdom : ExprDenotes a domTy Dom) (hbody : ExprDenotes a body Body)
    (hpwLt : pwCode.toNat < 256) :
    let (a', id) := a.mkForallE domTy body pwCode epoch
    ArenaExt a a' ∧ ArenaInv a' ∧
    (isSentinel32 id = false → ExprDenotes a' id (.forallE Dom Body { pw := decodePwCode8 pwCode })) := by
  unfold ConIxArena.mkForallE; dsimp only
  have hmd := hi.metaOk hdom; have hmb := hi.metaOk hbody
  have hbvbLt : (u32Max (infoBVarBound (a.exprInfo domTy)) (satPred16 (infoBVarBound (a.exprInfo body)))).toNat < 2 ^ 16 :=
    u32Max_lt_2_16 (bvb_lt_2_16 a domTy) (satPred16_lt_2_16 (bvb_lt_2_16 a body))
  refine mkScratchExpr2_arenaInv a etagForallE domTy body _ _ _ _ epoch hi
    (packInfo_ne_zero_of_tag etagForallE _ _ _ false pwCode _ (by decide) (by decide))
    (fun a' id hext _ hr hinfo ha0 ha1 => by
      have hpwEq : a'.exprPwCode id = pwCode := by
        unfold ConIxArena.exprPwCode; rw [hinfo, infoPwCode_packInfo, u32_and_0xff hpwLt]
      rw [← hpwEq]
      exact .forallE hr (by unfold ConIxArena.exprTag; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)]) ha0 ha1 (hdom.mono hext) (hbody.mono hext))
    (fun a' id _ _ _ hinfo _ _ hlo hhi =>
      ⟨by rw [hlo, hhi]; exact bVarMaskInv_forallE hmd.mask hmb.mask,
       fun hne => by
         unfold ConIxArena.exprBVarBound at hne ⊢
         rw [hinfo, infoBVarBound_packInfo, u32_and_0xffff hbvbLt] at hne ⊢
         have ⟨h1, h2, h3, h4⟩ := u32Max_ne_sat hne (bvb_lt_2_16 a domTy) (satPred16_lt_2_16 (bvb_lt_2_16 a body))
         simp only [Expr.bvarBound, Nat.max_le]
         exact ⟨Nat.le_trans (hmd.bvb h1) h3, Nat.le_trans (satPred16_sound hmb.bvb h2) h4⟩,
       fun hfv => by
         unfold ConIxArena.exprHasFVar at hfv; rw [hinfo, infoHasFVar_packInfo] at hfv
         have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hfv
         simp [Expr.hasFvar, hmd.noFVar h1, hmb.noFVar h2],
       fun hlp => by
         unfold ConIxArena.exprHasLP at hlp; rw [hinfo, infoHasLP_packInfo] at hlp
         have ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp hlp
         have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
         exact ⟨hmd.noLP h1, hmb.noLP h2, decodePwCode8_lt_oneBase h3⟩,
       fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id hext _ ha0 ha1 _ => by rw [ha0, ha1]; exact ⟨hext.realExpr_mono hdom.real, hext.realExpr_mono hbody.real⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))

private theorem allocExtra_ext_all (s : ScratchExprSoA) (v0 v1 : UInt32) (hsz : ScratchExprSizesOk s) :
    let (s', h) := s.allocExtra v0 v1
    ScratchExprSizesOk s' ∧ ScratchExprExt s s' ∧ s'.exprCount = s.exprCount ∧
    (isSentinel32 h = false →
      isScratchHandle h = true ∧ scratchIndex h < s'.extraCount.toNat ∧
      s'.extra0.getD (scratchIndex h) 0 = v0 ∧ s'.extra1.getD (scratchIndex h) 0 = v1) := by
  have hsp := allocExtra_spec s v0 v1 hsz
  rcases hal : s.allocExtra v0 v1 with ⟨s', h⟩
  simp only [hal] at hsp ⊢
  cases hsent : isSentinel32 h with
  | true =>
    have heq : s' = s := by
      unfold ScratchExprSoA.allocExtra at hal
      cases hle : u32Le s.extraCap s.extraCount with
      | true => simp only [hle, ↓reduceIte] at hal; cases hal; rfl
      | false =>
        simp only [hle, Bool.false_eq_true, ↓reduceIte] at hal
        exfalso
        have hh : h = mkScratchHandle s.extraCount.toNat := (Prod.mk.inj hal).2.symm
        rw [hh, isSentinel32_mkScratchHandle_any] at hsent; exact Bool.noConfusion hsent
    rw [heq]; exact ⟨hsz, ScratchExprExt.refl _, rfl, fun hc => Bool.noConfusion hc⟩
  | false =>
    obtain ⟨hh, hsz', hext', hx0, hx1⟩ := hsp hsent
    have hcnt : s'.exprCount = s.exprCount ∧ s'.extraCount.toNat = s.extraCount.toNat + 1 := by
      unfold ScratchExprSoA.allocExtra at hal
      cases hle : u32Le s.extraCap s.extraCount with
      | true => simp only [hle, ↓reduceIte] at hal; cases hal; rw [isSentinel32_fallback] at hsent; exact Bool.noConfusion hsent
      | false =>
        simp only [hle, Bool.false_eq_true, ↓reduceIte] at hal
        have hlt : s.extraCount.toNat < s.extraCap.toNat := by
          by_cases h0 : s.extraCount.toNat < s.extraCap.toNat
          · exact h0
          · exfalso; have := (u32Le_eq_true s.extraCap s.extraCount).mpr (by omega); rw [this] at hle; exact Bool.noConfusion hle
        cases hal; refine ⟨rfl, ?_⟩
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by have := hsz.2.2.2.2.2.2.2.2.1; omega)]
    exact ⟨hsz', hext', hcnt.1, fun _ =>
      ⟨hh ▸ isScratchHandle_mkScratchHandle _,
       by rw [hh, scratchIndex_mkScratchHandle (by have := hsz.2.2.2.2.2.2.2.2.1; have := hsz.2.2.2.2.2.2.2.2.2.1; omega), hcnt.2]; omega,
       hx0, hx1⟩⟩

theorem mkLetE_spec (a : ConIxArena) (ty val body epoch : UInt32) {Ty V B : Expr .anon}
    (hi : ArenaInv a) (hty : ExprDenotes a ty Ty) (hval : ExprDenotes a val V) (hbody : ExprDenotes a body B) :
    let (a', id) := a.mkLetE ty val body epoch
    ArenaExt a a' ∧ ArenaInv a' ∧
    (isSentinel32 id = false → ExprDenotes a' id (.letE Ty V B { nonDep := false })) := by
  unfold ConIxArena.mkLetE
  have hax := allocExtra_ext_all a.scratchExprs val body hi.sizesOk
  rcases a with ⟨eb, sl, se⟩
  rcases hal : se.allocExtra val body with ⟨se1, ex⟩
  simp only [hal] at hax ⊢
  obtain ⟨hsz1, hext1, hcnt1, hexOk⟩ := hax
  let a1 : ConIxArena := ⟨eb, sl, se1⟩
  have hextA1 : ArenaExt ⟨eb, sl, se⟩ a1 := ⟨rfl, ScratchLvlExt.refl _, hext1⟩
  have hi1 : ArenaInv a1 := arenaInv_of_same_exprCount hi hextA1 (arenaLvlInv_of_eq hi.lvlInv rfl rfl) hsz1 hcnt1
  cases hsent : isSentinel32 ex with
  | true =>
    simp only [↓reduceIte]
    exact ⟨hextA1, hi1, fun h => Bool.noConfusion (hsent.symm.trans h)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hscrEx, hltEx, hx0, hx1⟩ := hexOk hsent
    have hliveEx : LiveExtraHandle a1 ex := by unfold LiveExtraHandle; simp only [hscrEx, ↓reduceIte]; exact hltEx
    have hx0' : a1.extra0At ex = val := by unfold ConIxArena.extra0At; simp only [hscrEx, ↓reduceIte, u32_or_zero]; exact hx0
    have hx1' : a1.extra1At ex = body := by unfold ConIxArena.extra1At; simp only [hscrEx, ↓reduceIte, u32_or_zero]; exact hx1
    have hty1 := hty.mono hextA1; have hval1 := hval.mono hextA1; have hbody1 := hbody.mono hextA1
    have hmt := hi1.metaOk hty1; have hmv := hi1.metaOk hval1; have hmb := hi1.metaOk hbody1
    have hbvb1 : (u32Max (infoBVarBound (a1.exprInfo ty)) (infoBVarBound (a1.exprInfo val))).toNat < 2 ^ 16 :=
      u32Max_lt_2_16 (bvb_lt_2_16 a1 ty) (bvb_lt_2_16 a1 val)
    have hbvbLt : (u32Max (u32Max (infoBVarBound (a1.exprInfo ty)) (infoBVarBound (a1.exprInfo val)))
        (satPred16 (infoBVarBound (a1.exprInfo body)))).toNat < 2 ^ 16 :=
      u32Max_lt_2_16 hbvb1 (satPred16_lt_2_16 (bvb_lt_2_16 a1 body))
    have hstep := mkScratchExpr2_arenaInv (Enew := .letE Ty V B { nonDep := false })
      a1 etagLetE ty ex
      (packInfo etagLetE
        (infoHasFVar (a1.exprInfo ty) || infoHasFVar (a1.exprInfo val) || infoHasFVar (a1.exprInfo body))
        (infoHasLP (a1.exprInfo ty) || infoHasLP (a1.exprInfo val) || infoHasLP (a1.exprInfo body))
        true false pwCodeUnknown
        (u32Max (u32Max (infoBVarBound (a1.exprInfo ty)) (infoBVarBound (a1.exprInfo val)))
          (satPred16 (infoBVarBound (a1.exprInfo body)))))
      (mixHash32 (31 : UInt32) (mixHash32 (a1.exprHash ty) (mixHash32 (a1.exprHash val) (a1.exprHash body))))
      (a1.exprMaskLo ty ||| a1.exprMaskLo val ||| (shiftBinderMask32 (a1.exprMaskLo body) (a1.exprMaskHi body)).1)
      (a1.exprMaskHi ty ||| a1.exprMaskHi val ||| (shiftBinderMask32 (a1.exprMaskLo body) (a1.exprMaskHi body)).2)
      epoch hi1
      (packInfo_ne_zero_of_tag etagLetE _ _ true false pwCodeUnknown _ (by decide) (by decide))
      (fun a' id hext _ hr hinfo ha0 ha1 =>
        .letE hr (by unfold ConIxArena.exprTag; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)]) ha0 ha1
          (hext.liveExtra_mono hliveEx) (by rw [hext.extra0At_eq hliveEx, hx0'])
          (by rw [hext.extra1At_eq hliveEx, hx1'])
          (hty1.mono hext) (hval1.mono hext) (hbody1.mono hext))
      (fun a' id _ _ _ hinfo _ _ hlo hhi =>
        ⟨by rw [hlo, hhi]; exact bVarMaskInv_letE hmt.mask hmv.mask hmb.mask,
         fun hne => by
           unfold ConIxArena.exprBVarBound at hne ⊢
           rw [hinfo, infoBVarBound_packInfo, u32_and_0xffff hbvbLt] at hne ⊢
           have ⟨h12, h3, h12le, h3le⟩ := u32Max_ne_sat hne hbvb1 (satPred16_lt_2_16 (bvb_lt_2_16 a1 body))
           have ⟨h1, h2, h1le, h2le⟩ := u32Max_ne_sat h12 (bvb_lt_2_16 a1 ty) (bvb_lt_2_16 a1 val)
           simp only [Expr.bvarBound, Nat.max_le]
           exact ⟨⟨Nat.le_trans (hmt.bvb h1) (Nat.le_trans h1le h12le),
                   Nat.le_trans (hmv.bvb h2) (Nat.le_trans h2le h12le)⟩,
                  Nat.le_trans (satPred16_sound hmb.bvb h3) h3le⟩,
         fun hfv => by
           unfold ConIxArena.exprHasFVar at hfv; rw [hinfo, infoHasFVar_packInfo] at hfv
           have ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp hfv
           have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
           simp [Expr.hasFvar, hmt.noFVar h1, hmv.noFVar h2, hmb.noFVar h3],
         fun hlp => by
           unfold ConIxArena.exprHasLP at hlp; rw [hinfo, infoHasLP_packInfo] at hlp
           have ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp hlp
           have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
           exact ⟨hmt.noLP h1, hmv.noLP h2, hmb.noLP h3⟩,
         fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩)
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
      (fun a' id hext _ ha0 ha1 _ => by
        rw [ha0, ha1, hext.extra0At_eq hliveEx, hext.extra1At_eq hliveEx, hx0', hx1']
        exact ⟨hext.realExpr_mono hty1.real, hext.liveExtra_mono hliveEx,
               hext.realExpr_mono hval1.real, hext.realExpr_mono hbody1.real⟩)
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    exact ⟨hextA1.trans hstep.1, hstep.2.1, hstep.2.2⟩

theorem mkProj_spec (a : ConIxArena) (structCid fieldIdx sub epoch : UInt32) {Sub : Expr .anon}
    (hi : ArenaInv a) (hsub : ExprDenotes a sub Sub) :
    let (a', id) := a.mkProj structCid fieldIdx sub epoch
    ArenaExt a a' ∧ ArenaInv a' ∧
    (isSentinel32 id = false → ExprDenotes a' id (.proj (a.env.keyOfCid structCid) fieldIdx.toNat Sub)) := by
  unfold ConIxArena.mkProj
  have hax := allocExtra_ext_all a.scratchExprs fieldIdx sub hi.sizesOk
  rcases a with ⟨eb, sl, se⟩
  rcases hal : se.allocExtra fieldIdx sub with ⟨se1, ex⟩
  simp only [hal] at hax ⊢
  obtain ⟨hsz1, hext1, hcnt1, hexOk⟩ := hax
  let a1 : ConIxArena := ⟨eb, sl, se1⟩
  have hextA1 : ArenaExt ⟨eb, sl, se⟩ a1 := ⟨rfl, ScratchLvlExt.refl _, hext1⟩
  have hi1 : ArenaInv a1 := arenaInv_of_same_exprCount hi hextA1 (arenaLvlInv_of_eq hi.lvlInv rfl rfl) hsz1 hcnt1
  cases hsent : isSentinel32 ex with
  | true =>
    simp only [↓reduceIte]
    exact ⟨hextA1, hi1, fun h => Bool.noConfusion (hsent.symm.trans h)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hscrEx, hltEx, hx0, hx1⟩ := hexOk hsent
    have hliveEx : LiveExtraHandle a1 ex := by unfold LiveExtraHandle; simp only [hscrEx, ↓reduceIte]; exact hltEx
    have hx0' : a1.extra0At ex = fieldIdx := by unfold ConIxArena.extra0At; simp only [hscrEx, ↓reduceIte, u32_or_zero]; exact hx0
    have hx1' : a1.extra1At ex = sub := by unfold ConIxArena.extra1At; simp only [hscrEx, ↓reduceIte, u32_or_zero]; exact hx1
    have hsub1 := hsub.mono hextA1
    have hms := hi1.metaOk hsub1
    have hstep := mkScratchExpr2_arenaInv (Enew := .proj (a1.env.keyOfCid structCid) fieldIdx.toNat Sub)
      a1 etagProj structCid ex
      (packInfo etagProj (infoHasFVar (a1.exprInfo sub)) (infoHasLP (a1.exprInfo sub)) true false pwCodeUnknown
        (infoBVarBound (a1.exprInfo sub)))
      (mixHash32 (43 : UInt32) (mixHash32 structCid (mixHash32 fieldIdx (a1.exprHash sub))))
      (a1.exprMaskLo sub) (a1.exprMaskHi sub) epoch hi1
      (packInfo_ne_zero_of_tag etagProj _ _ true false pwCodeUnknown _ (by decide) (by decide))
      (fun a' id hext _ hr hinfo ha0 ha1 => by
        rw [← hext.env_eq_get]
        exact .proj hr (by unfold ConIxArena.exprTag; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)]) ha0 ha1
          (hext.liveExtra_mono hliveEx) (by rw [hext.extra0At_eq hliveEx, hx0'])
          (by rw [hext.extra1At_eq hliveEx, hx1']) (hsub1.mono hext))
      (fun a' id _ _ _ hinfo _ _ hlo hhi =>
        ⟨by rw [hlo, hhi]; exact bVarMaskInv_proj hms.mask,
         fun hne => by
           unfold ConIxArena.exprBVarBound at hne ⊢
           have hbvbS : (infoBVarBound (a1.exprInfo sub)).toNat < 2 ^ 16 := bvb_lt_2_16 a1 sub
           rw [hinfo, infoBVarBound_packInfo, u32_and_0xffff hbvbS] at hne ⊢
           exact hms.bvb hne,
         fun hfv => by
           unfold ConIxArena.exprHasFVar at hfv; rw [hinfo, infoHasFVar_packInfo] at hfv
           exact hms.noFVar hfv,
         fun hlp => by
           unfold ConIxArena.exprHasLP at hlp; rw [hinfo, infoHasLP_packInfo] at hlp
           exact hms.noLP hlp,
         fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩)
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id hext _ _ ha1 _ => by
        rw [ha1, hext.extra1At_eq hliveEx, hx1']
        exact ⟨hext.liveExtra_mono hliveEx, hext.realExpr_mono hsub1.real⟩)
    exact ⟨hextA1.trans hstep.1, hstep.2.1, hstep.2.2⟩

private theorem allocNat_spec (s : ScratchExprSoA) (n : Nat) (hsz : ScratchExprSizesOk s) :
    let (s', ph) := s.allocNat n
    ScratchExprSizesOk s' ∧ ScratchExprExt s s' ∧ s'.exprCount = s.exprCount ∧
    (isSentinel32 ph = false →
      isScratchHandle ph = true ∧ scratchIndex ph < s'.natCount.toNat ∧
      s'.natPool.getD (scratchIndex ph) 0 = n) := by
  rcases s with ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
    ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc⟩
  unfold ScratchExprSoA.allocNat
  cases hle : u32Le ncap nc with
  | true =>
    simp only [↓reduceIte]
    exact ⟨hsz, ScratchExprExt.refl _, trivial, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [ScratchExprSizesOk] at hsz
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hrest⟩ := hsz
    have hlt : nc.toNat < ncap.toNat := by
      by_cases h0 : nc.toNat < ncap.toNat
      · exact h0
      · exfalso; have := (u32Le_eq_true ncap nc).mpr (by omega); rw [this] at hle; exact Bool.noConfusion hle
    have hadd : (nc + (1 : UInt32)).toNat = nc.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hsi : scratchIndex (mkScratchHandle nc.toNat) = nc.toNat :=
      scratchIndex_mkScratchHandle (by omega)
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
             by dsimp only; rw [hadd]; omega, by simp [h17], hrest⟩,
            ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by dsimp only; rw [hadd]; omega,
             Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
             fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
             fun i hii => by
               dsimp only at hii ⊢
               rw [array_getD_eq_getElem! _ i _ (by simp [h17]; omega),
                   array_getD_eq_getElem! _ i _ (by rw [h17]; omega),
                   array_setIfInBounds_getElem! np nc.toNat i _ (by rw [h17]; omega)]
               simp [Nat.ne_of_lt hii],
             fun _ _ => rfl, fun _ _ => rfl⟩,
            trivial, fun _ =>
              ⟨isScratchHandle_mkScratchHandle _, by rw [hsi, hadd]; omega,
               by rw [hsi, array_getD_eq_getElem! _ _ _ (by simp [h17]; omega),
                    array_setIfInBounds_getElem! np nc.toNat nc.toNat _ (by rw [h17]; omega)]; simp⟩⟩

theorem mkNatLit_spec (a : ConIxArena) (n : Nat) (epoch : UInt32) (hi : ArenaInv a) :
    let (a', id) := a.mkNatLit n epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id (.lit (.natVal n))) := by
  unfold ConIxArena.mkNatLit
  cases hsm : Nat.blt n 0x10000000000000000 with
  | true =>
    simp only [↓reduceIte]
    have hlt64 : n < 2 ^ 64 := (nat_blt_eq_true _ _).mp hsm
    have hrecon : (UInt32.ofNat n).toNat + ((UInt32.ofNat (n >>> 32)).toNat <<< 32) = n := by
      rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega : n / 2 ^ 32 < 2 ^ 32), Nat.shiftLeft_eq]
      omega
    have hne0 := packInfo_ne_zero_of_tag etagNatImm false false false false pwCodeUnknown 0 (by decide) (by decide)
    have htagEq := infoTag_packInfo etagNatImm false false false false pwCodeUnknown 0 (by decide)
    refine mkScratchExpr2_arenaInv a etagNatImm (UInt32.ofNat n) (UInt32.ofNat (n >>> 32)) _ _ 0 0 epoch hi hne0
      (fun a' id _ _ hr hinfo ha0 ha1 => by
        rw [← hrecon]
        exact .natImm hr (by unfold ConIxArena.exprTag; rw [hinfo, htagEq]) ha0 ha1)
      (fun a' id _ _ _ hinfo _ _ hlo hhi =>
        ⟨by rw [hlo, hhi]; exact bVarMaskInv_lit _,
         fun _ => Nat.zero_le _,
         fun _ => rfl,
         fun _ => trivial,
         fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩)
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have han := allocNat_spec a.scratchExprs n hi.sizesOk
    rcases a with ⟨eb, sl, se⟩
    rcases hal : se.allocNat n with ⟨se1, ph⟩
    simp only [hal] at han ⊢
    obtain ⟨hsz1, hext1, hcnt1, hnatOk⟩ := han
    let a1 : ConIxArena := ⟨eb, sl, se1⟩
    have hextA1 : ArenaExt ⟨eb, sl, se⟩ a1 := ⟨rfl, ScratchLvlExt.refl _, hext1⟩
    have hi1 : ArenaInv a1 := arenaInv_of_same_exprCount hi hextA1 (arenaLvlInv_of_eq hi.lvlInv rfl rfl) hsz1 hcnt1
    cases hps : isSentinel32 ph with
    | true =>
      simp only [↓reduceIte]
      exact ⟨hextA1, hi1, fun h => Bool.noConfusion (hps.symm.trans h)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hscrPh, hltPh, hvalPh⟩ := hnatOk hps
      have hliveNat : LiveNatHandle a1 ph := by unfold LiveNatHandle; simp only [hscrPh, ↓reduceIte]; exact hltPh
      by_cases hfull : se1.exprCount.toNat < se1.exprCap.toNat
      · let infoB := packInfo etagNatBig false false false false pwCodeUnknown (0 : UInt32)
        let hashB := mixHash32 (41 : UInt32) (UInt32.ofNat n)
        have halN := allocNode_spec se1 infoB ph (0 : UInt32) hashB (0 : UInt32) (0 : UInt32) hsz1 hfull
        rcases hn : se1.allocNode infoB ph (0 : UInt32) hashB (0 : UInt32) (0 : UInt32) with ⟨se2, id⟩
        simp only [hn] at halN
        change ArenaExt ⟨eb, sl, se⟩ ⟨eb, sl, se2⟩ ∧ ArenaInv ⟨eb, sl, se2⟩ ∧
          (isSentinel32 id = false → ExprDenotes ⟨eb, sl, se2⟩ id (.lit (.natVal n)))
        obtain ⟨hid, hcnt2, hsz2, hext2, hinf2, ha02, ha12, hlo2, hhi2⟩ := halN
        let a2 : ConIxArena := ⟨eb, sl, se2⟩
        have hext12 : ArenaExt a1 a2 := ⟨rfl, ScratchLvlExt.refl _, hext2⟩
        have hext02 : ArenaExt ⟨eb, sl, se⟩ a2 := hextA1.trans hext12
        have hscrId : isScratchHandle id = true := hid ▸ isScratchHandle_mkScratchHandle _
        have hsi : scratchIndex id = se1.exprCount.toNat :=
          hid ▸ scratchIndex_mkScratchHandle (by have := hsz1.1; omega)
        have hrId : RealExprHandle a2 id := by
          unfold RealExprHandle; simp only [hscrId, ↓reduceIte, hsi]
          change 2 ≤ se1.exprCount.toNat ∧ se1.exprCount.toNat < se2.exprCount.toNat
          exact ⟨hi1.scrCountGe2, by omega⟩
        have hinfoId : a2.exprInfo id = infoB := by
          unfold ConIxArena.exprInfo; simp only [hscrId, ↓reduceIte, u32_or_zero]; exact hinf2
        have htagId : a2.exprTag id = etagNatBig := by
          unfold ConIxArena.exprTag; rw [hinfoId]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
        have ha0Id : a2.exprArg0 id = ph := by
          unfold ConIxArena.exprArg0; simp only [hscrId, ↓reduceIte, u32_or_zero]; exact ha02
        have hval2 : a2.natPoolAt ph = n := by
          rw [hext12.natPoolAt_eq hliveNat]; unfold ConIxArena.natPoolAt; simp only [hscrPh, ↓reduceIte]; exact hvalPh
        have hden : ExprDenotes a2 id (.lit (.natVal n)) := by
          rw [← hval2]; exact .natBig hrId htagId ha0Id (hext12.liveNat_mono hliveNat)
        have hmeta : ExprMetaOk a2 id (.lit (.natVal n)) :=
          ⟨by unfold ConIxArena.exprMaskLo ConIxArena.exprMaskHi
              simp only [hscrId, ↓reduceIte, u32_or_zero]; rw [hlo2, hhi2]; exact bVarMaskInv_lit _,
           fun _ => Nat.zero_le _,
           fun _ => rfl,
           fun _ => trivial,
           fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hinfoId] at hpf; dsimp only [infoB] at hpf; rw [infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩
        have hi2 := arenaInv_extend_one hi1 hext12 (arenaLvlInv_of_eq hi.lvlInv rfl rfl) hsz2 hid hcnt2 hden hmeta
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun ht => by rw [htagId] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun _ => by rw [ha0Id]; exact hext12.liveNat_mono hliveNat)
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
        exact ⟨hext02, hi2, fun _ => hden⟩
      · have hle : u32Le se1.exprCap se1.exprCount = true := (u32Le_eq_true _ _).mpr (by omega)
        simp only [ScratchExprSoA.allocNode, hle, ↓reduceIte]
        exact ⟨hextA1, hi1, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩

/-! ### Level-List Equivalence & Stack Push Helpers (`constLvlsIsEquiv`, `wmIotaCheckLvls`, `pushConstLvlsLoop`) -/

private theorem constLvlsIsEquivLoop_sound (e1 e2 : ExprId) (len : Nat) :
    ∀ (rem i : Nat) (st : WmState) {us1 us2 : List Level},
      i + rem = len →
      us1.length = len → us2.length = len →
      WmLvlStateInv st →
      (∀ (j : Nat), j < len → LvlDenotes st.arena (st.arena.exprConstLvlAt e1 j) us1[j]!) →
      (∀ (j : Nat), j < len → LvlDenotes st.arena (st.arena.exprConstLvlAt e2 j) us2[j]!) →
      LiveExprHandle st.arena e1 → LiveExprHandle st.arena e2 →
      let (st', ok) := constLvlsIsEquivLoop e1 e2 len rem i st
      ArenaExt st.arena st'.arena ∧
      st'.arena.scratchExprs = st.arena.scratchExprs ∧
      st'.wm = st.wm ∧ st'.curEpoch = st.curEpoch ∧
      st'.taskLimit = st.taskLimit ∧ st'.taskCaps = st.taskCaps ∧
      st'.maxReadLim = st.maxReadLim ∧
      WmLvlStateInv st' ∧
      (ok = true → ∀ j, i ≤ j → j < len → LevelEquiv us1[j]! us2[j]!)
  | 0, i, st, _, _, heq, _, _, hst, _, _, _, _ => by
    unfold constLvlsIsEquivLoop; dsimp only
    exact ⟨ArenaExt.refl _, rfl, rfl, rfl, rfl, rfl, rfl, hst, fun _ j hj1 hj2 => by omega⟩
  | rem + 1, i, st, us1, us2, heq, hl1, hl2, hst, hd1, hd2, he1, he2 => by
    unfold constLvlsIsEquivLoop
    have hnf : Nat.ble len i = false := by
      cases hb : Nat.ble len i with
      | false => rfl | true => have := (nat_ble_eq_true _ _).mp hb; omega
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    have hilt : i < len := by omega
    have hsp := lvlIsEquiv_sound st (st.arena.exprConstLvlAt e1 i) (st.arena.exprConstLvlAt e2 i) 64
      hst (hd1 i hilt) (hd2 i hilt)
    cases hr : lvlIsEquiv st (st.arena.exprConstLvlAt e1 i) (st.arena.exprConstLvlAt e2 i) 64 with
    | mk st1 ok =>
      rw [hr] at hsp; dsimp only at hsp ⊢
      obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, hok1⟩ := hsp
      cases ok with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, fun h => Bool.noConfusion h⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hconstLvlEq : ∀ (e : ExprId), LiveExprHandle st.arena e → ∀ j,
            st1.arena.exprConstLvlAt e j = st.arena.exprConstLvlAt e j := by
          intro e he j; unfold ConIxArena.exprConstLvlAt
          rw [hext1.exprTag_eq he, hext1.exprArg1_eq he]
          unfold ConIxArena.lvlSliceElemAt; rw [hexpr1, hext1.env_eq_get]
        have hih := constLvlsIsEquivLoop_sound e1 e2 len rem (i + 1) st1 (us1 := us1) (us2 := us2)
          (by omega) hl1 hl2 hst1
          (fun j hj => by rw [hconstLvlEq e1 he1 j]; exact (hd1 j hj).mono hext1)
          (fun j hj => by rw [hconstLvlEq e2 he2 j]; exact (hd2 j hj).mono hext1)
          (hext1.liveExpr_mono he1) (hext1.liveExpr_mono he2)
        cases hr2 : constLvlsIsEquivLoop e1 e2 len rem (i + 1) st1 with
        | mk st2 ok2 =>
          rw [hr2] at hih; dsimp only at hih ⊢
          obtain ⟨hext2, hexpr2, hwm2, hep2, htl2, htc2, hmr2, hst2, hok2⟩ := hih
          refine ⟨hext1.trans hext2, hexpr2.trans hexpr1, hwm2.trans hwm1, hep2.trans hep1,
                  htl2.trans htl1, htc2.trans htc1, hmr2.trans hmr1, hst2, fun h2t j hj1 hj2 => ?_⟩
          by_cases hji : j = i
          · subst hji; exact hok1 rfl
          · exact hok2 h2t j (by omega) hj2

private theorem levelEquivList_of_getElem! {us1 us2 : List Level} (hlen : us1.length = us2.length)
    (h : ∀ j < us1.length, LevelEquiv us1[j]! us2[j]!) : LevelEquivList us1 us2 := by
  intro φ
  induction us1 generalizing us2 with
  | nil => cases us2 with | nil => trivial | cons _ _ => simp at hlen
  | cons a as ih =>
    cases us2 with
    | nil => simp at hlen
    | cons b bs =>
      refine ⟨h 0 (by simp) φ, ih (by simp at hlen; omega) (fun j hj => h (j + 1) (by simp; omega))⟩

theorem constLvlsIsEquiv_sound (st : WmState) (e1 e2 : ExprId) {k1 k2 : Key .anon} {us1 us2 : List Level}
    (hst : WmLvlStateInv st)
    (h1 : ExprDenotes st.arena e1 (.const k1 us1)) (h2 : ExprDenotes st.arena e2 (.const k2 us2))
    (hct1 : isConstTag (st.arena.exprTag e1) = true) (hct2 : isConstTag (st.arena.exprTag e2) = true) :
    let (st', ok) := constLvlsIsEquiv st e1 e2
    ArenaExt st.arena st'.arena ∧
    st'.arena.scratchExprs = st.arena.scratchExprs ∧
    st'.wm = st.wm ∧ st'.curEpoch = st.curEpoch ∧
    st'.taskLimit = st.taskLimit ∧ st'.taskCaps = st.taskCaps ∧
    st'.maxReadLim = st.maxReadLim ∧
    WmLvlStateInv st' ∧
    (ok = true → LevelEquivList us1 us2) := by
  obtain ⟨us1', heq1, hl1, hd1⟩ := h1.const_inv hct1
  obtain ⟨us2', heq2, hl2, hd2⟩ := h2.const_inv hct2
  cases heq1; cases heq2
  unfold constLvlsIsEquiv; dsimp only
  cases hneq : Nat.beq (st.arena.exprConstLvlCount e1) (st.arena.exprConstLvlCount e2) with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact ⟨ArenaExt.refl _, trivial, trivial, trivial, trivial, trivial, trivial, hst, fun h => Bool.noConfusion h⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hlenEq : st.arena.exprConstLvlCount e1 = st.arena.exprConstLvlCount e2 := Nat.eq_of_beq_eq_true hneq
    have hsp := constLvlsIsEquivLoop_sound e1 e2 (st.arena.exprConstLvlCount e1)
      (st.arena.exprConstLvlCount e1) 0 st (us1 := us1) (us2 := us2)
      (Nat.zero_add _) hl1 (hl2.trans hlenEq.symm) hst
      (fun j hj => by rw [getElem!_pos us1 j (by omega)]; exact hd1 j (by omega))
      (fun j hj => by rw [getElem!_pos us2 j (by omega)]; exact hd2 j (by omega))
      h1.live h2.live
    cases hr : constLvlsIsEquivLoop e1 e2 (st.arena.exprConstLvlCount e1) (st.arena.exprConstLvlCount e1) 0 st with
    | mk st' ok =>
      rw [hr] at hsp; dsimp only at hsp ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hok⟩ := hsp
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun ht =>
        levelEquivList_of_getElem! (by omega) (fun j hj => hok ht j (Nat.zero_le _) (by omega))⟩

theorem wmIotaCheckLvls_sound (cHead recHead : ExprId) (ctorNumLvls lvlOff : Nat) :
    ∀ (rem i : Nat) (st : WmState) {usC usR : List Level},
      i + rem = ctorNumLvls →
      usC.length = ctorNumLvls → lvlOff + ctorNumLvls ≤ usR.length →
      WmLvlStateInv st →
      (∀ (j : Nat), j < ctorNumLvls → LvlDenotes st.arena (st.arena.exprConstLvlAt cHead j) usC[j]!) →
      (∀ (j : Nat), j < ctorNumLvls → LvlDenotes st.arena (st.arena.exprConstLvlAt recHead (lvlOff + j)) usR[lvlOff + j]!) →
      LiveExprHandle st.arena cHead → LiveExprHandle st.arena recHead →
      let (st', ok) := wmIotaCheckLvls cHead recHead ctorNumLvls lvlOff rem i st
      ArenaExt st.arena st'.arena ∧
      st'.arena.scratchExprs = st.arena.scratchExprs ∧
      st'.wm = st.wm ∧ st'.curEpoch = st.curEpoch ∧
      st'.taskLimit = st.taskLimit ∧ st'.taskCaps = st.taskCaps ∧
      st'.maxReadLim = st.maxReadLim ∧
      WmLvlStateInv st' ∧
      (ok = true → ∀ j, i ≤ j → j < ctorNumLvls → LevelEquiv usC[j]! usR[lvlOff + j]!)
  | 0, i, st, _, _, heq, _, _, hst, _, _, _, _ => by
    unfold wmIotaCheckLvls; dsimp only
    exact ⟨ArenaExt.refl _, rfl, rfl, rfl, rfl, rfl, rfl, hst, fun _ j hj1 hj2 => by omega⟩
  | rem + 1, i, st, usC, usR, heq, hlC, hlR, hst, hdC, hdR, hcH, hrH => by
    unfold wmIotaCheckLvls
    have hnf : Nat.ble ctorNumLvls i = false := by
      cases hb : Nat.ble ctorNumLvls i with
      | false => rfl | true => have := (nat_ble_eq_true _ _).mp hb; omega
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    have hilt : i < ctorNumLvls := by omega
    have hsp := lvlIsEquiv_sound st (st.arena.exprConstLvlAt cHead i)
      (st.arena.exprConstLvlAt recHead (lvlOff + i)) 64 hst (hdC i hilt) (hdR i hilt)
    cases hr : lvlIsEquiv st (st.arena.exprConstLvlAt cHead i) (st.arena.exprConstLvlAt recHead (lvlOff + i)) 64 with
    | mk st1 ok =>
      rw [hr] at hsp; dsimp only at hsp ⊢
      obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, hok1⟩ := hsp
      cases ok with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, fun h => Bool.noConfusion h⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hconstLvlEq : ∀ (e : ExprId), LiveExprHandle st.arena e → ∀ j,
            st1.arena.exprConstLvlAt e j = st.arena.exprConstLvlAt e j := by
          intro e he j; unfold ConIxArena.exprConstLvlAt
          rw [hext1.exprTag_eq he, hext1.exprArg1_eq he]
          unfold ConIxArena.lvlSliceElemAt; rw [hexpr1, hext1.env_eq_get]
        have hih := wmIotaCheckLvls_sound cHead recHead ctorNumLvls lvlOff rem (i + 1) st1
          (usC := usC) (usR := usR) (by omega) hlC hlR hst1
          (fun j hj => by rw [hconstLvlEq cHead hcH j]; exact (hdC j hj).mono hext1)
          (fun j hj => by rw [hconstLvlEq recHead hrH (lvlOff + j)]; exact (hdR j hj).mono hext1)
          (hext1.liveExpr_mono hcH) (hext1.liveExpr_mono hrH)
        cases hr2 : wmIotaCheckLvls cHead recHead ctorNumLvls lvlOff rem (i + 1) st1 with
        | mk st2 ok2 =>
          rw [hr2] at hih; dsimp only at hih ⊢
          obtain ⟨hext2, hexpr2, hwm2, hep2, htl2, htc2, hmr2, hst2, hok2⟩ := hih
          refine ⟨hext1.trans hext2, hexpr2.trans hexpr1, hwm2.trans hwm1, hep2.trans hep1,
                  htl2.trans htl1, htc2.trans htc1, hmr2.trans hmr1, hst2, fun h2t j hj1 hj2 => ?_⟩
          by_cases hji : j = i
          · subst hji; exact hok1 rfl
          · exact hok2 h2t j (by omega) hj2

theorem pushConstLvlsLoop_spec (a : ConIxArena) (constExpr : ExprId) (n : Nat) :
    ∀ (rem i : Nat) (wm : WmArea),
      i + rem = n → wm.WellFormed →
      let (wm', ok) := pushConstLvlsLoop a constExpr n rem i wm
      wm'.WellFormed ∧
      wm'.argStack = wm.argStack ∧ wm'.argSp = wm.argSp ∧ wm'.argCap = wm.argCap ∧
      wm'.envExprs = wm.envExprs ∧ wm'.envSp = wm.envSp ∧ wm'.envCap = wm.envCap ∧
      wm'.projStruct = wm.projStruct ∧ wm'.projField = wm.projField ∧ wm'.projArgMark = wm.projArgMark ∧
      wm'.projSp = wm.projSp ∧ wm'.projCap = wm.projCap ∧ wm'.lvlCap = wm.lvlCap ∧
      wm.lvlSp.toNat ≤ wm'.lvlSp.toNat ∧
      (∀ idx : UInt32, idx.toNat < wm.lvlSp.toNat → wm'.lvlAt idx = wm.lvlAt idx) ∧
      (ok = true →
        wm'.lvlSp.toNat = wm.lvlSp.toNat + rem ∧
        ∀ k < rem, wm'.lvlAt (wm.lvlSp + UInt32.ofNat k) = a.exprConstLvlAt constExpr (i + k))
  | 0, i, wm, _, hwm => by
    unfold pushConstLvlsLoop; dsimp only
    exact ⟨hwm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
           fun _ _ => rfl, fun _ => ⟨by omega, fun _ hk => by omega⟩⟩
  | rem + 1, i, wm, heq, hwm => by
    unfold pushConstLvlsLoop
    have hnf : Nat.ble n i = false := by
      cases hb : Nat.ble n i with
      | false => rfl | true => have := (nat_ble_eq_true _ _).mp hb; omega
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    have hp := WmArea.pushLvl_spec hwm (a.exprConstLvlAt constExpr i)
    cases hr1 : wm.pushLvl (a.exprConstLvlAt constExpr i) with
    | mk wm1 ok1 =>
      rw [hr1] at hp; dsimp only at hp ⊢
      obtain ⟨hwm1, haS1, haSp1, haC1, heS1, heSp1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hlC1, hf1, ht1⟩ := hp
      cases ok1 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        rw [hf1 rfl]
        exact ⟨hwm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
               fun _ _ => rfl, fun h => Bool.noConfusion h⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hlSp1, htop1, hkeep1⟩ := ht1 rfl
        have hih := pushConstLvlsLoop_spec a constExpr n rem (i + 1) wm1 (by omega) hwm1
        cases hr2 : pushConstLvlsLoop a constExpr n rem (i + 1) wm1 with
        | mk wm2 ok2 =>
          rw [hr2] at hih; dsimp only at hih ⊢
          obtain ⟨hwm2, haS2, haSp2, haC2, heS2, heSp2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, hlC2, hle2, hkeep2, hok2⟩ := hih
          refine ⟨hwm2, haS2.trans haS1, haSp2.trans haSp1, haC2.trans haC1,
                  heS2.trans heS1, heSp2.trans heSp1, heC2.trans heC1,
                  hpSt2.trans hpSt1, hpFd2.trans hpFd1, hpMk2.trans hpMk1,
                  hpSp2.trans hpSp1, hpC2.trans hpC1, hlC2.trans hlC1,
                  by omega, fun idx hidx => (hkeep2 idx (by omega)).trans (hkeep1 idx hidx), fun h2t => ?_⟩
          obtain ⟨hlSp2, hget2⟩ := hok2 h2t
          refine ⟨by omega, fun k hk => ?_⟩
          cases k with
          | zero =>
            have hadd0 : wm.lvlSp + UInt32.ofNat 0 = wm.lvlSp := by
              apply u32_eq_of_toNat_eq; rw [UInt32.toNat_add]; simp
            rw [hadd0, hkeep2 wm.lvlSp (by omega), htop1, Nat.add_zero]
          | succ k' =>
            have hcapLt := UInt32.toNat_lt wm2.lvlCap
            have hleCap : wm2.lvlSp.toNat ≤ wm2.lvlCap.toNat := hwm2.2.2.2.2.2.2.2.2.1
            have haddEq : wm.lvlSp + UInt32.ofNat (k' + 1) = wm1.lvlSp + UInt32.ofNat k' := by
              apply u32_eq_of_toNat_eq
              rw [UInt32.toNat_add, UInt32.toNat_add, u32_ofNat_toNat (by omega), u32_ofNat_toNat (by omega),
                  hlSp1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            rw [haddEq, hget2 k' (by omega), show i + 1 + k' = i + (k' + 1) by omega]

/-! ## 6. Capture-Avoiding `zeta` + `annot_zeta`, `exprInstLevels`, `wmInstEnv`/`wmInst1`, `wmAbstract1`, & Spine Helpers -/

/-- Structural capture-avoiding `letE` elimination (`zeta`) on `Expr .anon`. -/
@[expose] def zeta : Expr .anon → Expr .anon
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i (zeta ty)
  | .sort u => .sort u
  | .const n us => .const n us
  | .lit l => .lit l
  | .app f a => .app (zeta f) (zeta a)
  | .lam ty b mb => .lam (zeta ty) (zeta b) mb
  | .forallE ty b mb => .forallE (zeta ty) (zeta b) mb
  | .letE _ v b _ => (zeta b).instantiate1Lift (zeta v) 0
  | .proj sn i e => .proj sn i (zeta e)

private theorem noLetE_liftLooseBVars (amount : Nat) :
    ∀ (e : Expr .anon) (c : Nat), NoLetE e → NoLetE (Expr.liftLooseBVars amount c e)
  | .bvar _, _, _ => by unfold Expr.liftLooseBVars; split <;> trivial
  | .fvar _ _, _, h => h
  | .sort _, _, _ => trivial
  | .const _ _, _, _ => trivial
  | .lit _, _, _ => trivial
  | .app f a, c, ⟨hf, ha⟩ => ⟨noLetE_liftLooseBVars amount f c hf, noLetE_liftLooseBVars amount a c ha⟩
  | .lam t b _, c, ⟨ht, hb⟩ => ⟨noLetE_liftLooseBVars amount t c ht, noLetE_liftLooseBVars amount b (c + 1) hb⟩
  | .forallE t b _, c, ⟨ht, hb⟩ => ⟨noLetE_liftLooseBVars amount t c ht, noLetE_liftLooseBVars amount b (c + 1) hb⟩
  | .letE _ _ _ _, _, h => False.elim h
  | .proj _ _ e, c, he => noLetE_liftLooseBVars amount e c he

private theorem noLetE_instantiate1Lift :
    ∀ (e v : Expr .anon) (d : Nat), NoLetE e → NoLetE v → NoLetE (e.instantiate1Lift v d)
  | .bvar i, v, d, _, hv => by
    unfold Expr.instantiate1Lift
    split
    · exact noLetE_liftLooseBVars d v 0 hv
    · split <;> trivial
  | .fvar _ _, _, _, h, _ => h
  | .sort _, _, _, _, _ => trivial
  | .const _ _, _, _, _, _ => trivial
  | .lit _, _, _, _, _ => trivial
  | .app f a, v, d, ⟨hf, ha⟩, hv =>
    ⟨noLetE_instantiate1Lift f v d hf hv, noLetE_instantiate1Lift a v d ha hv⟩
  | .lam t b _, v, d, ⟨ht, hb⟩, hv =>
    ⟨noLetE_instantiate1Lift t v d ht hv, noLetE_instantiate1Lift b v (d + 1) hb hv⟩
  | .forallE t b _, v, d, ⟨ht, hb⟩, hv =>
    ⟨noLetE_instantiate1Lift t v d ht hv, noLetE_instantiate1Lift b v (d + 1) hb hv⟩
  | .letE _ _ _ _, _, _, h, _ => False.elim h
  | .proj _ _ e, v, d, he, hv => noLetE_instantiate1Lift e v d he hv

theorem noLetE_zeta : ∀ e : Expr .anon, NoLetE (zeta e)
  | .bvar _ | .sort _ | .const _ _ | .lit _ => trivial
  | .fvar _ ty => noLetE_zeta ty
  | .app f a => ⟨noLetE_zeta f, noLetE_zeta a⟩
  | .lam ty b _ => ⟨noLetE_zeta ty, noLetE_zeta b⟩
  | .forallE ty b _ => ⟨noLetE_zeta ty, noLetE_zeta b⟩
  | .letE _ v b _ => noLetE_instantiate1Lift (zeta b) (zeta v) 0 (noLetE_zeta b) (noLetE_zeta v)
  | .proj _ _ e => noLetE_zeta e

theorem zeta_of_noLetE : ∀ {e : Expr .anon}, NoLetE e → zeta e = e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar _ ty, h => congrArg (Expr.fvar _) (zeta_of_noLetE h)
  | .app f a, ⟨hf, ha⟩ => by simp [zeta, zeta_of_noLetE hf, zeta_of_noLetE ha]
  | .lam ty b _, ⟨ht, hb⟩ => by simp [zeta, zeta_of_noLetE ht, zeta_of_noLetE hb]
  | .forallE ty b _, ⟨ht, hb⟩ => by simp [zeta, zeta_of_noLetE ht, zeta_of_noLetE hb]
  | .letE _ _ _ _, h => False.elim h
  | .proj _ _ e, he => congrArg (Expr.proj _ _) (zeta_of_noLetE (e := e) he)

theorem zeta_idemp (e : Expr .anon) : zeta (zeta e) = zeta e :=
  zeta_of_noLetE (noLetE_zeta e)

private theorem bvarBound_liftLooseBVars (amount : Nat) :
    ∀ (e : Expr .anon) (c : Nat),
      (Expr.liftLooseBVars amount c e).bvarBound ≤ max e.bvarBound c + amount
  | .bvar i, c => by
    by_cases h : i ≥ c <;> simp [Expr.liftLooseBVars, Expr.bvarBound, h] <;> omega
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by simp [Expr.liftLooseBVars, Expr.bvarBound]
  | .app f a, c => by
    have hf := bvarBound_liftLooseBVars amount f c
    have ha := bvarBound_liftLooseBVars amount a c
    simp only [Expr.liftLooseBVars, Expr.bvarBound] at hf ha ⊢; omega
  | .lam t b _, c => by
    have ht := bvarBound_liftLooseBVars amount t c
    have hb := bvarBound_liftLooseBVars amount b (c + 1)
    simp only [Expr.liftLooseBVars, Expr.bvarBound] at ht hb ⊢; omega
  | .forallE t b _, c => by
    have ht := bvarBound_liftLooseBVars amount t c
    have hb := bvarBound_liftLooseBVars amount b (c + 1)
    simp only [Expr.liftLooseBVars, Expr.bvarBound] at ht hb ⊢; omega
  | .letE t v b _, c => by
    have ht := bvarBound_liftLooseBVars amount t c
    have hv := bvarBound_liftLooseBVars amount v c
    have hb := bvarBound_liftLooseBVars amount b (c + 1)
    simp only [Expr.liftLooseBVars, Expr.bvarBound] at ht hv hb ⊢; omega
  | .proj _ _ e, c => bvarBound_liftLooseBVars amount e c

private theorem bvarBound_instantiate1Lift :
    ∀ (e v : Expr .anon) (d : Nat),
      (e.instantiate1Lift v d).bvarBound ≤ max (e.bvarBound - 1) (v.bvarBound + d)
  | .bvar i, v, d => by
    rw [Expr.instantiate1Lift]
    by_cases hid : i = d
    · simp only [hid, ↓reduceIte]
      have h := bvarBound_liftLooseBVars d v 0
      simp only [Expr.bvarBound] at h ⊢; omega
    · simp only [hid, ↓reduceIte]
      by_cases hgt : i > d
      · simp only [hgt, ↓reduceIte, Expr.bvarBound]; omega
      · simp only [hgt, ↓reduceIte, Expr.bvarBound]; omega
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => by
    simp [Expr.instantiate1Lift, Expr.bvarBound]
  | .app f a, v, d => by
    have hf := bvarBound_instantiate1Lift f v d
    have ha := bvarBound_instantiate1Lift a v d
    simp only [Expr.instantiate1Lift, Expr.bvarBound] at hf ha ⊢; omega
  | .lam t b _, v, d => by
    have ht := bvarBound_instantiate1Lift t v d
    have hb := bvarBound_instantiate1Lift b v (d + 1)
    simp only [Expr.instantiate1Lift, Expr.bvarBound] at ht hb ⊢; omega
  | .forallE t b _, v, d => by
    have ht := bvarBound_instantiate1Lift t v d
    have hb := bvarBound_instantiate1Lift b v (d + 1)
    simp only [Expr.instantiate1Lift, Expr.bvarBound] at ht hb ⊢; omega
  | .letE t v' b _, v, d => by
    have ht := bvarBound_instantiate1Lift t v d
    have hv := bvarBound_instantiate1Lift v' v d
    have hb := bvarBound_instantiate1Lift b v (d + 1)
    simp only [Expr.instantiate1Lift, Expr.bvarBound] at ht hv hb ⊢; omega
  | .proj _ _ e, v, d => bvarBound_instantiate1Lift e v d

theorem bvarBound_zeta : ∀ e : Expr .anon, (zeta e).bvarBound ≤ e.bvarBound
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => Nat.le_refl _
  | .app f a => by
    have hf := bvarBound_zeta f; have ha := bvarBound_zeta a
    simp only [zeta, Expr.bvarBound]; omega
  | .lam t b _ => by
    have ht := bvarBound_zeta t; have hb := bvarBound_zeta b
    simp only [zeta, Expr.bvarBound]; omega
  | .forallE t b _ => by
    have ht := bvarBound_zeta t; have hb := bvarBound_zeta b
    simp only [zeta, Expr.bvarBound]; omega
  | .letE _ v b _ => by
    have hv := bvarBound_zeta v; have hb := bvarBound_zeta b
    have h := bvarBound_instantiate1Lift (zeta b) (zeta v) 0
    simp only [zeta, Expr.bvarBound]; omega
  | .proj _ _ e => bvarBound_zeta e

theorem looseBVarsBounded_iff_bvarBound_le : ∀ (e : Expr .anon) (k : Nat),
    e.looseBVarsBounded k = true ↔ e.bvarBound ≤ k
  | .bvar i, k => by simp [Expr.looseBVarsBounded, Expr.bvarBound]; omega
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by
    simp [Expr.looseBVarsBounded, Expr.bvarBound]
  | .app f a, k => by
    simp [Expr.looseBVarsBounded, Expr.bvarBound, Nat.max_le, looseBVarsBounded_iff_bvarBound_le f k,
          looseBVarsBounded_iff_bvarBound_le a k]
  | .lam t b _, k => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, Expr.bvarBound, Nat.max_le,
               looseBVarsBounded_iff_bvarBound_le t k, looseBVarsBounded_iff_bvarBound_le b (k + 1)]
    omega
  | .forallE t b _, k => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, Expr.bvarBound, Nat.max_le,
               looseBVarsBounded_iff_bvarBound_le t k, looseBVarsBounded_iff_bvarBound_le b (k + 1)]
    omega
  | .letE t v b _, k => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true, Expr.bvarBound, Nat.max_le,
               looseBVarsBounded_iff_bvarBound_le t k, looseBVarsBounded_iff_bvarBound_le v k,
               looseBVarsBounded_iff_bvarBound_le b (k + 1)]
    omega
  | .proj _ _ e, k => looseBVarsBounded_iff_bvarBound_le e k

theorem looseBVarsBounded_zeta {e : Expr .anon} {k : Nat} (h : e.looseBVarsBounded k = true) :
    (zeta e).looseBVarsBounded k = true :=
  (looseBVarsBounded_iff_bvarBound_le _ k).mpr
    (Nat.le_trans (bvarBound_zeta e) ((looseBVarsBounded_iff_bvarBound_le e k).mp h))

theorem instantiate1Lift_eq_instantiate1 {v : Expr .anon} (hv : v.bvarBound = 0) :
    ∀ (e : Expr .anon) (d : Nat), e.instantiate1Lift v d = e.instantiate1 v d
  | .bvar i, d => by
    unfold Expr.instantiate1Lift Expr.instantiate1
    by_cases hid : i = d
    · simp only [hid, ↓reduceIte]
      exact Expr.liftLooseBVars_of_bvarBound_le v d 0 (by omega)
    · simp only [hid, ↓reduceIte]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, d => by
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1Lift_eq_instantiate1 hv f d, instantiate1Lift_eq_instantiate1 hv a d]
  | .lam t b _, d => by
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1Lift_eq_instantiate1 hv t d, instantiate1Lift_eq_instantiate1 hv b (d + 1)]
  | .forallE t b _, d => by
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1Lift_eq_instantiate1 hv t d, instantiate1Lift_eq_instantiate1 hv b (d + 1)]
  | .letE t v' b _, d => by
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1Lift_eq_instantiate1 hv t d, instantiate1Lift_eq_instantiate1 hv v' d,
          instantiate1Lift_eq_instantiate1 hv b (d + 1)]
  | .proj _ _ e, d => by
    simp [Expr.instantiate1Lift, Expr.instantiate1, instantiate1Lift_eq_instantiate1 hv e d]

private theorem instantiate1_liftLooseBVars_closed {v : Expr .anon} (hv : v.bvarBound = 0) :
    ∀ (e : Expr .anon) (a c k : Nat),
      (Expr.liftLooseBVars a c e).instantiate1 v (k + a) =
        if c ≤ k then Expr.liftLooseBVars a c (e.instantiate1 v k)
        else (Expr.liftLooseBVars a c e).instantiate1 v (k + a)
  | .bvar i, a, c, k => by
    by_cases hck : c ≤ k
    · simp only [hck, ↓reduceIte]
      by_cases hic : i ≥ c
      · by_cases hik : i = k
        · subst hik
          simp only [Expr.liftLooseBVars, Expr.instantiate1, hic, ↓reduceIte]
          exact (Expr.liftLooseBVars_of_bvarBound_le v a c (by omega)).symm
        · have hne : ¬ (i + a = k + a) := by omega
          by_cases hgt : i > k
          · have hgt' : i + a > k + a := by omega
            simp only [Expr.liftLooseBVars, Expr.instantiate1, hic, hik, hne, hgt, hgt', ↓reduceIte,
                       show i - 1 ≥ c by omega, show i + a - 1 = i - 1 + a by omega]
          · have hng' : ¬ (i + a > k + a) := by omega
            simp only [Expr.liftLooseBVars, Expr.instantiate1, hic, hik, hne, hgt, hng', ↓reduceIte]
      · have h1 : ¬ (i = k + a) := by omega
        have h2 : ¬ (i > k + a) := by omega
        have h3 : ¬ (i = k) := by omega
        have h4 : ¬ (i > k) := by omega
        simp only [Expr.liftLooseBVars, Expr.instantiate1, hic, h1, h2, h3, h4, ↓reduceIte]
    · simp only [hck, ↓reduceIte]
  | .fvar _ _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => by
    split <;> rfl
  | .app f x, a, c, k => by
    by_cases hck : c ≤ k
    · have hf := instantiate1_liftLooseBVars_closed hv f a c k
      have hx := instantiate1_liftLooseBVars_closed hv x a c k
      simp only [hck, ↓reduceIte] at hf hx ⊢
      simp [Expr.liftLooseBVars, Expr.instantiate1, hf, hx]
    · simp only [hck, ↓reduceIte]
  | .lam t b _, a, c, k => by
    by_cases hck : c ≤ k
    · have ht := instantiate1_liftLooseBVars_closed hv t a c k
      have hb := instantiate1_liftLooseBVars_closed hv b a (c + 1) (k + 1)
      simp only [hck, show c + 1 ≤ k + 1 by omega, ↓reduceIte] at ht hb ⊢
      simp only [Expr.liftLooseBVars, Expr.instantiate1, ht, show k + a + 1 = k + 1 + a by omega, hb]
    · simp only [hck, ↓reduceIte]
  | .forallE t b _, a, c, k => by
    by_cases hck : c ≤ k
    · have ht := instantiate1_liftLooseBVars_closed hv t a c k
      have hb := instantiate1_liftLooseBVars_closed hv b a (c + 1) (k + 1)
      simp only [hck, show c + 1 ≤ k + 1 by omega, ↓reduceIte] at ht hb ⊢
      simp only [Expr.liftLooseBVars, Expr.instantiate1, ht, show k + a + 1 = k + 1 + a by omega, hb]
    · simp only [hck, ↓reduceIte]
  | .letE t v' b _, a, c, k => by
    by_cases hck : c ≤ k
    · have ht := instantiate1_liftLooseBVars_closed hv t a c k
      have hv' := instantiate1_liftLooseBVars_closed hv v' a c k
      have hb := instantiate1_liftLooseBVars_closed hv b a (c + 1) (k + 1)
      simp only [hck, show c + 1 ≤ k + 1 by omega, ↓reduceIte] at ht hv' hb ⊢
      simp only [Expr.liftLooseBVars, Expr.instantiate1, ht, hv', show k + a + 1 = k + 1 + a by omega, hb]
    · simp only [hck, ↓reduceIte]
  | .proj _ _ e, a, c, k => by
    by_cases hck : c ≤ k
    · have he := instantiate1_liftLooseBVars_closed hv e a c k
      simp only [hck, ↓reduceIte] at he ⊢
      simp [Expr.liftLooseBVars, Expr.instantiate1, he]
    · simp only [hck, ↓reduceIte]

private theorem instantiate1_instantiate1Lift_comm {v : Expr .anon} (hv : v.bvarBound = 0) :
    ∀ (b w : Expr .anon) (d k : Nat), d ≤ k →
      (b.instantiate1Lift w d).instantiate1 v k =
        (b.instantiate1 v (k + 1)).instantiate1Lift (w.instantiate1 v (k - d)) d
  | .bvar i, w, d, k, hdk => by
    by_cases hid : i = d
    · subst hid
      have hne : ¬ (i = k + 1) := by omega
      have hng : ¬ (i > k + 1) := by omega
      simp only [Expr.instantiate1Lift, Expr.instantiate1, hne, hng, ↓reduceIte]
      have h := instantiate1_liftLooseBVars_closed hv w i 0 (k - i)
      simp only [Nat.zero_le, ↓reduceIte, show k - i + i = k by omega] at h
      exact h
    · by_cases hgt : i > d
      · by_cases hik : i = k + 1
        · subst hik
          have heq : k + 1 - 1 = k := by omega
          simp only [Expr.instantiate1Lift, Expr.instantiate1, hid, hgt, heq, ↓reduceIte]
          exact (Expr.instantiate1Lift_of_bvarBound_le v (w.instantiate1 v (k - d)) d (by omega)).symm
        · by_cases hgtk : i > k + 1
          · simp only [Expr.instantiate1Lift, Expr.instantiate1, hid, hgt, hik, hgtk, ↓reduceIte,
              show ¬ (i - 1 = k) by omega, show i - 1 > k by omega,
              show ¬ (i - 1 = d) by omega, show i - 1 > d by omega]
          · simp only [Expr.instantiate1Lift, Expr.instantiate1, hid, hgt, hik, hgtk, ↓reduceIte,
              show ¬ (i - 1 = k) by omega, show ¬ (i - 1 > k) by omega]
      · have hne1 : ¬ (i = k + 1) := by omega
        have hng1 : ¬ (i > k + 1) := by omega
        have hne2 : ¬ (i = k) := by omega
        have hng2 : ¬ (i > k) := by omega
        simp only [Expr.instantiate1Lift, Expr.instantiate1, hid, hgt, hne1, hng1, hne2, hng2, ↓reduceIte]
  | .fvar _ _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f a, w, d, k, hdk => by
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1_instantiate1Lift_comm hv f w d k hdk,
          instantiate1_instantiate1Lift_comm hv a w d k hdk]
  | .lam t b _, w, d, k, hdk => by
    have hb := instantiate1_instantiate1Lift_comm hv b w (d + 1) (k + 1) (by omega)
    rw [show k + 1 - (d + 1) = k - d by omega] at hb
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1_instantiate1Lift_comm hv t w d k hdk, hb]
  | .forallE t b _, w, d, k, hdk => by
    have hb := instantiate1_instantiate1Lift_comm hv b w (d + 1) (k + 1) (by omega)
    rw [show k + 1 - (d + 1) = k - d by omega] at hb
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1_instantiate1Lift_comm hv t w d k hdk, hb]
  | .letE t v' b _, w, d, k, hdk => by
    have hb := instantiate1_instantiate1Lift_comm hv b w (d + 1) (k + 1) (by omega)
    rw [show k + 1 - (d + 1) = k - d by omega] at hb
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1_instantiate1Lift_comm hv t w d k hdk,
          instantiate1_instantiate1Lift_comm hv v' w d k hdk, hb]
  | .proj _ _ e, w, d, k, hdk => by
    simp [Expr.instantiate1Lift, Expr.instantiate1,
          instantiate1_instantiate1Lift_comm hv e w d k hdk]

theorem zeta_instantiate1 {v : Expr .anon} (hv : v.bvarBound = 0) :
    ∀ (e : Expr .anon) (k : Nat),
      zeta (e.instantiate1 v k) = (zeta e).instantiate1 (zeta v) k
  | .bvar i, k => by
    by_cases h1 : i = k
    · simp [Expr.instantiate1, zeta, h1]
    · by_cases h2 : i > k <;> simp [Expr.instantiate1, zeta, h1, h2]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, k => by
    simp [zeta, Expr.instantiate1, zeta_instantiate1 hv f k, zeta_instantiate1 hv a k]
  | .lam t b _, k => by
    simp [zeta, Expr.instantiate1, zeta_instantiate1 hv t k, zeta_instantiate1 hv b (k + 1)]
  | .forallE t b _, k => by
    simp [zeta, Expr.instantiate1, zeta_instantiate1 hv t k, zeta_instantiate1 hv b (k + 1)]
  | .letE _ v' b _, k => by
    have hvz : (zeta v).bvarBound = 0 := Nat.eq_zero_of_le_zero (hv ▸ bvarBound_zeta v)
    simp only [zeta, Expr.instantiate1, zeta_instantiate1 hv v' k, zeta_instantiate1 hv b (k + 1)]
    have hcomm := instantiate1_instantiate1Lift_comm hvz (zeta b) (zeta v') 0 k (Nat.zero_le _)
    simp only [Nat.sub_zero] at hcomm
    exact hcomm.symm
  | .proj _ _ e, k => by
    simp [zeta, Expr.instantiate1, zeta_instantiate1 hv e k]

private theorem abstract1_liftLooseBVars (d : Nat) :
    ∀ (e : Expr .anon) (a c k : Nat), c ≤ k →
      (Expr.liftLooseBVars a c e).abstract1 d (k + a) =
        Expr.liftLooseBVars a c (e.abstract1 d k)
  | .bvar i, a, c, k, _ => by
    by_cases h : i ≥ c <;> simp [Expr.liftLooseBVars, Expr.abstract1, h]
  | .fvar idx ty, a, c, k, hck => by
    by_cases h : idx = d
    · simp only [Expr.liftLooseBVars, Expr.abstract1, h, ↓reduceIte, show k ≥ c by omega]
    · simp only [Expr.liftLooseBVars, Expr.abstract1, h, ↓reduceIte]
  | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f x, a, c, k, hck => by
    simp [Expr.liftLooseBVars, Expr.abstract1,
          abstract1_liftLooseBVars d f a c k hck, abstract1_liftLooseBVars d x a c k hck]
  | .lam t b _, a, c, k, hck => by
    simp only [Expr.liftLooseBVars, Expr.abstract1, abstract1_liftLooseBVars d t a c k hck,
               show k + a + 1 = k + 1 + a by omega, abstract1_liftLooseBVars d b a (c + 1) (k + 1) (by omega)]
  | .forallE t b _, a, c, k, hck => by
    simp only [Expr.liftLooseBVars, Expr.abstract1, abstract1_liftLooseBVars d t a c k hck,
               show k + a + 1 = k + 1 + a by omega, abstract1_liftLooseBVars d b a (c + 1) (k + 1) (by omega)]
  | .letE t v b _, a, c, k, hck => by
    simp only [Expr.liftLooseBVars, Expr.abstract1, abstract1_liftLooseBVars d t a c k hck,
               abstract1_liftLooseBVars d v a c k hck,
               show k + a + 1 = k + 1 + a by omega, abstract1_liftLooseBVars d b a (c + 1) (k + 1) (by omega)]
  | .proj _ _ e, a, c, k, hck => by
    simp [Expr.liftLooseBVars, Expr.abstract1, abstract1_liftLooseBVars d e a c k hck]

private theorem abstract1_instantiate1Lift (x : Nat) :
    ∀ (b w : Expr .anon) (d k : Nat), d ≤ k →
      (b.instantiate1Lift w d).abstract1 x k =
        (b.abstract1 x (k + 1)).instantiate1Lift (w.abstract1 x (k - d)) d
  | .bvar i, w, d, k, hdk => by
    by_cases hid : i = d
    · subst hid
      simp only [Expr.instantiate1Lift, Expr.abstract1, ↓reduceIte]
      have h := abstract1_liftLooseBVars x w i 0 (k - i) (Nat.zero_le _)
      simp only [show k - i + i = k by omega] at h
      exact h
    · by_cases hgt : i > d
      · simp only [Expr.instantiate1Lift, Expr.abstract1, hid, hgt, ↓reduceIte]
      · simp only [Expr.instantiate1Lift, Expr.abstract1, hid, hgt, ↓reduceIte]
  | .fvar idx ty, w, d, k, hdk => by
    by_cases h : idx = x
    · simp only [Expr.instantiate1Lift, Expr.abstract1, h, ↓reduceIte, show ¬ (k + 1 = d) by omega,
                 show k + 1 > d by omega, show k + 1 - 1 = k by omega]
    · simp only [Expr.instantiate1Lift, Expr.abstract1, h, ↓reduceIte]
  | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f a, w, d, k, hdk => by
    simp [Expr.instantiate1Lift, Expr.abstract1,
          abstract1_instantiate1Lift x f w d k hdk, abstract1_instantiate1Lift x a w d k hdk]
  | .lam t b _, w, d, k, hdk => by
    have hb := abstract1_instantiate1Lift x b w (d + 1) (k + 1) (by omega)
    rw [show k + 1 - (d + 1) = k - d by omega] at hb
    simp [Expr.instantiate1Lift, Expr.abstract1, abstract1_instantiate1Lift x t w d k hdk, hb]
  | .forallE t b _, w, d, k, hdk => by
    have hb := abstract1_instantiate1Lift x b w (d + 1) (k + 1) (by omega)
    rw [show k + 1 - (d + 1) = k - d by omega] at hb
    simp [Expr.instantiate1Lift, Expr.abstract1, abstract1_instantiate1Lift x t w d k hdk, hb]
  | .letE t v b _, w, d, k, hdk => by
    have hb := abstract1_instantiate1Lift x b w (d + 1) (k + 1) (by omega)
    rw [show k + 1 - (d + 1) = k - d by omega] at hb
    simp [Expr.instantiate1Lift, Expr.abstract1,
          abstract1_instantiate1Lift x t w d k hdk, abstract1_instantiate1Lift x v w d k hdk, hb]
  | .proj _ _ e, w, d, k, hdk => by
    simp [Expr.instantiate1Lift, Expr.abstract1, abstract1_instantiate1Lift x e w d k hdk]

theorem zeta_abstract1 (d : Nat) :
    ∀ (e : Expr .anon) (k : Nat), zeta (e.abstract1 d k) = (zeta e).abstract1 d k
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar idx ty, k => by
    by_cases h : idx = d <;> simp [Expr.abstract1, zeta, h]
  | .app f a, k => by simp [zeta, Expr.abstract1, zeta_abstract1 d f k, zeta_abstract1 d a k]
  | .lam t b _, k => by simp [zeta, Expr.abstract1, zeta_abstract1 d t k, zeta_abstract1 d b (k + 1)]
  | .forallE t b _, k => by simp [zeta, Expr.abstract1, zeta_abstract1 d t k, zeta_abstract1 d b (k + 1)]
  | .letE _ v b _, k => by
    simp only [zeta, Expr.abstract1, zeta_abstract1 d v k, zeta_abstract1 d b (k + 1)]
    have h := abstract1_instantiate1Lift d (zeta b) (zeta v) 0 k (Nat.zero_le _)
    simp only [Nat.sub_zero] at h; exact h.symm
  | .proj _ _ e, k => by simp [zeta, Expr.abstract1, zeta_abstract1 d e k]

private theorem wscoped_liftLooseBVars (d amount : Nat) :
    ∀ (e : Expr .anon) (c : Nat), Expr.WScoped d e → Expr.WScoped d (Expr.liftLooseBVars amount c e)
  | .bvar i, c, _ => by by_cases h : i ≥ c <;> simp [Expr.liftLooseBVars, Expr.WScoped, h]
  | .fvar _ _, _, h => h
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => by simp [Expr.liftLooseBVars, Expr.WScoped]
  | .app f a, c, h => by
    simp only [Expr.liftLooseBVars, Expr.WScoped] at h ⊢
    exact ⟨wscoped_liftLooseBVars d amount f c h.1, wscoped_liftLooseBVars d amount a c h.2⟩
  | .lam t b _, c, h => by
    simp only [Expr.liftLooseBVars, Expr.WScoped] at h ⊢
    exact ⟨wscoped_liftLooseBVars d amount t c h.1, wscoped_liftLooseBVars d amount b (c + 1) h.2⟩
  | .forallE t b _, c, h => by
    simp only [Expr.liftLooseBVars, Expr.WScoped] at h ⊢
    exact ⟨wscoped_liftLooseBVars d amount t c h.1, wscoped_liftLooseBVars d amount b (c + 1) h.2⟩
  | .letE t v b _, c, h => by
    simp only [Expr.liftLooseBVars, Expr.WScoped] at h ⊢
    exact ⟨wscoped_liftLooseBVars d amount t c h.1, wscoped_liftLooseBVars d amount v c h.2.1,
           wscoped_liftLooseBVars d amount b (c + 1) h.2.2⟩
  | .proj _ _ e, c, he => by
    simp only [Expr.liftLooseBVars, Expr.WScoped] at he ⊢
    exact wscoped_liftLooseBVars d amount e c he

private theorem wscoped_instantiate1Lift (d : Nat) :
    ∀ (e v : Expr .anon) (k : Nat), Expr.WScoped d e → Expr.WScoped d v →
      Expr.WScoped d (e.instantiate1Lift v k)
  | .bvar i, v, k, _, hv => by
    by_cases h1 : i = k
    · simp only [Expr.instantiate1Lift, h1, ↓reduceIte]
      exact wscoped_liftLooseBVars d k v 0 hv
    · by_cases h2 : i > k <;> simp [Expr.instantiate1Lift, Expr.WScoped, h1, h2]
  | .fvar _ _, _, _, h, _ => h
  | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => by
    simp [Expr.instantiate1Lift, Expr.WScoped]
  | .app f a, v, k, h, hv => by
    simp only [Expr.instantiate1Lift, Expr.WScoped] at h ⊢
    exact ⟨wscoped_instantiate1Lift d f v k h.1 hv, wscoped_instantiate1Lift d a v k h.2 hv⟩
  | .lam t b _, v, k, h, hv => by
    simp only [Expr.instantiate1Lift, Expr.WScoped] at h ⊢
    exact ⟨wscoped_instantiate1Lift d t v k h.1 hv, wscoped_instantiate1Lift d b v (k + 1) h.2 hv⟩
  | .forallE t b _, v, k, h, hv => by
    simp only [Expr.instantiate1Lift, Expr.WScoped] at h ⊢
    exact ⟨wscoped_instantiate1Lift d t v k h.1 hv, wscoped_instantiate1Lift d b v (k + 1) h.2 hv⟩
  | .letE t v' b _, v, k, h, hv => by
    simp only [Expr.instantiate1Lift, Expr.WScoped] at h ⊢
    exact ⟨wscoped_instantiate1Lift d t v k h.1 hv, wscoped_instantiate1Lift d v' v k h.2.1 hv,
           wscoped_instantiate1Lift d b v (k + 1) h.2.2 hv⟩
  | .proj _ _ e, v, k, he, hv => by
    simp only [Expr.instantiate1Lift, Expr.WScoped] at he ⊢
    exact wscoped_instantiate1Lift d e v k he hv

theorem wscoped_zeta {d : Nat} : ∀ {e : Expr .anon}, Expr.WScoped d e → Expr.WScoped d (zeta e)
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by simp [zeta, Expr.WScoped]
  | .fvar _ ty, h => by
    simp only [zeta, Expr.WScoped] at h ⊢; exact ⟨h.1, wscoped_zeta (e := ty) h.2⟩
  | .app f a, h => by
    simp only [zeta, Expr.WScoped] at h ⊢; exact ⟨wscoped_zeta (e := f) h.1, wscoped_zeta (e := a) h.2⟩
  | .lam t b _, h => by
    simp only [zeta, Expr.WScoped] at h ⊢; exact ⟨wscoped_zeta (e := t) h.1, wscoped_zeta (e := b) h.2⟩
  | .forallE t b _, h => by
    simp only [zeta, Expr.WScoped] at h ⊢; exact ⟨wscoped_zeta (e := t) h.1, wscoped_zeta (e := b) h.2⟩
  | .letE _ v b _, h => by
    simp only [zeta, Expr.WScoped] at h ⊢
    exact wscoped_instantiate1Lift d _ _ 0 (wscoped_zeta (e := b) h.2.2) (wscoped_zeta (e := v) h.2.1)
  | .proj _ _ e, he => by
    simp only [zeta, Expr.WScoped] at he ⊢; exact wscoped_zeta (e := e) he

private theorem abstract1_instantiate1_fresh {d : Nat} {ty : Expr .anon} :
    ∀ (e : Expr .anon) (k : Nat), Expr.WScoped d e → e.looseBVarsBounded (k + 1) = true →
      (e.instantiate1 (.fvar d ty) k).abstract1 d k = e
  | .bvar i, k, _, hbd => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hbd
    by_cases hik : i = k
    · subst hik; simp [Expr.instantiate1, Expr.abstract1]
    · have hng : ¬ (i > k) := by omega
      simp [Expr.instantiate1, Expr.abstract1, hik, hng]
  | .fvar idx _, k, hws, _ => by
    simp only [Expr.WScoped] at hws
    simp [Expr.instantiate1, Expr.abstract1, show idx ≠ d by omega]
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, k, hws, hbd => by
    simp only [Expr.WScoped, Expr.looseBVarsBounded, Bool.and_eq_true] at hws hbd
    simp [Expr.instantiate1, Expr.abstract1,
          abstract1_instantiate1_fresh f k hws.1 hbd.1, abstract1_instantiate1_fresh a k hws.2 hbd.2]
  | .lam t b _, k, hws, hbd => by
    simp only [Expr.WScoped, Expr.looseBVarsBounded, Bool.and_eq_true] at hws hbd
    simp [Expr.instantiate1, Expr.abstract1,
          abstract1_instantiate1_fresh t k hws.1 hbd.1, abstract1_instantiate1_fresh b (k + 1) hws.2 hbd.2]
  | .forallE t b _, k, hws, hbd => by
    simp only [Expr.WScoped, Expr.looseBVarsBounded, Bool.and_eq_true] at hws hbd
    simp [Expr.instantiate1, Expr.abstract1,
          abstract1_instantiate1_fresh t k hws.1 hbd.1, abstract1_instantiate1_fresh b (k + 1) hws.2 hbd.2]
  | .letE t v b _, k, hws, hbd => by
    simp only [Expr.WScoped, Expr.looseBVarsBounded, Bool.and_eq_true] at hws hbd
    simp [Expr.instantiate1, Expr.abstract1,
          abstract1_instantiate1_fresh t k hws.1 hbd.1.1,
          abstract1_instantiate1_fresh v k hws.2.1 hbd.1.2,
          abstract1_instantiate1_fresh b (k + 1) hws.2.2 hbd.2]
  | .proj _ _ e, k, hws, hbd => by
    simp only [Expr.WScoped, Expr.looseBVarsBounded] at hws hbd
    simp [Expr.instantiate1, Expr.abstract1, abstract1_instantiate1_fresh e k hws hbd]

private def letCount : Expr .anon → Nat
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => 0
  | .app f a => letCount f + letCount a
  | .lam ty b _ | .forallE ty b _ => letCount ty + letCount b
  | .letE ty v b _ => letCount ty + letCount v + letCount b + 1
  | .proj _ _ e => letCount e

private theorem letCount_eq_zero_of_noLetE : ∀ {e : Expr .anon}, NoLetE e → letCount e = 0
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, ⟨hf, ha⟩ => by simp [letCount, letCount_eq_zero_of_noLetE (e := f) hf, letCount_eq_zero_of_noLetE (e := a) ha]
  | .lam t b _, ⟨ht, hb⟩ => by simp [letCount, letCount_eq_zero_of_noLetE (e := t) ht, letCount_eq_zero_of_noLetE (e := b) hb]
  | .forallE t b _, ⟨ht, hb⟩ => by simp [letCount, letCount_eq_zero_of_noLetE (e := t) ht, letCount_eq_zero_of_noLetE (e := b) hb]
  | .letE _ _ _ _, h => False.elim h
  | .proj _ _ e, he => letCount_eq_zero_of_noLetE (e := e) he

private theorem letCount_instantiate1_noLetE {v : Expr .anon} (hv : NoLetE v) :
    ∀ (e : Expr .anon) (k : Nat), letCount (e.instantiate1 v k) = letCount e
  | .bvar i, k => by
    by_cases h1 : i = k
    · simp only [Expr.instantiate1, h1, ↓reduceIte]; exact letCount_eq_zero_of_noLetE hv
    · by_cases h2 : i > k <;> simp [Expr.instantiate1, letCount, h1, h2]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, k => by
    simp [Expr.instantiate1, letCount,
          letCount_instantiate1_noLetE hv f k, letCount_instantiate1_noLetE hv a k]
  | .lam t b _, k => by
    simp [Expr.instantiate1, letCount,
          letCount_instantiate1_noLetE hv t k, letCount_instantiate1_noLetE hv b (k + 1)]
  | .forallE t b _, k => by
    simp [Expr.instantiate1, letCount,
          letCount_instantiate1_noLetE hv t k, letCount_instantiate1_noLetE hv b (k + 1)]
  | .letE t v' b _, k => by
    simp [Expr.instantiate1, letCount,
          letCount_instantiate1_noLetE hv t k, letCount_instantiate1_noLetE hv v' k,
          letCount_instantiate1_noLetE hv b (k + 1)]
  | .proj _ _ e, k => letCount_instantiate1_noLetE hv e k

private theorem wscoped_mono {d d' : Nat} (hle : d ≤ d') :
    ∀ {e : Expr .anon}, Expr.WScoped d e → Expr.WScoped d' e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by simp [Expr.WScoped]
  | .fvar _ ty, h => by
    simp only [Expr.WScoped] at h ⊢; exact ⟨by omega, h.2⟩
  | .app f a, h => by
    simp only [Expr.WScoped] at h ⊢; exact ⟨wscoped_mono hle (e := f) h.1, wscoped_mono hle (e := a) h.2⟩
  | .lam t b _, h => by
    simp only [Expr.WScoped] at h ⊢; exact ⟨wscoped_mono hle (e := t) h.1, wscoped_mono hle (e := b) h.2⟩
  | .forallE t b _, h => by
    simp only [Expr.WScoped] at h ⊢; exact ⟨wscoped_mono hle (e := t) h.1, wscoped_mono hle (e := b) h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.WScoped] at h ⊢
    exact ⟨wscoped_mono hle (e := t) h.1, wscoped_mono hle (e := v) h.2.1, wscoped_mono hle (e := b) h.2.2⟩
  | .proj _ _ e, h => by
    simp only [Expr.WScoped] at h ⊢; exact wscoped_mono hle (e := e) h

private theorem wscoped_instantiate1_gen {d : Nat} {v : Expr .anon} (hv : Expr.WScoped d v) :
    ∀ {e : Expr .anon} (k : Nat), Expr.WScoped d e → Expr.WScoped d (e.instantiate1 v k)
  | .bvar i, k, _ => by
    by_cases h1 : i = k
    · simp only [Expr.instantiate1, h1, ↓reduceIte]; exact hv
    · by_cases h2 : i > k <;> simp [Expr.instantiate1, Expr.WScoped, h1, h2]
  | .fvar _ _, _, h => h
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => by simp [Expr.instantiate1, Expr.WScoped]
  | .app f a, k, h => by
    simp only [Expr.instantiate1, Expr.WScoped] at h ⊢
    exact ⟨wscoped_instantiate1_gen hv k (e := f) h.1, wscoped_instantiate1_gen hv k (e := a) h.2⟩
  | .lam t b _, k, h => by
    simp only [Expr.instantiate1, Expr.WScoped] at h ⊢
    exact ⟨wscoped_instantiate1_gen hv k (e := t) h.1, wscoped_instantiate1_gen hv (k + 1) (e := b) h.2⟩
  | .forallE t b _, k, h => by
    simp only [Expr.instantiate1, Expr.WScoped] at h ⊢
    exact ⟨wscoped_instantiate1_gen hv k (e := t) h.1, wscoped_instantiate1_gen hv (k + 1) (e := b) h.2⟩
  | .letE t v' b _, k, h => by
    simp only [Expr.instantiate1, Expr.WScoped] at h ⊢
    exact ⟨wscoped_instantiate1_gen hv k (e := t) h.1, wscoped_instantiate1_gen hv k (e := v') h.2.1,
           wscoped_instantiate1_gen hv (k + 1) (e := b) h.2.2⟩
  | .proj _ _ e, k, h => by
    simp only [Expr.instantiate1, Expr.WScoped] at h ⊢
    exact wscoped_instantiate1_gen hv k (e := e) h

private theorem looseBVarsBounded_instantiate1_closed {v : Expr .anon} (hv : v.bvarBound = 0) :
    ∀ {e : Expr .anon} (k : Nat), e.looseBVarsBounded (k + 1) = true →
      (e.instantiate1 v k).looseBVarsBounded k = true := by
  intro e k hb
  rw [looseBVarsBounded_iff_bvarBound_le] at hb ⊢
  rw [← instantiate1Lift_eq_instantiate1 hv e k]
  have h := bvarBound_instantiate1Lift e v k
  omega

private def FvarTysNoLetE : Expr .anon → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar _ ty => NoLetE ty
  | .app f a => FvarTysNoLetE f ∧ FvarTysNoLetE a
  | .lam ty b _ | .forallE ty b _ => FvarTysNoLetE ty ∧ FvarTysNoLetE b
  | .letE ty v b _ => FvarTysNoLetE ty ∧ FvarTysNoLetE v ∧ FvarTysNoLetE b
  | .proj _ _ e => FvarTysNoLetE e

private theorem fvarTysNoLetE_of_noLetE : ∀ {e : Expr .anon}, NoLetE e → FvarTysNoLetE e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar _ _, h => h
  | .app f a, ⟨h1, h2⟩ => ⟨fvarTysNoLetE_of_noLetE (e := f) h1, fvarTysNoLetE_of_noLetE (e := a) h2⟩
  | .lam t b _, ⟨h1, h2⟩ => ⟨fvarTysNoLetE_of_noLetE (e := t) h1, fvarTysNoLetE_of_noLetE (e := b) h2⟩
  | .forallE t b _, ⟨h1, h2⟩ => ⟨fvarTysNoLetE_of_noLetE (e := t) h1, fvarTysNoLetE_of_noLetE (e := b) h2⟩
  | .letE _ _ _ _, h => False.elim h
  | .proj _ _ e, h => fvarTysNoLetE_of_noLetE (e := e) h

private theorem fvarTysNoLetE_of_wscoped0 : ∀ {e : Expr .anon}, Expr.WScoped 0 e → FvarTysNoLetE e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar _ _, h => by simp only [Expr.WScoped] at h; exact absurd h.1 (Nat.not_lt_zero _)
  | .app f a, h => by
    simp only [Expr.WScoped] at h
    exact ⟨fvarTysNoLetE_of_wscoped0 (e := f) h.1, fvarTysNoLetE_of_wscoped0 (e := a) h.2⟩
  | .lam t b _, h => by
    simp only [Expr.WScoped] at h
    exact ⟨fvarTysNoLetE_of_wscoped0 (e := t) h.1, fvarTysNoLetE_of_wscoped0 (e := b) h.2⟩
  | .forallE t b _, h => by
    simp only [Expr.WScoped] at h
    exact ⟨fvarTysNoLetE_of_wscoped0 (e := t) h.1, fvarTysNoLetE_of_wscoped0 (e := b) h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.WScoped] at h
    exact ⟨fvarTysNoLetE_of_wscoped0 (e := t) h.1, fvarTysNoLetE_of_wscoped0 (e := v) h.2.1,
           fvarTysNoLetE_of_wscoped0 (e := b) h.2.2⟩
  | .proj _ _ e, h => by simp only [Expr.WScoped] at h; exact fvarTysNoLetE_of_wscoped0 (e := e) h

private theorem fvarTysNoLetE_instantiate1 {v : Expr .anon} (hv : FvarTysNoLetE v) :
    ∀ {e : Expr .anon} (k : Nat), FvarTysNoLetE e → FvarTysNoLetE (e.instantiate1 v k)
  | .bvar i, k, _ => by
    by_cases h1 : i = k
    · simp only [Expr.instantiate1, h1, ↓reduceIte]; exact hv
    · by_cases h2 : i > k <;> simp [Expr.instantiate1, FvarTysNoLetE, h1, h2]
  | .fvar _ _, _, h => h
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => trivial
  | .app f a, k, ⟨h1, h2⟩ => ⟨fvarTysNoLetE_instantiate1 hv k (e := f) h1, fvarTysNoLetE_instantiate1 hv k (e := a) h2⟩
  | .lam t b _, k, ⟨h1, h2⟩ => ⟨fvarTysNoLetE_instantiate1 hv k (e := t) h1, fvarTysNoLetE_instantiate1 hv (k + 1) (e := b) h2⟩
  | .forallE t b _, k, ⟨h1, h2⟩ => ⟨fvarTysNoLetE_instantiate1 hv k (e := t) h1, fvarTysNoLetE_instantiate1 hv (k + 1) (e := b) h2⟩
  | .letE t v' b _, k, ⟨h1, h2, h3⟩ =>
    ⟨fvarTysNoLetE_instantiate1 hv k (e := t) h1, fvarTysNoLetE_instantiate1 hv k (e := v') h2,
     fvarTysNoLetE_instantiate1 hv (k + 1) (e := b) h3⟩
  | .proj _ _ e, k, h => fvarTysNoLetE_instantiate1 hv k (e := e) h

private theorem annot_zeta_aux :
    ∀ (lc sz : Nat) (e : Expr .anon) (d : Nat),
      letCount e ≤ lc → e.sizeB ≤ sz →
      Expr.WScoped d e → FvarTysNoLetE e → e.looseBVarsBounded 0 = true →
      Ix.Kernel.Rules.Annot d e (zeta e) := by
  intro lc
  induction lc with
  | zero =>
    intro sz
    induction sz with
    | zero => intro e _ _ hsz _ _ _; cases e <;> simp [Expr.sizeB] at hsz
    | succ sz ihsz =>
      intro e d hlc hsz hws hfv hbd
      cases e with
      | bvar _ => exact .bvar
      | fvar idx ty =>
        simp only [Expr.WScoped, FvarTysNoLetE] at hws hfv
        rw [zeta, zeta_of_noLetE hfv]
        exact .fvar hws.1
      | sort _ => exact .sort
      | const _ _ => exact .const
      | lit _ => exact .lit
      | app f a =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded, Bool.and_eq_true] at hlc hsz hws hfv hbd
        exact .app (ihsz f d (by omega) (by omega) hws.1 hfv.1 hbd.1)
                   (ihsz a d (by omega) (by omega) hws.2 hfv.2 hbd.2)
      | forallE ty b mb =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded, Bool.and_eq_true] at hlc hsz hws hfv hbd
        have hty := ihsz ty d (by omega) (by omega) hws.1 hfv.1 hbd.1
        have hfvWS : Expr.WScoped (d + 1) (.fvar d (zeta ty)) := by
          simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, wscoped_zeta hws.1⟩
        have hopenLC : letCount (b.instantiate1 (.fvar d (zeta ty)) 0) ≤ 0 := by
          rw [letCount_instantiate1_noLetE (v := .fvar d (zeta ty)) (noLetE_zeta ty)]; omega
        have hopenSZ : (b.instantiate1 (.fvar d (zeta ty)) 0).sizeB ≤ sz := by
          rw [Expr.sizeB_instantiate1 _ rfl]; omega
        have hopenWS : Expr.WScoped (d + 1) (b.instantiate1 (.fvar d (zeta ty)) 0) :=
          wscoped_instantiate1_gen hfvWS 0 (wscoped_mono (Nat.le_succ d) hws.2)
        have hopenFV : FvarTysNoLetE (b.instantiate1 (.fvar d (zeta ty)) 0) :=
          fvarTysNoLetE_instantiate1 (v := .fvar d (zeta ty)) (noLetE_zeta ty) 0 hfv.2
        have hopenBD : (b.instantiate1 (.fvar d (zeta ty)) 0).looseBVarsBounded 0 = true :=
          looseBVarsBounded_instantiate1_closed rfl 0 hbd.2
        have hb := ihsz _ (d + 1) hopenLC hopenSZ hopenWS hopenFV hopenBD
        have hzb : zeta (b.instantiate1 (.fvar d (zeta ty)) 0) = (zeta b).instantiate1 (.fvar d (zeta ty)) 0 := by
          rw [zeta_instantiate1 rfl, zeta, zeta_idemp]
        rw [hzb] at hb
        have habs : ((zeta b).instantiate1 (.fvar d (zeta ty)) 0).abstract1 d 0 = zeta b :=
          abstract1_instantiate1_fresh (zeta b) 0 (wscoped_zeta hws.2) (looseBVarsBounded_zeta hbd.2)
        have hfin := Ix.Kernel.Rules.Annot.forallE (mb := mb) (pw := mb.pw) hty hb
        simpa [zeta, habs] using hfin
      | lam ty b mb =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded, Bool.and_eq_true] at hlc hsz hws hfv hbd
        have hty := ihsz ty d (by omega) (by omega) hws.1 hfv.1 hbd.1
        have hfvWS : Expr.WScoped (d + 1) (.fvar d (zeta ty)) := by
          simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, wscoped_zeta hws.1⟩
        have hopenLC : letCount (b.instantiate1 (.fvar d (zeta ty)) 0) ≤ 0 := by
          rw [letCount_instantiate1_noLetE (v := .fvar d (zeta ty)) (noLetE_zeta ty)]; omega
        have hopenSZ : (b.instantiate1 (.fvar d (zeta ty)) 0).sizeB ≤ sz := by
          rw [Expr.sizeB_instantiate1 _ rfl]; omega
        have hopenWS : Expr.WScoped (d + 1) (b.instantiate1 (.fvar d (zeta ty)) 0) :=
          wscoped_instantiate1_gen hfvWS 0 (wscoped_mono (Nat.le_succ d) hws.2)
        have hopenFV : FvarTysNoLetE (b.instantiate1 (.fvar d (zeta ty)) 0) :=
          fvarTysNoLetE_instantiate1 (v := .fvar d (zeta ty)) (noLetE_zeta ty) 0 hfv.2
        have hopenBD : (b.instantiate1 (.fvar d (zeta ty)) 0).looseBVarsBounded 0 = true :=
          looseBVarsBounded_instantiate1_closed rfl 0 hbd.2
        have hb := ihsz _ (d + 1) hopenLC hopenSZ hopenWS hopenFV hopenBD
        have hzb : zeta (b.instantiate1 (.fvar d (zeta ty)) 0) = (zeta b).instantiate1 (.fvar d (zeta ty)) 0 := by
          rw [zeta_instantiate1 rfl, zeta, zeta_idemp]
        rw [hzb] at hb
        have habs : ((zeta b).instantiate1 (.fvar d (zeta ty)) 0).abstract1 d 0 = zeta b :=
          abstract1_instantiate1_fresh (zeta b) 0 (wscoped_zeta hws.2) (looseBVarsBounded_zeta hbd.2)
        have hfin := Ix.Kernel.Rules.Annot.lam (mb := mb) (pw := mb.pw) hty hb
        simpa [zeta, habs] using hfin
      | letE _ _ _ _ => simp [letCount] at hlc
      | proj _ _ sub =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded] at hlc hsz hws hfv hbd
        exact .proj (ihsz sub d hlc (by omega) hws hfv hbd)
  | succ lc ihlc =>
    intro sz
    induction sz with
    | zero => intro e _ _ hsz _ _ _; cases e <;> simp [Expr.sizeB] at hsz
    | succ sz ihsz =>
      intro e d hlc hsz hws hfv hbd
      cases e with
      | bvar _ => exact .bvar
      | fvar idx ty =>
        simp only [Expr.WScoped, FvarTysNoLetE] at hws hfv
        rw [zeta, zeta_of_noLetE hfv]
        exact .fvar hws.1
      | sort _ => exact .sort
      | const _ _ => exact .const
      | lit _ => exact .lit
      | app f a =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded, Bool.and_eq_true] at hlc hsz hws hfv hbd
        exact .app (ihsz f d (by omega) (by omega) hws.1 hfv.1 hbd.1)
                   (ihsz a d (by omega) (by omega) hws.2 hfv.2 hbd.2)
      | forallE ty b mb =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded, Bool.and_eq_true] at hlc hsz hws hfv hbd
        have hty := ihsz ty d (by omega) (by omega) hws.1 hfv.1 hbd.1
        have hfvWS : Expr.WScoped (d + 1) (.fvar d (zeta ty)) := by
          simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, wscoped_zeta hws.1⟩
        have hopenLC : letCount (b.instantiate1 (.fvar d (zeta ty)) 0) ≤ lc + 1 := by
          rw [letCount_instantiate1_noLetE (v := .fvar d (zeta ty)) (noLetE_zeta ty)]; omega
        have hopenSZ : (b.instantiate1 (.fvar d (zeta ty)) 0).sizeB ≤ sz := by
          rw [Expr.sizeB_instantiate1 _ rfl]; omega
        have hopenWS : Expr.WScoped (d + 1) (b.instantiate1 (.fvar d (zeta ty)) 0) :=
          wscoped_instantiate1_gen hfvWS 0 (wscoped_mono (Nat.le_succ d) hws.2)
        have hopenFV : FvarTysNoLetE (b.instantiate1 (.fvar d (zeta ty)) 0) :=
          fvarTysNoLetE_instantiate1 (v := .fvar d (zeta ty)) (noLetE_zeta ty) 0 hfv.2
        have hopenBD : (b.instantiate1 (.fvar d (zeta ty)) 0).looseBVarsBounded 0 = true :=
          looseBVarsBounded_instantiate1_closed rfl 0 hbd.2
        have hb := ihsz _ (d + 1) hopenLC hopenSZ hopenWS hopenFV hopenBD
        have hzb : zeta (b.instantiate1 (.fvar d (zeta ty)) 0) = (zeta b).instantiate1 (.fvar d (zeta ty)) 0 := by
          rw [zeta_instantiate1 rfl, zeta, zeta_idemp]
        rw [hzb] at hb
        have habs : ((zeta b).instantiate1 (.fvar d (zeta ty)) 0).abstract1 d 0 = zeta b :=
          abstract1_instantiate1_fresh (zeta b) 0 (wscoped_zeta hws.2) (looseBVarsBounded_zeta hbd.2)
        have hfin := Ix.Kernel.Rules.Annot.forallE (mb := mb) (pw := mb.pw) hty hb
        simpa [zeta, habs] using hfin
      | lam ty b mb =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded, Bool.and_eq_true] at hlc hsz hws hfv hbd
        have hty := ihsz ty d (by omega) (by omega) hws.1 hfv.1 hbd.1
        have hfvWS : Expr.WScoped (d + 1) (.fvar d (zeta ty)) := by
          simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, wscoped_zeta hws.1⟩
        have hopenLC : letCount (b.instantiate1 (.fvar d (zeta ty)) 0) ≤ lc + 1 := by
          rw [letCount_instantiate1_noLetE (v := .fvar d (zeta ty)) (noLetE_zeta ty)]; omega
        have hopenSZ : (b.instantiate1 (.fvar d (zeta ty)) 0).sizeB ≤ sz := by
          rw [Expr.sizeB_instantiate1 _ rfl]; omega
        have hopenWS : Expr.WScoped (d + 1) (b.instantiate1 (.fvar d (zeta ty)) 0) :=
          wscoped_instantiate1_gen hfvWS 0 (wscoped_mono (Nat.le_succ d) hws.2)
        have hopenFV : FvarTysNoLetE (b.instantiate1 (.fvar d (zeta ty)) 0) :=
          fvarTysNoLetE_instantiate1 (v := .fvar d (zeta ty)) (noLetE_zeta ty) 0 hfv.2
        have hopenBD : (b.instantiate1 (.fvar d (zeta ty)) 0).looseBVarsBounded 0 = true :=
          looseBVarsBounded_instantiate1_closed rfl 0 hbd.2
        have hb := ihsz _ (d + 1) hopenLC hopenSZ hopenWS hopenFV hopenBD
        have hzb : zeta (b.instantiate1 (.fvar d (zeta ty)) 0) = (zeta b).instantiate1 (.fvar d (zeta ty)) 0 := by
          rw [zeta_instantiate1 rfl, zeta, zeta_idemp]
        rw [hzb] at hb
        have habs : ((zeta b).instantiate1 (.fvar d (zeta ty)) 0).abstract1 d 0 = zeta b :=
          abstract1_instantiate1_fresh (zeta b) 0 (wscoped_zeta hws.2) (looseBVarsBounded_zeta hbd.2)
        have hfin := Ix.Kernel.Rules.Annot.lam (mb := mb) (pw := mb.pw) hty hb
        simpa [zeta, habs] using hfin
      | letE ty v b lm =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded, Bool.and_eq_true] at hlc hsz hws hfv hbd
        have hv := ihsz v d (by omega) (by omega) hws.2.1 hfv.2.1 hbd.1.2
        have hvCl : (zeta v).bvarBound = 0 :=
          Nat.eq_zero_of_le_zero (Nat.le_trans (bvarBound_zeta v) ((looseBVarsBounded_iff_bvarBound_le v 0).mp hbd.1.2))
        have hsubLC : letCount (b.instantiate1 (zeta v) 0) ≤ lc := by
          rw [letCount_instantiate1_noLetE (noLetE_zeta v)]; omega
        have hsubWS : Expr.WScoped d (b.instantiate1 (zeta v) 0) :=
          wscoped_instantiate1_gen (wscoped_zeta hws.2.1) 0 hws.2.2
        have hsubFV : FvarTysNoLetE (b.instantiate1 (zeta v) 0) :=
          fvarTysNoLetE_instantiate1 (fvarTysNoLetE_of_noLetE (noLetE_zeta v)) 0 hfv.2.2
        have hsubBD : (b.instantiate1 (zeta v) 0).looseBVarsBounded 0 = true :=
          looseBVarsBounded_instantiate1_closed hvCl 0 hbd.2
        have hb := ihlc (b.instantiate1 (zeta v) 0).sizeB (b.instantiate1 (zeta v) 0) d
          hsubLC (Nat.le_refl _) hsubWS hsubFV hsubBD
        have hzb : zeta (b.instantiate1 (zeta v) 0) = zeta (.letE ty v b lm) := by
          rw [zeta_instantiate1 hvCl, zeta_idemp, zeta, instantiate1Lift_eq_instantiate1 hvCl]
        rw [hzb] at hb
        exact .letE' hv hb
      | proj _ _ sub =>
        simp only [letCount, Expr.sizeB, Expr.WScoped, FvarTysNoLetE, Expr.looseBVarsBounded] at hlc hsz hws hfv hbd
        exact .proj (ihsz sub d hlc (by omega) hws hfv hbd)

/-- Any closed `fvar`-free expression satisfies `Ix.Kernel.Rules.Annot 0 e (zeta e)`. -/
theorem annot_zeta_closed {e : Expr .anon} (hws : Expr.WScoped 0 e)
    (hbd : e.looseBVarsBounded 0 = true) :
    Ix.Kernel.Rules.Annot 0 e (zeta e) :=
  annot_zeta_aux (letCount e) e.sizeB e 0 (Nat.le_refl _) (Nat.le_refl _)
    hws (fvarTysNoLetE_of_wscoped0 hws) hbd

/-! ### 6.2 `exprInstLevels`, `wmInstEnv`, `wmInst1`, `wmAbstract1`, & Spine Helpers -/

private theorem pwCodeValid_lt_256 {pw : UInt32} (h : pwCodeValid pw = true) : pw.toNat < 256 := by
  unfold pwCodeValid at h
  have h251 : pw.toNat < 251 := (u32Lt_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).2
  omega

private theorem pwCodeValid_of_substFromBuf_valid {a : ConIxArena} {wm : WmArea}
    {lvlBase lvlLen pwCode : UInt32}
    (hv : pwCodeValid (pwCodeSubstFromBuf a wm lvlBase lvlLen pwCode) = true) :
    pwCodeValid pwCode = true := by
  unfold pwCodeSubstFromBuf at hv
  by_cases h1 : (pwCode == pwCodeNever) = true
  · obtain rfl := (beqU32_eq_true _ _).mp h1; decide
  · have h1f := eq_false_of_not_eq_true h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hv
    by_cases h2 : (pwCode == pwCodeAlways) = true
    · obtain rfl := (beqU32_eq_true _ _).mp h2; decide
    · have h2f := eq_false_of_not_eq_true h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hv
      cases h3 : pwCodeValid pwCode with
      | true => rfl
      | false => simp only [h3, Bool.not_false, ↓reduceIte] at hv; exact Bool.noConfusion hv

theorem exprNoLP_inst_levelEquiv {E : Expr .anon} (hnl : NoLetE E) (hno : ExprNoLP E)
    (us : List Level) :
    LevelEquivExpr (E.instantiateLevelParams (List.range us.length) us) E := by
  induction E with
  | bvar _ => exact .bvar
  | lit _ => exact .lit
  | fvar _ ty ih => exact .fvar (ih hnl hno)
  | sort u =>
    refine .sort (fun φ => ?_)
    rw [Level.eval_subst]
    exact hno (Level.substFn φ (List.range us.length) us) φ
  | const n vs =>
    clear hnl
    refine .const (fun φ => ?_)
    induction vs with
    | nil => trivial
    | cons v vs ihv =>
      refine ⟨?_, ihv (fun u hu => hno u (List.mem_cons_of_mem v hu))⟩
      rw [Level.eval_subst]
      exact hno v List.mem_cons_self (Level.substFn φ (List.range us.length) us) φ
  | app f x ihf ihx => exact .app (ihf hnl.1 hno.1) (ihx hnl.2 hno.2)
  | lam ty b mb iht ihb =>
    have hpw : Level.substPW (List.range us.length) us mb.pw = mb.pw := by
      rcases hno.2.2 with h | h <;> rw [h] <;> rfl
    simp only [Expr.instantiateLevelParams, hpw]
    exact .lam (iht hnl.1 hno.1) (ihb hnl.2 hno.2.1)
  | forallE ty b mb iht ihb =>
    have hpw : Level.substPW (List.range us.length) us mb.pw = mb.pw := by
      rcases hno.2.2 with h | h <;> rw [h] <;> rfl
    simp only [Expr.instantiateLevelParams, hpw]
    exact .forallE (iht hnl.1 hno.1) (ihb hnl.2 hno.2.1)
  | letE _ _ _ _ => exact False.elim hnl
  | proj _ _ s ih => exact .proj (ih hnl hno)

private theorem getAppFn_instantiateLevelParams (ks : List LevelParam) (us : List Level) :
    ∀ e : Expr .anon,
      (e.instantiateLevelParams ks us).getAppFn = (e.getAppFn).instantiateLevelParams ks us
  | .app f _ => getAppFn_instantiateLevelParams ks us f
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _
  | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ _ | .proj _ _ _ => rfl

private theorem numArgs_instantiateLevelParams (ks : List LevelParam) (us : List Level) :
    ∀ e : Expr .anon, (e.instantiateLevelParams ks us).numArgs = e.numArgs
  | .app f _ => congrArg (· + 1) (numArgs_instantiateLevelParams ks us f)
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _
  | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ _ | .proj _ _ _ => rfl

private theorem levelEquivExpr_numArgs {e₁ e₂ : Expr .anon} (h : LevelEquivExpr e₁ e₂) :
    e₁.numArgs = e₂.numArgs := by
  induction h with
  | app _ _ ihf _ => exact congrArg (· + 1) ihf
  | _ => rfl

private theorem typeSortPropSpec_inst_levelEquiv {cenv : ConIxEnv} {Dom Dom' : Expr .anon}
    {us : List Level} (ht : TypeSortPropSpec cenv Dom)
    (heq : LevelEquivExpr (Dom.instantiateLevelParams (List.range us.length) us) Dom') :
    TypeSortPropSpec cenv Dom' := by
  rcases ht with ⟨d, b, rfl⟩ | ⟨dcid, dus, hfn, hlt, hfl, hne, hna, hdl⟩
  · simp only [Expr.instantiateLevelParams] at heq
    have hpw : Level.substPW (List.range us.length) us (.ifAllZero []) = .ifAllZero [] := rfl
    rw [hpw] at heq
    cases heq with
    | forallE _ _ => exact Or.inl ⟨_, _, rfl⟩
  · right
    have hfn' := LevelEquivExpr.getAppFn heq
    rw [getAppFn_instantiateLevelParams, hfn] at hfn'
    simp only [Expr.instantiateLevelParams] at hfn'
    cases hfn2 : Dom'.getAppFn with
    | const n' dus' =>
      rw [hfn2] at hfn'
      cases hfn' with
      | const husE =>
        refine ⟨dcid, dus', rfl, hlt, hfl, hne, ?_, ?_⟩
        · rw [← levelEquivExpr_numArgs heq, numArgs_instantiateLevelParams]; exact hna
        · rw [← levelEquivList_length husE, List.length_map]; exact hdl
    | _ => rw [hfn2] at hfn'; cases hfn'

private theorem exprInstLvlsArrLoop_sound (wm : WmArea) (lvlBase lvlLen epoch : UInt32)
    (e : ExprId) (n : Nat) {usInst usE : List Level} :
    ∀ (rem i : Nat) (a : ConIxArena) (acc : Array LevelId) (LsAcc : List Level),
      i + rem = n → usE.length = n → LsAcc.length = acc.size →
      ArenaInv a → WmLvlSliceDenotes a wm lvlBase lvlLen usInst →
      LiveExprHandle a e →
      (∀ (j : Nat), j < n → LvlDenotes a (a.exprConstLvlAt e j) usE[j]!) →
      (∀ (j : Nat) (hj : j < LsAcc.length), LvlDenotes a (acc.getD j 0) LsAcc[j]) →
      let (a', arr', ok) := exprInstLvlsArrLoop wm lvlBase lvlLen epoch e n rem i a acc
      ArenaExt a a' ∧ a'.scratchExprs = a.scratchExprs ∧ ArenaInv a' ∧
      (ok = true →
        ∃ LsRem : List Level,
          (LsAcc ++ LsRem).length = arr'.size ∧
          LsRem.length = rem ∧
          (∀ (j : Nat) (hj : j < (LsAcc ++ LsRem).length), LvlDenotes a' (arr'.getD j 0) (LsAcc ++ LsRem)[j]) ∧
          ∀ (k : Nat) (hk : k < LsRem.length),
            LevelEquiv LsRem[k] (Level.subst (List.range usInst.length) usInst usE[i + k]!))
  | 0, i, a, acc, LsAcc, _, _, haccLen, hi, _, _, _, haccDen => by
    unfold exprInstLvlsArrLoop; dsimp only
    refine ⟨ArenaExt.refl _, rfl, hi, fun _ => ⟨[], by simpa using haccLen, rfl, ?_, fun _ hk => by simp at hk⟩⟩
    intro j hj; simpa using haccDen j (by simpa using hj)
  | rem + 1, i, a, acc, LsAcc, heq, husE, haccLen, hi, husI, heLive, heDen, haccDen => by
    unfold exprInstLvlsArrLoop
    have hnf : Nat.ble n i = false := by
      cases hb : Nat.ble n i with
      | false => rfl | true => have := (nat_ble_eq_true _ _).mp hb; omega
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    have hilt : i < n := by omega
    have hex1 := lvlInstFromBufGo_ext wm lvlBase lvlLen epoch 64 a (a.exprConstLvlAt e i) hi.lvlInv husI (heDen i hilt)
    have hsp1 := lvlInstFromBufGo_sound wm lvlBase lvlLen epoch 64 a (a.exprConstLvlAt e i) hi.lvlInv husI (heDen i hilt)
    rcases hr1 : lvlInstFromBufGo wm lvlBase lvlLen epoch 64 a (a.exprConstLvlAt e i) with ⟨a1, u'⟩
    rw [hr1] at hex1 hsp1; dsimp only at hex1 hsp1 ⊢
    obtain ⟨hext1, hexpr1, hlvl1⟩ := hex1
    have hi1 : ArenaInv a1 := arenaInv_of_same_exprCount hi hext1 hlvl1
      (by rw [hexpr1]; exact hi.sizesOk) (by rw [hexpr1])
    cases hs : isSentinel32 u' with
    | true =>
      simp only [↓reduceIte]
      exact ⟨hext1, hexpr1, hi1, fun h => Bool.noConfusion h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨_, _, _, Lu', hu'D, hu'Eq⟩ := hsp1 hs
      have hconstLvlEq : ∀ j, a1.exprConstLvlAt e j = a.exprConstLvlAt e j := by
        intro j; unfold ConIxArena.exprConstLvlAt
        rw [hext1.exprTag_eq heLive, hext1.exprArg1_eq heLive]
        unfold ConIxArena.lvlSliceElemAt; rw [hexpr1, hext1.env_eq_get]
      have husI1 : WmLvlSliceDenotes a1 wm lvlBase lvlLen usInst :=
        ⟨husI.1, husI.2.1, fun j hjj => (husI.2.2 j hjj).mono hext1⟩
      have haccDen1 : ∀ (j : Nat) (hj : j < (LsAcc ++ [Lu']).length),
          LvlDenotes a1 ((acc.push u').getD j 0) (LsAcc ++ [Lu'])[j] := by
        intro j hj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hlt : j < LsAcc.length
        · have hget : (acc.push u').getD j 0 = acc.getD j 0 := by
            rw [array_getD_eq_getElem! _ j 0 (by rw [Array.size_push]; omega),
                array_getD_eq_getElem! _ j 0 (by omega),
                getElem!_pos (acc.push u') j (by rw [Array.size_push]; omega),
                getElem!_pos acc j (by omega), Array.getElem_push_lt (by omega)]
          rw [hget, List.getElem_append_left hlt]
          exact (haccDen j hlt).mono hext1
        · have hjeq : j = LsAcc.length := by omega
          subst hjeq
          have hget : (acc.push u').getD acc.size 0 = u' := by
            rw [array_getD_eq_getElem! _ _ 0 (by rw [Array.size_push]; omega),
                getElem!_pos (acc.push u') _ (by rw [Array.size_push]; omega),
                Array.getElem_push_eq]
          have helem : (LsAcc ++ [Lu'])[LsAcc.length]'(by simp) = Lu' := by simp
          rw [helem, haccLen, hget]; exact hu'D
      have hih := exprInstLvlsArrLoop_sound wm lvlBase lvlLen epoch e n (usInst := usInst) (usE := usE)
        rem (i + 1) a1 (acc.push u') (LsAcc ++ [Lu']) (by omega) husE
        (by simp [Array.size_push, haccLen]) hi1 husI1 (hext1.liveExpr_mono heLive)
        (fun j hj => by rw [hconstLvlEq j]; exact (heDen j hj).mono hext1) haccDen1
      rcases hr2 : exprInstLvlsArrLoop wm lvlBase lvlLen epoch e n rem (i + 1) a1 (acc.push u') with ⟨a2, arr2, ok2⟩
      rw [hr2] at hih; dsimp only at hih ⊢
      obtain ⟨hext2, hexpr2, hi2, hok2⟩ := hih
      refine ⟨hext1.trans hext2, hexpr2.trans hexpr1, hi2, fun h2t => ?_⟩
      obtain ⟨LsRem, hlen2, hrem2, hden2, heqv2⟩ := hok2 h2t
      refine ⟨Lu' :: LsRem, ?_, ?_, ?_, ?_⟩
      · simpa [List.append_assoc] using hlen2
      · simp [hrem2]
      · intro j hj
        simpa [List.append_assoc] using hden2 j (by simpa [List.append_assoc] using hj)
      · intro k hk
        cases k with
        | zero => simpa using hu'Eq
        | succ k' =>
          have hk' : k' < LsRem.length := by simp at hk; omega
          have := heqv2 k' hk'
          rwa [show i + 1 + k' = i + (k' + 1) by omega] at this

theorem exprInstLevels_sound (wm : WmArea) (lvlBase lvlLen epoch : UInt32) {us : List Level} :
    ∀ (fuel : Nat) (a : ConIxArena) (e : ExprId) {E : Expr .anon},
      ArenaInv a → WmLvlSliceDenotes a wm lvlBase lvlLen us →
      ExprDenotes a e E → NoLetE E →
      let (a', r) := exprInstLevels wm lvlBase lvlLen epoch fuel a e
      ArenaExt a a' ∧ ArenaInv a' ∧
      (isSentinel32 r = false →
        ∃ E', ExprDenotes a' r E' ∧
          LevelEquivExpr (E.instantiateLevelParams (List.range us.length) us) E')
  | 0, a, _, _, hi, _, _, _ => by
    unfold exprInstLevels; dsimp only
    exact ⟨ArenaExt.refl _, hi, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
  | fuel + 1, a, e, E, hi, hus, he, hnl => by
    unfold exprInstLevels
    cases hskip : (lvlLen == (0 : UInt32) || !a.exprHasLP e) with
    | true =>
      simp only [↓reduceIte]
      refine ⟨ArenaExt.refl _, hi, fun _ => ⟨E, he, ?_⟩⟩
      rcases (Bool.or_eq_true _ _).mp hskip with hl0 | hnlp
      · have hlen0 : us.length = 0 := by
          rw [hus.1]; exact congrArg UInt32.toNat ((beqU32_eq_true _ _).mp hl0)
        have husNil : us = [] := List.eq_nil_of_length_eq_zero hlen0
        subst husNil
        have hsub0 : ∀ u : Level, Level.subst [] [] u = u := by
          intro u; induction u with
          | zero => rfl
          | succ _ ih => simp [Level.subst, ih]
          | max _ _ ih1 ih2 => simp [Level.subst, ih1, ih2]
          | imax _ _ ih1 ih2 => simp [Level.subst, ih1, ih2]
          | param _ => rfl
        have hmap0 : ∀ ls : List Level, ls.map (Level.subst [] []) = ls := by
          intro ls; induction ls with
          | nil => rfl
          | cons l ls ih => simp [hsub0 l, ih]
        have hid : ∀ e' : Expr .anon, NoLetE e' → e'.instantiateLevelParams [] [] = e' := by
          intro e'; induction e' with
          | bvar _ | lit _ => intro _; rfl
          | fvar _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
          | sort u => intro _; simp [Expr.instantiateLevelParams, hsub0 u]
          | const n ls => intro _; simp [Expr.instantiateLevelParams, hmap0 ls]
          | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; simp [Expr.instantiateLevelParams, ih1 h1, ih2 h2]
          | lam _ _ mb ih1 ih2 =>
            intro ⟨h1, h2⟩
            have hpw : Level.substPW [] [] mb.pw = mb.pw := by
              rw [PropWhen.eq_iff_holds]; intro φ; rw [Level.holds_substPW]; rfl
            simp [Expr.instantiateLevelParams, ih1 h1, ih2 h2, hpw]
          | forallE _ _ mb ih1 ih2 =>
            intro ⟨h1, h2⟩
            have hpw : Level.substPW [] [] mb.pw = mb.pw := by
              rw [PropWhen.eq_iff_holds]; intro φ; rw [Level.holds_substPW]; rfl
            simp [Expr.instantiateLevelParams, ih1 h1, ih2 h2, hpw]
          | letE _ _ _ _ => intro h; exact False.elim h
          | proj _ _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
        simp only [List.length_nil, List.range_zero, hid E hnl]
        exact noLetE_levelEquiv_refl hnl
      · have hlpF : a.exprHasLP e = false := by cases h : a.exprHasLP e with | false => rfl | true => rw [h] at hnlp; exact Bool.noConfusion hnlp
        exact exprNoLP_inst_levelEquiv hnl ((hi.metaOk he).noLP hlpF) us
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases he with
      | bvar hr ht ha0 =>
        rw [ht]
        simp only [show (etagBVar == etagSort) = false by decide,
          show (etagBVar == etagConst1) = false by decide,
          show (etagBVar == etagConst) = false by decide,
          show (etagBVar == etagFVar) = false by decide,
          show (etagBVar == etagApp) = false by decide,
          show (etagBVar == etagLam) = false by decide,
          show (etagBVar == etagForallE) = false by decide,
          show (etagBVar == etagLetE) = false by decide,
          show (etagBVar == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, fun _ => ⟨_, .bvar hr ht ha0, .bvar⟩⟩
      | const0 hr ht ha0 =>
        rw [ht]
        simp only [show (etagConst0 == etagSort) = false by decide,
          show (etagConst0 == etagConst1) = false by decide,
          show (etagConst0 == etagConst) = false by decide,
          show (etagConst0 == etagFVar) = false by decide,
          show (etagConst0 == etagApp) = false by decide,
          show (etagConst0 == etagLam) = false by decide,
          show (etagConst0 == etagForallE) = false by decide,
          show (etagConst0 == etagLetE) = false by decide,
          show (etagConst0 == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, fun _ => ⟨_, .const0 hr ht ha0, .const (levelEquivList_refl [])⟩⟩
      | natImm hr ht ha0 ha1 =>
        rw [ht]
        simp only [show (etagNatImm == etagSort) = false by decide,
          show (etagNatImm == etagConst1) = false by decide,
          show (etagNatImm == etagConst) = false by decide,
          show (etagNatImm == etagFVar) = false by decide,
          show (etagNatImm == etagApp) = false by decide,
          show (etagNatImm == etagLam) = false by decide,
          show (etagNatImm == etagForallE) = false by decide,
          show (etagNatImm == etagLetE) = false by decide,
          show (etagNatImm == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, fun _ => ⟨_, .natImm hr ht ha0 ha1, .lit⟩⟩
      | natBig hr ht ha0 hnat =>
        rw [ht]
        simp only [show (etagNatBig == etagSort) = false by decide,
          show (etagNatBig == etagConst1) = false by decide,
          show (etagNatBig == etagConst) = false by decide,
          show (etagNatBig == etagFVar) = false by decide,
          show (etagNatBig == etagApp) = false by decide,
          show (etagNatBig == etagLam) = false by decide,
          show (etagNatBig == etagForallE) = false by decide,
          show (etagNatBig == etagLetE) = false by decide,
          show (etagNatBig == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, fun _ => ⟨_, .natBig hr ht ha0 hnat, .lit⟩⟩
      | strLit hr ht ha0 ha1 hstr =>
        rw [ht]
        simp only [show (etagStrLit == etagSort) = false by decide,
          show (etagStrLit == etagConst1) = false by decide,
          show (etagStrLit == etagConst) = false by decide,
          show (etagStrLit == etagFVar) = false by decide,
          show (etagStrLit == etagApp) = false by decide,
          show (etagStrLit == etagLam) = false by decide,
          show (etagStrLit == etagForallE) = false by decide,
          show (etagStrLit == etagLetE) = false by decide,
          show (etagStrLit == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, fun _ => ⟨_, .strLit hr ht ha0 ha1 hstr, .lit⟩⟩
      | letE _ _ _ _ _ _ _ _ _ _ => exact False.elim hnl
      | @sort _ u L _ ht ha0 hu =>
        rw [ht, ha0]
        simp only [show (etagSort == etagSort) = true by decide, ↓reduceIte]
        have hex1 := lvlInstFromBufGo_ext wm lvlBase lvlLen epoch 64 a u hi.lvlInv hus hu
        have hsp1 := lvlInstFromBufGo_sound wm lvlBase lvlLen epoch 64 a u hi.lvlInv hus hu
        rcases hr1 : lvlInstFromBufGo wm lvlBase lvlLen epoch 64 a u with ⟨ar1, u'⟩
        rw [hr1] at hex1 hsp1; dsimp only at hex1 hsp1 ⊢
        obtain ⟨hext1, hexpr1, hlvl1⟩ := hex1
        have hi1 := arenaInv_of_same_exprCount hi hext1 hlvl1 (by rw [hexpr1]; exact hi.sizesOk) (by rw [hexpr1])
        cases hs1 : isSentinel32 u' with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨_, _, _, L', hu'D, hu'Eq⟩ := hsp1 hs1
          have hms := mkSort_spec ar1 u' epoch hi1 hu'D
          rcases hr2 : ar1.mkSort u' epoch with ⟨ar2, id⟩
          rw [hr2] at hms; dsimp only at hms ⊢
          exact ⟨hext1.trans hms.1, hms.2.1, fun hns =>
            ⟨.sort L', hms.2.2 hns, .sort (fun φ => (hu'Eq φ).symm)⟩⟩
      | @const1 _ cid u L _ ht ha0 ha1 hu =>
        rw [ht, ha0, ha1]
        simp only [show (etagConst1 == etagSort) = false by decide,
          show (etagConst1 == etagConst1) = true by decide, Bool.false_eq_true, ↓reduceIte]
        have hex1 := lvlInstFromBufGo_ext wm lvlBase lvlLen epoch 64 a u hi.lvlInv hus hu
        have hsp1 := lvlInstFromBufGo_sound wm lvlBase lvlLen epoch 64 a u hi.lvlInv hus hu
        rcases hr1 : lvlInstFromBufGo wm lvlBase lvlLen epoch 64 a u with ⟨ar1, u'⟩
        rw [hr1] at hex1 hsp1; dsimp only at hex1 hsp1 ⊢
        obtain ⟨hext1, hexpr1, hlvl1⟩ := hex1
        have hi1 := arenaInv_of_same_exprCount hi hext1 hlvl1 (by rw [hexpr1]; exact hi.sizesOk) (by rw [hexpr1])
        cases hs1 : isSentinel32 u' with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨_, _, _, L', hu'D, hu'Eq⟩ := hsp1 hs1
          have hmc := mkConst1_spec ar1 cid u' epoch hi1 hu'D
          rcases hr2 : ar1.mkConst1 cid u' epoch with ⟨ar2, id⟩
          rw [hr2] at hmc; dsimp only at hmc ⊢
          refine ⟨hext1.trans hmc.1, hmc.2.1, fun hns => ?_⟩
          refine ⟨.const (a.env.keyOfCid cid) [L'], ?_, .const (fun φ => ⟨(hu'Eq φ).symm, trivial⟩)⟩
          rw [← hext1.env_eq_get]; exact hmc.2.2 hns
      | @const _ cid p usE hr ht ha0 ha1 hsl hlen husE =>
        rw [ht, ha0]
        simp only [show (etagConst == etagSort) = false by decide,
          show (etagConst == etagConst1) = false by decide,
          show (etagConst == etagConst) = true by decide, Bool.false_eq_true, ↓reduceIte]
        have heC : ExprDenotes a e (.const (a.env.keyOfCid cid) usE) :=
          .const hr ht ha0 ha1 hsl hlen husE
        have hct : isConstTag (a.exprTag e) = true := by rw [ht]; decide
        obtain ⟨usE', heqU, hcnt, hdenU⟩ := heC.const_inv hct
        rw [ha0] at heqU
        have husEq : usE = usE' := (Expr.const.inj heqU).2
        subst husEq
        have hloop := exprInstLvlsArrLoop_sound wm lvlBase lvlLen epoch e (a.exprConstLvlCount e)
          (usInst := us) (usE := usE) (a.exprConstLvlCount e) 0 a (emptyU32 (a.exprConstLvlCount e)) []
          (Nat.zero_add _) hcnt (by simp [emptyU32]) hi hus hr.toLive
          (fun j hj => by rw [getElem!_pos usE j (by omega)]; exact hdenU j (by omega))
          (fun _ hj => by simp at hj)
        rcases hr1 : exprInstLvlsArrLoop wm lvlBase lvlLen epoch e (a.exprConstLvlCount e)
            (a.exprConstLvlCount e) 0 a (emptyU32 (a.exprConstLvlCount e)) with ⟨ar1, us', ok⟩
        rw [hr1] at hloop; dsimp only at hloop ⊢
        obtain ⟨hext1, _, hi1, hok1⟩ := hloop
        cases ok with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨hext1, hi1, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨Ls', hlen', hrem', hden', heqv'⟩ := hok1 rfl
          simp only [List.nil_append] at hlen' hden'
          have hmc := mkConst_spec ar1 cid us' epoch hi1 hlen' hden'
          rcases hr2 : ar1.mkConst cid us' epoch with ⟨ar2, id⟩
          rw [hr2] at hmc; dsimp only at hmc ⊢
          refine ⟨hext1.trans hmc.1, hmc.2.1, fun hns => ?_⟩
          refine ⟨.const (a.env.keyOfCid cid) Ls', ?_, .const ?_⟩
          · rw [← hext1.env_eq_get]; exact hmc.2.2 hns
          · apply levelEquivList_of_getElem! (by simp [hcnt, hrem'])
            intro j hj
            have hj' : j < usE.length := by simpa using hj
            have h1 := heqv' j (by omega)
            rw [Nat.zero_add] at h1
            rw [getElem!_pos Ls' j (by omega),
                getElem!_pos (usE.map _) j (by simpa using hj'), List.getElem_map]
            rw [getElem!_pos usE j hj'] at h1
            exact fun φ => (h1 φ).symm
      | @fvar _ fid ty Ty hr ht ha0 ha1 hty =>
        have heF : ExprDenotes a e (.fvar fid.toNat Ty) := .fvar hr ht ha0 ha1 hty
        rw [ht, ha0, ha1]
        simp only [show (etagFVar == etagSort) = false by decide,
          show (etagFVar == etagConst1) = false by decide,
          show (etagFVar == etagConst) = false by decide,
          show (etagFVar == etagFVar) = true by decide, Bool.false_eq_true, ↓reduceIte]
        have hih := exprInstLevels_sound wm lvlBase lvlLen epoch fuel a ty hi hus hty hnl
        rcases hr1 : exprInstLevels wm lvlBase lvlLen epoch fuel a ty with ⟨ar1, ty'⟩
        rw [hr1] at hih; dsimp only at hih ⊢
        obtain ⟨hext1, hi1, hok1⟩ := hih
        cases hs1 : isSentinel32 ty' with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨Ty', hty'D, hty'Eq⟩ := hok1 hs1
          have hprf : a.exprIsProofFast e = true → TypeSortPropSpec ar1.env Ty' := by
            intro hp
            have hspec := (hi.metaOk heF).proofFast hp
            rcases hspec with h0 | ⟨_, _, h0, _⟩ | ⟨_, _, h0, hts⟩
            · simp [Expr.getAppFn] at h0
            · simp [Expr.getAppFn] at h0
            · simp only [Expr.getAppFn, Expr.fvar.injEq] at h0
              rw [← h0.2] at hts
              rw [hext1.env_eq_get]
              exact typeSortPropSpec_inst_levelEquiv hts hty'Eq
          have hmf := mkFVar_spec ar1 fid ty' epoch (a.exprIsProofFast e) hi1 hty'D hprf
          rcases hr2 : ar1.mkFVar fid ty' epoch (a.exprIsProofFast e) with ⟨ar2, id⟩
          rw [hr2] at hmf; dsimp only at hmf ⊢
          exact ⟨hext1.trans hmf.1, hmf.2.1, fun hns => ⟨.fvar fid.toNat Ty', hmf.2.2 hns, .fvar hty'Eq⟩⟩
      | @app _ f x F X _ ht ha0 ha1 hf hx =>
        rw [ht, ha0, ha1]
        simp only [show (etagApp == etagSort) = false by decide,
          show (etagApp == etagConst1) = false by decide,
          show (etagApp == etagConst) = false by decide,
          show (etagApp == etagFVar) = false by decide,
          show (etagApp == etagApp) = true by decide, Bool.false_eq_true, ↓reduceIte]
        have hih1 := exprInstLevels_sound wm lvlBase lvlLen epoch fuel a f hi hus hf hnl.1
        rcases hr1 : exprInstLevels wm lvlBase lvlLen epoch fuel a f with ⟨ar1, f'⟩
        rw [hr1] at hih1; dsimp only at hih1 ⊢
        obtain ⟨hext1, hi1, hok1⟩ := hih1
        cases hs1 : isSentinel32 f' with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨F', hf'D, hf'Eq⟩ := hok1 hs1
          have hus1 : WmLvlSliceDenotes ar1 wm lvlBase lvlLen us :=
            ⟨hus.1, hus.2.1, fun j hjj => (hus.2.2 j hjj).mono hext1⟩
          have hih2 := exprInstLevels_sound wm lvlBase lvlLen epoch fuel ar1 x hi1 hus1 (hx.mono hext1) hnl.2
          rcases hr2 : exprInstLevels wm lvlBase lvlLen epoch fuel ar1 x with ⟨ar2, x'⟩
          rw [hr2] at hih2; dsimp only at hih2 ⊢
          obtain ⟨hext2, hi2, hok2⟩ := hih2
          cases hs2 : isSentinel32 x' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext1.trans hext2, hi2, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨X', hx'D, hx'Eq⟩ := hok2 hs2
            have hma := mkApp_spec ar2 f' x' epoch hi2 (hf'D.mono hext2) hx'D
            rcases hr3 : ar2.mkApp f' x' epoch with ⟨ar3, id⟩
            rw [hr3] at hma; dsimp only at hma ⊢
            exact ⟨(hext1.trans hext2).trans hma.1, hma.2.1, fun hns =>
              ⟨.app F' X', hma.2.2 hns, .app hf'Eq hx'Eq⟩⟩
      | @lam _ dom body Dom Body _ ht ha0 ha1 hdom hbody =>
        rw [ht, ha0, ha1]
        simp only [show (etagLam == etagSort) = false by decide,
          show (etagLam == etagConst1) = false by decide,
          show (etagLam == etagConst) = false by decide,
          show (etagLam == etagFVar) = false by decide,
          show (etagLam == etagApp) = false by decide,
          show (etagLam == etagLam) = true by decide, Bool.false_eq_true, ↓reduceIte]
        have hih1 := exprInstLevels_sound wm lvlBase lvlLen epoch fuel a dom hi hus hdom hnl.1
        rcases hr1 : exprInstLevels wm lvlBase lvlLen epoch fuel a dom with ⟨ar1, ty'⟩
        rw [hr1] at hih1; dsimp only at hih1 ⊢
        obtain ⟨hext1, hi1, hok1⟩ := hih1
        cases hs1 : isSentinel32 ty' with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨Dom', hty'D, hty'Eq⟩ := hok1 hs1
          have hus1 : WmLvlSliceDenotes ar1 wm lvlBase lvlLen us :=
            ⟨hus.1, hus.2.1, fun j hjj => (hus.2.2 j hjj).mono hext1⟩
          have hih2 := exprInstLevels_sound wm lvlBase lvlLen epoch fuel ar1 body hi1 hus1 (hbody.mono hext1) hnl.2
          rcases hr2 : exprInstLevels wm lvlBase lvlLen epoch fuel ar1 body with ⟨ar2, b'⟩
          rw [hr2] at hih2; dsimp only at hih2 ⊢
          obtain ⟨hext2, hi2, hok2⟩ := hih2
          cases hs2 : isSentinel32 b' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext1.trans hext2, hi2, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨Body', hb'D, hb'Eq⟩ := hok2 hs2
            cases hpwv : pwCodeValid (pwCodeSubstFromBuf ar2 wm lvlBase lvlLen (a.exprPwCode e)) with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              exact ⟨hext1.trans hext2, hi2, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hus2 : WmLvlSliceDenotes ar2 wm lvlBase lvlLen us :=
                ⟨hus1.1, hus1.2.1, fun j hjj => (hus1.2.2 j hjj).mono hext2⟩
              have hpwEq := pwCodeSubstFromBuf_sound ar2 wm lvlBase lvlLen (a.exprPwCode e)
                hi2.lvlInv hus2 (pwCodeValid_of_substFromBuf_valid hpwv) hpwv
              have hml := mkLam_spec ar2 ty' b' (pwCodeSubstFromBuf ar2 wm lvlBase lvlLen (a.exprPwCode e))
                epoch hi2 (hty'D.mono hext2) hb'D (pwCodeValid_lt_256 hpwv)
              rcases hr3 : ar2.mkLam ty' b' _ epoch with ⟨ar3, id⟩
              rw [hr3] at hml; dsimp only at hml ⊢
              refine ⟨(hext1.trans hext2).trans hml.1, hml.2.1, fun hns =>
                ⟨.lam Dom' Body' { pw := decodePwCode8 _ }, hml.2.2 hns, ?_⟩⟩
              simp only [Expr.instantiateLevelParams, hpwEq]
              exact .lam hty'Eq hb'Eq
      | @forallE _ dom body Dom Body _ ht ha0 ha1 hdom hbody =>
        rw [ht, ha0, ha1]
        simp only [show (etagForallE == etagSort) = false by decide,
          show (etagForallE == etagConst1) = false by decide,
          show (etagForallE == etagConst) = false by decide,
          show (etagForallE == etagFVar) = false by decide,
          show (etagForallE == etagApp) = false by decide,
          show (etagForallE == etagLam) = false by decide,
          show (etagForallE == etagForallE) = true by decide, Bool.false_eq_true, ↓reduceIte]
        have hih1 := exprInstLevels_sound wm lvlBase lvlLen epoch fuel a dom hi hus hdom hnl.1
        rcases hr1 : exprInstLevels wm lvlBase lvlLen epoch fuel a dom with ⟨ar1, ty'⟩
        rw [hr1] at hih1; dsimp only at hih1 ⊢
        obtain ⟨hext1, hi1, hok1⟩ := hih1
        cases hs1 : isSentinel32 ty' with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨Dom', hty'D, hty'Eq⟩ := hok1 hs1
          have hus1 : WmLvlSliceDenotes ar1 wm lvlBase lvlLen us :=
            ⟨hus.1, hus.2.1, fun j hjj => (hus.2.2 j hjj).mono hext1⟩
          have hih2 := exprInstLevels_sound wm lvlBase lvlLen epoch fuel ar1 body hi1 hus1 (hbody.mono hext1) hnl.2
          rcases hr2 : exprInstLevels wm lvlBase lvlLen epoch fuel ar1 body with ⟨ar2, b'⟩
          rw [hr2] at hih2; dsimp only at hih2 ⊢
          obtain ⟨hext2, hi2, hok2⟩ := hih2
          cases hs2 : isSentinel32 b' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext1.trans hext2, hi2, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨Body', hb'D, hb'Eq⟩ := hok2 hs2
            cases hpwv : pwCodeValid (pwCodeSubstFromBuf ar2 wm lvlBase lvlLen (a.exprPwCode e)) with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              exact ⟨hext1.trans hext2, hi2, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hus2 : WmLvlSliceDenotes ar2 wm lvlBase lvlLen us :=
                ⟨hus1.1, hus1.2.1, fun j hjj => (hus1.2.2 j hjj).mono hext2⟩
              have hpwEq := pwCodeSubstFromBuf_sound ar2 wm lvlBase lvlLen (a.exprPwCode e)
                hi2.lvlInv hus2 (pwCodeValid_of_substFromBuf_valid hpwv) hpwv
              have hmf := mkForallE_spec ar2 ty' b' (pwCodeSubstFromBuf ar2 wm lvlBase lvlLen (a.exprPwCode e))
                epoch hi2 (hty'D.mono hext2) hb'D (pwCodeValid_lt_256 hpwv)
              rcases hr3 : ar2.mkForallE ty' b' _ epoch with ⟨ar3, id⟩
              rw [hr3] at hmf; dsimp only at hmf ⊢
              refine ⟨(hext1.trans hext2).trans hmf.1, hmf.2.1, fun hns =>
                ⟨.forallE Dom' Body' { pw := decodePwCode8 _ }, hmf.2.2 hns, ?_⟩⟩
              simp only [Expr.instantiateLevelParams, hpwEq]
              exact .forallE hty'Eq hb'Eq
      | @proj _ scid ex fidx sub Sub _ ht ha0 ha1 _ hx0 hx1 hsub =>
        rw [ht, ha0, ha1, hx0, hx1]
        simp only [show (etagProj == etagSort) = false by decide,
          show (etagProj == etagConst1) = false by decide,
          show (etagProj == etagConst) = false by decide,
          show (etagProj == etagFVar) = false by decide,
          show (etagProj == etagApp) = false by decide,
          show (etagProj == etagLam) = false by decide,
          show (etagProj == etagForallE) = false by decide,
          show (etagProj == etagLetE) = false by decide,
          show (etagProj == etagProj) = true by decide, Bool.false_eq_true, ↓reduceIte]
        have hih := exprInstLevels_sound wm lvlBase lvlLen epoch fuel a sub hi hus hsub hnl
        rcases hr1 : exprInstLevels wm lvlBase lvlLen epoch fuel a sub with ⟨ar1, sub'⟩
        rw [hr1] at hih; dsimp only at hih ⊢
        obtain ⟨hext1, hi1, hok1⟩ := hih
        cases hs1 : isSentinel32 sub' with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨Sub', hsub'D, hsub'Eq⟩ := hok1 hs1
          have hmp := mkProj_spec ar1 scid fidx sub' epoch hi1 hsub'D
          rcases hr2 : ar1.mkProj scid fidx sub' epoch with ⟨ar2, id⟩
          rw [hr2] at hmp; dsimp only at hmp ⊢
          refine ⟨hext1.trans hmp.1, hmp.2.1, fun hns =>
            ⟨.proj (a.env.keyOfCid scid) fidx.toNat Sub', ?_, .proj hsub'Eq⟩⟩
          rw [← hext1.env_eq_get]; exact hmp.2.2 hns

/-! ### `wmInstEnv`, `wmInst1`, & `wmAbstract1` Soundness -/

/-- `wm.envExprs[envBase .. envBase + envLen)` denotes the closed replacement list `vs`
with `vs[0]` at the top (`envBase + envLen - 1`) and `vs[k]` at `envBase + envLen - 1 - k`. -/
@[expose] def WmEnvSliceDenotes (a : ConIxArena) (wm : WmArea) (envBase envLen : UInt32)
    (vs : List (Expr .anon)) : Prop :=
  vs.length = envLen.toNat ∧
  envBase.toNat + envLen.toNat ≤ wm.envSp.toNat ∧
  ∀ (k : Nat) (hk : k < vs.length),
    ExprDenotes a (wm.envAt (envBase + envLen - (1 : UInt32) - UInt32.ofNat k)) vs[k] ∧
    vs[k].bvarBound = 0

theorem WmEnvSliceDenotes.mono {a a' : ConIxArena} (hext : ArenaExt a a')
    {wm : WmArea} {envBase envLen : UInt32} {vs : List (Expr .anon)}
    (h : WmEnvSliceDenotes a wm envBase envLen vs) :
    WmEnvSliceDenotes a' wm envBase envLen vs :=
  ⟨h.1, h.2.1, fun k hk => ⟨(h.2.2 k hk).1.mono hext, (h.2.2 k hk).2⟩⟩

private theorem instantiateList_nil : ∀ (e : Expr .anon) (d : Nat), e.instantiateList [] d = e
  | .bvar i, d => by
    rw [Expr.instantiateList]
    by_cases h : i < d <;> simp [h]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by rw [Expr.instantiateList]
  | .app f x, d => by rw [Expr.instantiateList, instantiateList_nil f d, instantiateList_nil x d]
  | .lam t b _, d => by rw [Expr.instantiateList, instantiateList_nil t d, instantiateList_nil b (d + 1)]
  | .forallE t b _, d => by rw [Expr.instantiateList, instantiateList_nil t d, instantiateList_nil b (d + 1)]
  | .letE t v b _, d => by
    rw [Expr.instantiateList, instantiateList_nil t d, instantiateList_nil v d, instantiateList_nil b (d + 1)]
  | .proj _ _ s, d => by rw [Expr.instantiateList, instantiateList_nil s d]

private theorem instantiateList_singleton_closed {v : Expr .anon} (hv : v.bvarBound = 0) :
    ∀ (e : Expr .anon) (d : Nat), e.instantiateList [v] d = e.instantiate1 v d
  | .bvar i, d => by
    rw [Expr.instantiateList, Expr.instantiate1]
    by_cases hlt : i < d
    · simp [hlt, show i ≠ d by omega, show ¬(i > d) by omega]
    · by_cases heq : i = d
      · subst heq; simp [show i - i = 0 by omega, Expr.instantiateList_of_bvarBound_le v [] i (by omega)]
      · simp [hlt, heq, show ¬(i - d < 1) by omega, show i > d by omega]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by rw [Expr.instantiateList, Expr.instantiate1]
  | .app f x, d => by
    rw [Expr.instantiateList, Expr.instantiate1,
        instantiateList_singleton_closed hv f d, instantiateList_singleton_closed hv x d]
  | .lam t b _, d => by
    rw [Expr.instantiateList, Expr.instantiate1,
        instantiateList_singleton_closed hv t d, instantiateList_singleton_closed hv b (d + 1)]
  | .forallE t b _, d => by
    rw [Expr.instantiateList, Expr.instantiate1,
        instantiateList_singleton_closed hv t d, instantiateList_singleton_closed hv b (d + 1)]
  | .letE t v' b _, d => by
    rw [Expr.instantiateList, Expr.instantiate1,
        instantiateList_singleton_closed hv t d, instantiateList_singleton_closed hv v' d,
        instantiateList_singleton_closed hv b (d + 1)]
  | .proj _ _ s, d => by
    rw [Expr.instantiateList, Expr.instantiate1, instantiateList_singleton_closed hv s d]

theorem wmInstEnv_sound (wm : WmArea) (envBase envLen epoch : UInt32) {vs : List (Expr .anon)} :
    ∀ (fuel : Nat) (a : ConIxArena) (depth : UInt32) (e : ExprId) {E : Expr .anon},
      ArenaInv a → WmEnvSliceDenotes a wm envBase envLen vs →
      ExprDenotes a e E → depth.toNat + fuel < 2 ^ 32 →
      let (a', r) := wmInstEnv wm envBase envLen epoch fuel a depth e
      ArenaExt a a' ∧ ArenaInv a' ∧
      (isSentinel32 r = false → ExprDenotes a' r (E.instantiateList vs depth.toNat))
  | 0, a, _, _, _, hi, _, _, _ => by
    unfold wmInstEnv; dsimp only
    exact ⟨ArenaExt.refl _, hi, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
  | fuel + 1, a, depth, e, E, hi, hvs, he, hdBound => by
    unfold wmInstEnv
    cases hskip : (envLen == (0 : UInt32) || exprMaskClosed a e) with
    | true =>
      simp only [↓reduceIte]
      refine ⟨ArenaExt.refl _, hi, fun _ => ?_⟩
      rcases (Bool.or_eq_true _ _).mp hskip with h0 | hcl
      · have hlen0 : vs.length = 0 := by
          rw [hvs.1]; exact congrArg UInt32.toNat ((beqU32_eq_true _ _).mp h0)
        have hnil : vs = [] := List.eq_nil_of_length_eq_zero hlen0
        subst hnil; rw [instantiateList_nil]; exact he
      · rw [maskIsClosed_instantiateList_eq_self (hi.metaOk he).mask hcl]; exact he
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hbvb : (a.exprBVarBound e != bvarSat16 && u32Le (a.exprBVarBound e) depth) with
      | true =>
        simp only [↓reduceIte]
        have ⟨hne, hle⟩ := (Bool.and_eq_true _ _).mp hbvb
        have hbd : E.bvarBound ≤ depth.toNat :=
          Nat.le_trans ((hi.metaOk he).bvb ((bneU32_eq_true _ _).mp hne)) ((u32Le_eq_true _ _).mp hle)
        rw [Expr.instantiateList_of_bvarBound_le E vs depth.toNat hbd]
        exact ⟨ArenaExt.refl _, hi, fun _ => he⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hdSucc : (depth + (1 : UInt32)).toNat = depth.toNat + 1 := by
          rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        cases he with
        | @bvar _ idx hr ht ha0 =>
          rw [ht, ha0]
          simp only [show (etagBVar == etagBVar) = true by decide, ↓reduceIte]
          cases hlt : u32Lt idx depth with
          | true =>
            simp only [↓reduceIte]
            have hilt : idx.toNat < depth.toNat := (u32Lt_eq_true _ _).mp hlt
            rw [Expr.instantiateList]; simp only [hilt, ↓reduceIte]
            exact ⟨ArenaExt.refl _, hi, fun _ => .bvar hr ht ha0⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hge : depth.toNat ≤ idx.toNat := by
              by_cases h0 : depth.toNat ≤ idx.toNat
              · exact h0
              · exfalso; rw [(u32Lt_eq_true _ _).mpr (by omega)] at hlt; exact Bool.noConfusion hlt
            have hrelN : (idx - depth).toNat = idx.toNat - depth.toNat := u32_sub_toNat hge
            have hidxLt := UInt32.toNat_lt idx
            cases hrl : u32Lt (idx - depth) envLen with
            | true =>
              simp only [↓reduceIte]
              have hrlt : idx.toNat - depth.toNat < vs.length := by
                rw [hvs.1, ← hrelN]; exact (u32Lt_eq_true _ _).mp hrl
              have hrelEq : UInt32.ofNat (idx.toNat - depth.toNat) = idx - depth :=
                u32_eq_of_toNat_eq (by rw [u32_ofNat_toNat (by omega), hrelN])
              rw [Expr.instantiateList]
              simp only [show ¬(idx.toNat < depth.toNat) by omega, hrlt, ↓reduceIte, ↓reduceDIte]
              have ⟨hrepD, hrepCl⟩ := hvs.2.2 (idx.toNat - depth.toNat) hrlt
              rw [Expr.instantiateList_of_bvarBound_le _ _ _ (by omega), ← hrelEq]
              exact ⟨ArenaExt.refl _, hi, fun _ => hrepD⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hrge : envLen.toNat ≤ idx.toNat - depth.toNat := by
                by_cases h0 : envLen.toNat ≤ idx.toNat - depth.toNat
                · exact h0
                · exfalso; rw [(u32Lt_eq_true _ _).mpr (by omega)] at hrl; exact Bool.noConfusion hrl
              have hnge : ¬ (idx.toNat - depth.toNat < vs.length) := by rw [hvs.1]; omega
              rw [Expr.instantiateList]
              simp only [show ¬(idx.toNat < depth.toNat) by omega, hnge, ↓reduceIte, ↓reduceDIte]
              have hsubN : (idx - envLen).toNat = idx.toNat - envLen.toNat := u32_sub_toNat (by omega)
              rw [hvs.1, ← hsubN]
              exact mkBVar_spec a (idx - envLen) epoch hi
        | fvar hr ht ha0 ha1 hty =>
          rw [ht]
          simp only [show (etagFVar == etagBVar) = false by decide,
            show (etagFVar == etagApp) = false by decide,
            show (etagFVar == etagLam) = false by decide,
            show (etagFVar == etagForallE) = false by decide,
            show (etagFVar == etagLetE) = false by decide,
            show (etagFVar == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          rw [Expr.instantiateList]
          exact ⟨ArenaExt.refl _, hi, fun _ => .fvar hr ht ha0 ha1 hty⟩
        | sort hr ht ha0 hu =>
          rw [ht]
          simp only [show (etagSort == etagBVar) = false by decide,
            show (etagSort == etagApp) = false by decide,
            show (etagSort == etagLam) = false by decide,
            show (etagSort == etagForallE) = false by decide,
            show (etagSort == etagLetE) = false by decide,
            show (etagSort == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          rw [Expr.instantiateList]
          exact ⟨ArenaExt.refl _, hi, fun _ => .sort hr ht ha0 hu⟩
        | const0 hr ht ha0 =>
          rw [ht]
          simp only [show (etagConst0 == etagBVar) = false by decide,
            show (etagConst0 == etagApp) = false by decide,
            show (etagConst0 == etagLam) = false by decide,
            show (etagConst0 == etagForallE) = false by decide,
            show (etagConst0 == etagLetE) = false by decide,
            show (etagConst0 == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          rw [Expr.instantiateList]
          exact ⟨ArenaExt.refl _, hi, fun _ => .const0 hr ht ha0⟩
        | const1 hr ht ha0 ha1 hu =>
          rw [ht]
          simp only [show (etagConst1 == etagBVar) = false by decide,
            show (etagConst1 == etagApp) = false by decide,
            show (etagConst1 == etagLam) = false by decide,
            show (etagConst1 == etagForallE) = false by decide,
            show (etagConst1 == etagLetE) = false by decide,
            show (etagConst1 == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          rw [Expr.instantiateList]
          exact ⟨ArenaExt.refl _, hi, fun _ => .const1 hr ht ha0 ha1 hu⟩
        | const hr ht ha0 ha1 hsl hlen hus =>
          rw [ht]
          simp only [show (etagConst == etagBVar) = false by decide,
            show (etagConst == etagApp) = false by decide,
            show (etagConst == etagLam) = false by decide,
            show (etagConst == etagForallE) = false by decide,
            show (etagConst == etagLetE) = false by decide,
            show (etagConst == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          rw [Expr.instantiateList]
          exact ⟨ArenaExt.refl _, hi, fun _ => .const hr ht ha0 ha1 hsl hlen hus⟩
        | natImm hr ht ha0 ha1 =>
          rw [ht]
          simp only [show (etagNatImm == etagBVar) = false by decide,
            show (etagNatImm == etagApp) = false by decide,
            show (etagNatImm == etagLam) = false by decide,
            show (etagNatImm == etagForallE) = false by decide,
            show (etagNatImm == etagLetE) = false by decide,
            show (etagNatImm == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          rw [Expr.instantiateList]
          exact ⟨ArenaExt.refl _, hi, fun _ => .natImm hr ht ha0 ha1⟩
        | natBig hr ht ha0 hnat =>
          rw [ht]
          simp only [show (etagNatBig == etagBVar) = false by decide,
            show (etagNatBig == etagApp) = false by decide,
            show (etagNatBig == etagLam) = false by decide,
            show (etagNatBig == etagForallE) = false by decide,
            show (etagNatBig == etagLetE) = false by decide,
            show (etagNatBig == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          rw [Expr.instantiateList]
          exact ⟨ArenaExt.refl _, hi, fun _ => .natBig hr ht ha0 hnat⟩
        | strLit hr ht ha0 ha1 hstr =>
          rw [ht]
          simp only [show (etagStrLit == etagBVar) = false by decide,
            show (etagStrLit == etagApp) = false by decide,
            show (etagStrLit == etagLam) = false by decide,
            show (etagStrLit == etagForallE) = false by decide,
            show (etagStrLit == etagLetE) = false by decide,
            show (etagStrLit == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
          rw [Expr.instantiateList]
          exact ⟨ArenaExt.refl _, hi, fun _ => .strLit hr ht ha0 ha1 hstr⟩
        | @app _ f x F X hr ht ha0 ha1 hf hx =>
          have heOrig : ExprDenotes a e (.app F X) := .app hr ht ha0 ha1 hf hx
          rw [ht, ha0, ha1]
          simp only [show (etagApp == etagBVar) = false by decide,
            show (etagApp == etagApp) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have hih1 := wmInstEnv_sound wm envBase envLen epoch fuel a depth f hi hvs hf (by omega)
          rcases hr1 : wmInstEnv wm envBase envLen epoch fuel a depth f with ⟨ar1, f'⟩
          rw [hr1] at hih1; dsimp only at hih1 ⊢
          obtain ⟨hext1, hi1, hok1⟩ := hih1
          cases hs1 : isSentinel32 f' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hf'D := hok1 hs1
            have hih2 := wmInstEnv_sound wm envBase envLen epoch fuel ar1 depth x hi1 (hvs.mono hext1) (hx.mono hext1) (by omega)
            rcases hr2 : wmInstEnv wm envBase envLen epoch fuel ar1 depth x with ⟨ar2, x'⟩
            rw [hr2] at hih2; dsimp only at hih2 ⊢
            obtain ⟨hext2, hi2, hok2⟩ := hih2
            cases hs2 : isSentinel32 x' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨hext1.trans hext2, hi2, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hx'D := hok2 hs2
              cases hsame : (f' == f && x' == x) with
              | true =>
                simp only [↓reduceIte]
                have ⟨hfEq, hxEq⟩ := (Bool.and_eq_true _ _).mp hsame
                obtain rfl := (beqU32_eq_true _ _).mp hfEq
                obtain rfl := (beqU32_eq_true _ _).mp hxEq
                have hF : F = F.instantiateList vs depth.toNat := (hf.mono (hext1.trans hext2)).det (hf'D.mono hext2)
                have hX : X = X.instantiateList vs depth.toNat := (hx.mono (hext1.trans hext2)).det hx'D
                refine ⟨hext1.trans hext2, hi2, fun _ => ?_⟩
                rw [Expr.instantiateList, ← hF, ← hX]
                exact heOrig.mono (hext1.trans hext2)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hma := mkApp_spec ar2 f' x' epoch hi2 (hf'D.mono hext2) hx'D
                rcases hr3 : ar2.mkApp f' x' epoch with ⟨ar3, id⟩
                rw [hr3] at hma; dsimp only at hma ⊢
                rw [Expr.instantiateList]
                exact ⟨(hext1.trans hext2).trans hma.1, hma.2.1, hma.2.2⟩
        | @lam _ dom body Dom Body hr ht ha0 ha1 hdom hbody =>
          have heOrig : ExprDenotes a e (.lam Dom Body { pw := decodePwCode8 (a.exprPwCode e) }) :=
            .lam hr ht ha0 ha1 hdom hbody
          rw [ht, ha0, ha1]
          simp only [show (etagLam == etagBVar) = false by decide,
            show (etagLam == etagApp) = false by decide,
            show (etagLam == etagLam) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have hih1 := wmInstEnv_sound wm envBase envLen epoch fuel a depth dom hi hvs hdom (by omega)
          rcases hr1 : wmInstEnv wm envBase envLen epoch fuel a depth dom with ⟨ar1, ty'⟩
          rw [hr1] at hih1; dsimp only at hih1 ⊢
          obtain ⟨hext1, hi1, hok1⟩ := hih1
          cases hs1 : isSentinel32 ty' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hty'D := hok1 hs1
            have hih2 := wmInstEnv_sound wm envBase envLen epoch fuel ar1 (depth + (1 : UInt32)) body
              hi1 (hvs.mono hext1) (hbody.mono hext1) (by omega)
            rcases hr2 : wmInstEnv wm envBase envLen epoch fuel ar1 (depth + (1 : UInt32)) body with ⟨ar2, b'⟩
            rw [hr2] at hih2; dsimp only at hih2 ⊢
            obtain ⟨hext2, hi2, hok2⟩ := hih2
            cases hs2 : isSentinel32 b' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨hext1.trans hext2, hi2, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hb'D := hok2 hs2
              rw [hdSucc] at hb'D
              cases hsame : (ty' == dom && b' == body) with
              | true =>
                simp only [↓reduceIte]
                have ⟨htEq, hbEq⟩ := (Bool.and_eq_true _ _).mp hsame
                obtain rfl := (beqU32_eq_true _ _).mp htEq
                obtain rfl := (beqU32_eq_true _ _).mp hbEq
                have hD : Dom = Dom.instantiateList vs depth.toNat := (hdom.mono (hext1.trans hext2)).det (hty'D.mono hext2)
                have hB : Body = Body.instantiateList vs (depth.toNat + 1) := (hbody.mono (hext1.trans hext2)).det hb'D
                refine ⟨hext1.trans hext2, hi2, fun _ => ?_⟩
                rw [Expr.instantiateList, ← hD, ← hB]
                exact heOrig.mono (hext1.trans hext2)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hpwLt : (a.exprPwCode e).toNat < 256 := by
                  unfold ConIxArena.exprPwCode infoPwCode
                  have : ((a.exprInfo e >>> (8 : UInt32)) &&& (0xFF : UInt32)).toNat ≤ (0xFF : UInt32).toNat := by
                    rw [UInt32.toNat_and]; exact Nat.and_le_right
                  have hff : (0xFF : UInt32).toNat = 255 := by decide
                  omega
                have hml := mkLam_spec ar2 ty' b' (a.exprPwCode e) epoch hi2 (hty'D.mono hext2) hb'D hpwLt
                rcases hr3 : ar2.mkLam ty' b' (a.exprPwCode e) epoch with ⟨ar3, id⟩
                rw [hr3] at hml; dsimp only at hml ⊢
                rw [Expr.instantiateList]
                exact ⟨(hext1.trans hext2).trans hml.1, hml.2.1, hml.2.2⟩
        | @forallE _ dom body Dom Body hr ht ha0 ha1 hdom hbody =>
          have heOrig : ExprDenotes a e (.forallE Dom Body { pw := decodePwCode8 (a.exprPwCode e) }) :=
            .forallE hr ht ha0 ha1 hdom hbody
          rw [ht, ha0, ha1]
          simp only [show (etagForallE == etagBVar) = false by decide,
            show (etagForallE == etagApp) = false by decide,
            show (etagForallE == etagLam) = false by decide,
            show (etagForallE == etagForallE) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have hih1 := wmInstEnv_sound wm envBase envLen epoch fuel a depth dom hi hvs hdom (by omega)
          rcases hr1 : wmInstEnv wm envBase envLen epoch fuel a depth dom with ⟨ar1, ty'⟩
          rw [hr1] at hih1; dsimp only at hih1 ⊢
          obtain ⟨hext1, hi1, hok1⟩ := hih1
          cases hs1 : isSentinel32 ty' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hty'D := hok1 hs1
            have hih2 := wmInstEnv_sound wm envBase envLen epoch fuel ar1 (depth + (1 : UInt32)) body
              hi1 (hvs.mono hext1) (hbody.mono hext1) (by omega)
            rcases hr2 : wmInstEnv wm envBase envLen epoch fuel ar1 (depth + (1 : UInt32)) body with ⟨ar2, b'⟩
            rw [hr2] at hih2; dsimp only at hih2 ⊢
            obtain ⟨hext2, hi2, hok2⟩ := hih2
            cases hs2 : isSentinel32 b' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨hext1.trans hext2, hi2, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hb'D := hok2 hs2
              rw [hdSucc] at hb'D
              cases hsame : (ty' == dom && b' == body) with
              | true =>
                simp only [↓reduceIte]
                have ⟨htEq, hbEq⟩ := (Bool.and_eq_true _ _).mp hsame
                obtain rfl := (beqU32_eq_true _ _).mp htEq
                obtain rfl := (beqU32_eq_true _ _).mp hbEq
                have hD : Dom = Dom.instantiateList vs depth.toNat := (hdom.mono (hext1.trans hext2)).det (hty'D.mono hext2)
                have hB : Body = Body.instantiateList vs (depth.toNat + 1) := (hbody.mono (hext1.trans hext2)).det hb'D
                refine ⟨hext1.trans hext2, hi2, fun _ => ?_⟩
                rw [Expr.instantiateList, ← hD, ← hB]
                exact heOrig.mono (hext1.trans hext2)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hpwLt : (a.exprPwCode e).toNat < 256 := by
                  unfold ConIxArena.exprPwCode infoPwCode
                  have : ((a.exprInfo e >>> (8 : UInt32)) &&& (0xFF : UInt32)).toNat ≤ (0xFF : UInt32).toNat := by
                    rw [UInt32.toNat_and]; exact Nat.and_le_right
                  have hff : (0xFF : UInt32).toNat = 255 := by decide
                  omega
                have hmf := mkForallE_spec ar2 ty' b' (a.exprPwCode e) epoch hi2 (hty'D.mono hext2) hb'D hpwLt
                rcases hr3 : ar2.mkForallE ty' b' (a.exprPwCode e) epoch with ⟨ar3, id⟩
                rw [hr3] at hmf; dsimp only at hmf ⊢
                rw [Expr.instantiateList]
                exact ⟨(hext1.trans hext2).trans hmf.1, hmf.2.1, hmf.2.2⟩
        | @letE _ ty ex v0 b0 Ty V B hr ht ha0 ha1 hex hx0 hx1 hty hv hb =>
          have heOrig : ExprDenotes a e (.letE Ty V B { nonDep := false }) :=
            .letE hr ht ha0 ha1 hex hx0 hx1 hty hv hb
          rw [ht, ha0, ha1, hx0, hx1]
          simp only [show (etagLetE == etagBVar) = false by decide,
            show (etagLetE == etagApp) = false by decide,
            show (etagLetE == etagLam) = false by decide,
            show (etagLetE == etagForallE) = false by decide,
            show (etagLetE == etagLetE) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have hih1 := wmInstEnv_sound wm envBase envLen epoch fuel a depth ty hi hvs hty (by omega)
          rcases hr1 : wmInstEnv wm envBase envLen epoch fuel a depth ty with ⟨ar1, ty'⟩
          rw [hr1] at hih1; dsimp only at hih1 ⊢
          obtain ⟨hext1, hi1, hok1⟩ := hih1
          cases hs1 : isSentinel32 ty' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hty'D := hok1 hs1
            have hih2 := wmInstEnv_sound wm envBase envLen epoch fuel ar1 depth v0 hi1 (hvs.mono hext1) (hv.mono hext1) (by omega)
            rcases hr2 : wmInstEnv wm envBase envLen epoch fuel ar1 depth v0 with ⟨ar2, v'⟩
            rw [hr2] at hih2; dsimp only at hih2 ⊢
            obtain ⟨hext2, hi2, hok2⟩ := hih2
            cases hs2 : isSentinel32 v' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨hext1.trans hext2, hi2, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hv'D := hok2 hs2
              have hih3 := wmInstEnv_sound wm envBase envLen epoch fuel ar2 (depth + (1 : UInt32)) b0
                hi2 (hvs.mono (hext1.trans hext2)) (hb.mono (hext1.trans hext2)) (by omega)
              rcases hr3 : wmInstEnv wm envBase envLen epoch fuel ar2 (depth + (1 : UInt32)) b0 with ⟨ar3, b'⟩
              rw [hr3] at hih3; dsimp only at hih3 ⊢
              obtain ⟨hext3, hi3, hok3⟩ := hih3
              cases hs3 : isSentinel32 b' with
              | true =>
                simp only [↓reduceIte]
                exact ⟨(hext1.trans hext2).trans hext3, hi3, fun h => Bool.noConfusion (hs3.symm.trans h)⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hb'D := hok3 hs3
                rw [hdSucc] at hb'D
                cases hsame : (ty' == ty && v' == v0 && b' == b0) with
                | true =>
                  simp only [↓reduceIte]
                  have ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp hsame
                  have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
                  obtain rfl := (beqU32_eq_true _ _).mp h1
                  obtain rfl := (beqU32_eq_true _ _).mp h2
                  obtain rfl := (beqU32_eq_true _ _).mp h3
                  have hext123 := (hext1.trans hext2).trans hext3
                  have hT := (hty.mono hext123).det (hty'D.mono (hext2.trans hext3))
                  have hV := (hv.mono hext123).det (hv'D.mono hext3)
                  have hB := (hb.mono hext123).det hb'D
                  refine ⟨hext123, hi3, fun _ => ?_⟩
                  rw [Expr.instantiateList, ← hT, ← hV, ← hB]
                  exact heOrig.mono hext123
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hml := mkLetE_spec ar3 ty' v' b' epoch hi3
                    (hty'D.mono (hext2.trans hext3)) (hv'D.mono hext3) hb'D
                  rcases hr4 : ar3.mkLetE ty' v' b' epoch with ⟨ar4, id⟩
                  rw [hr4] at hml; dsimp only at hml ⊢
                  rw [Expr.instantiateList]
                  exact ⟨((hext1.trans hext2).trans hext3).trans hml.1, hml.2.1, hml.2.2⟩
        | @proj _ scid ex fidx sub Sub hr ht ha0 ha1 hex hx0 hx1 hsub =>
          have heOrig : ExprDenotes a e (.proj (a.env.keyOfCid scid) fidx.toNat Sub) :=
            .proj hr ht ha0 ha1 hex hx0 hx1 hsub
          rw [ht, ha0, ha1, hx0, hx1]
          simp only [show (etagProj == etagBVar) = false by decide,
            show (etagProj == etagApp) = false by decide,
            show (etagProj == etagLam) = false by decide,
            show (etagProj == etagForallE) = false by decide,
            show (etagProj == etagLetE) = false by decide,
            show (etagProj == etagProj) = true by decide, Bool.false_eq_true, ↓reduceIte]
          have hih := wmInstEnv_sound wm envBase envLen epoch fuel a depth sub hi hvs hsub (by omega)
          rcases hr1 : wmInstEnv wm envBase envLen epoch fuel a depth sub with ⟨ar1, sub'⟩
          rw [hr1] at hih; dsimp only at hih ⊢
          obtain ⟨hext1, hi1, hok1⟩ := hih
          cases hs1 : isSentinel32 sub' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hsub'D := hok1 hs1
            cases hsame : (sub' == sub) with
            | true =>
              simp only [↓reduceIte]
              obtain rfl := (beqU32_eq_true _ _).mp hsame
              have hS := (hsub.mono hext1).det hsub'D
              refine ⟨hext1, hi1, fun _ => ?_⟩
              rw [Expr.instantiateList, ← hS]
              exact heOrig.mono hext1
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hmp := mkProj_spec ar1 scid fidx sub' epoch hi1 hsub'D
              rcases hr2 : ar1.mkProj scid fidx sub' epoch with ⟨ar2, id⟩
              rw [hr2] at hmp; dsimp only at hmp ⊢
              rw [Expr.instantiateList]
              refine ⟨hext1.trans hmp.1, hmp.2.1, fun hns => ?_⟩
              rw [← hext1.env_eq_get]; exact hmp.2.2 hns

theorem wmInst1_sound (fuel : Nat) (a : ConIxArena) (wm : WmArea) (body arg epoch : UInt32)
    {Body Arg : Expr .anon} (hi : ArenaInv a) (hwm : wm.WellFormed)
    (hbody : ExprDenotes a body Body) (harg : ExprDenotes a arg Arg) (hfuel : fuel < 2 ^ 32) :
    let (a', wm', res) := wmInst1 fuel a wm body arg epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ wm'.WellFormed ∧
    wm'.argStack = wm.argStack ∧ wm'.argSp = wm.argSp ∧ wm'.argCap = wm.argCap ∧
    wm'.envSp = wm.envSp ∧ wm'.envCap = wm.envCap ∧
    (∀ idx : UInt32, idx.toNat < wm.envSp.toNat → wm'.envAt idx = wm.envAt idx) ∧
    wm'.projStruct = wm.projStruct ∧ wm'.projField = wm.projField ∧ wm'.projArgMark = wm.projArgMark ∧
    wm'.projSp = wm.projSp ∧ wm'.projCap = wm.projCap ∧
    wm'.lvlBuf = wm.lvlBuf ∧ wm'.lvlSp = wm.lvlSp ∧ wm'.lvlCap = wm.lvlCap ∧
    (isSentinel32 res = false → ExprDenotes a' res (Body.instantiate1 Arg 0)) := by
  unfold wmInst1
  cases hclB : exprMaskClosed a body with
  | true =>
    simp only [↓reduceIte]
    refine ⟨ArenaExt.refl _, hi, hwm, trivial, trivial, trivial, trivial, trivial, fun _ _ => trivial,
            trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, fun _ => ?_⟩
    rw [maskIsClosed_instantiate1_eq_self (hi.metaOk hbody).mask hclB]; exact hbody
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hbv0 : (a.exprTag body == etagBVar && a.exprArg0 body == (0 : UInt32)) with
    | true =>
      simp only [↓reduceIte]
      have ⟨ht, ha0⟩ := (Bool.and_eq_true _ _).mp hbv0
      have htEq := (beqU32_eq_true _ _).mp ht
      have ha0Eq := (beqU32_eq_true _ _).mp ha0
      cases hbody with
      | bvar _ _ ha0' =>
        rw [ha0'] at ha0Eq; subst ha0Eq
        exact ⟨ArenaExt.refl _, hi, hwm, trivial, trivial, trivial, trivial, trivial, fun _ _ => trivial,
               trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, fun _ => harg⟩
      | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
        rw [htEq] at ht'; exact absurd ht' (by decide)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hclA : exprMaskClosed a arg with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, hwm, trivial, trivial, trivial, trivial, trivial, fun _ _ => trivial,
               trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hargCl : Arg.bvarBound = 0 :=
          Nat.eq_zero_of_le_zero ((looseBVarsBounded_iff_bvarBound_le Arg 0).mp
            (maskIsClosed_looseBVarsBounded (hi.metaOk harg).mask hclA))
        have hp := WmArea.pushEnv_spec hwm arg
        rcases hrp : wm.pushEnv arg with ⟨wm1, ok⟩
        rw [hrp] at hp; dsimp only at hp ⊢
        obtain ⟨hwm1, haS, haSp, haC, heC, hpSt, hpFd, hpMk, hpSp, hpC, hlB, hlSp, hlC, hf, ht⟩ := hp
        cases ok with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, hwm, trivial, trivial, trivial, trivial, trivial, fun _ _ => trivial,
                 trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨heSp1, htop1, hkeep1⟩ := ht rfl
          have hslice : WmEnvSliceDenotes a wm1 wm.envSp (1 : UInt32) [Arg] := by
            refine ⟨rfl, by rw [heSp1]; exact Nat.le_refl _, fun k hk => ?_⟩
            have hk0 : k = 0 := by simp at hk; omega
            subst hk0
            have hidx : wm.envSp + (1 : UInt32) - (1 : UInt32) - UInt32.ofNat 0 = wm.envSp := by
              apply u32_eq_of_toNat_eq
              have hlt : wm.envSp.toNat + 1 < 2 ^ 32 := by
                have := hwm1.2.2.1; have := UInt32.toNat_lt wm1.envCap; omega
              rw [u32_sub_toNat (by simp), show (UInt32.ofNat 0).toNat = 0 from rfl, Nat.sub_zero,
                  u32_sub_toNat (by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt]; omega),
                  UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt]
              omega
            rw [hidx, htop1]; exact ⟨harg, hargCl⟩
          have hinst := wmInstEnv_sound wm1 wm.envSp (1 : UInt32) epoch fuel a (0 : UInt32) body
            hi hslice hbody (by simpa using hfuel)
          rcases hri : wmInstEnv wm1 wm.envSp (1 : UInt32) epoch fuel a (0 : UInt32) body with ⟨a1, res⟩
          rw [hri] at hinst; dsimp only at hinst ⊢
          refine ⟨hinst.1, hinst.2.1, WmArea.setEnvSp_wf hwm1 (by rw [heC]; exact hwm.2.2.1),
                  haS, haSp, haC, rfl, heC, fun idx hidx => hkeep1 idx hidx,
                  hpSt, hpFd, hpMk, hpSp, hpC, hlB, hlSp, hlC, fun hns => ?_⟩
          have hd := hinst.2.2 hns
          rwa [show (0 : UInt32).toNat = 0 from rfl, instantiateList_singleton_closed hargCl] at hd

private theorem abstract1_of_not_hasFvar (d : Nat) :
    ∀ (e : Expr .anon) (k : Nat), e.hasFvar = false → e.abstract1 d k = e
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .fvar _ _, _, h => by simp [Expr.hasFvar] at h
  | .app f x, k, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.abstract1, abstract1_of_not_hasFvar d f k h.1, abstract1_of_not_hasFvar d x k h.2]
  | .lam t b _, k, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.abstract1, abstract1_of_not_hasFvar d t k h.1, abstract1_of_not_hasFvar d b (k + 1) h.2]
  | .forallE t b _, k, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.abstract1, abstract1_of_not_hasFvar d t k h.1, abstract1_of_not_hasFvar d b (k + 1) h.2]
  | .letE t v b _, k, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.abstract1, abstract1_of_not_hasFvar d t k h.1.1,
          abstract1_of_not_hasFvar d v k h.1.2, abstract1_of_not_hasFvar d b (k + 1) h.2]
  | .proj _ _ s, k, h => by simp [Expr.abstract1, abstract1_of_not_hasFvar d s k h]

theorem wmAbstract1_sound (targetFVarId epoch : UInt32) :
    ∀ (fuel : Nat) (a : ConIxArena) (depth : UInt32) (e : ExprId) {E : Expr .anon},
      ArenaInv a → ExprDenotes a e E → depth.toNat + fuel < 2 ^ 32 →
      let (a', r) := wmAbstract1 targetFVarId epoch fuel a depth e
      ArenaExt a a' ∧ ArenaInv a' ∧
      (isSentinel32 r = false → ExprDenotes a' r (E.abstract1 targetFVarId.toNat depth.toNat))
  | 0, a, _, _, _, hi, _, _ => by
    unfold wmAbstract1; dsimp only
    exact ⟨ArenaExt.refl _, hi, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
  | fuel + 1, a, depth, e, E, hi, he, hdBound => by
    unfold wmAbstract1
    cases hfv : a.exprHasFVar e with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [abstract1_of_not_hasFvar targetFVarId.toNat E depth.toNat ((hi.metaOk he).noFVar hfv)]
      exact ⟨ArenaExt.refl _, hi, fun _ => he⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hdSucc : (depth + (1 : UInt32)).toNat = depth.toNat + 1 := by
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      cases he with
      | @fvar _ fid ty Ty hr ht ha0 ha1 hty =>
        rw [ht, ha0]
        simp only [show (etagFVar == etagFVar) = true by decide, ↓reduceIte]
        cases hEq : (fid == targetFVarId) with
        | true =>
          simp only [↓reduceIte]
          obtain rfl := (beqU32_eq_true _ _).mp hEq
          simp only [Expr.abstract1, ↓reduceIte]
          exact mkBVar_spec a depth epoch hi
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hne : fid.toNat ≠ targetFVarId.toNat := fun h => by
            have := u32_eq_of_toNat_eq h; subst this
            exact Bool.noConfusion (((beqU32_eq_true _ _).mpr rfl).symm.trans hEq)
          simp only [Expr.abstract1, hne, ↓reduceIte]
          exact ⟨ArenaExt.refl _, hi, fun _ => .fvar hr ht ha0 ha1 hty⟩
      | bvar hr ht ha0 =>
        rw [ht]; simp only [show (etagBVar == etagFVar) = false by decide,
          show (etagBVar == etagApp) = false by decide, show (etagBVar == etagLam) = false by decide,
          show (etagBVar == etagForallE) = false by decide, show (etagBVar == etagLetE) = false by decide,
          show (etagBVar == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, fun _ => .bvar hr ht ha0⟩
      | sort hr ht ha0 hu =>
        rw [ht]; simp only [show (etagSort == etagFVar) = false by decide,
          show (etagSort == etagApp) = false by decide, show (etagSort == etagLam) = false by decide,
          show (etagSort == etagForallE) = false by decide, show (etagSort == etagLetE) = false by decide,
          show (etagSort == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, fun _ => .sort hr ht ha0 hu⟩
      | const0 hr ht ha0 =>
        rw [ht]; simp only [show (etagConst0 == etagFVar) = false by decide,
          show (etagConst0 == etagApp) = false by decide, show (etagConst0 == etagLam) = false by decide,
          show (etagConst0 == etagForallE) = false by decide, show (etagConst0 == etagLetE) = false by decide,
          show (etagConst0 == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, fun _ => .const0 hr ht ha0⟩
      | const1 hr ht ha0 ha1 hu =>
        rw [ht]; simp only [show (etagConst1 == etagFVar) = false by decide,
          show (etagConst1 == etagApp) = false by decide, show (etagConst1 == etagLam) = false by decide,
          show (etagConst1 == etagForallE) = false by decide, show (etagConst1 == etagLetE) = false by decide,
          show (etagConst1 == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, fun _ => .const1 hr ht ha0 ha1 hu⟩
      | const hr ht ha0 ha1 hsl hlen hus =>
        rw [ht]; simp only [show (etagConst == etagFVar) = false by decide,
          show (etagConst == etagApp) = false by decide, show (etagConst == etagLam) = false by decide,
          show (etagConst == etagForallE) = false by decide, show (etagConst == etagLetE) = false by decide,
          show (etagConst == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, fun _ => .const hr ht ha0 ha1 hsl hlen hus⟩
      | natImm hr ht ha0 ha1 =>
        rw [ht]; simp only [show (etagNatImm == etagFVar) = false by decide,
          show (etagNatImm == etagApp) = false by decide, show (etagNatImm == etagLam) = false by decide,
          show (etagNatImm == etagForallE) = false by decide, show (etagNatImm == etagLetE) = false by decide,
          show (etagNatImm == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, fun _ => .natImm hr ht ha0 ha1⟩
      | natBig hr ht ha0 hnat =>
        rw [ht]; simp only [show (etagNatBig == etagFVar) = false by decide,
          show (etagNatBig == etagApp) = false by decide, show (etagNatBig == etagLam) = false by decide,
          show (etagNatBig == etagForallE) = false by decide, show (etagNatBig == etagLetE) = false by decide,
          show (etagNatBig == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, fun _ => .natBig hr ht ha0 hnat⟩
      | strLit hr ht ha0 ha1 hstr =>
        rw [ht]; simp only [show (etagStrLit == etagFVar) = false by decide,
          show (etagStrLit == etagApp) = false by decide, show (etagStrLit == etagLam) = false by decide,
          show (etagStrLit == etagForallE) = false by decide, show (etagStrLit == etagLetE) = false by decide,
          show (etagStrLit == etagProj) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact ⟨ArenaExt.refl _, hi, fun _ => .strLit hr ht ha0 ha1 hstr⟩
      | @app _ f x F X hr ht ha0 ha1 hf hx =>
        have heOrig : ExprDenotes a e (.app F X) := .app hr ht ha0 ha1 hf hx
        rw [ht, ha0, ha1]
        simp only [show (etagApp == etagFVar) = false by decide,
          show (etagApp == etagApp) = true by decide, Bool.false_eq_true, ↓reduceIte]
        have hih1 := wmAbstract1_sound targetFVarId epoch fuel a depth f hi hf (by omega)
        rcases hr1 : wmAbstract1 targetFVarId epoch fuel a depth f with ⟨ar1, f'⟩
        rw [hr1] at hih1; dsimp only at hih1 ⊢
        obtain ⟨hext1, hi1, hok1⟩ := hih1
        cases hs1 : isSentinel32 f' with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hf'D := hok1 hs1
          have hih2 := wmAbstract1_sound targetFVarId epoch fuel ar1 depth x hi1 (hx.mono hext1) (by omega)
          rcases hr2 : wmAbstract1 targetFVarId epoch fuel ar1 depth x with ⟨ar2, x'⟩
          rw [hr2] at hih2; dsimp only at hih2 ⊢
          obtain ⟨hext2, hi2, hok2⟩ := hih2
          cases hs2 : isSentinel32 x' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext1.trans hext2, hi2, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hx'D := hok2 hs2
            cases hsame : (f' == f && x' == x) with
            | true =>
              simp only [↓reduceIte]
              have ⟨hfEq, hxEq⟩ := (Bool.and_eq_true _ _).mp hsame
              obtain rfl := (beqU32_eq_true _ _).mp hfEq
              obtain rfl := (beqU32_eq_true _ _).mp hxEq
              have hF := (hf.mono (hext1.trans hext2)).det (hf'D.mono hext2)
              have hX := (hx.mono (hext1.trans hext2)).det hx'D
              refine ⟨hext1.trans hext2, hi2, fun _ => ?_⟩
              rw [Expr.abstract1, ← hF, ← hX]; exact heOrig.mono (hext1.trans hext2)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hma := mkApp_spec ar2 f' x' epoch hi2 (hf'D.mono hext2) hx'D
              rcases hr3 : ar2.mkApp f' x' epoch with ⟨ar3, id⟩
              rw [hr3] at hma; dsimp only at hma ⊢
              rw [Expr.abstract1]; exact ⟨(hext1.trans hext2).trans hma.1, hma.2.1, hma.2.2⟩
      | @lam _ dom body Dom Body hr ht ha0 ha1 hdom hbody =>
        have heOrig : ExprDenotes a e (.lam Dom Body { pw := decodePwCode8 (a.exprPwCode e) }) :=
          .lam hr ht ha0 ha1 hdom hbody
        rw [ht, ha0, ha1]
        simp only [show (etagLam == etagFVar) = false by decide,
          show (etagLam == etagApp) = false by decide,
          show (etagLam == etagLam) = true by decide, Bool.false_eq_true, ↓reduceIte]
        have hih1 := wmAbstract1_sound targetFVarId epoch fuel a depth dom hi hdom (by omega)
        rcases hr1 : wmAbstract1 targetFVarId epoch fuel a depth dom with ⟨ar1, ty'⟩
        rw [hr1] at hih1; dsimp only at hih1 ⊢
        obtain ⟨hext1, hi1, hok1⟩ := hih1
        cases hs1 : isSentinel32 ty' with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hty'D := hok1 hs1
          have hih2 := wmAbstract1_sound targetFVarId epoch fuel ar1 (depth + (1 : UInt32)) body hi1 (hbody.mono hext1) (by omega)
          rcases hr2 : wmAbstract1 targetFVarId epoch fuel ar1 (depth + (1 : UInt32)) body with ⟨ar2, b'⟩
          rw [hr2] at hih2; dsimp only at hih2 ⊢
          obtain ⟨hext2, hi2, hok2⟩ := hih2
          cases hs2 : isSentinel32 b' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext1.trans hext2, hi2, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hb'D := hok2 hs2; rw [hdSucc] at hb'D
            cases hsame : (ty' == dom && b' == body) with
            | true =>
              simp only [↓reduceIte]
              have ⟨htEq, hbEq⟩ := (Bool.and_eq_true _ _).mp hsame
              obtain rfl := (beqU32_eq_true _ _).mp htEq
              obtain rfl := (beqU32_eq_true _ _).mp hbEq
              have hD := (hdom.mono (hext1.trans hext2)).det (hty'D.mono hext2)
              have hB := (hbody.mono (hext1.trans hext2)).det hb'D
              refine ⟨hext1.trans hext2, hi2, fun _ => ?_⟩
              rw [Expr.abstract1, ← hD, ← hB]; exact heOrig.mono (hext1.trans hext2)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hpwLt : (a.exprPwCode e).toNat < 256 := by
                unfold ConIxArena.exprPwCode infoPwCode
                have : ((a.exprInfo e >>> (8 : UInt32)) &&& (0xFF : UInt32)).toNat ≤ (0xFF : UInt32).toNat := by
                  rw [UInt32.toNat_and]; exact Nat.and_le_right
                have hff : (0xFF : UInt32).toNat = 255 := by decide
                omega
              have hml := mkLam_spec ar2 ty' b' (a.exprPwCode e) epoch hi2 (hty'D.mono hext2) hb'D hpwLt
              rcases hr3 : ar2.mkLam ty' b' (a.exprPwCode e) epoch with ⟨ar3, id⟩
              rw [hr3] at hml; dsimp only at hml ⊢
              rw [Expr.abstract1]; exact ⟨(hext1.trans hext2).trans hml.1, hml.2.1, hml.2.2⟩
      | @forallE _ dom body Dom Body hr ht ha0 ha1 hdom hbody =>
        have heOrig : ExprDenotes a e (.forallE Dom Body { pw := decodePwCode8 (a.exprPwCode e) }) :=
          .forallE hr ht ha0 ha1 hdom hbody
        rw [ht, ha0, ha1]
        simp only [show (etagForallE == etagFVar) = false by decide,
          show (etagForallE == etagApp) = false by decide,
          show (etagForallE == etagLam) = false by decide,
          show (etagForallE == etagForallE) = true by decide, Bool.false_eq_true, ↓reduceIte]
        have hih1 := wmAbstract1_sound targetFVarId epoch fuel a depth dom hi hdom (by omega)
        rcases hr1 : wmAbstract1 targetFVarId epoch fuel a depth dom with ⟨ar1, ty'⟩
        rw [hr1] at hih1; dsimp only at hih1 ⊢
        obtain ⟨hext1, hi1, hok1⟩ := hih1
        cases hs1 : isSentinel32 ty' with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hty'D := hok1 hs1
          have hih2 := wmAbstract1_sound targetFVarId epoch fuel ar1 (depth + (1 : UInt32)) body hi1 (hbody.mono hext1) (by omega)
          rcases hr2 : wmAbstract1 targetFVarId epoch fuel ar1 (depth + (1 : UInt32)) body with ⟨ar2, b'⟩
          rw [hr2] at hih2; dsimp only at hih2 ⊢
          obtain ⟨hext2, hi2, hok2⟩ := hih2
          cases hs2 : isSentinel32 b' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext1.trans hext2, hi2, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hb'D := hok2 hs2; rw [hdSucc] at hb'D
            cases hsame : (ty' == dom && b' == body) with
            | true =>
              simp only [↓reduceIte]
              have ⟨htEq, hbEq⟩ := (Bool.and_eq_true _ _).mp hsame
              obtain rfl := (beqU32_eq_true _ _).mp htEq
              obtain rfl := (beqU32_eq_true _ _).mp hbEq
              have hD := (hdom.mono (hext1.trans hext2)).det (hty'D.mono hext2)
              have hB := (hbody.mono (hext1.trans hext2)).det hb'D
              refine ⟨hext1.trans hext2, hi2, fun _ => ?_⟩
              rw [Expr.abstract1, ← hD, ← hB]; exact heOrig.mono (hext1.trans hext2)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hpwLt : (a.exprPwCode e).toNat < 256 := by
                unfold ConIxArena.exprPwCode infoPwCode
                have : ((a.exprInfo e >>> (8 : UInt32)) &&& (0xFF : UInt32)).toNat ≤ (0xFF : UInt32).toNat := by
                  rw [UInt32.toNat_and]; exact Nat.and_le_right
                have hff : (0xFF : UInt32).toNat = 255 := by decide
                omega
              have hmf := mkForallE_spec ar2 ty' b' (a.exprPwCode e) epoch hi2 (hty'D.mono hext2) hb'D hpwLt
              rcases hr3 : ar2.mkForallE ty' b' (a.exprPwCode e) epoch with ⟨ar3, id⟩
              rw [hr3] at hmf; dsimp only at hmf ⊢
              rw [Expr.abstract1]; exact ⟨(hext1.trans hext2).trans hmf.1, hmf.2.1, hmf.2.2⟩
      | @letE _ ty ex v0 b0 Ty V B hr ht ha0 ha1 hex hx0 hx1 hty hv hb =>
        have heOrig : ExprDenotes a e (.letE Ty V B { nonDep := false }) :=
          .letE hr ht ha0 ha1 hex hx0 hx1 hty hv hb
        rw [ht, ha0, ha1, hx0, hx1]
        simp only [show (etagLetE == etagFVar) = false by decide,
          show (etagLetE == etagApp) = false by decide,
          show (etagLetE == etagLam) = false by decide,
          show (etagLetE == etagForallE) = false by decide,
          show (etagLetE == etagLetE) = true by decide, Bool.false_eq_true, ↓reduceIte]
        have hih1 := wmAbstract1_sound targetFVarId epoch fuel a depth ty hi hty (by omega)
        rcases hr1 : wmAbstract1 targetFVarId epoch fuel a depth ty with ⟨ar1, ty'⟩
        rw [hr1] at hih1; dsimp only at hih1 ⊢
        obtain ⟨hext1, hi1, hok1⟩ := hih1
        cases hs1 : isSentinel32 ty' with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hty'D := hok1 hs1
          have hih2 := wmAbstract1_sound targetFVarId epoch fuel ar1 depth v0 hi1 (hv.mono hext1) (by omega)
          rcases hr2 : wmAbstract1 targetFVarId epoch fuel ar1 depth v0 with ⟨ar2, v'⟩
          rw [hr2] at hih2; dsimp only at hih2 ⊢
          obtain ⟨hext2, hi2, hok2⟩ := hih2
          cases hs2 : isSentinel32 v' with
          | true =>
            simp only [↓reduceIte]
            exact ⟨hext1.trans hext2, hi2, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hv'D := hok2 hs2
            have hih3 := wmAbstract1_sound targetFVarId epoch fuel ar2 (depth + (1 : UInt32)) b0
              hi2 (hb.mono (hext1.trans hext2)) (by omega)
            rcases hr3 : wmAbstract1 targetFVarId epoch fuel ar2 (depth + (1 : UInt32)) b0 with ⟨ar3, b'⟩
            rw [hr3] at hih3; dsimp only at hih3 ⊢
            obtain ⟨hext3, hi3, hok3⟩ := hih3
            cases hs3 : isSentinel32 b' with
            | true =>
              simp only [↓reduceIte]
              exact ⟨(hext1.trans hext2).trans hext3, hi3, fun h => Bool.noConfusion (hs3.symm.trans h)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hb'D := hok3 hs3; rw [hdSucc] at hb'D
              cases hsame : (ty' == ty && v' == v0 && b' == b0) with
              | true =>
                simp only [↓reduceIte]
                have ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp hsame
                have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
                obtain rfl := (beqU32_eq_true _ _).mp h1
                obtain rfl := (beqU32_eq_true _ _).mp h2
                obtain rfl := (beqU32_eq_true _ _).mp h3
                have hext123 := (hext1.trans hext2).trans hext3
                have hT := (hty.mono hext123).det (hty'D.mono (hext2.trans hext3))
                have hV := (hv.mono hext123).det (hv'D.mono hext3)
                have hB := (hb.mono hext123).det hb'D
                refine ⟨hext123, hi3, fun _ => ?_⟩
                rw [Expr.abstract1, ← hT, ← hV, ← hB]; exact heOrig.mono hext123
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hml := mkLetE_spec ar3 ty' v' b' epoch hi3
                  (hty'D.mono (hext2.trans hext3)) (hv'D.mono hext3) hb'D
                rcases hr4 : ar3.mkLetE ty' v' b' epoch with ⟨ar4, id⟩
                rw [hr4] at hml; dsimp only at hml ⊢
                rw [Expr.abstract1]
                exact ⟨((hext1.trans hext2).trans hext3).trans hml.1, hml.2.1, hml.2.2⟩
      | @proj _ scid ex fidx sub Sub hr ht ha0 ha1 hex hx0 hx1 hsub =>
        have heOrig : ExprDenotes a e (.proj (a.env.keyOfCid scid) fidx.toNat Sub) :=
          .proj hr ht ha0 ha1 hex hx0 hx1 hsub
        rw [ht, ha0, ha1, hx0, hx1]
        simp only [show (etagProj == etagFVar) = false by decide,
          show (etagProj == etagApp) = false by decide,
          show (etagProj == etagLam) = false by decide,
          show (etagProj == etagForallE) = false by decide,
          show (etagProj == etagLetE) = false by decide,
          show (etagProj == etagProj) = true by decide, Bool.false_eq_true, ↓reduceIte]
        have hih := wmAbstract1_sound targetFVarId epoch fuel a depth sub hi hsub (by omega)
        rcases hr1 : wmAbstract1 targetFVarId epoch fuel a depth sub with ⟨ar1, sub'⟩
        rw [hr1] at hih; dsimp only at hih ⊢
        obtain ⟨hext1, hi1, hok1⟩ := hih
        cases hs1 : isSentinel32 sub' with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hsub'D := hok1 hs1
          cases hsame : (sub' == sub) with
          | true =>
            simp only [↓reduceIte]
            obtain rfl := (beqU32_eq_true _ _).mp hsame
            have hS := (hsub.mono hext1).det hsub'D
            refine ⟨hext1, hi1, fun _ => ?_⟩
            rw [Expr.abstract1, ← hS]; exact heOrig.mono hext1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hmp := mkProj_spec ar1 scid fidx sub' epoch hi1 hsub'D
            rcases hr2 : ar1.mkProj scid fidx sub' epoch with ⟨ar2, id⟩
            rw [hr2] at hmp; dsimp only at hmp ⊢
            rw [Expr.abstract1]
            refine ⟨hext1.trans hmp.1, hmp.2.1, fun hns => ?_⟩
            rw [← hext1.env_eq_get]; exact hmp.2.2 hns

/-! ### Spine Helpers (`ArgStackDenotes`, `unwindAppToStackLoop`, `rebuildArgsLoop`, `applyStackSliceLoop`, `telescopeSlotsAllNever`) -/

/-- `wm.argStack[base .. top)` denotes `args` in spine order (`args[0]` at `top - 1`,
`args[k]` at `top - 1 - k`, `args[args.length - 1]` at `base`). -/
@[expose] def ArgStackDenotes (a : ConIxArena) (wm : WmArea) (base top : UInt32)
    (args : List (Expr .anon)) : Prop :=
  base.toNat ≤ top.toNat ∧
  top.toNat ≤ wm.argSp.toNat ∧
  args.length = top.toNat - base.toNat ∧
  ∀ (k : Nat) (hk : k < args.length),
    ExprDenotes a (wm.argAt (top - (1 : UInt32) - UInt32.ofNat k)) args[k]

theorem ArgStackDenotes.mono {a a' : ConIxArena} (hext : ArenaExt a a')
    {wm : WmArea} {base top : UInt32} {args : List (Expr .anon)}
    (h : ArgStackDenotes a wm base top args) : ArgStackDenotes a' wm base top args :=
  ⟨h.1, h.2.1, h.2.2.1, fun k hk => (h.2.2.2 k hk).mono hext⟩

theorem ArgStackDenotes.agree {a : ConIxArena} {wm wm' : WmArea} {base top : UInt32}
    {args : List (Expr .anon)} (h : ArgStackDenotes a wm base top args)
    (htop : top.toNat ≤ wm'.argSp.toNat)
    (hkeep : ∀ idx : UInt32, idx.toNat < top.toNat → wm'.argAt idx = wm.argAt idx) :
    ArgStackDenotes a wm' base top args := by
  refine ⟨h.1, htop, h.2.2.1, fun k hk => ?_⟩
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hge1 : (1 : UInt32).toNat ≤ top.toNat := by have := h.1; have := h.2.2.1; omega
  have htopLt := UInt32.toNat_lt top
  have hlt : (top - (1 : UInt32) - UInt32.ofNat k).toNat < top.toNat := by
    have hkLe : (UInt32.ofNat k).toNat ≤ (top - (1 : UInt32)).toNat := by
      rw [u32_sub_toNat hge1, u32_ofNat_toNat (by have := h.1; have := h.2.2.1; omega)]; have := h.1; have := h.2.2.1; omega
    rw [u32_sub_toNat hkLe, u32_sub_toNat hge1, u32_ofNat_toNat (by have := h.1; have := h.2.2.1; omega)]
    omega
  rw [hkeep _ hlt]; exact h.2.2.2 k hk

theorem ArgStackDenotes.nil {a : ConIxArena} {wm : WmArea} {base : UInt32}
    (h : base.toNat ≤ wm.argSp.toNat) : ArgStackDenotes a wm base base [] :=
  ⟨Nat.le_refl _, h, by simp, fun _ hk => by simp at hk⟩

theorem mkAppN_append (f : Expr .anon) (as bs : List (Expr .anon)) :
    Expr.mkAppN f (as ++ bs) = Expr.mkAppN (Expr.mkAppN f as) bs := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem mkAppN_getAppFn_getAppArgs : ∀ e : Expr .anon,
    Expr.mkAppN e.getAppFn e.getAppArgs = e
  | .app f x => by
    rw [Expr.getAppFn, Expr.getAppArgs, mkAppN_append, mkAppN_getAppFn_getAppArgs f]; rfl
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _
  | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ _ | .proj _ _ _ => rfl

theorem unwindAppToStackLoop_spec (a : ConIxArena) :
    ∀ (fuel : Nat) (wm : WmArea) (e : ExprId) {E : Expr .anon},
      wm.WellFormed → ExprDenotes a e E →
      let (wm', head, ok) := unwindAppToStackLoop a fuel wm e
      wm'.WellFormed ∧
      wm'.argCap = wm.argCap ∧ wm'.envExprs = wm.envExprs ∧ wm'.envSp = wm.envSp ∧ wm'.envCap = wm.envCap ∧
      wm'.projStruct = wm.projStruct ∧ wm'.projField = wm.projField ∧ wm'.projArgMark = wm.projArgMark ∧
      wm'.projSp = wm.projSp ∧ wm'.projCap = wm.projCap ∧
      wm'.lvlBuf = wm.lvlBuf ∧ wm'.lvlSp = wm.lvlSp ∧ wm'.lvlCap = wm.lvlCap ∧
      wm.argSp.toNat ≤ wm'.argSp.toNat ∧
      (∀ idx : UInt32, idx.toNat < wm.argSp.toNat → wm'.argAt idx = wm.argAt idx) ∧
      (ok = true →
        ExprDenotes a head E.getAppFn ∧
        ArgStackDenotes a wm' wm.argSp wm'.argSp E.getAppArgs)
  | 0, wm, e, _, hwm, _ => by
    unfold unwindAppToStackLoop; dsimp only
    exact ⟨hwm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           Nat.le_refl _, fun _ _ => rfl, fun h => Bool.noConfusion h⟩
  | fuel + 1, wm, e, E, hwm, he => by
    unfold unwindAppToStackLoop
    cases happ : (a.exprTag e == etagApp) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnotApp : ∀ f x, E ≠ .app f x := by
        intro f x hEq; subst hEq
        cases he with
        | app _ ht _ _ _ _ => rw [ht] at happ; exact absurd happ (by decide)
      have hfn : E.getAppFn = E ∧ E.getAppArgs = [] := by
        cases E with
        | app f x => exact False.elim (hnotApp f x rfl)
        | _ => exact ⟨rfl, rfl⟩
      exact ⟨hwm, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
             trivial, trivial, trivial, Nat.le_refl _, fun _ _ => trivial,
             fun _ => ⟨hfn.1.symm ▸ he, hfn.2.symm ▸ ArgStackDenotes.nil (Nat.le_refl _)⟩⟩
    | true =>
      simp only [↓reduceIte]
      have htEq := (beqU32_eq_true _ _).mp happ
      cases he with
      | @app _ f x F X _ _ ha0 ha1 hf hx =>
        rw [ha0, ha1]
        have hp := WmArea.pushArg_spec hwm x
        rcases hrp : wm.pushArg x with ⟨wm1, ok1⟩
        rw [hrp] at hp; dsimp only at hp ⊢
        obtain ⟨hwm1, haC1, heS1, heSp1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hlB1, hlSp1, hlC1, hf1, ht1⟩ := hp
        cases ok1 with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          rw [hf1 rfl]
          exact ⟨hwm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                 Nat.le_refl _, fun _ _ => rfl, fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨haSp1, htop1, hkeep1⟩ := ht1 rfl
          have hih := unwindAppToStackLoop_spec a fuel wm1 f hwm1 hf
          rcases hru : unwindAppToStackLoop a fuel wm1 f with ⟨wm2, head, ok2⟩
          rw [hru] at hih; dsimp only at hih ⊢
          obtain ⟨hwm2, haC2, heS2, heSp2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, hlB2, hlSp2, hlC2, hle2, hkeep2, hok2⟩ := hih
          refine ⟨hwm2, haC2.trans haC1, heS2.trans heS1, heSp2.trans heSp1, heC2.trans heC1,
                  hpSt2.trans hpSt1, hpFd2.trans hpFd1, hpMk2.trans hpMk1, hpSp2.trans hpSp1, hpC2.trans hpC1,
                  hlB2.trans hlB1, hlSp2.trans hlSp1, hlC2.trans hlC1,
                  by omega, fun idx hidx => (hkeep2 idx (by omega)).trans (hkeep1 idx hidx), fun h2t => ?_⟩
          obtain ⟨hhead, hstack⟩ := hok2 h2t
          refine ⟨hhead, by omega, Nat.le_refl _, ?_, fun k hk => ?_⟩
          · simp only [Expr.getAppArgs, List.length_append, List.length_singleton, hstack.2.2.1]; omega
          · simp only [Expr.getAppArgs] at hk ⊢
            by_cases hlt : k < F.getAppArgs.length
            · rw [List.getElem_append_left hlt]; exact hstack.2.2.2 k hlt
            · have hkeq : k = F.getAppArgs.length := by simp at hk; omega
              subst hkeq
              rw [List.getElem_append_right (Nat.le_refl _)]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              have hidxEq : wm2.argSp - (1 : UInt32) - UInt32.ofNat F.getAppArgs.length = wm.argSp := by
                apply u32_eq_of_toNat_eq
                have h1 : (1 : UInt32).toNat = 1 := rfl
                have hlt32 := UInt32.toNat_lt wm2.argSp
                have hlen := hstack.2.2.1
                rw [u32_sub_toNat (by rw [u32_sub_toNat (by omega), u32_ofNat_toNat (by omega)]; omega),
                    u32_sub_toNat (by omega), u32_ofNat_toNat (by omega)]
                omega
              rw [hidxEq, hkeep2 wm.argSp (by omega), htop1]
              exact hx
      | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
        rw [htEq] at ht'; exact absurd ht' (by decide)

theorem rebuildArgsLoop_spec (argBase epoch : UInt32) :
    ∀ (fuel : Nat) (a : ConIxArena) (wm : WmArea) (acc : ExprId) {Acc : Expr .anon} {args : List (Expr .anon)},
      ArenaInv a → wm.WellFormed → ExprDenotes a acc Acc →
      ArgStackDenotes a wm argBase wm.argSp args →
      let (a', wm', res) := rebuildArgsLoop argBase epoch fuel a wm acc
      ArenaExt a a' ∧ ArenaInv a' ∧ wm'.WellFormed ∧
      wm'.argStack = wm.argStack ∧ wm'.argSp = argBase ∧ wm'.argCap = wm.argCap ∧
      wm'.envExprs = wm.envExprs ∧ wm'.envSp = wm.envSp ∧ wm'.envCap = wm.envCap ∧
      wm'.projStruct = wm.projStruct ∧ wm'.projField = wm.projField ∧ wm'.projArgMark = wm.projArgMark ∧
      wm'.projSp = wm.projSp ∧ wm'.projCap = wm.projCap ∧
      wm'.lvlBuf = wm.lvlBuf ∧ wm'.lvlSp = wm.lvlSp ∧ wm'.lvlCap = wm.lvlCap ∧
      (isSentinel32 res = false → ExprDenotes a' res (Expr.mkAppN Acc args))
  | 0, a, wm, _, _, _, hi, hwm, _, hst => by
    unfold rebuildArgsLoop; dsimp only
    exact ⟨ArenaExt.refl _, hi, WmArea.setArgSp_wf hwm (Nat.le_trans hst.1 hwm.1),
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
  | fuel + 1, a, wm, acc, Acc, args, hi, hwm, hacc, hst => by
    unfold rebuildArgsLoop
    cases hle : u32Le wm.argSp argBase with
    | true =>
      simp only [↓reduceIte]
      have hspEq : wm.argSp = argBase := u32_eq_of_toNat_eq (Nat.le_antisymm ((u32Le_eq_true _ _).mp hle) hst.1)
      have hnil : args = [] := List.eq_nil_of_length_eq_zero (by rw [hst.2.2.1, hspEq]; omega)
      subst hnil
      exact ⟨ArenaExt.refl _, hi, hwm, trivial, hspEq, trivial, trivial, trivial, trivial, trivial,
             trivial, trivial, trivial, trivial, trivial, trivial, trivial, fun _ => hacc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlt : argBase.toNat < wm.argSp.toNat := by
        by_cases h0 : argBase.toNat < wm.argSp.toNat
        · exact h0
        · exfalso; rw [(u32Le_eq_true _ _).mpr (by omega)] at hle; exact Bool.noConfusion hle
      have hne0 : wm.argSp ≠ (0 : UInt32) := fun hc => by
        have := congrArg UInt32.toNat hc; change wm.argSp.toNat = 0 at this; omega
      have hpop := WmArea.popArg_spec hwm hne0
      rcases hrp : wm.popArg with ⟨wm1, arg⟩
      rw [hrp] at hpop; dsimp only at hpop ⊢
      obtain ⟨hwm1, _, haSp1, hargEq, haS1, haC1, heS1, heSp1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hlB1, hlSp1, hlC1⟩ := hpop
      cases args with
      | nil => have := hst.2.2.1; simp at this; omega
      | cons a0 rest =>
        have hargD : ExprDenotes a arg a0 := by
          have h0 := hst.2.2.2 0 (by simp)
          have hsub0 : wm.argSp - (1 : UInt32) - UInt32.ofNat 0 = wm.argSp - (1 : UInt32) := by
            apply u32_eq_of_toNat_eq; rw [u32_sub_toNat (by simp)]; simp
          rw [hsub0, ← hargEq] at h0; exact h0
        have hma := mkApp_spec a acc arg epoch hi hacc hargD
        rcases hrm : a.mkApp acc arg epoch with ⟨a1, acc1⟩
        rw [hrm] at hma; dsimp only at hma ⊢
        obtain ⟨hext1, hi1, hok1⟩ := hma
        cases hs1 : isSentinel32 acc1 with
        | true =>
          simp only [↓reduceIte]
          exact ⟨hext1, hi1, WmArea.setArgSp_wf hwm1 (by rw [haC1]; exact Nat.le_trans hst.1 hwm.1),
                 haS1, rfl, haC1, heS1, heSp1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hlB1, hlSp1, hlC1,
                 fun h => Bool.noConfusion (hs1.symm.trans h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hst1 : ArgStackDenotes a1 wm1 argBase wm1.argSp rest := by
            refine ⟨by omega, Nat.le_refl _, by have := hst.2.2.1; simp at this; omega, fun k hk => ?_⟩
            have hidxEq : wm1.argSp - (1 : UInt32) - UInt32.ofNat k =
                wm.argSp - (1 : UInt32) - UInt32.ofNat (k + 1) := by
              apply u32_eq_of_toNat_eq
              have h1 : (1 : UInt32).toNat = 1 := rfl
              have hlt32 := UInt32.toNat_lt wm.argSp
              have hlen := hst.2.2.1; simp at hlen
              rw [u32_sub_toNat (by rw [u32_sub_toNat (by omega), u32_ofNat_toNat (by omega)]; omega),
                  u32_sub_toNat (by omega), u32_ofNat_toNat (by omega),
                  u32_sub_toNat (by rw [u32_sub_toNat (by omega), u32_ofNat_toNat (by omega)]; omega),
                  u32_sub_toNat (by omega), u32_ofNat_toNat (by omega)]
              omega
            have hkeep : wm1.argAt (wm1.argSp - (1 : UInt32) - UInt32.ofNat k) =
                wm.argAt (wm.argSp - (1 : UInt32) - UInt32.ofNat (k + 1)) := by
              rw [hidxEq]; unfold WmArea.argAt; rw [haS1]
            rw [hkeep]; exact (hst.2.2.2 (k + 1) (by simp; omega)).mono hext1
          have hih := rebuildArgsLoop_spec argBase epoch fuel a1 wm1 acc1 hi1 hwm1 (hok1 hs1) hst1
          rcases hrr : rebuildArgsLoop argBase epoch fuel a1 wm1 acc1 with ⟨a2, wm2, res⟩
          rw [hrr] at hih; dsimp only at hih ⊢
          obtain ⟨hext2, hi2, hwm2, haS2, haSp2, haC2, heS2, heSp2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, hlB2, hlSp2, hlC2, hok2⟩ := hih
          exact ⟨hext1.trans hext2, hi2, hwm2, haS2.trans haS1, haSp2, haC2.trans haC1,
                 heS2.trans heS1, heSp2.trans heSp1, heC2.trans heC1,
                 hpSt2.trans hpSt1, hpFd2.trans hpFd1, hpMk2.trans hpMk1, hpSp2.trans hpSp1, hpC2.trans hpC1,
                 hlB2.trans hlB1, hlSp2.trans hlSp1, hlC2.trans hlC1, hok2⟩

theorem applyStackSliceLoop_spec (wm : WmArea) (topIdx epoch : UInt32) {slice : List (Expr .anon)} :
    ∀ (rem k : Nat) (a : ConIxArena) (acc : ExprId) {Acc : Expr .anon},
      k + rem = slice.length → ArenaInv a → ExprDenotes a acc Acc →
      (∀ (j : Nat) (hj : j < slice.length), ExprDenotes a (wm.argAt (topIdx - UInt32.ofNat j)) slice[j]) →
      let (a', res) := applyStackSliceLoop wm topIdx epoch rem k a acc
      ArenaExt a a' ∧ ArenaInv a' ∧
      (isSentinel32 res = false → ExprDenotes a' res (Expr.mkAppN Acc (slice.drop k)))
  | 0, k, a, acc, Acc, heq, hi, hacc, _ => by
    unfold applyStackSliceLoop; dsimp only
    rw [List.drop_of_length_le (by omega)]
    exact ⟨ArenaExt.refl _, hi, fun _ => hacc⟩
  | rem + 1, k, a, acc, Acc, heq, hi, hacc, hden => by
    unfold applyStackSliceLoop; dsimp only
    have hklt : k < slice.length := by omega
    have hma := mkApp_spec a acc (wm.argAt (topIdx - UInt32.ofNat k)) epoch hi hacc (hden k hklt)
    rcases hrm : a.mkApp acc (wm.argAt (topIdx - UInt32.ofNat k)) epoch with ⟨a1, acc1⟩
    rw [hrm] at hma; dsimp only at hma ⊢
    obtain ⟨hext1, hi1, hok1⟩ := hma
    cases hs1 : isSentinel32 acc1 with
    | true =>
      simp only [↓reduceIte]
      exact ⟨hext1, hi1, fun h => Bool.noConfusion (hs1.symm.trans h)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hih := applyStackSliceLoop_spec wm topIdx epoch (slice := slice) rem (k + 1) a1 acc1
        (by omega) hi1 (hok1 hs1) (fun j hj => (hden j hj).mono hext1)
      rcases hrr : applyStackSliceLoop wm topIdx epoch rem (k + 1) a1 acc1 with ⟨a2, res⟩
      rw [hrr] at hih; dsimp only at hih ⊢
      refine ⟨hext1.trans hih.1, hih.2.1, fun hns => ?_⟩
      have hd := hih.2.2 hns
      rw [List.drop_eq_getElem_cons hklt]; exact hd

private def SyntacticAllNever : Nat → Expr .anon → Prop
  | 0, _ => True
  | n + 1, .forallE _ body mb => mb.pw.isNever = true ∧ SyntacticAllNever n body
  | _ + 1, _ => False

private theorem syntacticAllNever_instantiate1 (v : Expr .anon) :
    ∀ (n : Nat) (T : Expr .anon) (k : Nat),
      SyntacticAllNever n T → SyntacticAllNever n (T.instantiate1 v k)
  | 0, _, _, _ => trivial
  | n + 1, .forallE _ body _, k, ⟨hnev, hrest⟩ =>
    ⟨hnev, syntacticAllNever_instantiate1 v n body (k + 1) hrest⟩
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .app _ _, _, h
  | _ + 1, .lam _ _ _, _, h | _ + 1, .letE _ _ _ _, _, h | _ + 1, .proj _ _ _, _, h =>
    False.elim h

private theorem syntacticAllNever_to_khmCerts {env : Env .anon} {d : Nat} :
    ∀ (args : List (Expr .anon)) (T : Expr .anon),
      SyntacticAllNever args.length T → KhmCerts env d true T args
  | [], _, _ => .nil
  | arg :: rest, .forallE _ body _, ⟨hnev, hrest⟩ =>
    .skip rfl hnev (syntacticAllNever_to_khmCerts rest (body.instantiate1 arg 0)
      (syntacticAllNever_instantiate1 arg rest.length body 0 hrest))
  | _ :: _, .bvar _, h | _ :: _, .fvar _ _, h | _ :: _, .sort _, h
  | _ :: _, .const _ _, h | _ :: _, .lit _, h | _ :: _, .app _ _, h
  | _ :: _, .lam _ _ _, h | _ :: _, .letE _ _ _ _, h | _ :: _, .proj _ _ _, h =>
    False.elim h

private theorem telescopeSlotsAllNever_syntactic (a : ConIxArena) :
    ∀ (n : Nat) (ty : ExprId) {Ty : Expr .anon},
      ExprDenotes a ty Ty → telescopeSlotsAllNever a n ty = true →
      SyntacticAllNever n (zeta Ty)
  | 0, _, _, _, _ => trivial
  | n + 1, ty, Ty, hty, hnev => by
    unfold telescopeSlotsAllNever at hnev
    cases hcond : (a.exprTag ty == etagForallE && a.exprPwCode ty == pwCodeNever) with
    | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hnev
    | true =>
      simp only [hcond, ↓reduceIte] at hnev
      have ⟨ht, hpw⟩ := (Bool.and_eq_true _ _).mp hcond
      have htEq := (beqU32_eq_true _ _).mp ht
      have hpwEq := (beqU32_eq_true _ _).mp hpw
      cases hty with
      | @forallE _ dom body Dom Body _ _ ha0 ha1 hdom hbody =>
        rw [ha1] at hnev
        have hpwN : decodePwCode8 (a.exprPwCode ty) = .never := by rw [hpwEq]; rfl
        simp only [zeta, hpwN]
        exact ⟨rfl, telescopeSlotsAllNever_syntactic a n body hbody hnev⟩
      | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
        rw [htEq] at ht'; exact absurd ht' (by decide)

theorem telescopeSlotsAllNever_sound {env : Env .anon} {d : Nat} (a : ConIxArena)
    (n : Nat) (ty : ExprId) {Ty : Expr .anon} (args : List (Expr .anon))
    (hlen : args.length = n) (hty : ExprDenotes a ty Ty)
    (hnev : telescopeSlotsAllNever a n ty = true) :
    KhmCerts env d true (zeta Ty) (args.map zeta) :=
  syntacticAllNever_to_khmCerts (args.map zeta) (zeta Ty)
    (by rw [List.length_map, hlen]; exact telescopeSlotsAllNever_syntactic a n ty hty hnev)

/-! ## 7. `CapsSound`, `EnvSim`, & Krivine Head Machine (`wmRunLoop` / `wmRun`) Soundness -/

/-! ### 7.1 `CapsSound`, `EnvSim`, `WmFullStateInv`, & `KhmRedLE` Algebra -/

/-- Capability snapshot soundness for `(lim, caps)` against `(ce, envAt)`. -/
structure CapsSound (ce : ConIxEnv) (envAt : UInt32 → Env .anon) (lim caps : UInt32) : Prop where
  natLit   : capsHasNat caps = true →
      natLitSupported (envAt lim) = true ∧ ce.consts.isVisibleAt cidNatSucc lim = true
  strLit   : capsHasStr caps = true →
      strLitSupported (envAt lim) = true
  punit    : capsHasPUnit caps = true →
      ∀ us : List Level, isUnitLikeTy (envAt lim) (.const punitName us) = true
  natOp    : ∀ cid : ConstId,
      natOpIdxOfCid cid ≠ notFound32 →
      capsHasNatOp caps (natOpIdxOfCid cid) = true →
      ce.consts.isVisibleAt cid lim = true →
      natOpStored (envAt lim) (ce.keyOfCid cid) = true

/-- Simulation relation between an immutable `PhaseA` `ConIxEnv` and a monotone family
of `IxCK` prefix environments `envAt : UInt32 → Env .anon`.
Captures the exact Phase-A / Ingress contract for Track 2 & Track 3 composition. -/
structure EnvSim (ce : ConIxEnv) (envAt : UInt32 → Env .anon) : Prop where
  envMono      : ∀ {l₁ l₂ : UInt32}, l₁.toNat ≤ l₂.toNat → EnvExt (envAt l₁) (envAt l₂)
  storeNoLetE  : ∀ lim : UInt32, StoreNoLetE (envAt lim)
  storeClosed  : ∀ lim : UInt32, StoreClosed (envAt lim)
  pinnedRoles  : ∀ (cid : ConstId) (r : Ix.Kernel.Role), cidToRole? cid = some r → ce.keyOfCid cid = .role r
  constInfo    : ∀ {cid lim : UInt32},
      ce.consts.isVisibleAt cid lim = true →
      ce.consts.typeIdAt cid ≠ nullHandle →
      ∃ (ci : ConstantInfo .anon) (TyRaw : Expr .anon),
        (envAt lim).find? (ce.keyOfCid cid) = some ci ∧
        ci.isTowerEntry = false ∧
        ci.toConstantVal.levelParams.length = (cmetaNumLvls (ce.consts.meta0At cid)).toNat ∧
        NoLetE TyRaw ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a → ExprDenotes a (ce.consts.typeIdAt cid) TyRaw) ∧
        (∀ us : List Level, us.length = ci.toConstantVal.levelParams.length →
          TyRaw.instantiateLevelParams (List.range us.length) us =
            ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
  defnUnfold   : ∀ {cid lim : UInt32},
      ce.consts.isVisibleAt cid lim = true →
      cmetaKind (ce.consts.meta0At cid) = ckindDefn →
      cmetaCanUnfold (ce.consts.meta0At cid) = true →
      ce.consts.valAt cid ≠ nullHandle →
      ∃ (cv : ConstantVal .anon) (val : Expr .anon) (hint : Ix.Kernel.ReducibilityHint) (ValRaw : Expr .anon),
        (envAt lim).find? (ce.keyOfCid cid) = some (.defnInfo cv val hint) ∧
        cv.levelParams.length = (cmetaNumLvls (ce.consts.meta0At cid)).toNat ∧
        NoLetE ValRaw ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a → ExprDenotes a (ce.consts.valAt cid) ValRaw) ∧
        (∀ us : List Level, us.length = cv.levelParams.length →
          ValRaw.instantiateLevelParams (List.range us.length) us =
            val.instantiateLevelParams cv.levelParams us)
  projTable    : ∀ {structCid fieldIdx lim : UInt32},
      ce.consts.isVisibleAt structCid lim = true →
      let tblIdx := ce.consts.aux1At structCid
      tblIdx ≠ (0 : UInt32) → tblIdx.toNat < ce.projTbls.structCid.size →
      let ti := tblIdx.toNat
      let numFields := (ce.projTbls.numFields.getD ti 0) ||| 0
      fieldIdx.toNat < numFields.toNat →
      let ctorCid := (ce.projTbls.ctorCid.getD ti 0) ||| 0
      let numParams := (ce.projTbls.numParams.getD ti 0) ||| 0
      let numLvls := (ce.projTbls.numLvls.getD ti 0) ||| 0
      let structSort := (ce.projTbls.structSort.getD ti 0) ||| 0
      let gIdx := ((ce.projTbls.guardStart.getD ti 0) ||| 0).toNat + fieldIdx.toNat
      let guardLvl := (ce.projTbls.guards.getD gIdx 0) ||| 0
      let bIdx := ((ce.projTbls.bodyStart.getD ti 0) ||| 0).toNat + fieldIdx.toNat
      let bodyId := (ce.projTbls.bodies.getD bIdx nullHandle) ||| 0
      ∃ (entry : ProjEntry .anon) (BodyRaw : Expr .anon),
        (envAt lim).findProj? (ce.keyOfCid structCid) fieldIdx.toNat = some entry ∧
        entry.ctor = ce.keyOfCid ctorCid ∧
        entry.numParams = numParams.toNat ∧
        entry.numFields = numFields.toNat ∧
        numParams.toNat + numFields.toNat < 2 ^ 32 ∧
        entry.levelParams.length = numLvls.toNat ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a →
          ∃ gL : Level, LvlDenotes a guardLvl gL ∧
            (Level.isEquiv entry.structSort .zero = some true →
              a.lvlIsAlwaysZero structSort = true ∧
              ∀ us : List Level, us.length = numLvls.toNat →
                LevelEquiv (Level.subst (List.range us.length) us gL)
                  (Level.subst entry.levelParams us entry.fieldSort))) ∧
        NoLetE BodyRaw ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a → ExprDenotes a bodyId BodyRaw) ∧
        (∀ us : List Level, us.length = numLvls.toNat →
          BodyRaw.instantiateLevelParams (List.range us.length) us =
            entry.body.instantiateLevelParams entry.levelParams us)
  projCtorInfo : ∀ {structCid fieldIdx lim : UInt32},
      ce.consts.isVisibleAt structCid lim = true →
      let tblIdx := ce.consts.aux1At structCid
      tblIdx ≠ (0 : UInt32) → tblIdx.toNat < ce.projTbls.structCid.size →
      let ti := tblIdx.toNat
      let ctorCid := (ce.projTbls.ctorCid.getD ti 0) ||| 0
      let numFields := (ce.projTbls.numFields.getD ti 0) ||| 0
      let numLvls := (ce.projTbls.numLvls.getD ti 0) ||| 0
      fieldIdx.toNat < numFields.toNat →
      ce.consts.isVisibleAt ctorCid lim = true →
      ∃ (cvC : ConstantVal .anon) (nP nF : Nat) (CtorTyRaw : Expr .anon),
        (envAt lim).find? (ce.keyOfCid ctorCid) = some (.ctorInfo cvC nP nF) ∧
        cvC.levelParams.length = numLvls.toNat ∧
        NoLetE CtorTyRaw ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a → ExprDenotes a (ce.consts.typeIdAt ctorCid) CtorTyRaw) ∧
        (∀ us : List Level, us.length = numLvls.toNat →
          CtorTyRaw.instantiateLevelParams (List.range us.length) us =
            cvC.type.instantiateLevelParams cvC.levelParams us)
  recRulePlain : ∀ {recCid lim : UInt32} {ri : Nat},
      ce.consts.isVisibleAt recCid lim = true →
      cmetaKind (ce.consts.meta0At recCid) = ckindRec →
      let aux0 := ce.consts.aux0At recCid
      let rulesSlice := ce.consts.aux1At recCid
      let rStart := recRulesStart rulesSlice
      let rCount := recRulesCount rulesSlice
      rStart ≤ ri → ri < rStart + rCount →
      let ctorCid := (ce.recRules.ctorCid.getD ri 0) ||| 0
      let rFlags := (ce.recRules.flags.getD ri 0) ||| 0
      let ctorParams := (ce.recRules.ctorParams.getD ri 0) ||| 0
      let nfields := (ce.recRules.nfields.getD ri 0) ||| 0
      let rhsRaw := (ce.recRules.rhs.getD ri nullHandle) ||| 0
      ce.consts.isVisibleAt ctorCid lim = true →
      (rFlags &&& rflagInert) = (0 : UInt32) →
      (rFlags &&& rflagPlain) ≠ (0 : UInt32) →
      ∃ (cv : ConstantVal .anon) (rules : List (RecRule .anon))
        (rl : RecRule .anon) (cvj : ConstantVal .anon) (cnP cnF : Nat)
        (RecTyRaw CtorTyRaw RhsRaw : Expr .anon),
        (envAt lim).find? (ce.keyOfCid recCid) = some (.recInfo cv (hi16 aux0).toNat (lo16 aux0).toNat rules) ∧
        cv.levelParams.length = (cmetaNumLvls (ce.consts.meta0At recCid)).toNat ∧
        (envAt lim).find? (ce.keyOfCid ctorCid) = some (.ctorInfo cvj cnP cnF) ∧
        cvj.levelParams.length = (cmetaNumLvls (ce.consts.meta0At ctorCid)).toNat ∧
        rules.find? (fun r' => r'.ctor == ce.keyOfCid ctorCid) = some rl ∧
        rl.ctorParams = ctorParams.toNat ∧
        rl.nfields = nfields.toNat ∧
        ctorParams.toNat ≤ (lo16 aux0).toNat ∧
        (lo16 aux0).toNat ≤ (hi16 aux0).toNat ∧
        ctorParams.toNat + nfields.toNat < 2 ^ 32 ∧
        rl.fire = .plain ∧
        ((rFlags &&& rflagParamsBlind) ≠ (0 : UInt32) → rl.paramsBlind = true) ∧
        (cvj.levelParams.length ≤ cv.levelParams.length →
          cv.levelParams.length - cvj.levelParams.length ≤ 1 →
          ∀ (us : List Level), us.length = cv.levelParams.length →
          ∀ (j : Nat) (hj : j < cvj.levelParams.length),
            Level.subst cv.levelParams us (.param cvj.levelParams[j]) =
              us[cv.levelParams.length - cvj.levelParams.length + j]!) ∧
        NoLetE RecTyRaw ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a → ExprDenotes a (ce.consts.typeIdAt recCid) RecTyRaw) ∧
        (∀ us : List Level, us.length = cv.levelParams.length →
          RecTyRaw.instantiateLevelParams (List.range us.length) us =
            cv.type.instantiateLevelParams cv.levelParams us) ∧
        NoLetE CtorTyRaw ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a → ExprDenotes a (ce.consts.typeIdAt ctorCid) CtorTyRaw) ∧
        (∀ us : List Level, us.length = cvj.levelParams.length →
          CtorTyRaw.instantiateLevelParams (List.range us.length) us =
            cvj.type.instantiateLevelParams cvj.levelParams us) ∧
        NoLetE RhsRaw ∧
        (∀ a : ConIxArena, a.env = ce → ArenaInv a → ExprDenotes a rhsRaw RhsRaw) ∧
        (∀ us : List Level, us.length = cv.levelParams.length →
          RhsRaw.instantiateLevelParams (List.range us.length) us =
            rl.rhs.instantiateLevelParams cv.levelParams us)
  proofFastConst : ∀ {cid lim : UInt32} {us : List Level} {e : Expr .anon},
      ce.consts.isVisibleAt cid lim = true →
      (cmetaPropFlags (ce.consts.meta0At cid) &&& pflagAlwaysProp) ≠ (0 : UInt32) →
      us.length = (cmetaNumLvls (ce.consts.meta0At cid)).toNat →
      NoLetE e → e.getAppFn = .const (ce.keyOfCid cid) us →
      isProofFast (envAt lim).find? e = true
  typeSortPropConst : ∀ {dcid lim : UInt32} {dus : List Level} {dom : Expr .anon},
      ce.consts.isVisibleAt dcid lim = true →
      (cmetaPropFlags (ce.consts.meta0At dcid) &&& pflagTypeAlwaysZero) ≠ (0 : UInt32) →
      cmetaTypeArity (ce.consts.meta0At dcid) ≠ (0xFFFF : UInt32) →
      NoLetE dom → dom.getAppFn = .const (ce.keyOfCid dcid) dus →
      dom.numArgs = (cmetaTypeArity (ce.consts.meta0At dcid)).toNat →
      dus.length = (cmetaNumLvls (ce.consts.meta0At dcid)).toNat →
      Ix.Kernel.typeSortPW (envAt lim).find? dom = some (.ifAllZero [])

/-- Complete state invariant for `WmState`. -/
structure WmFullStateInv (envAt : UInt32 → Env .anon) (st : WmState) : Prop where
  arenaInv   : ArenaInv st.arena
  wmWF       : st.wm.WellFormed
  lvlCache   : LvlLeqCacheInv st.arena st.curEpoch st.lvlLeqC
  envSim     : EnvSim st.arena.env envAt
  capsSound  : CapsSound st.arena.env envAt st.taskLimit st.taskCaps
  readLimLe  : st.maxReadLim.toNat ≤ st.taskLimit.toNat

theorem WmFullStateInv.toLvl {envAt : UInt32 → Env .anon} {st : WmState}
    (h : WmFullStateInv envAt st) : WmLvlStateInv st :=
  ⟨h.arenaInv.lvlInv, h.lvlCache⟩

theorem WmFullStateInv.withArena {envAt : UInt32 → Env .anon} {st : WmState} {a' : ConIxArena}
    (h : WmFullStateInv envAt st) (hext : ArenaExt st.arena a') (hi' : ArenaInv a') :
    WmFullStateInv envAt { st with arena := a' } :=
  ⟨hi', h.wmWF, lvlLeqCacheInv_mono hext h.lvlCache,
   hext.env_eq_get ▸ h.envSim, hext.env_eq_get ▸ h.capsSound, h.readLimLe⟩

theorem WmFullStateInv.withWm {envAt : UInt32 → Env .anon} {st : WmState} {wm' : WmArea}
    (h : WmFullStateInv envAt st) (hwm' : wm'.WellFormed) :
    WmFullStateInv envAt { st with wm := wm' } :=
  ⟨h.arenaInv, hwm', h.lvlCache, h.envSim, h.capsSound, h.readLimLe⟩

theorem WmFullStateInv.withArenaWm {envAt : UInt32 → Env .anon} {st : WmState}
    {a' : ConIxArena} {wm' : WmArea}
    (h : WmFullStateInv envAt st) (hext : ArenaExt st.arena a') (hi' : ArenaInv a')
    (hwm' : wm'.WellFormed) :
    WmFullStateInv envAt { st with arena := a', wm := wm' } :=
  ⟨hi', hwm', lvlLeqCacheInv_mono hext h.lvlCache,
   hext.env_eq_get ▸ h.envSim, hext.env_eq_get ▸ h.capsSound, h.readLimLe⟩

theorem WmFullStateInv.ofLvlState {envAt : UInt32 → Env .anon} {st st' : WmState}
    (h : WmFullStateInv envAt st) (hext : ArenaExt st.arena st'.arena)
    (hexpr : st'.arena.scratchExprs = st.arena.scratchExprs)
    (hwm : st'.wm = st.wm) (htl : st'.taskLimit = st.taskLimit)
    (htc : st'.taskCaps = st.taskCaps) (hmr : st'.maxReadLim = st.maxReadLim)
    (hlvl : WmLvlStateInv st') :
    WmFullStateInv envAt st' :=
  ⟨arenaInv_of_same_exprCount h.arenaInv hext hlvl.1 (by rw [hexpr]; exact h.arenaInv.sizesOk) (by rw [hexpr]),
   hwm ▸ h.wmWF, hlvl.2, hext.env_eq_get ▸ h.envSim,
   htl ▸ htc ▸ hext.env_eq_get ▸ h.capsSound, hmr ▸ htl ▸ h.readLimLe⟩

theorem noteReadLim_spec {envAt : UInt32 → Env .anon} {st : WmState} {lim : UInt32}
    (h : WmFullStateInv envAt st) (hle : lim.toNat ≤ st.taskLimit.toNat) :
    let st' := st.noteReadLim lim
    st'.arena = st.arena ∧ st'.wm = st.wm ∧ st'.lvlLeqC = st.lvlLeqC ∧
    st'.curEpoch = st.curEpoch ∧ st'.taskLimit = st.taskLimit ∧ st'.taskCaps = st.taskCaps ∧
    st.maxReadLim.toNat ≤ st'.maxReadLim.toNat ∧
    lim.toNat ≤ st'.maxReadLim.toNat ∧
    WmFullStateInv envAt st' := by
  unfold WmState.noteReadLim
  cases hle0 : u32Le lim st.maxReadLim with
  | true =>
    simp only [↓reduceIte]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
           Nat.le_refl _, (u32Le_eq_true _ _).mp hle0, h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : st.maxReadLim.toNat < lim.toNat := by
      by_cases h0 : st.maxReadLim.toNat < lim.toNat
      · exact h0
      · exfalso; rw [(u32Le_eq_true _ _).mpr (by omega)] at hle0; exact Bool.noConfusion hle0
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
           by omega, Nat.le_refl _, ⟨h.arenaInv, h.wmWF, h.lvlCache, h.envSim, h.capsSound, hle⟩⟩

theorem isVisibleAt_mono {cs : ConstSoA} {cid l₁ l₂ : UInt32}
    (hvis : cs.isVisibleAt cid l₁ = true) (hle : l₁.toNat ≤ l₂.toNat) :
    cs.isVisibleAt cid l₂ = true := by
  unfold ConstSoA.isVisibleAt at hvis ⊢
  have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hvis
  rw [h1, Bool.true_and]
  have hlt := (u32Lt_eq_true _ _).mp h2
  exact (u32Lt_eq_true _ _).mpr (by omega)

theorem declLimit_succ_le_of_visible {cs : ConstSoA} {cid lim : UInt32}
    (hvis : cs.isVisibleAt cid lim = true) :
    (cs.declLimitAt cid + (1 : UInt32)).toNat = (cs.declLimitAt cid).toNat + 1 ∧
    (cs.declLimitAt cid + (1 : UInt32)).toNat ≤ lim.toNat := by
  unfold ConstSoA.isVisibleAt at hvis
  have hlt : (cs.declLimitAt cid).toNat < lim.toNat := (u32Lt_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hvis).2
  have hlt32 := UInt32.toNat_lt lim
  have hadd : (cs.declLimitAt cid + (1 : UInt32)).toNat = (cs.declLimitAt cid).toNat + 1 := by
    rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hadd, by omega⟩

theorem isVisibleAt_of_declLimit_succ_le {cs : ConstSoA} {cid lim₁ lim₂ : UInt32}
    (hvis : cs.isVisibleAt cid lim₁ = true)
    (hle : (cs.declLimitAt cid + (1 : UInt32)).toNat ≤ lim₂.toNat) :
    cs.isVisibleAt cid lim₂ = true := by
  have ⟨hadd, _⟩ := declLimit_succ_le_of_visible hvis
  unfold ConstSoA.isVisibleAt at hvis ⊢
  rw [((Bool.and_eq_true _ _).mp hvis).1, Bool.true_and]
  exact (u32Lt_eq_true _ _).mpr (by omega)

/-- Head reduction modulo `LevelEquivExpr` (on `zeta`-expanded terms):
`KhmRedLE env d E₁ E₂` means `∃ K, KhmRed env d (zeta E₁) K ∧ LevelEquivExpr K (zeta E₂)`. -/
@[expose] def KhmRedLE (env : Env .anon) (d : Nat) (E₁ E₂ : Expr .anon) : Prop :=
  ∃ K : Expr .anon, KhmRed env d (zeta E₁) K ∧ LevelEquivExpr K (zeta E₂)

theorem KhmRedLE.refl {env : Env .anon} {d : Nat} (E : Expr .anon) : KhmRedLE env d E E :=
  ⟨zeta E, .refl, noLetE_levelEquiv_refl (noLetE_zeta E)⟩

theorem KhmRedLE.of_red {env : Env .anon} {d : Nat} {E₁ E₂ : Expr .anon}
    (h : KhmRed env d (zeta E₁) (zeta E₂)) : KhmRedLE env d E₁ E₂ :=
  ⟨zeta E₂, h, noLetE_levelEquiv_refl (noLetE_zeta E₂)⟩

theorem KhmRedLE.of_eq_zeta {env : Env .anon} {d : Nat} {E₁ E₂ : Expr .anon}
    (h : zeta E₁ = zeta E₂) : KhmRedLE env d E₁ E₂ :=
  ⟨zeta E₂, h ▸ .refl, noLetE_levelEquiv_refl (noLetE_zeta E₂)⟩

theorem KhmRedLE.trans {env : Env .anon} (hnl : StoreNoLetE env) {d : Nat} {E₁ E₂ E₃ : Expr .anon}
    (h1 : KhmRedLE env d E₁ E₂) (h2 : KhmRedLE env d E₂ E₃) : KhmRedLE env d E₁ E₃ := by
  obtain ⟨K₁, hr1, heq1⟩ := h1
  obtain ⟨K₂, hr2, heq2⟩ := h2
  obtain ⟨K₂', hK2E, hr2'⟩ := khmRed_levelEquiv hnl hr2 heq1.symm
  exact ⟨K₂', .trans hr1 hr2', hK2E.symm.trans heq2⟩

theorem KhmRedLE.appFn {env : Env .anon} {d : Nat} {F₁ F₂ A : Expr .anon}
    (h : KhmRedLE env d F₁ F₂) : KhmRedLE env d (.app F₁ A) (.app F₂ A) := by
  obtain ⟨K, hr, heq⟩ := h
  exact ⟨.app K (zeta A), .appFn hr, .app heq (noLetE_levelEquiv_refl (noLetE_zeta A))⟩

theorem KhmRedLE.projArg {env : Env .anon} {d : Nat} {sn : Key .anon} {i : Nat} {E₁ E₂ : Expr .anon}
    (h : KhmRedLE env d E₁ E₂) : KhmRedLE env d (.proj sn i E₁) (.proj sn i E₂) := by
  obtain ⟨K, hr, heq⟩ := h
  exact ⟨.proj sn i K, .projArg hr, .proj heq⟩

theorem zeta_mkAppN (f : Expr .anon) (args : List (Expr .anon)) :
    zeta (Expr.mkAppN f args) = Expr.mkAppN (zeta f) (args.map zeta) := by
  induction args generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem khmRed_mkAppN_fn {env : Env .anon} {d : Nat} {f₁ f₂ : Expr .anon}
    (h : KhmRed env d f₁ f₂) (args : List (Expr .anon)) :
    KhmRed env d (Expr.mkAppN f₁ args) (Expr.mkAppN f₂ args) := by
  induction args generalizing f₁ f₂ with
  | nil => exact h
  | cons a as ih => exact ih (.appFn h)

theorem KhmRedLE.mkAppN_fn {env : Env .anon} {d : Nat} {F₁ F₂ : Expr .anon}
    (h : KhmRedLE env d F₁ F₂) (args : List (Expr .anon)) :
    KhmRedLE env d (Expr.mkAppN F₁ args) (Expr.mkAppN F₂ args) := by
  induction args generalizing F₁ F₂ with
  | nil => exact h
  | cons a as ih => exact ih h.appFn

private theorem getAppFn_mkAppN_const (c : Key .anon) (us : List Level) (args : List (Expr .anon)) :
    (Expr.mkAppN (.const c us) args).getAppFn = .const c us := by
  have aux : ∀ (f : Expr .anon) (as : List (Expr .anon)), (Expr.mkAppN f as).getAppFn = f.getAppFn := by
    intro f as; induction as generalizing f with
    | nil => rfl
    | cons a as ih => exact ih (.app f a)
  exact aux (.const c us) args

private theorem getAppArgs_mkAppN_const (c : Key .anon) (us : List Level) (args : List (Expr .anon)) :
    (Expr.mkAppN (.const c us) args).getAppArgs = args := by
  have aux : ∀ (f : Expr .anon) (as : List (Expr .anon)),
      (Expr.mkAppN f as).getAppArgs = f.getAppArgs ++ as := by
    intro f as; induction as generalizing f with
    | nil => simp [Expr.mkAppN]
    | cons a as ih =>
      rw [Expr.mkAppN, ih (.app f a), Expr.getAppArgs, List.append_assoc]; rfl
  simpa [Expr.getAppArgs] using aux (.const c us) args

private theorem levelEquivExpr_noLetE_right {a b : Expr .anon} (h : LevelEquivExpr a b) : NoLetE b := by
  induction h with
  | bvar | sort _ | const _ | lit => trivial
  | fvar _ ih => exact ih
  | app _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | lam _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | forallE _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | proj _ ih => exact ih

private theorem levelEquivExprList_refl_zeta (xs : List (Expr .anon)) :
    LevelEquivExpr.LevelEquivExprList (xs.map zeta) (xs.map zeta) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (noLetE_levelEquiv_refl (noLetE_zeta x)) ih

private theorem u32Max_le_left (a b : UInt32) : a.toNat ≤ (u32Max a b).toNat := by
  unfold u32Max; cases hb : u32Le a b with
  | true => simp only [↓reduceIte]; exact (u32Le_eq_true _ _).mp hb
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _

private theorem u32Max_le_right (a b : UInt32) : b.toNat ≤ (u32Max a b).toNat := by
  unfold u32Max; cases hb : u32Le a b with
  | true => simp only [↓reduceIte]; exact Nat.le_refl _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : b.toNat ≤ a.toNat
    · exact h0
    · exfalso; rw [(u32Le_eq_true _ _).mpr (by omega)] at hb; exact Bool.noConfusion hb

/-! ### 7.2 Projection Continuation Stack (`ProjStackDenotes`) -/

/-- `ProjStackDenotes a wm projBase topP rootArgBase argBase ctx` means `wm.projStack[projBase .. topP)`
and the nested argument slices in `wm.argStack[rootArgBase .. argBase)` form the evaluation context
`ctx : Expr .anon → Expr .anon` wrapping the current inner term. -/
inductive ProjStackDenotes (a : ConIxArena) (wm : WmArea) (projBase rootArgBase : UInt32) :
    UInt32 → UInt32 → (Expr .anon → Expr .anon) → Prop where
  | nil :
      projBase.toNat ≤ wm.projSp.toNat →
      rootArgBase.toNat ≤ wm.argSp.toNat →
      ProjStackDenotes a wm projBase rootArgBase projBase rootArgBase id
  | cons {topP outerArgBase argBase : UInt32} {outerArgs : List (Expr .anon)}
      {outerCtx : Expr .anon → Expr .anon} :
      projBase.toNat ≤ topP.toNat →
      topP.toNat < wm.projSp.toNat →
      rootArgBase.toNat ≤ outerArgBase.toNat →
      outerArgBase.toNat ≤ argBase.toNat →
      argBase.toNat ≤ wm.argSp.toNat →
      ArgStackDenotes a wm outerArgBase argBase outerArgs →
      ((wm.projArgMark.getD topP.toNat 0) ||| 0) = outerArgBase →
      ProjStackDenotes a wm projBase rootArgBase topP outerArgBase outerCtx →
      ProjStackDenotes a wm projBase rootArgBase (topP + (1 : UInt32)) argBase
        (fun inner =>
          let structCid := (wm.projStruct.getD topP.toNat 0) ||| 0
          let fieldIdx := ((wm.projField.getD topP.toNat 0) ||| 0) &&& (0x7FFFFFFF : UInt32)
          outerCtx (Expr.mkAppN (.proj (a.env.keyOfCid structCid) fieldIdx.toNat inner) outerArgs))

theorem ProjStackDenotes.bounds {a : ConIxArena} {wm : WmArea}
    {projBase rootArgBase topP argBase : UInt32} {ctx : Expr .anon → Expr .anon}
    (h : ProjStackDenotes a wm projBase rootArgBase topP argBase ctx) :
    projBase.toNat ≤ topP.toNat ∧ topP.toNat ≤ wm.projSp.toNat ∧
    rootArgBase.toNat ≤ argBase.toNat ∧ argBase.toNat ≤ wm.argSp.toNat := by
  cases h with
  | nil h1 h2 => exact ⟨Nat.le_refl _, h1, Nat.le_refl _, h2⟩
  | @cons topP0 _ _ _ _ h1 h2 h3 h4 h5 _ _ _ =>
    have hlt32 := UInt32.toNat_lt wm.projSp
    have hadd : (topP0 + (1 : UInt32)).toNat = topP0.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega, by omega, h5⟩

theorem ProjStackDenotes.mono {a a' : ConIxArena} (hext : ArenaExt a a')
    {wm : WmArea} {projBase rootArgBase topP argBase : UInt32} {ctx : Expr .anon → Expr .anon}
    (h : ProjStackDenotes a wm projBase rootArgBase topP argBase ctx) :
    ProjStackDenotes a' wm projBase rootArgBase topP argBase ctx := by
  induction h with
  | nil h1 h2 => exact .nil h1 h2
  | cons h1 h2 h3 h4 h5 hargs hmk _ ih =>
    rw [← hext.env_eq_get]
    exact .cons h1 h2 h3 h4 h5 (hargs.mono hext) hmk ih

theorem ProjStackDenotes.agree {a : ConIxArena} {wm wm' : WmArea}
    {projBase rootArgBase topP argBase : UInt32} {ctx : Expr .anon → Expr .anon}
    (h : ProjStackDenotes a wm projBase rootArgBase topP argBase ctx)
    (hprojSp : topP.toNat ≤ wm'.projSp.toNat)
    (hargSp : argBase.toNat ≤ wm'.argSp.toNat)
    (hargKeep : ∀ idx : UInt32, idx.toNat < argBase.toNat → wm'.argAt idx = wm.argAt idx)
    (hprojKeep : ∀ idx : Nat, idx < topP.toNat →
      wm'.projStruct.getD idx 0 = wm.projStruct.getD idx 0 ∧
      wm'.projField.getD idx 0 = wm.projField.getD idx 0 ∧
      wm'.projArgMark.getD idx 0 = wm.projArgMark.getD idx 0) :
    ProjStackDenotes a wm' projBase rootArgBase topP argBase ctx := by
  induction h with
  | nil _ _ => exact .nil hprojSp hargSp
  | @cons topP0 outerAB ab outerArgs outerCtx h1 h2 h3 h4 _ hargs hmk _ ih =>
    have hlt32 := UInt32.toNat_lt wm.projSp
    have hadd : (topP0 + (1 : UInt32)).toNat = topP0.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have htopLt : topP0.toNat < (topP0 + (1 : UInt32)).toNat := by omega
    have ⟨hS, hF, hM⟩ := hprojKeep topP0.toNat htopLt
    have hih := ih (by omega) (by omega)
      (fun idx hidx => hargKeep idx (by omega))
      (fun idx hidx => hprojKeep idx (by omega))
    have hres := ProjStackDenotes.cons h1 (by omega) h3 h4 hargSp
      (hargs.agree hargSp hargKeep) (by rw [hM]; exact hmk) hih
    simpa only [hS, hF] using hres

private theorem fVarsOrdered_levelEquiv_mr {S : Nat → Prop} {e₁ e₂ : Expr .anon}
    (h : LevelEquivExpr e₁ e₂) : FVarsOrdered S e₁ ↔ FVarsOrdered S e₂ := by
  induction h generalizing S with
  | bvar | sort _ | const _ | lit => exact Iff.rfl
  | fvar _ ih => exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    exact ⟨fun ⟨h1, h2⟩ => ⟨ih1.mp h1, ih2.mp h2⟩, fun ⟨h1, h2⟩ => ⟨ih1.mpr h1, ih2.mpr h2⟩⟩
  | proj _ ih => exact ih

private theorem fVarsOrdered_mkAppN_iff_mr {S : Nat → Prop} :
    ∀ (f : Expr .anon) (as : List (Expr .anon)),
      FVarsOrdered S (Expr.mkAppN f as) ↔ FVarsOrdered S f ∧ ∀ a ∈ as, FVarsOrdered S a
  | f, [] => by simp [Expr.mkAppN]
  | f, a :: as => by
    rw [Expr.mkAppN, fVarsOrdered_mkAppN_iff_mr (.app f a) as]
    constructor
    · rintro ⟨⟨hf, ha⟩, hrest⟩
      refine ⟨hf, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ha
      · exact hrest x hmem
    · rintro ⟨hf, hall⟩
      exact ⟨⟨hf, hall a (List.Mem.head _)⟩, fun x hx => hall x (List.Mem.tail _ hx)⟩

theorem ProjStackDenotes.congr_redLE {a : ConIxArena} {wm : WmArea}
    {projBase rootArgBase topP argBase : UInt32} {ctx : Expr .anon → Expr .anon}
    (h : ProjStackDenotes a wm projBase rootArgBase topP argBase ctx)
    {env : Env .anon} {d : Nat} {E₁ E₂ : Expr .anon}
    (hred : KhmRedLE env d E₁ E₂) :
    KhmRedLE env d (ctx E₁) (ctx E₂) := by
  induction h generalizing E₁ E₂ with
  | nil _ _ => exact hred
  | cons _ _ _ _ _ _ _ _ ih => exact ih (hred.projArg.mkAppN_fn _)

theorem ProjStackDenotes.fVarsOrdered_iff {a : ConIxArena} {wm : WmArea}
    {projBase rootArgBase topP argBase : UInt32} {ctx : Expr .anon → Expr .anon}
    (h : ProjStackDenotes a wm projBase rootArgBase topP argBase ctx)
    {S : Nat → Prop} :
    ∀ (X : Expr .anon),
      FVarsOrdered S (zeta (ctx X)) →
      FVarsOrdered S (zeta X) ∧
      (∀ Y : Expr .anon, FVarsOrdered S (zeta Y) → FVarsOrdered S (zeta (ctx Y))) := by
  induction h with
  | nil _ _ => intro X hX; exact ⟨hX, fun _ hY => hY⟩
  | cons _ _ _ _ _ _ _ _ ih =>
    intro X hX
    have ⟨hIn, hWrap⟩ := ih _ hX
    rw [zeta_mkAppN, fVarsOrdered_mkAppN_iff_mr] at hIn
    refine ⟨hIn.1, fun Y hY => hWrap _ ?_⟩
    rw [zeta_mkAppN, fVarsOrdered_mkAppN_iff_mr]
    exact ⟨hY, hIn.2⟩

theorem ProjStackDenotes.fVarsOrdered_iff_raw {a : ConIxArena} {wm : WmArea}
    {projBase rootArgBase topP argBase : UInt32} {ctx : Expr .anon → Expr .anon}
    (h : ProjStackDenotes a wm projBase rootArgBase topP argBase ctx)
    {S : Nat → Prop} :
    ∀ (X : Expr .anon),
      FVarsOrdered S (ctx X) →
      FVarsOrdered S X ∧
      (∀ Y : Expr .anon, FVarsOrdered S Y → FVarsOrdered S (ctx Y)) := by
  induction h with
  | nil _ _ => intro X hX; exact ⟨hX, fun _ hY => hY⟩
  | cons _ _ _ _ _ _ _ _ ih =>
    intro X hX
    have ⟨hIn, hWrap⟩ := ih _ hX
    rw [fVarsOrdered_mkAppN_iff_mr] at hIn
    exact ⟨hIn.1, fun Y hY => hWrap _ ((fVarsOrdered_mkAppN_iff_mr _ _).mpr ⟨hY, hIn.2⟩)⟩

theorem ProjStackDenotes.pop_top {a : ConIxArena} {wm : WmArea}
    {projBase rootArgBase topP argBase : UInt32} {ctx : Expr .anon → Expr .anon}
    (h : ProjStackDenotes a wm projBase rootArgBase topP argBase ctx)
    (hlt : projBase.toNat < topP.toNat) :
    let prevP := topP - (1 : UInt32)
    let structCid := (wm.projStruct.getD prevP.toNat 0) ||| 0
    let fieldIdx := ((wm.projField.getD prevP.toNat 0) ||| 0) &&& (0x7FFFFFFF : UInt32)
    let outerAB := (wm.projArgMark.getD prevP.toNat 0) ||| 0
    ∃ (outerArgs : List (Expr .anon)) (outerCtx : Expr .anon → Expr .anon),
      projBase.toNat ≤ prevP.toNat ∧
      prevP.toNat < wm.projSp.toNat ∧
      rootArgBase.toNat ≤ outerAB.toNat ∧
      outerAB.toNat ≤ argBase.toNat ∧
      ArgStackDenotes a wm outerAB argBase outerArgs ∧
      ProjStackDenotes a wm projBase rootArgBase prevP outerAB outerCtx ∧
      (∀ inner : Expr .anon,
        ctx inner = outerCtx (Expr.mkAppN (.proj (a.env.keyOfCid structCid) fieldIdx.toNat inner) outerArgs)) := by
  cases h with
  | nil _ _ => omega
  | @cons topP0 outerAB ab outerArgs outerCtx h1 h2 h3 h4 h5 hargs hmk hrest =>
    have hlt32 := UInt32.toNat_lt wm.projSp
    have hprev : topP0 + (1 : UInt32) - (1 : UInt32) = topP0 := by
      apply u32_eq_of_toNat_eq
      rw [u32_sub_toNat (by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]; omega),
          UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    dsimp only
    rw [hprev, hmk]
    exact ⟨outerArgs, outerCtx, h1, h2, h3, h4, hargs, hrest, fun _ => rfl⟩

/-! ### 7.3 Individual Reduction Primitives (`wmBeta`, `wmZeta`, `wmDelta`, `wmNatLitToCtor`, `wmNatOpEval`, `wmProj`) -/

private theorem ite_elim {α : Sort _} {P : α → Prop} {b : Bool} {t e : α}
    (ht : b = true → P t) (hf : b = false → P e) : P (if b = true then t else e) := by
  cases b with | true => exact ht rfl | false => exact hf rfl

private theorem ite_not_elim {α : Sort _} {P : α → Prop} {b : Bool} {t e : α}
    (hf : b = false → P t) (ht : b = true → P e) : P (if (!b) = true then t else e) := by
  cases b with | false => exact hf rfl | true => exact ht rfl

private theorem prop_ite_true {P : Prop} [Decidable P] {α : Sort _} {t e : α} (h : P) :
    (if P then t else e) = t := by split <;> first | rfl | contradiction

private theorem prop_ite_false {P : Prop} [Decidable P] {α : Sort _} {t e : α} (h : ¬ P) :
    (if P then t else e) = e := by split <;> first | rfl | contradiction

private theorem zeta_wmInst1_eq (a : ConIxArena) (wm : WmArea) (body arg epoch : UInt32)
    (fuel : Nat) {Body Arg : Expr .anon} (hi : ArenaInv a)
    (hbody : ExprDenotes a body Body) (harg : ExprDenotes a arg Arg)
    (hns : isSentinel32 (wmInst1 fuel a wm body arg epoch).2.2 = false) :
    zeta (Body.instantiate1 Arg 0) = (zeta Body).instantiate1 (zeta Arg) 0 ∧
    zeta (Body.instantiate1 Arg 0) = (zeta Body).instantiate1Lift (zeta Arg) 0 := by
  unfold wmInst1 at hns
  cases hclB : exprMaskClosed a body with
  | true =>
    have hb0 : Body.bvarBound = 0 :=
      Nat.eq_zero_of_le_zero ((looseBVarsBounded_iff_bvarBound_le Body 0).mp
        (maskIsClosed_looseBVarsBounded (hi.metaOk hbody).mask hclB))
    have hzb0 : (zeta Body).bvarBound = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ bvarBound_zeta Body)
    rw [Expr.instantiate1_of_bvarBound_le Body Arg 0 (by omega),
        Expr.instantiate1_of_bvarBound_le (zeta Body) (zeta Arg) 0 (by omega),
        Expr.instantiate1Lift_of_bvarBound_le (zeta Body) (zeta Arg) 0 (by omega)]
    exact ⟨rfl, rfl⟩
  | false =>
    simp only [hclB, Bool.false_eq_true, ↓reduceIte] at hns
    cases hbv0 : (a.exprTag body == etagBVar && a.exprArg0 body == (0 : UInt32)) with
    | true =>
      have ⟨ht, ha0⟩ := (Bool.and_eq_true _ _).mp hbv0
      have htEq := (beqU32_eq_true _ _).mp ht
      have ha0Eq := (beqU32_eq_true _ _).mp ha0
      cases hbody with
      | bvar _ _ ha0' =>
        rw [ha0'] at ha0Eq; subst ha0Eq
        have hlift0 : Expr.liftLooseBVars 0 0 (zeta Arg) = zeta Arg := by
          clear hns hclB hbv0 ht ha0 htEq ha0' hi harg
          have aux : ∀ (e : Expr .anon) (c : Nat), Expr.liftLooseBVars 0 c e = e := by
            intro e; induction e with
            | bvar i => intro c; by_cases h : i ≥ c <;> simp [Expr.liftLooseBVars, h]
            | fvar _ _ | sort _ | const _ _ | lit _ => intro _; rfl
            | app _ _ ih1 ih2 => intro c; simp [Expr.liftLooseBVars, ih1 c, ih2 c]
            | lam _ _ _ ih1 ih2 => intro c; simp [Expr.liftLooseBVars, ih1 c, ih2 (c + 1)]
            | forallE _ _ _ ih1 ih2 => intro c; simp [Expr.liftLooseBVars, ih1 c, ih2 (c + 1)]
            | letE _ _ _ _ ih1 ih2 ih3 => intro c; simp [Expr.liftLooseBVars, ih1 c, ih2 c, ih3 (c + 1)]
            | proj _ _ _ ih => intro c; simp [Expr.liftLooseBVars, ih c]
          exact aux (zeta Arg) 0
        simp [Expr.instantiate1, Expr.instantiate1Lift, zeta, hlift0]
      | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
        rw [htEq] at ht'; exact absurd ht' (by decide)
    | false =>
      simp only [hbv0, Bool.false_eq_true, ↓reduceIte] at hns
      cases hclA : exprMaskClosed a arg with
      | false =>
        simp only [hclA, Bool.not_false, ↓reduceIte, isSentinel32_fallback] at hns
        exact Bool.noConfusion hns
      | true =>
        have ha0 : Arg.bvarBound = 0 :=
          Nat.eq_zero_of_le_zero ((looseBVarsBounded_iff_bvarBound_le Arg 0).mp
            (maskIsClosed_looseBVarsBounded (hi.metaOk harg).mask hclA))
        have hza0 : (zeta Arg).bvarBound = 0 := Nat.eq_zero_of_le_zero (ha0 ▸ bvarBound_zeta Arg)
        rw [zeta_instantiate1 ha0 Body 0, instantiate1Lift_eq_instantiate1 hza0 (zeta Body) 0]
        exact ⟨rfl, rfl⟩

@[expose] def WmBetaPost (envAt : UInt32 → Env .anon) (st : WmState)
    (lamId arg argBase projBase : UInt32) (Dom Body Arg : Expr .anon)
    (res : WmState × WmStepRes) : Prop :=
  let (st', sr) := res
  ArenaExt st.arena st'.arena ∧
  WmFullStateInv envAt st' ∧
  st'.curEpoch = st.curEpoch ∧ st'.taskLimit = st.taskLimit ∧
  st'.taskCaps = st.taskCaps ∧ st'.maxReadLim = st.maxReadLim ∧
  st'.wm.argStack = st.wm.argStack ∧ st'.wm.argSp = st.wm.argSp ∧ st'.wm.argCap = st.wm.argCap ∧
  st'.wm.projStruct = st.wm.projStruct ∧ st'.wm.projField = st.wm.projField ∧
  st'.wm.projArgMark = st.wm.projArgMark ∧ st'.wm.projSp = st.wm.projSp ∧ st'.wm.projCap = st.wm.projCap ∧
  match sr with
  | .done red =>
    ExprDenotes st'.arena red (Body.instantiate1 Arg 0) ∧
    ∀ (lim : UInt32) (d : Nat),
      KhmRedLE (envAt lim) d (.app (.lam Dom Body { pw := decodePwCode8 (st.arena.exprPwCode lamId) }) Arg)
        (Body.instantiate1 Arg 0)
  | .needBeta ty body a ab pb =>
    st' = st ∧ ExprDenotes st.arena ty Dom ∧ ExprDenotes st.arena body Body ∧
    a = arg ∧ ab = argBase ∧ pb = projBase
  | .fallback => True
  | _ => False

theorem wmBeta_sound {envAt : UInt32 → Env .anon} {st : WmState}
    {lamId arg argBase projBase : UInt32} {instFuel : Nat}
    {Dom Body Arg : Expr .anon}
    (hst : WmFullStateInv envAt st)
    (hlam : ExprDenotes st.arena lamId (.lam Dom Body { pw := decodePwCode8 (st.arena.exprPwCode lamId) }))
    (harg : ExprDenotes st.arena arg Arg) (hfuel : instFuel < 2 ^ 32) :
    WmBetaPost envAt st lamId arg argBase projBase Dom Body Arg
      (wmBeta st lamId arg argBase projBase instFuel) := by
  cases hlam with
  | @lam _ dom body _ _ _ _ ha0 ha1 hdom hbody =>
    unfold wmBeta; dsimp only; rw [ha0, ha1]
    cases hnev : (st.arena.exprPwCode lamId == pwCodeNever) with
    | true =>
      rw [if_bool_true rfl]
      have hpwEq := (beqU32_eq_true _ _).mp hnev
      have hinst := wmInst1_sound instFuel st.arena st.wm body arg st.curEpoch hst.arenaInv hst.wmWF hbody harg hfuel
      have hzeta := zeta_wmInst1_eq st.arena st.wm body arg st.curEpoch instFuel hst.arenaInv hbody harg
      rcases hr : wmInst1 instFuel st.arena st.wm body arg st.curEpoch with ⟨a1, wm1, red⟩
      rw [hr] at hinst hzeta; dsimp only at hinst hzeta ⊢
      obtain ⟨hext1, hi1, hwm1, haS, haSp, haC, _, _, _, hpSt, hpFd, hpMk, hpSp, hpC, _, _, _, hredD⟩ := hinst
      cases hs : isSentinel32 red with
      | true =>
        rw [if_bool_true rfl]
        exact ⟨hext1, hst.withArenaWm hext1 hi1 hwm1, rfl, rfl, rfl, rfl,
               haS, haSp, haC, hpSt, hpFd, hpMk, hpSp, hpC, trivial⟩
      | false =>
        rw [if_bool_false rfl]
        refine ⟨hext1, hst.withArenaWm hext1 hi1 hwm1, rfl, rfl, rfl, rfl,
                haS, haSp, haC, hpSt, hpFd, hpMk, hpSp, hpC, hredD hs, fun lim d => ?_⟩
        apply KhmRedLE.of_red
        rw [(hzeta hs).1]
        have hpwN : decodePwCode8 (st.arena.exprPwCode lamId) = .never := by rw [hpwEq]; rfl
        simp only [zeta, hpwN]
        exact .betaGate rfl
    | false =>
      rw [if_bool_false rfl]
      exact ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, rfl,
             rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
             rfl, hdom, hbody, rfl, rfl, rfl⟩

@[expose] def WmZetaPost (envAt : UInt32 → Env .anon) (st : WmState)
    (Ty V B : Expr .anon) (res : WmState × WmStepRes) : Prop :=
  let (st', sr) := res
  ArenaExt st.arena st'.arena ∧
  WmFullStateInv envAt st' ∧
  st'.curEpoch = st.curEpoch ∧ st'.taskLimit = st.taskLimit ∧
  st'.taskCaps = st.taskCaps ∧ st'.maxReadLim = st.maxReadLim ∧
  st'.wm.argStack = st.wm.argStack ∧ st'.wm.argSp = st.wm.argSp ∧ st'.wm.argCap = st.wm.argCap ∧
  st'.wm.projStruct = st.wm.projStruct ∧ st'.wm.projField = st.wm.projField ∧
  st'.wm.projArgMark = st.wm.projArgMark ∧ st'.wm.projSp = st.wm.projSp ∧ st'.wm.projCap = st.wm.projCap ∧
  match sr with
  | .done red =>
    ExprDenotes st'.arena red (B.instantiate1 V 0) ∧
    ∀ (lim : UInt32) (d : Nat),
      KhmRedLE (envAt lim) d (.letE Ty V B { nonDep := false }) (B.instantiate1 V 0)
  | .fallback => True
  | _ => False

theorem wmZeta_sound {envAt : UInt32 → Env .anon} {st : WmState}
    {letId : ExprId} {allowZeta : Bool} {instFuel : Nat}
    {Ty V B : Expr .anon}
    (hst : WmFullStateInv envAt st)
    (hlet : ExprDenotes st.arena letId (.letE Ty V B { nonDep := false }))
    (hfuel : instFuel < 2 ^ 32) :
    WmZetaPost envAt st Ty V B (wmZeta st letId allowZeta instFuel) := by
  unfold wmZeta
  cases allowZeta with
  | false =>
    rw [if_not_bool_false rfl]
    exact ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  | true =>
    rw [if_not_bool_true rfl]
    cases hlet with
    | @letE _ ty ex val body _ _ _ _ _ _ ha1 _ hx0 hx1 _ hval hbody =>
      dsimp only; rw [ha1, hx0, hx1]
      have hinst := wmInst1_sound instFuel st.arena st.wm body val st.curEpoch hst.arenaInv hst.wmWF hbody hval hfuel
      have hzeta := zeta_wmInst1_eq st.arena st.wm body val st.curEpoch instFuel hst.arenaInv hbody hval
      rcases hr : wmInst1 instFuel st.arena st.wm body val st.curEpoch with ⟨a1, wm1, red⟩
      rw [hr] at hinst hzeta; dsimp only at hinst hzeta ⊢
      obtain ⟨hext1, hi1, hwm1, haS, haSp, haC, _, _, _, hpSt, hpFd, hpMk, hpSp, hpC, _, _, _, hredD⟩ := hinst
      cases hs : isSentinel32 red with
      | true =>
        rw [if_bool_true rfl]
        exact ⟨hext1, hst.withArenaWm hext1 hi1 hwm1, rfl, rfl, rfl, rfl,
               haS, haSp, haC, hpSt, hpFd, hpMk, hpSp, hpC, trivial⟩
      | false =>
        rw [if_bool_false rfl]
        refine ⟨hext1, hst.withArenaWm hext1 hi1 hwm1, rfl, rfl, rfl, rfl,
                haS, haSp, haC, hpSt, hpFd, hpMk, hpSp, hpC, hredD hs, fun lim d => ?_⟩
        exact KhmRedLE.of_eq_zeta (hzeta hs).2.symm

@[expose] def WmDeltaPost (envAt : UInt32 → Env .anon) (st : WmState)
    (k : Key .anon) (us : List Level) (res : WmState × ExprId) : Prop :=
  let (st', r) := res
  ArenaExt st.arena st'.arena ∧
  WmFullStateInv envAt st' ∧
  st'.curEpoch = st.curEpoch ∧ st'.taskLimit = st.taskLimit ∧
  st'.taskCaps = st.taskCaps ∧ st.maxReadLim.toNat ≤ st'.maxReadLim.toNat ∧
  st'.wm.argStack = st.wm.argStack ∧ st'.wm.argSp = st.wm.argSp ∧ st'.wm.argCap = st.wm.argCap ∧
  st'.wm.projStruct = st.wm.projStruct ∧ st'.wm.projField = st.wm.projField ∧
  st'.wm.projArgMark = st.wm.projArgMark ∧ st'.wm.projSp = st.wm.projSp ∧ st'.wm.projCap = st.wm.projCap ∧
  (isSentinel32 r = false →
    ∃ Out, ExprDenotes st'.arena r Out ∧
      (∀ S : Nat → Prop, FVarsOrdered S Out) ∧
      ∀ (lim : UInt32) (d : Nat),
        st'.maxReadLim.toNat ≤ lim.toNat →
        KhmRedLE (envAt lim) d (.const k us) Out)

private def wmDeltaAfterNote (st1 : WmState) (constExpr valId : ExprId) (nLvls instFuel : Nat) :
    WmState × ExprId :=
  if Nat.beq nLvls 0 || !st1.arena.exprHasLP valId then (st1, valId)
  else
    let lvlBase := st1.wm.lvlSp
    let (wm1, ok) := pushConstLvlsLoop st1.arena constExpr nLvls nLvls 0 st1.wm
    if !ok then ({ st1 with wm := wm1.setLvlSp lvlBase }, fallbackSentinel32)
    else
      let (a1, unfolded) :=
        exprInstLevels wm1 lvlBase (UInt32.ofNat nLvls) st1.curEpoch instFuel st1.arena valId
      ({ st1 with arena := a1, wm := wm1.setLvlSp lvlBase }, unfolded)

theorem wmDelta_sound {envAt : UInt32 → Env .anon} {st : WmState}
    {constExpr : ExprId} {instFuel : Nat} {k : Key .anon} {us : List Level}
    (hst : WmFullStateInv envAt st)
    (hc : ExprDenotes st.arena constExpr (.const k us))
    (hct : isConstTag (st.arena.exprTag constExpr) = true) :
    WmDeltaPost envAt st k us (wmDelta st constExpr instFuel) := by
  obtain ⟨us', hEq, hlen, husD⟩ := hc.const_inv hct
  cases hEq
  have hmiss : WmDeltaPost envAt st (st.arena.env.keyOfCid (st.arena.exprArg0 constExpr)) us (st, notFound32) :=
    ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, Nat.le_refl _,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     fun h => by rw [show isSentinel32 notFound32 = true by decide] at h; exact Bool.noConfusion h⟩
  unfold wmDelta
  refine ite_not_elim (fun _ => hmiss) (fun hvis => ?_)
  refine ite_elim (fun _ => hmiss) (fun hkind => ?_)
  have ⟨hdk1, hdk2⟩ := Bool.or_eq_false_iff.mp hkind
  have hkindEq : cmetaKind (st.arena.env.consts.meta0At (st.arena.exprArg0 constExpr)) = ckindDefn := by
    cases hb : (cmetaKind (st.arena.env.consts.meta0At (st.arena.exprArg0 constExpr)) == ckindDefn) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (cmetaKind (st.arena.env.consts.meta0At (st.arena.exprArg0 constExpr)) != ckindDefn) = true := by
        show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hdk1; exact Bool.noConfusion hdk1
  have hcanEq : cmetaCanUnfold (st.arena.env.consts.meta0At (st.arena.exprArg0 constExpr)) = true := by
    cases hb : cmetaCanUnfold (st.arena.env.consts.meta0At (st.arena.exprArg0 constExpr)) with
    | true => rfl | false => rw [hb] at hdk2; exact Bool.noConfusion hdk2
  refine ite_elim (fun _ => hmiss) (fun hval0 => ?_)
  have hvalNe : st.arena.env.consts.valAt (st.arena.exprArg0 constExpr) ≠ nullHandle := fun h =>
    Bool.noConfusion (((beqU32_eq_true _ _).mpr h).symm.trans hval0)
  refine ite_not_elim (fun _ => hmiss) (fun hnl => ?_)
  have hnlEq : us.length = (cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 constExpr))).toNat :=
    hlen.trans (Nat.eq_of_beq_eq_true hnl)
  have hlimLe := (declLimit_succ_le_of_visible hvis).2
  have hnr := noteReadLim_spec hst hlimLe
  obtain ⟨cv0, val0, hint0, ValRaw, hfind0, hcvLen0, hValNL, hValDen, hValInst0⟩ :=
    hst.envSim.defnUnfold hvis hkindEq hcanEq hvalNe
  have hOutOrd : ∀ (Out : Expr .anon),
      LevelEquivExpr (ValRaw.instantiateLevelParams (List.range us.length) us) Out →
      ∀ S : Nat → Prop, FVarsOrdered S Out := fun Out hOutLE S => by
    have hcl := (hst.envSim.storeClosed st.taskLimit).defn hfind0
    have hRawO : FVarsOrdered S (ValRaw.instantiateLevelParams (List.range us.length) us) := by
      rw [hValInst0 us (hnlEq.trans hcvLen0.symm)]
      exact fVarsOrdered_instantiateLevelParams _ _ (fVarsOrdered_of_not_hasFvar _ hcl)
    exact (fVarsOrdered_levelEquiv_mr hOutLE).mp hRawO
  -- Factor through `wmDeltaAfterNote` with opaque `st1`!
  change WmDeltaPost envAt st (st.arena.env.keyOfCid (st.arena.exprArg0 constExpr)) us
    (wmDeltaAfterNote (st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 constExpr) + (1 : UInt32)))
      constExpr (st.arena.env.consts.valAt (st.arena.exprArg0 constExpr))
      (st.arena.exprConstLvlCount constExpr) instFuel)
  generalize hst1Eq : st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 constExpr) + (1 : UInt32)) = st1
  rw [hst1Eq] at hnr
  obtain ⟨ha1, hwm1, _, hep1, htl1, htc1, hmrLe1, hlimLe1, hst1⟩ := hnr
  have hValD : ExprDenotes st1.arena (st.arena.env.consts.valAt (st.arena.exprArg0 constExpr)) ValRaw := by
    rw [ha1]; exact hValDen st.arena rfl hst.arenaInv
  have hstep : ∀ (lim : UInt32) (d : Nat) (Out : Expr .anon),
      st1.maxReadLim.toNat ≤ lim.toNat →
      LevelEquivExpr (ValRaw.instantiateLevelParams (List.range us.length) us) Out →
      KhmRedLE (envAt lim) d (.const (st.arena.env.keyOfCid (st.arena.exprArg0 constExpr)) us) Out := by
    intro lim d Out hlim2 hOutLE
    have hvisLim := isVisibleAt_of_declLimit_succ_le hvis (Nat.le_trans hlimLe1 hlim2)
    obtain ⟨cv, val, hint, ValRaw', hfind, hcvLen, _, hValDen', hValInst⟩ :=
      hst.envSim.defnUnfold hvisLim hkindEq hcanEq hvalNe
    have hValEq : ValRaw = ValRaw' :=
      (hValDen st.arena rfl hst.arenaInv).det (hValDen' st.arena rfl hst.arenaInv)
    subst hValEq
    have husLen : us.length = cv.levelParams.length := hnlEq.trans hcvLen.symm
    have hunf : unfoldDefinition (envAt lim) (.const (st.arena.env.keyOfCid (st.arena.exprArg0 constExpr)) us) =
        some (val.instantiateLevelParams cv.levelParams us) := by
      unfold unfoldDefinition; simp [Expr.getAppFn, Expr.getAppArgs, Expr.mkAppN, hfind, husLen]
    have hOutNL : NoLetE Out := levelEquivExpr_noLetE_right hOutLE
    refine ⟨val.instantiateLevelParams cv.levelParams us, .delta hunf, ?_⟩
    rw [zeta_of_noLetE hOutNL, ← hValInst us husLen]
    exact hOutLE
  unfold wmDeltaAfterNote
  refine ite_elim (fun hskip => ?_) (fun _ => ?_)
  · have hValSelfLE : LevelEquivExpr (ValRaw.instantiateLevelParams (List.range us.length) us) ValRaw := by
      rcases (Bool.or_eq_true _ _).mp hskip with h0 | hnlp
      · have husNil : us = [] := List.eq_nil_of_length_eq_zero (hlen.trans (Nat.eq_of_beq_eq_true h0))
        subst husNil
        have hsub0 : ∀ u : Level, Level.subst [] [] u = u := by
          intro u; induction u with
          | zero => rfl | param _ => rfl
          | succ _ ih => simp [Level.subst, ih]
          | max _ _ ih1 ih2 => simp [Level.subst, ih1, ih2]
          | imax _ _ ih1 ih2 => simp [Level.subst, ih1, ih2]
        have hmap0 : ∀ ls : List Level, ls.map (Level.subst [] []) = ls := by
          intro ls; induction ls with | nil => rfl | cons l ls ih => simp [hsub0 l, ih]
        have hid : ∀ e' : Expr .anon, NoLetE e' → e'.instantiateLevelParams [] [] = e' := by
          intro e'; induction e' with
          | bvar _ | lit _ => intro _; rfl
          | fvar _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
          | sort u => intro _; simp [Expr.instantiateLevelParams, hsub0 u]
          | const n ls => intro _; simp [Expr.instantiateLevelParams, hmap0 ls]
          | app _ _ ih1 ih2 => intro ⟨h1, h2⟩; simp [Expr.instantiateLevelParams, ih1 h1, ih2 h2]
          | lam _ _ mb ih1 ih2 =>
            intro ⟨h1, h2⟩
            have hpw : Level.substPW [] [] mb.pw = mb.pw := by
              rw [PropWhen.eq_iff_holds]; intro φ; rw [Level.holds_substPW]; rfl
            simp [Expr.instantiateLevelParams, ih1 h1, ih2 h2, hpw]
          | forallE _ _ mb ih1 ih2 =>
            intro ⟨h1, h2⟩
            have hpw : Level.substPW [] [] mb.pw = mb.pw := by
              rw [PropWhen.eq_iff_holds]; intro φ; rw [Level.holds_substPW]; rfl
            simp [Expr.instantiateLevelParams, ih1 h1, ih2 h2, hpw]
          | letE _ _ _ _ => intro h; exact False.elim h
          | proj _ _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
        simp only [List.length_nil, List.range_zero, hid ValRaw hValNL]
        exact noLetE_levelEquiv_refl hValNL
      · have hlpF : st1.arena.exprHasLP (st.arena.env.consts.valAt (st.arena.exprArg0 constExpr)) = false := by
          cases hb : st1.arena.exprHasLP (st.arena.env.consts.valAt (st.arena.exprArg0 constExpr)) with
          | false => rfl | true => rw [hb] at hnlp; exact Bool.noConfusion hnlp
        exact exprNoLP_inst_levelEquiv hValNL ((hst1.arenaInv.metaOk hValD).noLP hlpF) us
    exact ⟨ha1 ▸ ArenaExt.refl _, hst1, hep1, htl1, htc1, hmrLe1,
           by rw [hwm1], by rw [hwm1], by rw [hwm1], by rw [hwm1], by rw [hwm1],
           by rw [hwm1], by rw [hwm1], by rw [hwm1],
           fun _ => ⟨ValRaw, hValD, hOutOrd ValRaw hValSelfLE, fun lim d hlim2 => hstep lim d ValRaw hlim2 hValSelfLE⟩⟩
  · have hpush := pushConstLvlsLoop_spec st1.arena constExpr (st.arena.exprConstLvlCount constExpr)
      (st.arena.exprConstLvlCount constExpr) 0 st1.wm (Nat.zero_add _) hst1.wmWF
    rcases hrp : pushConstLvlsLoop st1.arena constExpr (st.arena.exprConstLvlCount constExpr)
        (st.arena.exprConstLvlCount constExpr) 0 st1.wm with ⟨wm2, okL⟩
    rw [hrp] at hpush; dsimp only at hpush
    obtain ⟨hwm2, haS2, haSp2, haC2, _, _, _, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, hlC2, _, _, hokL⟩ := hpush
    have hwmR : (wm2.setLvlSp st1.wm.lvlSp).WellFormed :=
      WmArea.setLvlSp_wf hwm2 (by rw [hlC2]; exact hst1.wmWF.2.2.2.2.2.2.2.2.1)
    refine ite_not_elim (fun _ => ?_) (fun hokT => ?_)
    · exact ⟨ha1 ▸ ArenaExt.refl _, hst1.withWm hwmR, hep1, htl1, htc1, hmrLe1,
             haS2.trans (by rw [hwm1]), haSp2.trans (by rw [hwm1]), haC2.trans (by rw [hwm1]),
             hpSt2.trans (by rw [hwm1]), hpFd2.trans (by rw [hwm1]), hpMk2.trans (by rw [hwm1]),
             hpSp2.trans (by rw [hwm1]), hpC2.trans (by rw [hwm1]),
             fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
    · obtain ⟨hlSp2, hget2⟩ := hokL hokT
      have hspLt : wm2.lvlSp.toNat < 2 ^ 32 := UInt32.toNat_lt wm2.lvlSp
      have hcntLt : (st.arena.exprConstLvlCount constExpr) < 2 ^ 32 := by omega
      have hslice : WmLvlSliceDenotes st1.arena wm2 st1.wm.lvlSp
          (UInt32.ofNat (st.arena.exprConstLvlCount constExpr)) us := by
        refine ⟨by rw [hlen, u32_ofNat_toNat hcntLt], by rw [u32_ofNat_toNat hcntLt]; omega, fun k hk => ?_⟩
        rw [hget2 k (by omega), Nat.zero_add, ha1]
        exact husD k hk
      have hinst := exprInstLevels_sound wm2 st1.wm.lvlSp
        (UInt32.ofNat (st.arena.exprConstLvlCount constExpr)) st1.curEpoch instFuel
        st1.arena (st.arena.env.consts.valAt (st.arena.exprArg0 constExpr))
        hst1.arenaInv hslice hValD hValNL
      rcases hri : exprInstLevels wm2 st1.wm.lvlSp
          (UInt32.ofNat (st.arena.exprConstLvlCount constExpr)) st1.curEpoch instFuel
          st1.arena (st.arena.env.consts.valAt (st.arena.exprArg0 constExpr)) with ⟨a2, unf⟩
      rw [hri] at hinst; dsimp only at hinst
      obtain ⟨hext2, hi2, hok2⟩ := hinst
      refine ⟨ha1 ▸ hext2, hst1.withArenaWm hext2 hi2 hwmR, hep1, htl1, htc1, hmrLe1,
              haS2.trans (by rw [hwm1]), haSp2.trans (by rw [hwm1]), haC2.trans (by rw [hwm1]),
              hpSt2.trans (by rw [hwm1]), hpFd2.trans (by rw [hwm1]), hpMk2.trans (by rw [hwm1]),
              hpSp2.trans (by rw [hwm1]), hpC2.trans (by rw [hwm1]), fun hns => ?_⟩
      obtain ⟨Out, hOutD, hOutLE⟩ := hok2 hns
      exact ⟨Out, hOutD, hOutOrd Out hOutLE, fun lim d hlim2 => hstep lim d Out hlim2 hOutLE⟩

theorem wmRawNatLit?_sound {a : ConIxArena} {envAt : UInt32 → Env .anon}
    (hsim : EnvSim a.env envAt) {e : ExprId} {E : Expr .anon} {n : Nat}
    (he : ExprDenotes a e E) (hr : wmRawNatLit? a e = some n) :
    rawNatLit? (zeta E) = some n := by
  unfold wmRawNatLit? at hr
  cases hnt : isNatTag (a.exprTag e) with
  | true =>
    simp only [hnt, ↓reduceIte, Option.some.injEq] at hr
    rw [he.nat_inv hnt, hr]; rfl
  | false =>
    simp only [hnt, Bool.false_eq_true, ↓reduceIte] at hr
    cases hc0 : (a.exprTag e == etagConst0 && a.exprArg0 e == cidNatZero) with
    | false => simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hr; exact nomatch hr
    | true =>
      simp only [hc0, ↓reduceIte, Option.some.injEq] at hr
      subst hr
      have ⟨ht, ha0⟩ := (Bool.and_eq_true _ _).mp hc0
      have htEq := (beqU32_eq_true _ _).mp ht
      have ha0Eq := (beqU32_eq_true _ _).mp ha0
      cases he with
      | const0 _ _ ha0' =>
        rw [ha0'] at ha0Eq; subst ha0Eq
        rw [hsim.pinnedRoles cidNatZero .natZero rfl]
        simp [zeta, rawNatLit?, natZeroName]
      | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
        rw [htEq] at ht'; exact absurd ht' (by decide)

@[expose] def WmNatLitToCtorPost (envAt : UInt32 → Env .anon) (st : WmState) (E : Expr .anon)
    (res : WmState × ExprId) : Prop :=
  let (st', r) := res
  ArenaExt st.arena st'.arena ∧
  WmFullStateInv envAt st' ∧
  st'.wm = st.wm ∧ st'.curEpoch = st.curEpoch ∧
  st'.taskLimit = st.taskLimit ∧ st'.taskCaps = st.taskCaps ∧
  st.maxReadLim.toNat ≤ st'.maxReadLim.toNat ∧
  (isSentinel32 r = false →
    ∃ Out, ExprDenotes st'.arena r Out ∧
      (∀ S : Nat → Prop, FVarsOrdered S E → FVarsOrdered S Out) ∧
      ∀ (lim caps : UInt32) (d : Nat),
        st'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible st.taskCaps caps = true →
        CapsSound st.arena.env envAt lim caps →
        KhmRedLE (envAt lim) d E Out)

theorem wmNatLitToCtor_sound {envAt : UInt32 → Env .anon} {st : WmState}
    {e : ExprId} {E : Expr .anon}
    (hst : WmFullStateInv envAt st) (he : ExprDenotes st.arena e E) :
    WmNatLitToCtorPost envAt st E (wmNatLitToCtor st e) := by
  unfold wmNatLitToCtor; dsimp only
  cases hcond : (!capsHasNat st.taskCaps || !isNatTag (st.arena.exprTag e)) with
  | true =>
    rw [if_bool_true rfl]
    exact ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, rfl, Nat.le_refl _,
           fun _ => ⟨E, he, fun _ h => h, fun _ _ _ _ _ _ => KhmRedLE.refl E⟩⟩
  | false =>
    rw [if_bool_false rfl]
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hcond
    have hnatCap : capsHasNat st.taskCaps = true := by cases hb : capsHasNat st.taskCaps with | true => rfl | false => rw [hb] at h1; exact Bool.noConfusion h1
    have hnatTag : isNatTag (st.arena.exprTag e) = true := by cases hb : isNatTag (st.arena.exprTag e) with | true => rfl | false => rw [hb] at h2; exact Bool.noConfusion h2
    have hEeq := he.nat_inv hnatTag
    have hvisSucc := (hst.capsSound.natLit hnatCap).2
    have hnr := noteReadLim_spec hst (declLimit_succ_le_of_visible hvisSucc).2
    let st1 := st.noteReadLim (st.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32))
    obtain ⟨ha1, hwm1, _, hep1, htl1, htc1, hmrLe1, _, hst1⟩ := hnr
    cases hn : st.arena.exprNatVal e with
    | zero =>
      have hmc := mkConst0_spec st1.arena cidNatZero st1.curEpoch hst1.arenaInv
      rcases hrm : st1.arena.mkConst0 cidNatZero st1.curEpoch with ⟨a1, z⟩
      rw [hrm] at hmc; dsimp only at hmc ⊢
      obtain ⟨hext1, hi1, hok1⟩ := hmc
      refine ⟨ha1 ▸ hext1, hst1.withArena hext1 hi1, hwm1, hep1, htl1, htc1, hmrLe1, fun hns => ?_⟩
      refine ⟨.const (st1.arena.env.keyOfCid cidNatZero) [], hok1 hns, fun _ _ => trivial, fun lim caps d _ hcomp hcs => ?_⟩
      apply KhmRedLE.of_red
      rw [hEeq, hn, ha1, hst.envSim.pinnedRoles cidNatZero .natZero rfl]
      exact .natLit (hcs.natLit (capsCompatible_hasNat hcomp hnatCap)).1
    | succ k =>
      have hmc := mkConst0_spec st1.arena cidNatSucc st1.curEpoch hst1.arenaInv
      rcases hrm : st1.arena.mkConst0 cidNatSucc st1.curEpoch with ⟨a1, sHead⟩
      rw [hrm] at hmc; dsimp only at hmc ⊢
      obtain ⟨hext1, hi1, hok1⟩ := hmc
      cases hs1 : isSentinel32 sHead with
      | true =>
        rw [if_bool_true rfl]
        exact ⟨ha1 ▸ hext1, hst1.withArena hext1 hi1, hwm1, hep1, htl1, htc1, hmrLe1,
               fun h => Bool.noConfusion (hs1.symm.trans h)⟩
      | false =>
        rw [if_bool_false rfl]
        have hml := mkNatLit_spec a1 k st1.curEpoch hi1
        rcases hrl : a1.mkNatLit k st1.curEpoch with ⟨a2, litK⟩
        rw [hrl] at hml; dsimp only at hml ⊢
        obtain ⟨hext2, hi2, hok2⟩ := hml
        cases hs2 : isSentinel32 litK with
        | true =>
          rw [if_bool_true rfl]
          exact ⟨ha1 ▸ (hext1.trans hext2), hst1.withArena (hext1.trans hext2) hi2,
                 hwm1, hep1, htl1, htc1, hmrLe1, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
        | false =>
          rw [if_bool_false rfl]
          have hma := mkApp_spec a2 sHead litK st1.curEpoch hi2 ((hok1 hs1).mono hext2) (hok2 hs2)
          rcases hra : a2.mkApp sHead litK st1.curEpoch with ⟨a3, res⟩
          rw [hra] at hma; dsimp only at hma ⊢
          obtain ⟨hext3, hi3, hok3⟩ := hma
          refine ⟨ha1 ▸ ((hext1.trans hext2).trans hext3),
                  hst1.withArena ((hext1.trans hext2).trans hext3) hi3,
                  hwm1, hep1, htl1, htc1, hmrLe1, fun hns => ?_⟩
          refine ⟨.app (.const (st1.arena.env.keyOfCid cidNatSucc) []) (.lit (.natVal k)),
                  hok3 hns, fun _ _ => ⟨trivial, trivial⟩, fun lim caps d _ hcomp hcs => ?_⟩
          apply KhmRedLE.of_red
          rw [hEeq, hn, ha1, hst.envSim.pinnedRoles cidNatSucc .natSucc rfl]
          exact .natLit (hcs.natLit (capsCompatible_hasNat hcomp hnatCap)).1

@[expose] def WmNatOpEvalPost (envAt : UInt32 → Env .anon) (st : WmState)
    (cid : ConstId) (n1 n2 : Nat) (res : WmState × ExprId) : Prop :=
  let (st', r) := res
  ArenaExt st.arena st'.arena ∧
  WmFullStateInv envAt st' ∧
  st'.wm = st.wm ∧ st'.curEpoch = st.curEpoch ∧
  st'.taskLimit = st.taskLimit ∧ st'.taskCaps = st.taskCaps ∧
  st'.maxReadLim = st.maxReadLim ∧
  (isSentinel32 r = false →
    ∃ Out, ExprDenotes st'.arena r Out ∧
      natOpResult (st.arena.env.keyOfCid cid) n1 n2 = some Out ∧
      (cid ≠ cidNatPred → st.arena.env.keyOfCid cid ∈ natBinOpNames))

theorem wmNatOpEval_sound {envAt : UInt32 → Env .anon} {st : WmState}
    (cid : ConstId) (n1 n2 : Nat)
    (hst : WmFullStateInv envAt st) :
    WmNatOpEvalPost envAt st cid n1 n2 (wmNatOpEval st cid n1 n2) := by
  have hretLit : ∀ (v : Nat) (hres : natOpResult (st.arena.env.keyOfCid cid) n1 n2 = some (.lit (.natVal v)))
      (hbin : cid ≠ cidNatPred → st.arena.env.keyOfCid cid ∈ natBinOpNames),
      WmNatOpEvalPost envAt st cid n1 n2
        (let (a1, r) := st.arena.mkNatLit v st.curEpoch; ({ st with arena := a1 }, r)) := by
    intro v hres hbin
    have hm := mkNatLit_spec st.arena v st.curEpoch hst.arenaInv
    rcases hr : st.arena.mkNatLit v st.curEpoch with ⟨a1, r⟩
    rw [hr] at hm; dsimp only at hm ⊢
    exact ⟨hm.1, hst.withArena hm.1 hm.2.1, rfl, rfl, rfl, rfl, rfl, fun hns =>
      ⟨.lit (.natVal v), hm.2.2 hns, hres, hbin⟩⟩
  have hfail : WmNatOpEvalPost envAt st cid n1 n2 (st, notFound32) :=
    ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, rfl, rfl,
     fun h => by rw [show isSentinel32 notFound32 = true by decide] at h; exact Bool.noConfusion h⟩
  unfold wmNatOpEval; dsimp only
  cases hc1 : (cid == cidNatPred) with
  | true =>
    rw [if_bool_true rfl]; obtain rfl := (beqU32_eq_true _ _).mp hc1
    exact hretLit (n1 - 1) (by rw [hst.envSim.pinnedRoles cidNatPred .natPred rfl]; simp [natOpResult, natPredName])
      (fun h => absurd rfl h)
  | false =>
    rw [if_bool_false rfl]
    cases hc2 : (cid == cidNatAdd) with
    | true =>
      rw [if_bool_true rfl]; obtain rfl := (beqU32_eq_true _ _).mp hc2
      exact hretLit (n1 + n2) (by rw [hst.envSim.pinnedRoles cidNatAdd .natAdd rfl]; simp [natOpResult, natAddName])
        (fun _ => by rw [hst.envSim.pinnedRoles cidNatAdd .natAdd rfl]; decide)
    | false =>
      rw [if_bool_false rfl]
      cases hc3 : (cid == cidNatSub) with
      | true =>
        rw [if_bool_true rfl]; obtain rfl := (beqU32_eq_true _ _).mp hc3
        exact hretLit (n1 - n2) (by rw [hst.envSim.pinnedRoles cidNatSub .natSub rfl]; simp [natOpResult, natSubName])
          (fun _ => by rw [hst.envSim.pinnedRoles cidNatSub .natSub rfl]; decide)
      | false =>
        rw [if_bool_false rfl]
        cases hc4 : (cid == cidNatMul) with
        | true =>
          rw [if_bool_true rfl]; obtain rfl := (beqU32_eq_true _ _).mp hc4
          exact hretLit (n1 * n2) (by rw [hst.envSim.pinnedRoles cidNatMul .natMul rfl]; simp [natOpResult, natMulName])
            (fun _ => by rw [hst.envSim.pinnedRoles cidNatMul .natMul rfl]; decide)
        | false =>
          rw [if_bool_false rfl]
          cases hc5 : (cid == cidNatPow) with
          | true =>
            rw [if_bool_true rfl]; obtain rfl := (beqU32_eq_true _ _).mp hc5
            cases hdos : (Nat.blt 16777216 n2 || (Nat.blt 2 n1 && Nat.blt 1 n2 && Nat.blt 0 (Nat.shiftRight n1 (16777216 / n2)))) with
            | true => rw [if_bool_true rfl]; exact hfail
            | false =>
              rw [if_bool_false rfl]
              have hle : ¬ (n2 > 16777216) := fun hgt => by
                have := (nat_blt_eq_true 16777216 n2).mpr hgt
                rw [this, Bool.true_or] at hdos; exact Bool.noConfusion hdos
              exact hretLit (n1 ^ n2)
                (by rw [hst.envSim.pinnedRoles cidNatPow .natPow rfl]; simp [natOpResult, natPowName, hle])
                (fun _ => by rw [hst.envSim.pinnedRoles cidNatPow .natPow rfl]; decide)
          | false =>
            rw [if_bool_false rfl]
            cases hc6 : (cid == cidNatDiv) with
            | true =>
              rw [if_bool_true rfl]; obtain rfl := (beqU32_eq_true _ _).mp hc6
              exact hretLit (n1 / n2) (by rw [hst.envSim.pinnedRoles cidNatDiv .natDiv rfl]; simp [natOpResult, natDivName])
                (fun _ => by rw [hst.envSim.pinnedRoles cidNatDiv .natDiv rfl]; decide)
            | false =>
              rw [if_bool_false rfl]
              cases hc7 : (cid == cidNatMod) with
              | true =>
                rw [if_bool_true rfl]; obtain rfl := (beqU32_eq_true _ _).mp hc7
                exact hretLit (n1 % n2) (by rw [hst.envSim.pinnedRoles cidNatMod .natMod rfl]; simp [natOpResult, natModName])
                  (fun _ => by rw [hst.envSim.pinnedRoles cidNatMod .natMod rfl]; decide)
              | false =>
                rw [if_bool_false rfl]
                cases hc8 : (cid == cidNatGcd) with
                | true =>
                  rw [if_bool_true rfl]; obtain rfl := (beqU32_eq_true _ _).mp hc8
                  exact hretLit (Nat.gcd n1 n2) (by rw [hst.envSim.pinnedRoles cidNatGcd .natGcd rfl]; simp [natOpResult, natGcdName])
                    (fun _ => by rw [hst.envSim.pinnedRoles cidNatGcd .natGcd rfl]; decide)
                | false =>
                  rw [if_bool_false rfl]
                  cases hc9 : (cid == cidNatLand) with
                  | true =>
                    rw [if_bool_true rfl]; obtain rfl := (beqU32_eq_true _ _).mp hc9
                    exact hretLit (Nat.land n1 n2) (by rw [hst.envSim.pinnedRoles cidNatLand .natLand rfl]; simp [natOpResult, natLandName])
                      (fun _ => by rw [hst.envSim.pinnedRoles cidNatLand .natLand rfl]; decide)
                  | false =>
                    rw [if_bool_false rfl]
                    cases hc10 : (cid == cidNatLor) with
                    | true =>
                      rw [if_bool_true rfl]; obtain rfl := (beqU32_eq_true _ _).mp hc10
                      exact hretLit (Nat.lor n1 n2) (by rw [hst.envSim.pinnedRoles cidNatLor .natLor rfl]; simp [natOpResult, natLorName])
                        (fun _ => by rw [hst.envSim.pinnedRoles cidNatLor .natLor rfl]; decide)
                    | false =>
                      rw [if_bool_false rfl]
                      cases hc11 : (cid == cidNatXor) with
                      | true =>
                        rw [if_bool_true rfl]; obtain rfl := (beqU32_eq_true _ _).mp hc11
                        exact hretLit (Nat.xor n1 n2) (by rw [hst.envSim.pinnedRoles cidNatXor .natXor rfl]; simp [natOpResult, natXorName])
                          (fun _ => by rw [hst.envSim.pinnedRoles cidNatXor .natXor rfl]; decide)
                      | false =>
                        rw [if_bool_false rfl]
                        cases hc12 : (cid == cidNatShiftLeft) with
                        | true =>
                          rw [if_bool_true rfl]; obtain rfl := (beqU32_eq_true _ _).mp hc12
                          cases hdos : Nat.blt 16777216 n2 with
                          | true => rw [if_bool_true rfl]; exact hfail
                          | false =>
                            rw [if_bool_false rfl]
                            exact hretLit (Nat.shiftLeft n1 n2) (by rw [hst.envSim.pinnedRoles cidNatShiftLeft .natShiftLeft rfl]; simp [natOpResult, natShiftLeftName])
                              (fun _ => by rw [hst.envSim.pinnedRoles cidNatShiftLeft .natShiftLeft rfl]; decide)
                        | false =>
                          rw [if_bool_false rfl]
                          cases hc13 : (cid == cidNatShiftRight) with
                          | true =>
                            rw [if_bool_true rfl]; obtain rfl := (beqU32_eq_true _ _).mp hc13
                            exact hretLit (Nat.shiftRight n1 n2) (by rw [hst.envSim.pinnedRoles cidNatShiftRight .natShiftRight rfl]; simp [natOpResult, natShiftRightName])
                              (fun _ => by rw [hst.envSim.pinnedRoles cidNatShiftRight .natShiftRight rfl]; decide)
                          | false =>
                            rw [if_bool_false rfl]
                            cases hc14 : (cid == cidNatBeq) with
                            | true =>
                              rw [if_bool_true rfl]; obtain rfl := (beqU32_eq_true _ _).mp hc14
                              let resCid := if Nat.beq n1 n2 then cidBoolTrue else cidBoolFalse
                              have hm := mkConst0_spec st.arena resCid st.curEpoch hst.arenaInv
                              rcases hr : st.arena.mkConst0 resCid st.curEpoch with ⟨a1, r⟩
                              rw [hr] at hm; dsimp only at hm ⊢
                              refine ⟨hm.1, hst.withArena hm.1 hm.2.1, rfl, rfl, rfl, rfl, rfl, fun hns => ?_⟩
                              refine ⟨.const (st.arena.env.keyOfCid resCid) [], hm.2.2 hns, ?_,
                                fun _ => by rw [hst.envSim.pinnedRoles cidNatBeq .natBeq rfl]; decide⟩
                              rw [hst.envSim.pinnedRoles cidNatBeq .natBeq rfl]
                              by_cases heq : n1 = n2
                              · have hbt : Nat.beq n1 n2 = true := (nat_beq_eq_true _ _).mpr heq
                                simp only [resCid, hbt, ↓reduceIte, hst.envSim.pinnedRoles cidBoolTrue .boolTrue rfl]
                                simp [natOpResult, natBeqName, heq, boolTrueName]
                              · have hbf : Nat.beq n1 n2 = false := by
                                  cases hb : Nat.beq n1 n2 with | false => rfl | true => exact absurd ((nat_beq_eq_true _ _).mp hb) heq
                                simp only [resCid, hbf, Bool.false_eq_true, ↓reduceIte, hst.envSim.pinnedRoles cidBoolFalse .boolFalse rfl]
                                simp [natOpResult, natBeqName, heq, boolFalseName]
                            | false =>
                              rw [if_bool_false rfl]
                              cases hc15 : (cid == cidNatBle) with
                              | true =>
                                rw [if_bool_true rfl]; obtain rfl := (beqU32_eq_true _ _).mp hc15
                                let resCid := if Nat.ble n1 n2 then cidBoolTrue else cidBoolFalse
                                have hm := mkConst0_spec st.arena resCid st.curEpoch hst.arenaInv
                                rcases hr : st.arena.mkConst0 resCid st.curEpoch with ⟨a1, r⟩
                                rw [hr] at hm; dsimp only at hm ⊢
                                refine ⟨hm.1, hst.withArena hm.1 hm.2.1, rfl, rfl, rfl, rfl, rfl, fun hns => ?_⟩
                                refine ⟨.const (st.arena.env.keyOfCid resCid) [], hm.2.2 hns, ?_,
                                  fun _ => by rw [hst.envSim.pinnedRoles cidNatBle .natBle rfl]; decide⟩
                                rw [hst.envSim.pinnedRoles cidNatBle .natBle rfl]
                                by_cases hle : n1 ≤ n2
                                · have hbt : Nat.ble n1 n2 = true := (nat_ble_eq_true _ _).mpr hle
                                  simp only [resCid, hbt, ↓reduceIte, hst.envSim.pinnedRoles cidBoolTrue .boolTrue rfl]
                                  simp [natOpResult, natBleName, hle, boolTrueName]
                                · have hbf : Nat.ble n1 n2 = false := by
                                    cases hb : Nat.ble n1 n2 with | false => rfl | true => exact absurd ((nat_ble_eq_true _ _).mp hb) hle
                                  simp only [resCid, hbf, Bool.false_eq_true, ↓reduceIte, hst.envSim.pinnedRoles cidBoolFalse .boolFalse rfl]
                                  simp [natOpResult, natBleName, hle, boolFalseName]
                              | false =>
                                rw [if_bool_false rfl]; exact hfail

theorem findRecRuleLoop_sound (rr : RecRuleSoA) (ctorCid : ConstId) :
    ∀ (rem idx : Nat),
      let r := findRecRuleLoop rr ctorCid rem idx
      r ≠ notFound32 →
      idx + rem < 2 ^ 32 →
      idx ≤ r.toNat ∧ r.toNat < idx + rem ∧
      ((rr.ctorCid.getD r.toNat 0) ||| 0) = ctorCid
  | 0, _, hne, _ => by unfold findRecRuleLoop at hne; exact absurd rfl hne
  | rem + 1, idx, hne, hlt => by
    unfold findRecRuleLoop at hne ⊢
    cases heq : (((rr.ctorCid.getD idx 0) ||| 0) == ctorCid) with
    | true =>
      simp only [heq, ↓reduceIte] at hne ⊢
      have hu : (UInt32.ofNat idx).toNat = idx := u32_ofNat_toNat (by omega)
      rw [hu]; exact ⟨Nat.le_refl _, by omega, (beqU32_eq_true _ _).mp heq⟩
    | false =>
      simp only [heq, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      have ⟨h1, h2, h3⟩ := findRecRuleLoop_sound rr ctorCid rem (idx + 1) hne (by omega)
      exact ⟨by omega, by omega, h3⟩

/-- Postcondition of `wmProj` (`Red.proj`, covering fast `.done`, stuck `.done nullHandle`,
certified `.needProjCert`, and `.fallback`). -/
@[expose] def WmProjPost (envAt : UInt32 → Env .anon) (st : WmState)
    (structCid fieldIdx outerArgBase outerProjBase : UInt32) (Sub : Expr .anon)
    (res : WmState × WmStepRes) : Prop :=
  let (st', sr) := res
  ArenaExt st.arena st'.arena ∧
  WmFullStateInv envAt st' ∧
  st'.curEpoch = st.curEpoch ∧ st'.taskLimit = st.taskLimit ∧
  st'.taskCaps = st.taskCaps ∧ st.maxReadLim.toNat ≤ st'.maxReadLim.toNat ∧
  st.wm.argSp.toNat ≤ st'.wm.argSp.toNat ∧
  st'.wm.argCap = st.wm.argCap ∧
  (∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st'.wm.argAt idx = st.wm.argAt idx) ∧
  st'.wm.projStruct = st.wm.projStruct ∧ st'.wm.projField = st.wm.projField ∧
  st'.wm.projArgMark = st.wm.projArgMark ∧ st'.wm.projSp = st.wm.projSp ∧ st'.wm.projCap = st.wm.projCap ∧
  match sr with
  | .done fVal =>
    st'.wm.argSp = st.wm.argSp ∧
    (fVal ≠ nullHandle →
      ∃ FVal, ExprDenotes st'.arena fVal FVal ∧
        (∀ S : Nat → Prop, FVarsOrdered S Sub → FVarsOrdered S FVal) ∧
        ∀ (lim : UInt32) (d : Nat), st'.maxReadLim.toNat ≤ lim.toNat →
          KhmRedLE (envAt lim) d (.proj (st.arena.env.keyOfCid structCid) fieldIdx.toNat Sub) FVal)
  | .needProjCert ctorTy cBase cCount fVal oAB oPB =>
    cBase = st.wm.argSp ∧ oAB = outerArgBase ∧ oPB = outerProjBase ∧
    st'.wm.argSp.toNat = st.wm.argSp.toNat + cCount.toNat ∧
    ∃ (CtorTy FVal : Expr .anon) (cArgs : List (Expr .anon)),
      ExprDenotes st'.arena ctorTy CtorTy ∧
      ExprDenotes st'.arena fVal FVal ∧
      ArgStackDenotes st'.arena st'.wm cBase st'.wm.argSp cArgs ∧
      (∀ S : Nat → Prop, FVarsOrdered S Sub →
        FVarsOrdered S CtorTy ∧ (∀ a ∈ cArgs, FVarsOrdered S a) ∧
        FVarsOrdered S FVal) ∧
      ∀ (lim : UInt32) (d : Nat), st'.maxReadLim.toNat ≤ lim.toNat →
        KhmCerts (envAt lim) d true (zeta CtorTy) (cArgs.map zeta) →
        KhmRedLE (envAt lim) d (.proj (st.arena.env.keyOfCid structCid) fieldIdx.toNat Sub) FVal
  | .fallback => st'.wm.argSp = st.wm.argSp
  | _ => False

private theorem wmProjAfterNote_sound {envAt : UInt32 → Env .anon} {st st1 : WmState}
    {fLvl fInst : Nat} {cs : ConstSoA} {pt : ProjTableSoA} {ti : Nat}
    {structCid fieldIdx ctorCid numParams numFields numLvls ctorArgBase cHead cArity outerArgBase outerProjBase : UInt32}
    {Sub : Expr .anon} {us : List Level}
    (hcs : cs = st.arena.env.consts) (hpt : pt = st.arena.env.projTbls)
    (hti : ti = (st.arena.env.consts.aux1At structCid).toNat)
    (hctor : ctorCid = (pt.ctorCid.getD ti 0) ||| 0)
    (hnp : numParams = (pt.numParams.getD ti 0) ||| 0)
    (hnf : numFields = (pt.numFields.getD ti 0) ||| 0)
    (hnl : numLvls = (pt.numLvls.getD ti 0) ||| 0)
    (hcAB : ctorArgBase = st.wm.argSp)
    (hcAr : cArity = st1.wm.argSp - st.wm.argSp)
    (hst : WmFullStateInv envAt st) (hst1 : WmFullStateInv envAt st1)
    (ha1 : st1.arena = st.arena) (hep1 : st1.curEpoch = st.curEpoch)
    (htl1 : st1.taskLimit = st.taskLimit) (htc1 : st1.taskCaps = st.taskCaps)
    (hmrLe1 : st.maxReadLim.toNat ≤ st1.maxReadLim.toNat)
    (haLe1 : st.wm.argSp.toNat ≤ st1.wm.argSp.toNat)
    (haC1 : st1.wm.argCap = st.wm.argCap)
    (haKeep1 : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st1.wm.argAt idx = st.wm.argAt idx)
    (hpSt1 : st1.wm.projStruct = st.wm.projStruct) (hpFd1 : st1.wm.projField = st.wm.projField)
    (hpMk1 : st1.wm.projArgMark = st.wm.projArgMark) (hpSp1 : st1.wm.projSp = st.wm.projSp)
    (hpC1 : st1.wm.projCap = st.wm.projCap)
    (hvis : st.arena.env.consts.isVisibleAt structCid st.taskLimit = true)
    (htblNe : st.arena.env.consts.aux1At structCid ≠ (0 : UInt32))
    (htblLt : ti < st.arena.env.projTbls.structCid.size)
    (hflLt : fieldIdx.toNat < numFields.toNat)
    (hvisC : st.arena.env.consts.isVisibleAt ctorCid st.taskLimit = true)
    (hSRead : (st.arena.env.consts.declLimitAt structCid + (1 : UInt32)).toNat ≤ st1.maxReadLim.toNat)
    (hCRead : (st.arena.env.consts.declLimitAt ctorCid + (1 : UInt32)).toNat ≤ st1.maxReadLim.toNat)
    (hHeadEq : Sub.getAppFn = .const (st.arena.env.keyOfCid ctorCid) us)
    (husLen : us.length = numLvls.toNat)
    (husD : ∀ (i : Nat) (hi : i < us.length), LvlDenotes st.arena (st.arena.exprConstLvlAt cHead i) us[i])
    (harEq : cArity = numParams + numFields)
    (hcArgsD : ArgStackDenotes st.arena st1.wm st.wm.argSp st1.wm.argSp Sub.getAppArgs) :
    WmProjPost envAt st structCid fieldIdx outerArgBase outerProjBase Sub
      (wmProjAfterNote fLvl fInst st1 cs pt ti fieldIdx ctorCid numParams numLvls
        ctorArgBase cHead cArity outerArgBase outerProjBase) := by
  unfold wmProjAfterNote
  have hpush := pushConstLvlsLoop_spec st1.arena cHead numLvls.toNat numLvls.toNat 0 st1.wm
    (Nat.zero_add _) hst1.wmWF
  rcases hrp : pushConstLvlsLoop st1.arena cHead numLvls.toNat numLvls.toNat 0 st1.wm with ⟨wm2, okLvls⟩
  rw [hrp] at hpush; dsimp only at hpush
  obtain ⟨hwm2, haS2, haSp2, haC2, _, _, _, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, hlC2, _, _, hokL⟩ := hpush
  have hwm3WF : (wm2.setLvlSp st1.wm.lvlSp).WellFormed :=
    WmArea.setLvlSp_wf hwm2 (by rw [hlC2]; exact hst1.wmWF.2.2.2.2.2.2.2.2.1)
  have hwmR3WF : ((wm2.setLvlSp st1.wm.lvlSp).setArgSp ctorArgBase).WellFormed :=
    WmArea.setArgSp_wf hwm3WF (by dsimp only [WmArea.setLvlSp]; rw [hcAB, haC2, haC1]; exact hst.wmWF.1)
  refine ite_not_elim (fun _ => ?_) (fun hokLT => ?_)
  · exact ⟨ha1 ▸ ArenaExt.refl _, hst1.withWm hwmR3WF, hep1, htl1, htc1, hmrLe1,
           by change st.wm.argSp.toNat ≤ ctorArgBase.toNat; rw [hcAB]; exact Nat.le_refl _,
           haC2.trans haC1,
           fun idx hidx => by unfold WmArea.argAt; dsimp only [WmArea.setArgSp, WmArea.setLvlSp]; rw [haS2]; exact haKeep1 idx hidx,
           hpSt2.trans hpSt1, hpFd2.trans hpFd1, hpMk2.trans hpMk1, hpSp2.trans hpSp1, hpC2.trans hpC1, hcAB⟩
  · obtain ⟨hlSp2, hget2⟩ := hokL hokLT
    have hspLt : wm2.lvlSp.toNat < 2 ^ 32 := UInt32.toNat_lt wm2.lvlSp
    have ha1Env : st1.arena.env = st.arena.env := congrArg ConIxArena.env ha1
    have hslice : WmLvlSliceDenotes st1.arena wm2 st1.wm.lvlSp numLvls us := by
      refine ⟨husLen, by omega, fun k hk => ?_⟩
      rw [hget2 k (by omega), Nat.zero_add, ha1]
      exact husD k hk
    have hflLt' : fieldIdx.toNat < ((st.arena.env.projTbls.numFields.getD (st.arena.env.consts.aux1At structCid).toNat 0) ||| 0).toNat := by
      rw [← hti, ← hpt, ← hnf]; exact hflLt
    have htblLt' : (st.arena.env.consts.aux1At structCid).toNat < st.arena.env.projTbls.structCid.size := by
      rw [← hti]; exact htblLt
    let Pfire : ConIxArena × Bool → Prop := fun p =>
      ArenaExt st1.arena p.1 ∧ ArenaInv p.1 ∧
      (p.2 = true → ∀ (lim : UInt32), st1.maxReadLim.toNat ≤ lim.toNat →
        ∀ entry : ProjEntry .anon,
          (envAt lim).findProj? (st.arena.env.keyOfCid structCid) fieldIdx.toNat = some entry →
          FireSem entry us)
    have hfireSpec :
        Pfire (if !st1.arena.lvlIsAlwaysZero ((pt.structSort.getD ti 0) ||| 0) then (st1.arena, true)
          else
            let gIdx := ((pt.guardStart.getD ti 0) ||| 0).toNat + fieldIdx.toNat
            let guardLvl := (pt.guards.getD gIdx 0) ||| 0
            let (aG, instG) := lvlInstFromBufGo wm2 st1.wm.lvlSp numLvls st1.curEpoch fLvl st1.arena guardLvl
            if isSentinel32 instG then (aG, false)
            else (aG, aG.lvlIsAlwaysZero instG)) := by
      refine ite_not_elim (fun hazS => ?_) (fun hazS => ?_)
      · refine ⟨ArenaExt.refl _, hst1.arenaInv, fun _ lim hlim2 entry hent Hzero => ?_⟩
        have hvisSL := isVisibleAt_of_declLimit_succ_le hvis (Nat.le_trans hSRead hlim2)
        obtain ⟨entry', _, hent', _, _, _, _, _, hguard, _⟩ :=
          hst.envSim.projTable hvisSL htblNe htblLt' hflLt'
        rw [hent] at hent'; cases hent'
        obtain ⟨_, _, hguardZ⟩ := hguard st1.arena ha1Env hst1.arenaInv
        have hazT := (hguardZ Hzero).1
        rw [← hti, ← hpt] at hazT
        rw [hazT] at hazS; exact Bool.noConfusion hazS
      · obtain ⟨entry0, _, hent0, _, _, _, _, _, hguard0, _⟩ :=
          hst.envSim.projTable hvis htblNe htblLt' hflLt'
        obtain ⟨gL0, hgD0, _⟩ := hguard0 st1.arena ha1Env hst1.arenaInv
        rw [← hti, ← hpt] at hgD0
        have hexG := lvlInstFromBufGo_ext wm2 st1.wm.lvlSp numLvls st1.curEpoch fLvl
          st1.arena ((pt.guards.getD (((pt.guardStart.getD ti 0) ||| 0).toNat + fieldIdx.toNat) 0) ||| 0)
          hst1.arenaInv.lvlInv hslice hgD0
        have hspG := lvlInstFromBufGo_sound wm2 st1.wm.lvlSp numLvls st1.curEpoch fLvl
          st1.arena ((pt.guards.getD (((pt.guardStart.getD ti 0) ||| 0).toNat + fieldIdx.toNat) 0) ||| 0)
          hst1.arenaInv.lvlInv hslice hgD0
        rcases hrg : lvlInstFromBufGo wm2 st1.wm.lvlSp numLvls st1.curEpoch fLvl st1.arena
            ((pt.guards.getD (((pt.guardStart.getD ti 0) ||| 0).toNat + fieldIdx.toNat) 0) ||| 0) with ⟨aG, instG⟩
        rw [hrg] at hexG hspG; dsimp only at hexG hspG
        have hgoalEq :
            (let gIdx := ((pt.guardStart.getD ti 0) ||| 0).toNat + fieldIdx.toNat
             let guardLvl := (pt.guards.getD gIdx 0) ||| 0
             let (aG, instG) := lvlInstFromBufGo wm2 st1.wm.lvlSp numLvls st1.curEpoch fLvl st1.arena guardLvl
             if isSentinel32 instG then (aG, false) else (aG, aG.lvlIsAlwaysZero instG)) =
            (if isSentinel32 instG then (aG, false) else (aG, aG.lvlIsAlwaysZero instG)) := by
          dsimp only; rw [hrg]
        rw [hgoalEq]
        obtain ⟨hextG, hexprG, hlvlG⟩ := hexG
        have hiG := arenaInv_of_same_exprCount hst1.arenaInv hextG hlvlG
          (by rw [hexprG]; exact hst1.arenaInv.sizesOk) (by rw [hexprG])
        refine ite_elim (fun _ => ⟨hextG, hiG, fun h => Bool.noConfusion h⟩) (fun hsG => ?_)
        obtain ⟨_, _, _, Linst, hLinstD, hLinstEq⟩ := hspG hsG
        refine ⟨hextG, hiG, fun hazG lim hlim2 entry hent Hzero φ => ?_⟩
        have hvisSL := isVisibleAt_of_declLimit_succ_le hvis (Nat.le_trans hSRead hlim2)
        obtain ⟨entry', _, hent', _, _, _, _, _, hguard, _⟩ :=
          hst.envSim.projTable hvisSL htblNe htblLt' hflLt'
        rw [hent] at hent'; cases hent'
        obtain ⟨gL, hgD, hguardZ⟩ := hguard st1.arena ha1Env hst1.arenaInv
        rw [← hti, ← hpt] at hgD
        obtain rfl := hgD0.det hgD
        have h0 := (hlvlG.flagsSound hLinstD).1 hazG φ
        have h1 := hLinstEq φ
        have husLen' : us.length = ((st.arena.env.projTbls.numLvls.getD (st.arena.env.consts.aux1At structCid).toNat 0) ||| 0).toNat := by
          rw [← hti, ← hpt, ← hnl]; exact husLen
        have h2 := (hguardZ Hzero).2 us husLen' φ
        omega
    rcases hrf :
      (if !st1.arena.lvlIsAlwaysZero ((pt.structSort.getD ti (0 : UInt32)) ||| (0 : UInt32)) then (st1.arena, true)
      else
        let gIdx := ((pt.guardStart.getD ti (0 : UInt32)) ||| (0 : UInt32)).toNat + fieldIdx.toNat
        let guardLvl := (pt.guards.getD gIdx (0 : UInt32)) ||| (0 : UInt32)
        let (aG, instG) := lvlInstFromBufGo wm2 st1.wm.lvlSp numLvls st1.curEpoch fLvl st1.arena guardLvl
        if isSentinel32 instG then (aG, false)
        else (aG, aG.lvlIsAlwaysZero instG)) with ⟨a1, fireOk⟩
    rw [hrf] at hfireSpec; dsimp only [Pfire] at hfireSpec
    obtain ⟨hext1, hi1, hfireOk⟩ := hfireSpec
    refine ite_not_elim (fun _ => ?_) (fun hfireT => ?_)
    · exact ⟨ha1 ▸ hext1, hst1.withArenaWm hext1 hi1 hwmR3WF, hep1, htl1, htc1, hmrLe1,
             by change st.wm.argSp.toNat ≤ ctorArgBase.toNat; rw [hcAB]; exact Nat.le_refl _,
             haC2.trans haC1,
             fun idx hidx => by unfold WmArea.argAt; dsimp only [WmArea.setArgSp, WmArea.setLvlSp]; rw [haS2]; exact haKeep1 idx hidx,
             hpSt2.trans hpSt1, hpFd2.trans hpFd1, hpMk2.trans hpMk1, hpSp2.trans hpSp1, hpC2.trans hpC1,
             hcAB, fun h => absurd rfl h⟩
    · obtain ⟨_, _, _, _, _, _, hNPF32, hElv0, _, _, _, _⟩ :=
        hst.envSim.projTable hvis htblNe htblLt' hflLt'
      have hvisC' : st.arena.env.consts.isVisibleAt ((st.arena.env.projTbls.ctorCid.getD (st.arena.env.consts.aux1At structCid).toNat 0) ||| 0) st.taskLimit = true := by
        rw [← hti, ← hpt, ← hctor]; exact hvisC
      obtain ⟨cvC0, nP0, nF0, CtorTyRaw, hCfind0, hCvLen0, hCtorNL, hCtorDen, hCtorInst0⟩ :=
        hst.envSim.projCtorInfo hvis htblNe htblLt' hflLt' hvisC'
      have hCtorD1 : ExprDenotes a1 (cs.typeIdAt ctorCid) CtorTyRaw := by
        rw [hcs, hctor, hpt, hti]; exact hCtorDen a1 (hext1.env_eq_get.trans ha1Env) hi1
      have hslice1 : WmLvlSliceDenotes a1 wm2 st1.wm.lvlSp numLvls us :=
        ⟨hslice.1, hslice.2.1, fun i hi => (hslice.2.2 i hi).mono hext1⟩
      have hinstC := exprInstLevels_sound wm2 st1.wm.lvlSp numLvls st1.curEpoch fInst a1
        (cs.typeIdAt ctorCid) hi1 hslice1 hCtorD1 hCtorNL
      rcases hric : exprInstLevels wm2 st1.wm.lvlSp numLvls st1.curEpoch fInst a1
          (cs.typeIdAt ctorCid) with ⟨a2, ctorTyInst⟩
      rw [hric] at hinstC; dsimp only at hinstC
      obtain ⟨hext2, hi2, hokC⟩ := hinstC
      have hext12 : ArenaExt st1.arena a2 := hext1.trans hext2
      have hext02 : ArenaExt st.arena a2 := ha1 ▸ hext12
      refine ite_elim (fun _ => ?_) (fun hsC => ?_)
      · exact ⟨hext02, hst1.withArenaWm hext12 hi2 hwmR3WF, hep1, htl1, htc1, hmrLe1,
               by change st.wm.argSp.toNat ≤ ctorArgBase.toNat; rw [hcAB]; exact Nat.le_refl _,
               haC2.trans haC1,
               fun idx hidx => by unfold WmArea.argAt; dsimp only [WmArea.setArgSp, WmArea.setLvlSp]; rw [haS2]; exact haKeep1 idx hidx,
               hpSt2.trans hpSt1, hpFd2.trans hpFd1, hpMk2.trans hpMk1, hpSp2.trans hpSp1, hpC2.trans hpC1, hcAB⟩
      · obtain ⟨CtorTyInst, hCtorInstD, hCtorLE⟩ := hokC hsC
        let wm3 := wm2.setLvlSp st1.wm.lvlSp
        have hwm3Args : ArgStackDenotes a2 wm3 st.wm.argSp wm3.argSp Sub.getAppArgs := by
          have h1 : ArgStackDenotes a2 st1.wm st.wm.argSp st1.wm.argSp Sub.getAppArgs := hcArgsD.mono hext02
          have hsp : wm3.argSp = st1.wm.argSp := haSp2
          rw [hsp]
          exact h1.agree (by rw [hsp]; exact Nat.le_refl _)
            (fun idx _ => by unfold WmArea.argAt; dsimp only [wm3, WmArea.setLvlSp]; rw [haS2])
        have hNPF32' : numParams.toNat + numFields.toNat < 2 ^ 32 := by
          rw [hnp, hnf, hpt, hti]; exact hNPF32
        have hArityNat : cArity.toNat = numParams.toNat + numFields.toNat := by
          rw [harEq, UInt32.toNat_add, Nat.mod_eq_of_lt hNPF32']
        have hcArgsLen : Sub.getAppArgs.length = numParams.toNat + numFields.toNat := by
          have h1 := hcArgsD.2.2.1
          have h2 : cArity.toNat = st1.wm.argSp.toNat - st.wm.argSp.toNat := by rw [hcAr]; exact u32_sub_toNat haLe1
          omega
        have hfPosNat : (numParams + fieldIdx).toNat = numParams.toNat + fieldIdx.toNat := by
          rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
        have hfLtArgs : numParams.toNat + fieldIdx.toNat < Sub.getAppArgs.length := by omega
        have hfPosU32 : numParams + fieldIdx = UInt32.ofNat (numParams.toNat + fieldIdx.toNat) :=
          u32_eq_of_toNat_eq (by rw [hfPosNat, u32_ofNat_toNat (by omega)])
        let fieldVal := wm3.argAt (wm3.argSp - (1 : UInt32) - (numParams + fieldIdx))
        have hFValD : ExprDenotes a2 fieldVal Sub.getAppArgs[numParams.toNat + fieldIdx.toNat] := by
          show ExprDenotes a2 (wm3.argAt (wm3.argSp - (1 : UInt32) - (numParams + fieldIdx))) _
          rw [hfPosU32]
          exact hwm3Args.2.2.2 (numParams.toNat + fieldIdx.toNat) hfLtArgs
        have hprojRule : ∀ (lim : UInt32) (d : Nat), st1.maxReadLim.toNat ≤ lim.toNat →
            KhmCerts (envAt lim) d true (zeta CtorTyInst) (Sub.getAppArgs.map zeta) →
            KhmRedLE (envAt lim) d (.proj (st.arena.env.keyOfCid structCid) fieldIdx.toNat Sub)
              Sub.getAppArgs[numParams.toNat + fieldIdx.toNat] := by
          intro lim d hlim2 hCerts
          have hvisSL := isVisibleAt_of_declLimit_succ_le hvis (Nat.le_trans hSRead hlim2)
          have hvisCL := isVisibleAt_of_declLimit_succ_le hvisC (Nat.le_trans hCRead hlim2)
          have hvisCL' : st.arena.env.consts.isVisibleAt ((st.arena.env.projTbls.ctorCid.getD (st.arena.env.consts.aux1At structCid).toNat 0) ||| 0) lim = true := by
            rw [← hti, ← hpt, ← hctor]; exact hvisCL
          obtain ⟨entry, _, hent, hEctor, hEnP, hEnF, _, hElv, _, _, _, _⟩ :=
            hst.envSim.projTable hvisSL htblNe htblLt' hflLt'
          obtain ⟨cvC, nP, nF, CtorTyRaw', hCfind, hCvLen, _, hCtorDen', hCtorInst'⟩ :=
            hst.envSim.projCtorInfo hvisSL htblNe htblLt' hflLt' hvisCL'
          have hRawEq : CtorTyRaw = CtorTyRaw' := by
            have h1 := hCtorDen' a1 (hext1.env_eq_get.trans ha1Env) hi1
            rw [← hti, ← hpt, ← hctor, ← hcs] at h1
            exact hCtorD1.det h1
          subst hRawEq
          rw [← hti, ← hpt, ← hctor] at hEctor hCfind
          rw [← hti, ← hpt, ← hnp] at hEnP
          rw [← hti, ← hpt, ← hnf] at hEnF
          rw [← hti, ← hpt, ← hnl] at hElv hCtorInst'
          have hSubEq : Sub = Expr.mkAppN (.const (st.arena.env.keyOfCid ctorCid) us) Sub.getAppArgs := by
            rw [← hHeadEq]; exact (mkAppN_getAppFn_getAppArgs Sub).symm
          have hSubZeta : zeta Sub = Expr.mkAppN (.const (st.arena.env.keyOfCid ctorCid) us)
              (Sub.getAppArgs.map zeta) :=
            (congrArg zeta hSubEq).trans (zeta_mkAppN _ _)
          have hZHead : (zeta Sub).getAppFn = .const entry.ctor us := by
            rw [hSubZeta, getAppFn_mkAppN_const, hEctor]
          have hZArgs : (zeta Sub).getAppArgs = Sub.getAppArgs.map zeta := by
            rw [hSubZeta, getAppArgs_mkAppN_const]
          have hZLen : (zeta Sub).getAppArgs.length = entry.numParams + entry.numFields := by
            rw [hZArgs, List.length_map, hcArgsLen, hEnP, hEnF]
          have husLenE : us.length = entry.levelParams.length := husLen.trans hElv.symm
          have hFire : FireSem entry us := hfireOk hfireT lim hlim2 entry hent
          have hCtorEq : LevelEquivExpr (zeta CtorTyInst)
              (cvC.type.instantiateLevelParams cvC.levelParams us) := by
            rw [zeta_of_noLetE (levelEquivExpr_noLetE_right hCtorLE), ← hCtorInst' us husLen]
            exact hCtorLE.symm
          have hCerts' : KhmCerts (envAt lim) d true
              (cvC.type.instantiateLevelParams cvC.levelParams us) (zeta Sub).getAppArgs := by
            rw [hZArgs]
            exact khmCerts_levelEquiv (hst.envSim.storeNoLetE lim) hCerts hCtorEq
              (levelEquivExprList_refl_zeta Sub.getAppArgs)
          have hR := KhmRed.proj hent hZHead (hEnF ▸ hflLt) hZLen husLenE hFire
            (hEctor.symm ▸ hCfind) hCerts'
          have hGetD : (zeta Sub).getAppArgs.getD (entry.numParams + fieldIdx.toNat) (.bvar 0) =
              zeta Sub.getAppArgs[numParams.toNat + fieldIdx.toNat] := by
            rw [hZArgs, hEnP, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map]; exact hfLtArgs),
                Option.getD_some, List.getElem_map]
          rw [hGetD] at hR
          exact KhmRedLE.of_red hR
        refine ite_elim (fun hnev => ?_) (fun _ => ?_)
        · refine ⟨hext02, hst1.withArenaWm hext12 hi2 hwmR3WF, hep1, htl1, htc1, hmrLe1,
                  by change st.wm.argSp.toNat ≤ ctorArgBase.toNat; rw [hcAB]; exact Nat.le_refl _,
                  haC2.trans haC1,
                  fun idx hidx => by unfold WmArea.argAt; dsimp only [WmArea.setArgSp, WmArea.setLvlSp]; rw [haS2]; exact haKeep1 idx hidx,
                  hpSt2.trans hpSt1, hpFd2.trans hpFd1, hpMk2.trans hpMk1, hpSp2.trans hpSp1, hpC2.trans hpC1,
                  hcAB, fun _ => ?_⟩
          refine ⟨Sub.getAppArgs[numParams.toNat + fieldIdx.toNat], hFValD, fun S hSubO => ?_, fun lim d hlim2 => ?_⟩
          · have hSubEq : Sub = Expr.mkAppN (.const (st.arena.env.keyOfCid ctorCid) us) Sub.getAppArgs := by
              rw [← hHeadEq]; exact (mkAppN_getAppFn_getAppArgs Sub).symm
            rw [hSubEq, fVarsOrdered_mkAppN_iff_mr] at hSubO
            exact hSubO.2 _ (List.getElem_mem hfLtArgs)
          · exact hprojRule lim d hlim2
              (telescopeSlotsAllNever_sound a2 cArity.toNat ctorTyInst Sub.getAppArgs
                (by rw [hcArgsLen, hArityNat]) hCtorInstD hnev)
        · have hsp3Eq : wm3.argSp.toNat = st.wm.argSp.toNat + cArity.toNat := by
            change wm2.argSp.toNat = _; rw [haSp2, hcAr, u32_sub_toNat haLe1]; omega
          have hfvProj : ∀ S : Nat → Prop, FVarsOrdered S Sub →
              FVarsOrdered S CtorTyInst ∧
              (∀ a ∈ Sub.getAppArgs, FVarsOrdered S a) ∧
              FVarsOrdered S Sub.getAppArgs[numParams.toNat + fieldIdx.toNat] := by
            intro S hSubO
            have hCtorO : FVarsOrdered S CtorTyInst := by
              have hcl := (hst.envSim.storeClosed st.taskLimit).type hCfind0
              have hRawO : FVarsOrdered S (CtorTyRaw.instantiateLevelParams (List.range us.length) us) := by
                rw [hCtorInst0 us (by rw [husLen, hnl, hpt, hti])]
                exact fVarsOrdered_instantiateLevelParams _ _ (fVarsOrdered_of_not_hasFvar _ hcl)
              exact (fVarsOrdered_levelEquiv_mr hCtorLE).mp hRawO
            have hSubEq : Sub = Expr.mkAppN (.const (st.arena.env.keyOfCid ctorCid) us) Sub.getAppArgs := by
              rw [← hHeadEq]; exact (mkAppN_getAppFn_getAppArgs Sub).symm
            rw [hSubEq, fVarsOrdered_mkAppN_iff_mr] at hSubO
            exact ⟨hCtorO, hSubO.2, hSubO.2 _ (List.getElem_mem hfLtArgs)⟩
          refine ⟨hext02, hst1.withArenaWm hext12 hi2 hwm3WF, hep1, htl1, htc1, hmrLe1,
                  by change st.wm.argSp.toNat ≤ wm2.argSp.toNat; rw [haSp2]; exact haLe1,
                  haC2.trans haC1,
                  fun idx hidx => by unfold WmArea.argAt; dsimp only [wm3, WmArea.setLvlSp]; rw [haS2]; exact haKeep1 idx hidx,
                  hpSt2.trans hpSt1, hpFd2.trans hpFd1, hpMk2.trans hpMk1, hpSp2.trans hpSp1, hpC2.trans hpC1,
                  hcAB, rfl, rfl, hsp3Eq,
                  CtorTyInst, Sub.getAppArgs[numParams.toNat + fieldIdx.toNat], Sub.getAppArgs,
                  hCtorInstD, hFValD, by rw [hcAB]; exact hwm3Args, hfvProj, hprojRule⟩

theorem wmProjCore_sound {envAt : UInt32 → Env .anon} {st : WmState}
    {fUnw fLvl fInst : Nat}
    {structCid fieldIdx subWhnf outerArgBase outerProjBase : UInt32} {Sub : Expr .anon}
    (hst : WmFullStateInv envAt st) (hsub : ExprDenotes st.arena subWhnf Sub) :
    WmProjPost envAt st structCid fieldIdx outerArgBase outerProjBase Sub
      (wmProjCore fUnw fLvl fInst st structCid fieldIdx subWhnf outerArgBase outerProjBase) := by
  have hstuck : WmProjPost envAt st structCid fieldIdx outerArgBase outerProjBase Sub (st, .done nullHandle) :=
    ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, rfl, fun _ _ => rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd rfl h⟩
  unfold wmProjCore
  refine ite_not_elim (fun _ => hstuck) (fun hvis => ?_)
  refine ite_elim (fun _ => hstuck) (fun htbl => ?_)
  have ⟨ht1, ht2⟩ := Bool.or_eq_false_iff.mp htbl
  have htblNe : st.arena.env.consts.aux1At structCid ≠ (0 : UInt32) := fun h =>
    Bool.noConfusion (((beqU32_eq_true _ _).mpr h).symm.trans ht1)
  have htblLt : (st.arena.env.consts.aux1At structCid).toNat < st.arena.env.projTbls.structCid.size := by
    cases hb : Nat.blt (st.arena.env.consts.aux1At structCid).toNat st.arena.env.projTbls.structCid.size with
    | true => exact (nat_blt_eq_true _ _).mp hb
    | false => rw [hb] at ht2; exact Bool.noConfusion ht2
  refine ite_not_elim (fun _ => hstuck) (fun hfl => ?_)
  have hflLt : fieldIdx.toNat < ((st.arena.env.projTbls.numFields.getD (st.arena.env.consts.aux1At structCid).toNat 0) ||| 0).toNat :=
    (u32Lt_eq_true _ _).mp hfl
  have hunw := unwindAppToStackLoop_spec st.arena fUnw st.wm subWhnf hst.wmWF hsub
  rcases hru : unwindAppToStackLoop st.arena fUnw st.wm subWhnf with ⟨wm1, cHead, okUnw⟩
  rw [hru] at hunw; dsimp only at hunw
  obtain ⟨hwm1, haC1, _, _, _, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, haLe1, haKeep1, hokU⟩ := hunw
  have hwmReset : (wm1.setArgSp st.wm.argSp).WellFormed :=
    WmArea.setArgSp_wf hwm1 (by rw [haC1]; exact hst.wmWF.1)
  refine ite_not_elim (fun _ => ?_) (fun hokUT => ?_)
  · exact ⟨ArenaExt.refl _, hst.withWm hwmReset, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, haC1,
           fun idx hidx => haKeep1 idx hidx, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, rfl⟩
  · obtain ⟨hcHeadD, hcArgsD⟩ := hokU hokUT
    refine ite_elim (fun _ => ?_) (fun hchk => ?_)
    · exact ⟨ArenaExt.refl _, hst.withWm hwmReset, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, haC1,
             fun idx hidx => haKeep1 idx hidx, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, rfl,
             fun h => absurd rfl h⟩
    · have ⟨hc1234, hc5⟩ := Bool.or_eq_false_iff.mp hchk
      have ⟨hc123, hc4⟩ := Bool.or_eq_false_iff.mp hc1234
      have ⟨hc12, hc3⟩ := Bool.or_eq_false_iff.mp hc123
      have ⟨hc1, hc2⟩ := Bool.or_eq_false_iff.mp hc12
      let ti := (st.arena.env.consts.aux1At structCid).toNat
      let ctorCid := (st.arena.env.projTbls.ctorCid.getD ti 0) ||| 0
      let numParams := (st.arena.env.projTbls.numParams.getD ti 0) ||| 0
      let numFields := (st.arena.env.projTbls.numFields.getD ti 0) ||| 0
      let numLvls := (st.arena.env.projTbls.numLvls.getD ti 0) ||| 0
      have hct : isConstTag (st.arena.exprTag cHead) = true := by
        cases hb : isConstTag (st.arena.exprTag cHead) with | true => rfl | false => rw [hb] at hc1; exact Bool.noConfusion hc1
      have hcidEq : st.arena.exprArg0 cHead = ctorCid := by
        cases hb : (st.arena.exprArg0 cHead == ctorCid) with
        | true => exact (beqU32_eq_true _ _).mp hb
        | false =>
          have : (st.arena.exprArg0 cHead != ctorCid) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
          rw [this] at hc2; exact Bool.noConfusion hc2
      have harEq : wm1.argSp - st.wm.argSp = numParams + numFields := by
        cases hb : (wm1.argSp - st.wm.argSp == numParams + numFields) with
        | true => exact (beqU32_eq_true _ _).mp hb
        | false =>
          have : (wm1.argSp - st.wm.argSp != numParams + numFields) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
          rw [this] at hc3; exact Bool.noConfusion hc3
      have hlvEq : st.arena.exprConstLvlCount cHead = numLvls.toNat := by
        cases hb : Nat.beq (st.arena.exprConstLvlCount cHead) numLvls.toNat with
        | true => exact Nat.eq_of_beq_eq_true hb
        | false => rw [hb] at hc4; exact Bool.noConfusion hc4
      have hvisC : st.arena.env.consts.isVisibleAt ctorCid st.taskLimit = true := by
        cases hb : st.arena.env.consts.isVisibleAt ctorCid st.taskLimit with | true => rfl | false => rw [hb] at hc5; exact Bool.noConfusion hc5
      obtain ⟨us, hHeadEq, husLen, husD⟩ := hcHeadD.const_inv hct
      rw [hcidEq] at hHeadEq
      have hlimS := declLimit_succ_le_of_visible hvis
      have hlimC := declLimit_succ_le_of_visible hvisC
      have hmaxLe : (u32Max (st.arena.env.consts.declLimitAt structCid + (1 : UInt32))
          (st.arena.env.consts.declLimitAt ctorCid + (1 : UInt32))).toNat ≤ st.taskLimit.toNat := by
        unfold u32Max; split
        · exact hlimC.2
        · exact hlimS.2
      have hnr := noteReadLim_spec (hst.withWm hwm1) hmaxLe
      obtain ⟨ha1, hwm1Eq, _, hep1, htl1, htc1, hmrLe1, hmaxRead1, hst1⟩ := hnr
      have hSRead : (st.arena.env.consts.declLimitAt structCid + (1 : UInt32)).toNat ≤
          (({ st with wm := wm1 }).noteReadLim
            (u32Max (st.arena.env.consts.declLimitAt structCid + (1 : UInt32))
                    (st.arena.env.consts.declLimitAt ctorCid + (1 : UInt32)))).maxReadLim.toNat :=
        Nat.le_trans (u32Max_le_left _ _) hmaxRead1
      have hCRead : (st.arena.env.consts.declLimitAt ctorCid + (1 : UInt32)).toNat ≤
          (({ st with wm := wm1 }).noteReadLim
            (u32Max (st.arena.env.consts.declLimitAt structCid + (1 : UInt32))
                    (st.arena.env.consts.declLimitAt ctorCid + (1 : UInt32)))).maxReadLim.toNat :=
        Nat.le_trans (u32Max_le_right _ _) hmaxRead1
      exact wmProjAfterNote_sound rfl rfl rfl rfl rfl rfl rfl rfl (by rw [hwm1Eq])
        hst hst1 ha1 hep1 htl1 htc1 hmrLe1
        (hwm1Eq ▸ haLe1) (hwm1Eq ▸ haC1) (hwm1Eq ▸ haKeep1)
        (hwm1Eq ▸ hpSt1) (hwm1Eq ▸ hpFd1) (hwm1Eq ▸ hpMk1) (hwm1Eq ▸ hpSp1) (hwm1Eq ▸ hpC1)
        hvis htblNe htblLt hflLt hvisC hSRead hCRead hHeadEq (husLen.trans hlvEq) husD
        harEq (hwm1Eq ▸ hcArgsD)

theorem wmProj_sound {envAt : UInt32 → Env .anon} {st : WmState}
    {structCid fieldIdx subWhnf outerArgBase outerProjBase : UInt32} {Sub : Expr .anon}
    (hst : WmFullStateInv envAt st) (hsub : ExprDenotes st.arena subWhnf Sub) :
    WmProjPost envAt st structCid fieldIdx outerArgBase outerProjBase Sub
      (wmProj st structCid fieldIdx subWhnf outerArgBase outerProjBase) :=
  wmProjCore_sound hst hsub

/-! ### 7.4 `wmIotaAfterCtor` / `wmIotaAfterMajor` & 4-Way Mutual Machine (`wmNatLit`, `wmIota`, `wmFinishStuck`, `wmRunLoop`, `wmRun`) -/

theorem ExprDenotes.ne_null {a : ConIxArena} {e : ExprId} {E : Expr .anon}
    (h : ExprDenotes a e E) : e ≠ nullHandle := by
  have hr := h.real
  unfold RealExprHandle at hr
  cases hs : isScratchHandle e with
  | true =>
    intro h0; subst h0
    have : isScratchHandle nullHandle = false := by decide
    rw [this] at hs; exact Bool.noConfusion hs
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hr
    intro h0; subst h0; exact absurd hr.1 (by decide)

theorem ExprDenotes.const_lvl_denotes {a : ConIxArena} {e : ExprId} {k : Key .anon} {us : List Level}
    (h : ExprDenotes a e (.const k us)) (j : Nat) (hj : j < us.length) :
    LvlDenotes a (a.exprConstLvlAt e j) us[j]! := by
  generalize hE : Expr.const k us = E at h
  cases h with
  | const0 _ ht _ =>
    cases hE; simp at hj
  | @const1 _ _ u U _ ht _ ha1 hu =>
    cases hE
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    unfold ConIxArena.exprConstLvlAt
    rw [ht, ha1]
    simp only [show (etagConst1 == etagConst1) = true by decide, ↓reduceIte,
               List.getElem!_eq_getElem?_getD,
               List.getElem?_cons_zero, Option.getD_some]
    exact hu
  | @const _ _ p _ _ ht _ ha1 _ hlen hus =>
    cases hE
    unfold ConIxArena.exprConstLvlAt
    rw [ht, ha1]
    simp only [show (etagConst == etagConst1) = false by decide,
               show (etagConst == etagConst) = true by decide,
               Bool.false_eq_true, ↓reduceIte,
               List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact hus j hj
  | bvar _ _ _ | fvar _ _ _ _ _ | sort _ _ _ _ | app _ _ _ _ _ _ | lam _ _ _ _ _ _
  | forallE _ _ _ _ _ _ | letE _ _ _ _ _ _ _ _ _ _ | natImm _ _ _ _ | natBig _ _ _ _
  | strLit _ _ _ _ _ | proj _ _ _ _ _ _ _ _ => cases hE

private theorem hi16_lt (w : UInt32) : (hi16 w).toNat < 2 ^ 16 := by
  unfold hi16
  rw [UInt32.toNat_shiftRight, show (16 : UInt32).toNat % 32 = 16 from by decide, Nat.shiftRight_eq_div_pow]
  have := UInt32.toNat_lt w; omega

private theorem lo16_lt (w : UInt32) : (lo16 w).toNat < 2 ^ 16 := by
  unfold lo16
  rw [UInt32.toNat_and, show (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 from by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem recRulesStart_add_count_lt (w : UInt32) :
    recRulesStart w + recRulesCount w < 2 ^ 32 := by
  unfold recRulesStart recRulesCount
  have h1 : (w &&& (0x00FFFFFF : UInt32)).toNat < 2 ^ 24 := by
    rw [UInt32.toNat_and, show (0x00FFFFFF : UInt32).toNat = 2 ^ 24 - 1 from by decide,
        Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have h2 : (w >>> (24 : UInt32)).toNat < 2 ^ 8 := by
    rw [UInt32.toNat_shiftRight, show (24 : UInt32).toNat % 32 = 24 from by decide, Nat.shiftRight_eq_div_pow]
    have := UInt32.toNat_lt w; omega
  omega

private theorem u32_or_msb_and_low31 (x : UInt32) (b : Bool) (hx : x.toNat < 2 ^ 31) :
    (x ||| (if b = true then (0x80000000 : UInt32) else (0 : UInt32))) &&& (0x7FFFFFFF : UInt32) = x := by
  apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi
  rw [u32_testBit_iff_getLsbD, u32_testBit_iff_getLsbD, UInt32.toNat_and, Nat.testBit_and,
      UInt32.toNat_or, Nat.testBit_or]
  have hm : Nat.testBit (0x7FFFFFFF : UInt32).toNat i = decide (i < 31) := by
    change Nat.testBit (2 ^ 31 - 1) i = _; rw [Nat.testBit_two_pow_sub_one]
  rw [hm]
  by_cases h31 : i < 31
  · simp only [h31, decide_true, Bool.and_true]
    have hmsb : Nat.testBit (if b = true then (0x80000000 : UInt32) else (0 : UInt32)).toNat i = false := by
      cases b with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        change Nat.testBit (2 ^ 31) i = false
        rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    rw [hmsb, Bool.or_false]
  · simp only [h31, decide_false, Bool.and_false]
    have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Nat.testBit_lt_two_pow hlt).symm

private theorem levelEquivExprList_symm {xs ys : List (Expr .anon)}
    (h : LevelEquivExpr.LevelEquivExprList xs ys) : LevelEquivExpr.LevelEquivExprList ys xs := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons ha.symm ih

private theorem khmDefEqList_symm {env : Env .anon} {d : Nat} :
    ∀ {xs ys : List (Expr .anon)}, KhmDefEqList env d xs ys → KhmDefEqList env d ys xs
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ha hr => .cons (.symm ha) (khmDefEqList_symm hr)

theorem argStack_split_top {a : ConIxArena} {wm : WmArea} {argBase top : UInt32}
    {args : List (Expr .anon)} {n : Nat}
    (h : ArgStackDenotes a wm argBase top args) (hn : n ≤ args.length) :
    let mid := top - UInt32.ofNat n
    argBase.toNat ≤ mid.toNat ∧
    mid.toNat = top.toNat - n ∧
    ArgStackDenotes a wm mid top (args.take n) ∧
    ArgStackDenotes a wm argBase mid (args.drop n) := by
  have h1 := h.1; have h2 := h.2.1; have hlen := h.2.2.1
  have hlt32 := UInt32.toNat_lt top
  have hn32 : (UInt32.ofNat n).toNat = n := u32_ofNat_toNat (by omega)
  have hmid : (top - UInt32.ofNat n).toNat = top.toNat - n := by
    rw [u32_sub_toNat (by omega), hn32]
  refine ⟨by omega, hmid, ?_, ?_⟩
  · refine ⟨by omega, h2, by rw [List.length_take, Nat.min_eq_left hn]; omega, fun k hk => ?_⟩
    rw [List.length_take, Nat.min_eq_left hn] at hk
    rw [List.getElem_take]
    exact h.2.2.2 k (by omega)
  · refine ⟨by omega, by omega, by rw [List.length_drop]; omega, fun k hk => ?_⟩
    rw [List.length_drop] at hk
    have hidx : (top - UInt32.ofNat n) - (1 : UInt32) - UInt32.ofNat k =
        top - (1 : UInt32) - UInt32.ofNat (n + k) := by
      apply u32_eq_of_toNat_eq
      have h1n : (1 : UInt32).toNat = 1 := rfl
      have hsub1 : (top - UInt32.ofNat n - (1 : UInt32)).toNat = top.toNat - n - 1 := by
        rw [u32_sub_toNat (by omega), hmid]; rfl
      rw [u32_sub_toNat (by rw [hsub1, u32_ofNat_toNat (by omega)]; omega),
          hsub1, u32_ofNat_toNat (by omega),
          u32_sub_toNat (by rw [u32_sub_toNat (by omega), u32_ofNat_toNat (by omega)]; omega),
          u32_sub_toNat (by omega), u32_ofNat_toNat (by omega)]
      omega
    rw [hidx, List.getElem_drop]
    exact h.2.2.2 (n + k) (by omega)

/-- Postcondition of `wmIota` (`Red.iota`, covering fast `.done rhsApp`, stuck `.done nullHandle`,
certified `.needIotaCert`, and `.fallback`). -/
@[expose] def WmIotaPost (envAt : UInt32 → Env .anon) (st : WmState)
    (recCid : ConstId) (us : List Level) (recArgs : List (Expr .anon))
    (outerArgBase outerProjBase : UInt32) (res : WmState × WmStepRes) : Prop :=
  let (st', sr) := res
  ArenaExt st.arena st'.arena ∧
  WmFullStateInv envAt st' ∧
  st'.curEpoch = st.curEpoch ∧ st'.taskLimit = st.taskLimit ∧
  st'.taskCaps = st.taskCaps ∧ st.maxReadLim.toNat ≤ st'.maxReadLim.toNat ∧
  st'.wm.argCap = st.wm.argCap ∧
  st'.wm.projCap = st.wm.projCap ∧
  (∀ idx : UInt32, idx.toNat < outerArgBase.toNat → st'.wm.argAt idx = st.wm.argAt idx) ∧
  (∀ idx : Nat, idx < st.wm.projSp.toNat →
    st'.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
    st'.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
    st'.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0) ∧
  st'.wm.projSp = st.wm.projSp ∧
  match sr with
  | .done rIota =>
    if rIota = nullHandle then
      st'.wm.argSp = st.wm.argSp ∧
      (∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st'.wm.argAt idx = st.wm.argAt idx)
    else
      ∃ (nConsumed : Nat) (RhsApp : Expr .anon),
        nConsumed ≤ recArgs.length ∧
        st'.wm.argSp.toNat = st.wm.argSp.toNat - nConsumed ∧
        outerArgBase.toNat ≤ st'.wm.argSp.toNat ∧
        (∀ idx : UInt32, idx.toNat < st'.wm.argSp.toNat → st'.wm.argAt idx = st.wm.argAt idx) ∧
        ExprDenotes st'.arena rIota RhsApp ∧
        ArgStackDenotes st'.arena st'.wm outerArgBase st'.wm.argSp (recArgs.drop nConsumed) ∧
        (∀ S : Nat → Prop,
          FVarsOrdered S (Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) us) recArgs) →
          FVarsOrdered S (Expr.mkAppN RhsApp (recArgs.drop nConsumed))) ∧
        ∀ (lim caps : UInt32) (d : Nat),
          st'.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible st.taskCaps caps = true →
          CapsSound st.arena.env envAt lim caps →
          KhmRedLE (envAt lim) d
            (Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) us) recArgs)
            (Expr.mkAppN RhsApp (recArgs.drop nConsumed))
  | .needIotaCert recTy ctorTy recArgBase majorIdx rulePrefix
      majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB =>
    oAB = outerArgBase ∧ oPB = outerProjBase ∧
    majArgBase = st.wm.argSp ∧
    (∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st'.wm.argAt idx = st.wm.argAt idx) ∧
    majorIdx.toNat + 1 ≤ recArgs.length ∧
    recArgBase.toNat = st.wm.argSp.toNat - (majorIdx.toNat + 1) ∧
    outerArgBase.toNat ≤ recArgBase.toNat ∧
    recArgBase + (majorIdx + (1 : UInt32)) = majArgBase ∧
    ctorParams.toNat ≤ rulePrefix.toNat ∧
    rulePrefix.toNat ≤ majorIdx.toNat ∧
    ctorParams.toNat + nfields.toNat < 2 ^ 32 ∧
    st'.wm.argSp.toNat = majArgBase.toNat + (ctorParams.toNat + nfields.toNat) ∧
    (needIdxEq = false → majorIdx = rulePrefix) ∧
    ∃ (RecTy CtorTy MajPrep RhsApp : Expr .anon) (majArgs : List (Expr .anon)),
      ExprDenotes st'.arena recTy RecTy ∧
      ExprDenotes st'.arena ctorTy CtorTy ∧
      ExprDenotes st'.arena majPrep MajPrep ∧
      ExprDenotes st'.arena rhsApp RhsApp ∧
      ArgStackDenotes st'.arena st'.wm outerArgBase recArgBase (recArgs.drop (majorIdx.toNat + 1)) ∧
      ArgStackDenotes st'.arena st'.wm recArgBase majArgBase (recArgs.take (majorIdx.toNat + 1)) ∧
      ArgStackDenotes st'.arena st'.wm majArgBase st'.wm.argSp majArgs ∧
      (∀ S : Nat → Prop,
        FVarsOrdered S (Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) us) recArgs) →
        FVarsOrdered S RecTy ∧ FVarsOrdered S CtorTy ∧ FVarsOrdered S MajPrep ∧
        (∀ a ∈ recArgs.take (majorIdx.toNat + 1), FVarsOrdered S a) ∧
        (∀ a ∈ majArgs, FVarsOrdered S a) ∧
        FVarsOrdered S (Expr.mkAppN RhsApp (recArgs.drop (majorIdx.toNat + 1)))) ∧
      (needIdxEq = false →
        ∀ (lim caps : UInt32) (d : Nat),
          st'.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible st.taskCaps caps = true →
          CapsSound st.arena.env envAt lim caps →
          KhmCerts (envAt lim) d true (zeta CtorTy) (majArgs.map zeta) →
          (needParamsEq = true →
            KhmDefEqList (envAt lim) d
              ((recArgs.take ctorParams.toNat).map zeta)
              ((majArgs.take ctorParams.toNat).map zeta)) →
          KhmCerts (envAt lim) d true (zeta RecTy)
            ((recArgs.take majorIdx.toNat ++ [MajPrep]).map zeta) →
          KhmRedLE (envAt lim) d
            (Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) us) recArgs)
            (Expr.mkAppN RhsApp (recArgs.drop (majorIdx.toNat + 1))))
  | .fallback => st'.wm.argSp = st.wm.argSp
  | _ => False

private theorem wmIotaAfterCtor_sound {envAt : UInt32 → Env .anon} {st st3 : WmState}
    {fInst : Nat} {cs : ConstSoA}
    {recHead cHead majPrep recCid ctorCid majorIdx rulePrefix needArgs numLvls ctorNumLvls
     recTop majArgBase majArity ctorParams nfields rFlags rhsRaw outerArgBase outerProjBase : UInt32}
    {lvlOff ri : Nat}
    {usR usC : List Level} {recArgs : List (Expr .anon)} {MajPrep : Expr .anon}
    (hcs : cs = st.arena.env.consts)
    (hmajAB : majArgBase = st.wm.argSp)
    (hrecTop : recTop = st.wm.argSp - (1 : UInt32))
    (hmI : majorIdx = hi16 (cs.aux0At recCid))
    (hrP : rulePrefix = lo16 (cs.aux0At recCid))
    (hneed : needArgs = majorIdx + (1 : UInt32))
    (hnl : numLvls = cmetaNumLvls (cs.meta0At recCid))
    (hcnl : ctorNumLvls = cmetaNumLvls (cs.meta0At ctorCid))
    (hmajAr : majArity = st3.wm.argSp - majArgBase)
    (hmajArEq : majArity = ctorParams + nfields)
    (hctorCid : ctorCid = (st.arena.env.recRules.ctorCid.getD ri 0) ||| 0)
    (hrFlags : rFlags = (st.arena.env.recRules.flags.getD ri 0) ||| 0)
    (hcParams : ctorParams = (st.arena.env.recRules.ctorParams.getD ri 0) ||| 0)
    (hnfields : nfields = (st.arena.env.recRules.nfields.getD ri 0) ||| 0)
    (hrhsRaw : rhsRaw = (st.arena.env.recRules.rhs.getD ri nullHandle) ||| 0)
    (hriLo : recRulesStart (cs.aux1At recCid) ≤ ri)
    (hriHi : ri < recRulesStart (cs.aux1At recCid) + recRulesCount (cs.aux1At recCid))
    (hnInert : (rFlags &&& rflagInert) = (0 : UInt32))
    (hPlain : (rFlags &&& rflagPlain) ≠ (0 : UInt32))
    (hcnlLe : ctorNumLvls.toNat ≤ numLvls.toNat)
    (hlvlOff : lvlOff = numLvls.toNat - ctorNumLvls.toNat)
    (hlvlOffLe : lvlOff ≤ 1)
    (hst : WmFullStateInv envAt st) (hst3 : WmFullStateInv envAt st3)
    (hext03 : ArenaExt st.arena st3.arena)
    (hep3 : st3.curEpoch = st.curEpoch)
    (htl3 : st3.taskLimit = st.taskLimit) (htc3 : st3.taskCaps = st.taskCaps)
    (hmrLe3 : st.maxReadLim.toNat ≤ st3.maxReadLim.toNat)
    (haLe3 : st.wm.argSp.toNat ≤ st3.wm.argSp.toNat)
    (haC3 : st3.wm.argCap = st.wm.argCap) (hpC3 : st3.wm.projCap = st.wm.projCap)
    (hpSp3 : st3.wm.projSp = st.wm.projSp)
    (haKeep3 : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st3.wm.argAt idx = st.wm.argAt idx)
    (hpKeep3 : ∀ idx : Nat, idx < st.wm.projSp.toNat →
      st3.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
      st3.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
      st3.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0)
    (hvisR : cs.isVisibleAt recCid st.taskLimit = true)
    (hkindR : cmetaKind (cs.meta0At recCid) = ckindRec)
    (hvisC : cs.isVisibleAt ctorCid st.taskLimit = true)
    (hRRead : (cs.declLimitAt recCid + (1 : UInt32)).toNat ≤ st3.maxReadLim.toNat)
    (hCRead : (cs.declLimitAt ctorCid + (1 : UInt32)).toNat ≤ st3.maxReadLim.toNat)
    (hrecHeadD : ExprDenotes st3.arena recHead (.const (st.arena.env.keyOfCid recCid) usR))
    (husRLen : usR.length = numLvls.toNat)
    (husRD : ∀ (j : Nat) (_ : j < usR.length), LvlDenotes st3.arena (st3.arena.exprConstLvlAt recHead j) usR[j]!)
    (hrecArgsD : ArgStackDenotes st3.arena st3.wm outerArgBase st.wm.argSp recArgs)
    (hneedLe : majorIdx.toNat + 1 ≤ recArgs.length)
    (hmajPrepD : ExprDenotes st3.arena majPrep MajPrep)
    (hcHeadD : ExprDenotes st3.arena cHead (.const (st.arena.env.keyOfCid ctorCid) usC))
    (hmajHeadEq : MajPrep.getAppFn = .const (st.arena.env.keyOfCid ctorCid) usC)
    (husCLen : usC.length = ctorNumLvls.toNat)
    (husCD : ∀ (j : Nat) (_ : j < usC.length), LvlDenotes st3.arena (st3.arena.exprConstLvlAt cHead j) usC[j]!)
    (hmajArgsD : ArgStackDenotes st3.arena st3.wm st.wm.argSp st3.wm.argSp MajPrep.getAppArgs)
    (hMajOrd : ∀ S : Nat → Prop, FVarsOrdered S recArgs[majorIdx.toNat] → FVarsOrdered S MajPrep)
    (hMajRed : ∀ (lim caps : UInt32) (d : Nat),
      st3.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible st.taskCaps caps = true →
      CapsSound st.arena.env envAt lim caps →
      KhmRedLE (envAt lim) d recArgs[majorIdx.toNat] MajPrep) :
    WmIotaPost envAt st recCid usR recArgs outerArgBase outerProjBase
      (wmIotaAfterCtor fInst st3 cs recHead cHead majPrep recCid ctorCid majorIdx rulePrefix
        needArgs numLvls ctorNumLvls recTop majArgBase majArity ctorParams nfields rFlags rhsRaw
        outerArgBase outerProjBase lvlOff) := by
  have hrr0 := hst.envSim.recRulePlain (lim := st.taskLimit) (ri := ri)
    (hcs ▸ hvisR) (hcs ▸ hkindR) (hcs ▸ hriLo) (hcs ▸ hriHi)
    (by rw [← hctorCid, ← hcs]; exact hvisC)
    (by rw [← hrFlags]; exact hnInert) (by rw [← hrFlags]; exact hPlain)
  obtain ⟨cv0, rules0, rl0, cvj0, cnP0, cnF0, RecTyRaw, CtorTyRaw, RhsRaw,
          hRfind0, hcv0Len, hCfind0, hcvj0Len, hrlFind0, hrl0P, hrl0F, hCPleRP, hRPleMI, hCPNF32, _, _, _,
          hRecNL, hRecDen, hRecInst0, hCtorNL, hCtorDen, hCtorInst0, hRhsNL, hRhsDen, hRhsInst0⟩ := hrr0
  have hCPleRP' : ctorParams.toNat ≤ rulePrefix.toNat := by rw [hrP, hcs, hcParams]; exact hCPleRP
  have hRPleMI' : rulePrefix.toNat ≤ majorIdx.toNat := by rw [hmI, hrP, hcs]; exact hRPleMI
  have hCPNF32' : ctorParams.toNat + nfields.toNat < 2 ^ 32 := by rw [hcParams, hnfields]; exact hCPNF32
  have hneedNat : needArgs.toNat = majorIdx.toNat + 1 := by
    have := hi16_lt (cs.aux0At recCid)
    rw [hneed, UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by rw [hmI]; omega)]
  have hmajArNat : majArity.toNat = ctorParams.toNat + nfields.toNat := by
    rw [hmajArEq, UInt32.toNat_add, Nat.mod_eq_of_lt hCPNF32']
  have hmajArgsLen : MajPrep.getAppArgs.length = ctorParams.toNat + nfields.toNat := by
    have h1 := hmajArgsD.2.2.1
    have h2 : majArity.toNat = st3.wm.argSp.toNat - st.wm.argSp.toNat := by
      rw [hmajAr, hmajAB]; exact u32_sub_toNat haLe3
    omega
  have hclSpec := wmIotaCheckLvls_sound cHead recHead ctorNumLvls.toNat lvlOff ctorNumLvls.toNat 0 st3
    (usC := usC) (usR := usR) (Nat.zero_add _) husCLen (by omega) hst3.toLvl
    (fun j hj => husCD j (by omega))
    (fun j hj => husRD (lvlOff + j) (by omega))
    hcHeadD.live hrecHeadD.live
  unfold wmIotaAfterCtor
  rcases hcl : wmIotaCheckLvls cHead recHead ctorNumLvls.toNat lvlOff ctorNumLvls.toNat 0 st3 with ⟨st4, lvlsOk⟩
  rw [hcl] at hclSpec; dsimp only at hclSpec
  obtain ⟨hext34, hexpr34, hwm34, hep34, htl34, htc34, hmr34, hlvl4, hlvlsOk⟩ := hclSpec
  have hst4 : WmFullStateInv envAt st4 :=
    hst3.ofLvlState hext34 hexpr34 hwm34 htl34 htc34 hmr34 hlvl4
  have hext04 : ArenaExt st.arena st4.arena := hext03.trans hext34
  have hep4 : st4.curEpoch = st.curEpoch := hep34.trans hep3
  have htl4 : st4.taskLimit = st.taskLimit := htl34.trans htl3
  have htc4 : st4.taskCaps = st.taskCaps := htc34.trans htc3
  have hmrLe4 : st.maxReadLim.toNat ≤ st4.maxReadLim.toNat := hmr34 ▸ hmrLe3
  have haC4 : st4.wm.argCap = st.wm.argCap := (congrArg WmArea.argCap hwm34).trans haC3
  have hpC4 : st4.wm.projCap = st.wm.projCap := (congrArg WmArea.projCap hwm34).trans hpC3
  have hpSp4 : st4.wm.projSp = st.wm.projSp := (congrArg WmArea.projSp hwm34).trans hpSp3
  have haSp4 : st4.wm.argSp = st3.wm.argSp := congrArg WmArea.argSp hwm34
  have haKeep4 : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st4.wm.argAt idx = st.wm.argAt idx := by
    intro idx hidx; rw [hwm34]; exact haKeep3 idx hidx
  have hpKeep4 : ∀ idx : Nat, idx < st.wm.projSp.toNat →
      st4.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
      st4.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
      st4.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
    intro idx hidx; rw [hwm34]; exact hpKeep3 idx hidx
  have hoABle : outerArgBase.toNat ≤ st.wm.argSp.toNat := hrecArgsD.1
  have hwmR4WF : (st4.wm.setArgSp majArgBase).WellFormed :=
    WmArea.setArgSp_wf hst4.wmWF (by rw [hmajAB, haC4]; exact hst.wmWF.1)
  refine ite_not_elim (fun _ => ?_) (fun hlvlsT => ?_)
  · exact ⟨hext04, hst4.withWm hwmR4WF, hep4, htl4, htc4, hmrLe4, haC4, hpC4,
           fun idx hidx => haKeep4 idx (by omega), hpKeep4, hpSp4,
           by dsimp only; rw [prop_ite_true rfl]; exact ⟨hmajAB, haKeep4⟩⟩
  · have hlvlsEq := hlvlsOk hlvlsT
    have hprlSpec := pushConstLvlsLoop_spec st4.arena recHead numLvls.toNat numLvls.toNat 0 st4.wm
      (Nat.zero_add _) hst4.wmWF
    rcases hprl : pushConstLvlsLoop st4.arena recHead numLvls.toNat numLvls.toNat 0 st4.wm with ⟨wm2, okRL⟩
    rw [hprl] at hprlSpec; dsimp only at hprlSpec
    obtain ⟨hwm2, haS2, haSp2, haC2, _, _, _, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, hlC2, _, _, hokRL⟩ := hprlSpec
    have hwmR2WF : ((wm2.setLvlSp st4.wm.lvlSp).setArgSp majArgBase).WellFormed :=
      WmArea.setArgSp_wf (WmArea.setLvlSp_wf hwm2 (by rw [hlC2]; exact hst4.wmWF.2.2.2.2.2.2.2.2.1))
        (by rw [hmajAB]; change wm2.argCap.toNat ≥ _; rw [haC2, haC4]; exact hst.wmWF.1)
    have haKeep2 : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → wm2.argAt idx = st.wm.argAt idx := by
      intro idx hidx; unfold WmArea.argAt; rw [haS2]; exact haKeep4 idx hidx
    have hpKeep2 : ∀ idx : Nat, idx < st.wm.projSp.toNat →
        wm2.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
        wm2.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
        wm2.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
      intro idx hidx; rw [hpSt2, hpFd2, hpMk2]; exact hpKeep4 idx hidx
    refine ite_not_elim (fun _ => ?_) (fun hokRLT => ?_)
    · exact ⟨hext04, hst4.withWm hwmR2WF, hep4, htl4, htc4, hmrLe4,
             haC2.trans haC4, hpC2.trans hpC4, fun idx hidx => haKeep2 idx (by omega),
             hpKeep2, hpSp2.trans hpSp4, hmajAB⟩
    · obtain ⟨hlSp2, hgetRL⟩ := hokRL hokRLT
      have hconstLvl34 : ∀ (e : ExprId), LiveExprHandle st3.arena e → ∀ j,
          st4.arena.exprConstLvlAt e j = st3.arena.exprConstLvlAt e j := by
        intro e he j; unfold ConIxArena.exprConstLvlAt
        rw [hext34.exprTag_eq he, hext34.exprArg1_eq he]
        unfold ConIxArena.lvlSliceElemAt; rw [hexpr34, hext34.env_eq_get]
      have hsliceR : WmLvlSliceDenotes st4.arena wm2 st4.wm.lvlSp numLvls usR := by
        refine ⟨husRLen, by have := UInt32.toNat_lt wm2.lvlSp; omega, fun k hk => ?_⟩
        rw [hgetRL k (by omega), Nat.zero_add, hconstLvl34 recHead hrecHeadD.live k]
        have hd := (husRD k hk).mono hext34
        rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hd
      have hRhsD4 : ExprDenotes st4.arena rhsRaw RhsRaw := by
        rw [hrhsRaw]; exact hRhsDen st4.arena hext04.env_eq_get hst4.arenaInv
      have hinstR := exprInstLevels_sound wm2 st4.wm.lvlSp numLvls st4.curEpoch fInst st4.arena rhsRaw
        hst4.arenaInv hsliceR hRhsD4 hRhsNL
      rcases hrr : exprInstLevels wm2 st4.wm.lvlSp numLvls st4.curEpoch fInst st4.arena rhsRaw with ⟨a1, rhsInst⟩
      rw [hrr] at hinstR; dsimp only at hinstR
      obtain ⟨hext41, hi1, hokRhs⟩ := hinstR
      have hext01 : ArenaExt st.arena a1 := hext04.trans hext41
      refine ite_elim (fun _ => ?_) (fun hsR => ?_)
      · exact ⟨hext01, hst4.withArenaWm hext41 hi1 hwmR2WF, hep4, htl4, htc4, hmrLe4,
               haC2.trans haC4, hpC2.trans hpC4, fun idx hidx => haKeep2 idx (by omega),
               hpKeep2, hpSp2.trans hpSp4, hmajAB⟩
      · obtain ⟨RhsInst, hRhsInstD, hRhsInstLE⟩ := hokRhs hsR
        have hRecD1 : ExprDenotes a1 (cs.typeIdAt recCid) RecTyRaw := by
          rw [hcs]; exact hRecDen a1 hext01.env_eq_get hi1
        have hsliceR1 : WmLvlSliceDenotes a1 wm2 st4.wm.lvlSp numLvls usR :=
          ⟨hsliceR.1, hsliceR.2.1, fun k hk => (hsliceR.2.2 k hk).mono hext41⟩
        have hinstRec := exprInstLevels_sound wm2 st4.wm.lvlSp numLvls st4.curEpoch fInst a1
          (cs.typeIdAt recCid) hi1 hsliceR1 hRecD1 hRecNL
        rcases hrt : exprInstLevels wm2 st4.wm.lvlSp numLvls st4.curEpoch fInst a1
            (cs.typeIdAt recCid) with ⟨a2, recTyInst⟩
        rw [hrt] at hinstRec; dsimp only at hinstRec
        obtain ⟨hext12, hi2, hokRec⟩ := hinstRec
        have hext42 : ArenaExt st4.arena a2 := hext41.trans hext12
        have hext02 : ArenaExt st.arena a2 := hext04.trans hext42
        refine ite_elim (fun _ => ?_) (fun hsRec => ?_)
        · exact ⟨hext02, hst4.withArenaWm hext42 hi2 hwmR2WF, hep4, htl4, htc4, hmrLe4,
                 haC2.trans haC4, hpC2.trans hpC4, fun idx hidx => haKeep2 idx (by omega),
                 hpKeep2, hpSp2.trans hpSp4, hmajAB⟩
        · obtain ⟨RecTyInst, hRecInstD, hRecInstLE⟩ := hokRec hsRec
          unfold wmIotaAfterRec
          have hwm3WF : (wm2.setLvlSp st4.wm.lvlSp).WellFormed :=
            WmArea.setLvlSp_wf hwm2 (by rw [hlC2]; exact hst4.wmWF.2.2.2.2.2.2.2.2.1)
          have hpclSpec := pushConstLvlsLoop_spec a2 cHead ctorNumLvls.toNat ctorNumLvls.toNat 0
            (wm2.setLvlSp st4.wm.lvlSp) (Nat.zero_add _) hwm3WF
          rcases hpcl : pushConstLvlsLoop a2 cHead ctorNumLvls.toNat ctorNumLvls.toNat 0
              (wm2.setLvlSp st4.wm.lvlSp) with ⟨wm4, okCL⟩
          rw [hpcl] at hpclSpec; dsimp only at hpclSpec
          obtain ⟨hwm4, haS4, haSp4', haC4', _, _, _, hpSt4, hpFd4, hpMk4, hpSp4', hpC4', hlC4, _, _, hokCL⟩ := hpclSpec
          have hwm5WF : (wm4.setLvlSp st4.wm.lvlSp).WellFormed :=
            WmArea.setLvlSp_wf hwm4 (by rw [hlC4]; change st4.wm.lvlSp.toNat ≤ wm2.lvlCap.toNat; rw [hlC2]; exact hst4.wmWF.2.2.2.2.2.2.2.2.1)
          have hwmR4'WF : ((wm4.setLvlSp st4.wm.lvlSp).setArgSp majArgBase).WellFormed :=
            WmArea.setArgSp_wf hwm5WF (by rw [hmajAB]; change wm4.argCap.toNat ≥ _; rw [haC4']; change wm2.argCap.toNat ≥ _; rw [haC2, haC4]; exact hst.wmWF.1)
          have haKeep4' : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → wm4.argAt idx = st.wm.argAt idx := by
            intro idx hidx; unfold WmArea.argAt; rw [haS4]; exact haKeep2 idx hidx
          have hpKeep4' : ∀ idx : Nat, idx < st.wm.projSp.toNat →
              wm4.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
              wm4.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
              wm4.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
            intro idx hidx; rw [hpSt4, hpFd4, hpMk4]; exact hpKeep2 idx hidx
          refine ite_not_elim (fun _ => ?_) (fun hokCLT => ?_)
          · exact ⟨hext02, hst4.withArenaWm hext42 hi2 hwmR4'WF, hep4, htl4, htc4, hmrLe4,
                   haC4'.trans (haC2.trans haC4), hpC4'.trans (hpC2.trans hpC4),
                   fun idx hidx => haKeep4' idx (by omega), hpKeep4',
                   hpSp4'.trans (hpSp2.trans hpSp4), hmajAB⟩
          · obtain ⟨hlSp4, hgetCL⟩ := hokCL hokCLT
            have hcHeadD2 : ExprDenotes a2 cHead (.const (st.arena.env.keyOfCid ctorCid) usC) :=
              hcHeadD.mono (hext34.trans hext42)
            have hsliceC : WmLvlSliceDenotes a2 wm4 st4.wm.lvlSp ctorNumLvls usC := by
              refine ⟨husCLen, by have := UInt32.toNat_lt wm4.lvlSp; change st4.wm.lvlSp.toNat + ctorNumLvls.toNat < 2 ^ 32; have : st4.wm.lvlSp.toNat + ctorNumLvls.toNat = wm4.lvlSp.toNat := hlSp4.symm; omega, fun k hk => ?_⟩
              have hget := hgetCL k (by omega)
              rw [Nat.zero_add] at hget
              change wm4.lvlAt (st4.wm.lvlSp + UInt32.ofNat k) = _ at hget
              change LvlDenotes a2 (wm4.lvlAt (st4.wm.lvlSp + UInt32.ofNat k)) usC[k]
              rw [hget]
              have hd := hcHeadD2.const_lvl_denotes k hk
              rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hd
            have hCtorD2 : ExprDenotes a2 (cs.typeIdAt ctorCid) CtorTyRaw := by
              rw [hcs, hctorCid]; exact hCtorDen a2 hext02.env_eq_get hi2
            have hinstC := exprInstLevels_sound wm4 st4.wm.lvlSp ctorNumLvls st4.curEpoch fInst a2
              (cs.typeIdAt ctorCid) hi2 hsliceC hCtorD2 hCtorNL
            rcases hct : exprInstLevels wm4 st4.wm.lvlSp ctorNumLvls st4.curEpoch fInst a2
                (cs.typeIdAt ctorCid) with ⟨a3, ctorTyInst⟩
            rw [hct] at hinstC; dsimp only at hinstC
            obtain ⟨hext23, hi3, hokCtor⟩ := hinstC
            have hext43 : ArenaExt st4.arena a3 := hext42.trans hext23
            have hext03' : ArenaExt st.arena a3 := hext04.trans hext43
            refine ite_elim (fun _ => ?_) (fun hsCtor => ?_)
            · exact ⟨hext03', hst4.withArenaWm hext43 hi3 hwmR4'WF, hep4, htl4, htc4, hmrLe4,
                     haC4'.trans (haC2.trans haC4), hpC4'.trans (hpC2.trans hpC4),
                     fun idx hidx => haKeep4' idx (by omega), hpKeep4',
                     hpSp4'.trans (hpSp2.trans hpSp4), hmajAB⟩
            · obtain ⟨CtorTyInst, hCtorInstD, hCtorInstLE⟩ := hokCtor hsCtor
              unfold wmIotaAfterCtorTy
              let wm5 := wm4.setLvlSp st4.wm.lvlSp
              have hwm5Sp : wm5.argSp = st3.wm.argSp := haSp4'.trans (haSp2.trans haSp4)
              have hwm5ArgAt : ∀ idx : UInt32, wm5.argAt idx = st3.wm.argAt idx := by
                intro idx; unfold WmArea.argAt; dsimp only [wm5, WmArea.setLvlSp]
                rw [haS4]; change wm2.argStack.getD _ _ ||| _ = _; rw [haS2, hwm34]
              have hrecArgs3 : ArgStackDenotes a3 wm5 outerArgBase st.wm.argSp recArgs :=
                (hrecArgsD.mono (hext34.trans hext43)).agree (by rw [hwm5Sp]; exact haLe3)
                  (fun idx _ => hwm5ArgAt idx)
              have hmajArgs3 : ArgStackDenotes a3 wm5 st.wm.argSp wm5.argSp MajPrep.getAppArgs := by
                have h0 := (hmajArgsD.mono (hext34.trans hext43)).agree (by rw [hwm5Sp]; exact Nat.le_refl _)
                  (fun idx _ => hwm5ArgAt idx)
                rwa [← hwm5Sp] at h0
              have hprefSpec := applyStackSliceLoop_spec wm5 recTop st4.curEpoch
                (slice := recArgs.take rulePrefix.toNat) rulePrefix.toNat 0 a3 rhsInst
                (by rw [Nat.zero_add, List.length_take, Nat.min_eq_left (by omega)])
                hi3 (hRhsInstD.mono (hext12.trans hext23))
                (fun j hj => by
                  rw [List.length_take, Nat.min_eq_left (by omega)] at hj
                  rw [List.getElem_take, hrecTop]
                  exact hrecArgs3.2.2.2 j (by omega))
              rcases hap1 : applyStackSliceLoop wm5 recTop st4.curEpoch rulePrefix.toNat 0 a3 rhsInst with ⟨a4, rhsWithPrefix⟩
              rw [hap1] at hprefSpec; dsimp only at hprefSpec
              obtain ⟨hext34', hi4, hokPref⟩ := hprefSpec
              have hext44 : ArenaExt st4.arena a4 := hext43.trans hext34'
              have hext04' : ArenaExt st.arena a4 := hext04.trans hext44
              refine ite_elim (fun _ => ?_) (fun hsPref => ?_)
              · exact ⟨hext04', hst4.withArenaWm hext44 hi4 hwmR4'WF, hep4, htl4, htc4, hmrLe4,
                       haC4'.trans (haC2.trans haC4), hpC4'.trans (hpC2.trans hpC4),
                       fun idx hidx => haKeep4' idx (by omega), hpKeep4',
                       hpSp4'.trans (hpSp2.trans hpSp4), hmajAB⟩
              · have hPrefD := hokPref hsPref
                rw [List.drop_zero] at hPrefD
                have hmajTopEq : ∀ j < nfields.toNat,
                    (wm5.argSp - (1 : UInt32) - ctorParams) - UInt32.ofNat j =
                    wm5.argSp - (1 : UInt32) - UInt32.ofNat (ctorParams.toNat + j) := by
                  intro j hj
                  apply u32_eq_of_toNat_eq
                  have hlt32 := UInt32.toNat_lt wm5.argSp
                  have hge : ctorParams.toNat + nfields.toNat ≤ wm5.argSp.toNat := by
                    have := hmajArgs3.1; have := hmajArgs3.2.2.1; omega
                  have h1n : (1 : UInt32).toNat = 1 := rfl
                  have hs1 : (wm5.argSp - (1 : UInt32)).toNat = wm5.argSp.toNat - 1 := u32_sub_toNat (by omega)
                  have hs2 : (wm5.argSp - (1 : UInt32) - ctorParams).toNat = wm5.argSp.toNat - 1 - ctorParams.toNat := by
                    rw [u32_sub_toNat (by omega), hs1]
                  rw [u32_sub_toNat (by rw [hs2, u32_ofNat_toNat (by omega)]; omega),
                      hs2, u32_ofNat_toNat (by omega),
                      u32_sub_toNat (by rw [hs1, u32_ofNat_toNat (by omega)]; omega),
                      hs1, u32_ofNat_toNat (by omega)]
                  omega
                have hfldsSpec := applyStackSliceLoop_spec wm5 (wm5.argSp - (1 : UInt32) - ctorParams) st4.curEpoch
                  (slice := MajPrep.getAppArgs.drop ctorParams.toNat) nfields.toNat 0 a4 rhsWithPrefix
                  (by rw [Nat.zero_add, List.length_drop]; omega)
                  hi4 hPrefD
                  (fun j hj => by
                    rw [List.length_drop] at hj
                    rw [hmajTopEq j (by omega), List.getElem_drop]
                    exact (hmajArgs3.2.2.2 (ctorParams.toNat + j) (by omega)).mono hext34')
                rcases hap2 : applyStackSliceLoop wm5 (wm5.argSp - (1 : UInt32) - ctorParams) st4.curEpoch
                    nfields.toNat 0 a4 rhsWithPrefix with ⟨a5, rhsApp⟩
                rw [hap2] at hfldsSpec; dsimp only at hfldsSpec
                obtain ⟨hext45, hi5, hokApp⟩ := hfldsSpec
                have hext45' : ArenaExt st4.arena a5 := hext44.trans hext45
                have hext05 : ArenaExt st.arena a5 := hext04.trans hext45'
                refine ite_elim (fun _ => ?_) (fun hsApp => ?_)
                · exact ⟨hext05, hst4.withArenaWm hext45' hi5 hwmR4'WF, hep4, htl4, htc4, hmrLe4,
                         haC4'.trans (haC2.trans haC4), hpC4'.trans (hpC2.trans hpC4),
                         fun idx hidx => haKeep4' idx (by omega), hpKeep4',
                         hpSp4'.trans (hpSp2.trans hpSp4), hmajAB⟩
                · have hAppD := hokApp hsApp
                  rw [List.drop_zero, ← mkAppN_append] at hAppD
                  let RhsApp := Expr.mkAppN RhsInst (recArgs.take rulePrefix.toNat ++ MajPrep.getAppArgs.drop ctorParams.toNat)
                  have hsplit := argStack_split_top (hrecArgs3.mono (hext34'.trans hext45)) hneedLe
                  have hneedU32 : UInt32.ofNat (majorIdx.toNat + 1) = needArgs :=
                    u32_eq_of_toNat_eq (by rw [hneedNat, u32_ofNat_toNat (by have := hi16_lt (cs.aux0At recCid); rw [hmI]; omega)])
                  have hrecABEq : st.wm.argSp - UInt32.ofNat (majorIdx.toNat + 1) = majArgBase - needArgs := by
                    rw [hmajAB, hneedU32]
                  have hrecABNat : (majArgBase - needArgs).toNat = st.wm.argSp.toNat - (majorIdx.toNat + 1) := by
                    rw [← hrecABEq]; exact hsplit.2.1
                  have hoABleRec : outerArgBase.toNat ≤ (majArgBase - needArgs).toNat := by
                    rw [← hrecABEq]; exact hsplit.1
                  have hrecAdd : (majArgBase - needArgs) + (majorIdx + (1 : UInt32)) = majArgBase := by
                    apply u32_eq_of_toNat_eq
                    have hlt32 := UInt32.toNat_lt st.wm.argSp
                    have h1 : (majorIdx + (1 : UInt32)).toNat = majorIdx.toNat + 1 := by rw [← hneed]; exact hneedNat
                    have hlen := hrecArgsD.2.2.1; have hlo := hrecArgsD.1
                    rw [UInt32.toNat_add, hrecABNat, h1, Nat.mod_eq_of_lt (by omega), hmajAB]
                    omega
                  have hRemArgsD : ArgStackDenotes a5 wm5 outerArgBase (majArgBase - needArgs)
                      (recArgs.drop (majorIdx.toNat + 1)) := by
                    rw [← hrecABEq]; exact hsplit.2.2.2
                  have hHeadArgsD : ArgStackDenotes a5 wm5 (majArgBase - needArgs) majArgBase
                      (recArgs.take (majorIdx.toNat + 1)) := by
                    rw [← hrecABEq, hmajAB]; exact hsplit.2.2.1
                  have hMajArgsD5 : ArgStackDenotes a5 wm5 majArgBase wm5.argSp MajPrep.getAppArgs := by
                    rw [hmajAB]; exact hmajArgs3.mono (hext34'.trans hext45)
                  have hRecInstD5 : ExprDenotes a5 recTyInst RecTyInst := hRecInstD.mono (hext23.trans (hext34'.trans hext45))
                  have hCtorInstD5 : ExprDenotes a5 ctorTyInst CtorTyInst := hCtorInstD.mono (hext34'.trans hext45)
                  have hMajPrepD5 : ExprDenotes a5 majPrep MajPrep := hmajPrepD.mono (hext34.trans hext45')
                  have hiotaRule : (majorIdx != rulePrefix) = false →
                      ∀ (lim caps : UInt32) (d : Nat),
                        st4.maxReadLim.toNat ≤ lim.toNat →
                        capsCompatible st.taskCaps caps = true →
                        CapsSound st.arena.env envAt lim caps →
                        KhmCerts (envAt lim) d true (zeta CtorTyInst) (MajPrep.getAppArgs.map zeta) →
                        (((rFlags &&& rflagParamsBlind) == (0 : UInt32) && ctorParams != (0 : UInt32)) = true →
                          KhmDefEqList (envAt lim) d
                            ((recArgs.take ctorParams.toNat).map zeta)
                            ((MajPrep.getAppArgs.take ctorParams.toNat).map zeta)) →
                        KhmCerts (envAt lim) d true (zeta RecTyInst)
                          ((recArgs.take majorIdx.toNat ++ [MajPrep]).map zeta) →
                        KhmRedLE (envAt lim) d
                          (Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) usR) recArgs)
                          (Expr.mkAppN RhsApp (recArgs.drop (majorIdx.toNat + 1))) := by
                    intro hidxF lim caps d hlim2 hcomp hcsLim hCertC hParEq hCertR
                    have hmIrP : majorIdx = rulePrefix := by
                      cases hb : (majorIdx == rulePrefix) with
                      | true => exact (beqU32_eq_true _ _).mp hb
                      | false =>
                        have : (majorIdx != rulePrefix) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
                        rw [this] at hidxF; exact Bool.noConfusion hidxF
                    have hlim3 : st3.maxReadLim.toNat ≤ lim.toNat := hmr34 ▸ hlim2
                    have hvisRL := isVisibleAt_of_declLimit_succ_le hvisR (Nat.le_trans hRRead hlim3)
                    have hvisCL := isVisibleAt_of_declLimit_succ_le hvisC (Nat.le_trans hCRead hlim3)
                    have hrrL := hst.envSim.recRulePlain (lim := lim) (ri := ri)
                      (hcs ▸ hvisRL) (hcs ▸ hkindR) (hcs ▸ hriLo) (hcs ▸ hriHi)
                      (by rw [← hctorCid, ← hcs]; exact hvisCL)
                      (by rw [← hrFlags]; exact hnInert) (by rw [← hrFlags]; exact hPlain)
                    obtain ⟨cv, rules, rl, cvj, cnP, cnF, RecTyRaw', CtorTyRaw', RhsRaw',
                            hRfind, hcvLen, hCfind, hcvjLen, hrlFind, hrlP, hrlF, _, _, _, hrlFire,
                            hrlPB, hrlLvls, _, hRecDen', hRecInst', _, hCtorDen', hCtorInst', _, hRhsDen', hRhsInst'⟩ := hrrL
                    have hRecRawEq : RecTyRaw = RecTyRaw' :=
                      (hRecDen st.arena rfl hst.arenaInv).det (hRecDen' st.arena rfl hst.arenaInv)
                    have hCtorRawEq : CtorTyRaw = CtorTyRaw' :=
                      (hCtorDen st.arena rfl hst.arenaInv).det (hCtorDen' st.arena rfl hst.arenaInv)
                    have hRhsRawEq : RhsRaw = RhsRaw' :=
                      (hRhsDen st.arena rfl hst.arenaInv).det (hRhsDen' st.arena rfl hst.arenaInv)
                    subst hRecRawEq; subst hCtorRawEq; subst hRhsRawEq
                    have hcvLen' : usR.length = cv.levelParams.length := by rw [husRLen, hnl, hcs, hcvLen]
                    have hcvjLen' : usC.length = cvj.levelParams.length := by rw [husCLen, hcnl, hcs, hctorCid, hcvjLen]
                    have hrlP' : rl.ctorParams = ctorParams.toNat := by rw [hcParams]; exact hrlP
                    have hrlF' : rl.nfields = nfields.toNat := by rw [hnfields]; exact hrlF
                    have hCfind' : (envAt lim).find? (st.arena.env.keyOfCid ctorCid) = some (.ctorInfo cvj cnP cnF) := by
                      rw [hctorCid]; exact hCfind
                    have hrlFind' : rules.find? (fun r' => r'.ctor == st.arena.env.keyOfCid ctorCid) = some rl := by
                      rw [hctorCid]; exact hrlFind
                    have hRfind' : (envAt lim).find? (st.arena.env.keyOfCid recCid) =
                        some (.recInfo cv majorIdx.toNat rulePrefix.toNat rules) := by
                      rw [hmI, hrP, hcs]; exact hRfind
                    -- Reduce `recArgs[majorIdx]` to `Maj'` with `LevelEquivExpr Maj' (zeta MajPrep)`
                    obtain ⟨Maj', hMajRed', hMajLE⟩ := hMajRed lim caps d hlim3 hcomp hcsLim
                    have hMajEq : MajPrep = Expr.mkAppN (.const (st.arena.env.keyOfCid ctorCid) usC) MajPrep.getAppArgs := by
                      rw [← hmajHeadEq]; exact (mkAppN_getAppFn_getAppArgs MajPrep).symm
                    have hMajZeta : zeta MajPrep = Expr.mkAppN (.const (st.arena.env.keyOfCid ctorCid) usC) (MajPrep.getAppArgs.map zeta) :=
                      (congrArg zeta hMajEq).trans (zeta_mkAppN _ _)
                    have hMajZFn : (zeta MajPrep).getAppFn = .const (st.arena.env.keyOfCid ctorCid) usC := by
                      rw [hMajZeta, getAppFn_mkAppN_const]
                    have hMajZArgs : (zeta MajPrep).getAppArgs = MajPrep.getAppArgs.map zeta := by
                      rw [hMajZeta, getAppArgs_mkAppN_const]
                    have hFnLE := hMajLE.getAppFn
                    rw [hMajZFn] at hFnLE
                    generalize hMfn : Maj'.getAppFn = mfn at hFnLE
                    cases hFnLE with
                    | @const _ usj' _ husjLE =>
                      have hArgsLE : LevelEquivExpr.LevelEquivExprList Maj'.getAppArgs (MajPrep.getAppArgs.map zeta) := by
                        rw [← hMajZArgs]; exact hMajLE.getAppArgs
                      have hMaj'ArgsLen : Maj'.getAppArgs.length = rl.ctorParams + rl.nfields := by
                        rw [levelEquivExprList_length hArgsLE, List.length_map, hmajArgsLen, hrlP', hrlF']
                      let eHead := Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) usR) (recArgs.take (majorIdx.toNat + 1))
                      have heZeta : zeta eHead = Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) usR)
                          ((recArgs.take (majorIdx.toNat + 1)).map zeta) := zeta_mkAppN _ _
                      have heFn : (zeta eHead).getAppFn = .const (st.arena.env.keyOfCid recCid) usR := by
                        rw [heZeta, getAppFn_mkAppN_const]
                      have heArgs : (zeta eHead).getAppArgs = (recArgs.take (majorIdx.toNat + 1)).map zeta := by
                        rw [heZeta, getAppArgs_mkAppN_const]
                      have heArgsLen : (zeta eHead).getAppArgs.length = majorIdx.toNat + 1 := by
                        rw [heArgs, List.length_map, List.length_take, Nat.min_eq_left hneedLe]
                      have heMajGet : (zeta eHead).getAppArgs.getD majorIdx.toNat (.bvar 0) = zeta recArgs[majorIdx.toNat] := by
                        rw [heArgs, List.getD_eq_getElem?_getD,
                            List.getElem?_eq_getElem (by rw [List.length_map, List.length_take, Nat.min_eq_left hneedLe]; omega),
                            Option.getD_some, List.getElem_map, List.getElem_take]
                      have hFireLvls : ∀ φ, Level.EvalEqList φ usj'
                          (recFireComparands rl cv.levelParams usR cvj.levelParams (zeta eHead).getAppArgs rulePrefix.toNat).1 := by
                        have hcomp1 : (recFireComparands rl cv.levelParams usR cvj.levelParams (zeta eHead).getAppArgs rulePrefix.toNat).1 =
                            cvj.levelParams.map (fun p => Level.subst cv.levelParams usR (.param p)) := by
                          unfold recFireComparands; rw [hrlFire]
                        rw [hcomp1]
                        have husC_eq : LevelEquivList usC (cvj.levelParams.map (fun p => Level.subst cv.levelParams usR (.param p))) := by
                          apply levelEquivList_of_getElem!
                          · rw [List.length_map, hcvjLen']
                          · intro j hj
                            have hjC : j < ctorNumLvls.toNat := by omega
                            have hjV : j < cvj.levelParams.length := by omega
                            have h1 := hlvlsEq j (Nat.zero_le _) hjC
                            have h2 := hrlLvls (by omega) (by omega) usR hcvLen' j hjV
                            rw [List.getElem!_eq_getElem?_getD (l := cvj.levelParams.map _), List.getElem?_map,
                                List.getElem?_eq_getElem hjV, Option.map_some, Option.getD_some, h2]
                            have hoff : cv.levelParams.length - cvj.levelParams.length = lvlOff := by omega
                            rw [hoff]; exact h1
                        exact levelEquivList_trans husjLE husC_eq
                      have hFireParams : rl.compareParams = true →
                          KhmDefEqList (envAt lim) d (Maj'.getAppArgs.take rl.ctorParams)
                            (recFireComparands rl cv.levelParams usR cvj.levelParams (zeta eHead).getAppArgs rulePrefix.toNat).2 := by
                        intro hcp
                        have hcomp2 : (recFireComparands rl cv.levelParams usR cvj.levelParams (zeta eHead).getAppArgs rulePrefix.toNat).2 =
                            (recArgs.take rl.ctorParams).map zeta := by
                          unfold recFireComparands; rw [hrlFire]; dsimp only
                          rw [heArgs, ← List.map_take, List.take_take, Nat.min_eq_left (by omega)]
                        rw [hcomp2, hrlP']
                        by_cases hcp0 : ctorParams = (0 : UInt32)
                        · rw [hcp0]; exact .nil
                        · have hpb0 : (rFlags &&& rflagParamsBlind) = (0 : UInt32) := by
                            by_cases h0 : (rFlags &&& rflagParamsBlind) = (0 : UInt32)
                            · exact h0
                            · exfalso
                              have hpb := hrlPB (by rw [← hrFlags]; exact h0)
                              unfold RecRule.compareParams at hcp; rw [hrlFire, hpb] at hcp
                              exact Bool.noConfusion hcp
                          have hneedP : ((rFlags &&& rflagParamsBlind) == (0 : UInt32) && ctorParams != (0 : UInt32)) = true := by
                            rw [Bool.and_eq_true]
                            exact ⟨(beqU32_eq_true _ _).mpr hpb0, (bneU32_eq_true _ _).mpr hcp0⟩
                          have hsym := khmDefEqList_symm (hParEq hneedP)
                          have htkLE : LevelEquivExpr.LevelEquivExprList
                              ((MajPrep.getAppArgs.take ctorParams.toNat).map zeta)
                              (Maj'.getAppArgs.take ctorParams.toNat) := by
                            rw [List.map_take]
                            exact levelEquivExprList_take ctorParams.toNat (levelEquivExprList_symm hArgsLE)
                          exact khmDefEqList_levelEquiv (hst.envSim.storeNoLetE lim) hsym htkLE
                            (levelEquivExprList_refl_zeta (recArgs.take ctorParams.toNat))
                      have hRecTyEq : LevelEquivExpr (zeta RecTyInst)
                          (cv.type.instantiateLevelParams cv.levelParams usR) := by
                        rw [zeta_of_noLetE (levelEquivExpr_noLetE_right hRecInstLE), ← hRecInst' usR hcvLen']
                        exact hRecInstLE.symm
                      have hCertR' : KhmCerts (envAt lim) d true
                          (cv.type.instantiateLevelParams cv.levelParams usR)
                          ((zeta eHead).getAppArgs.take majorIdx.toNat ++ [Maj']) := by
                        have hleArgs : LevelEquivExpr.LevelEquivExprList
                            ((recArgs.take majorIdx.toNat ++ [MajPrep]).map zeta)
                            ((zeta eHead).getAppArgs.take majorIdx.toNat ++ [Maj']) := by
                          rw [List.map_append, List.map_singleton, heArgs, ← List.map_take,
                              List.take_take, Nat.min_eq_left (by omega)]
                          exact LevelEquivExpr.levelEquivExprList_append
                            (levelEquivExprList_refl_zeta (recArgs.take majorIdx.toNat))
                            (.cons hMajLE.symm .nil)
                        exact khmCerts_levelEquiv (hst.envSim.storeNoLetE lim) hCertR hRecTyEq hleArgs
                      have hCtorTyEq : LevelEquivExpr (zeta CtorTyInst)
                          (cvj.type.instantiateLevelParams cvj.levelParams usj') := by
                        have h1 : LevelEquivExpr (zeta CtorTyInst)
                            (cvj.type.instantiateLevelParams cvj.levelParams usC) := by
                          rw [zeta_of_noLetE (levelEquivExpr_noLetE_right hCtorInstLE), ← hCtorInst' usC hcvjLen']
                          exact hCtorInstLE.symm
                        have hCtorNLj : NoLetE cvj.type :=
                          (hst.envSim.storeNoLetE lim).type hCfind'
                        exact h1.trans (LevelEquivExpr.instantiateLevelParams_congr cvj.levelParams
                          (levelEquivList_symm husjLE) (noLetE_levelEquiv_refl hCtorNLj))
                      have hCertC' : KhmCerts (envAt lim) d true
                          (cvj.type.instantiateLevelParams cvj.levelParams usj') Maj'.getAppArgs :=
                        khmCerts_levelEquiv (hst.envSim.storeNoLetE lim) hCertC hCtorTyEq
                          (levelEquivExprList_symm hArgsLE)
                      have hIota := KhmRed.iota (e := zeta eHead) (major := Maj') (residual := .bvar 0)
                        heFn hRfind' heArgsLen hcvLen' (heMajGet.symm ▸ hMajRed')
                        hMfn hCfind' hrlFind' hMaj'ArgsLen
                        (by rw [hrlFire]; decide)
                        hFireLvls hFireParams hCertR' hCertC'
                        (fun h => absurd (congrArg UInt32.toNat hmIrP) h)
                        (fun h => absurd (congrArg UInt32.toNat hmIrP) h)
                      have hRhsLE : LevelEquivExpr
                          (Expr.mkAppN (rl.rhs.instantiateLevelParams cv.levelParams usR)
                            ((zeta eHead).getAppArgs.take rulePrefix.toNat ++ Maj'.getAppArgs.drop rl.ctorParams))
                          (zeta RhsApp) := by
                        dsimp only [RhsApp]
                        rw [zeta_mkAppN RhsInst, List.map_append, heArgs, ← List.map_take,
                            List.take_take, Nat.min_eq_left (by omega), hrlP']
                        have hRhsHeadLE : LevelEquivExpr (rl.rhs.instantiateLevelParams cv.levelParams usR) (zeta RhsInst) := by
                          rw [zeta_of_noLetE (levelEquivExpr_noLetE_right hRhsInstLE), ← hRhsInst' usR hcvLen']
                          exact hRhsInstLE
                        exact LevelEquivExpr.mkAppN hRhsHeadLE
                          (LevelEquivExpr.levelEquivExprList_append
                            (levelEquivExprList_refl_zeta (recArgs.take rulePrefix.toNat))
                            (by rw [List.map_drop]; exact levelEquivExprList_drop ctorParams.toNat hArgsLE))
                      have hHeadRed : KhmRedLE (envAt lim) d eHead RhsApp := ⟨_, hIota, hRhsLE⟩
                      have hFullEq : Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) usR) recArgs =
                          Expr.mkAppN eHead (recArgs.drop (majorIdx.toNat + 1)) := by
                        dsimp only [eHead]
                        rw [← mkAppN_append, List.take_append_drop]
                      rw [hFullEq]
                      exact hHeadRed.mkAppN_fn (recArgs.drop (majorIdx.toNat + 1))
                  have hfvIota : ∀ S : Nat → Prop,
                      FVarsOrdered S (Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) usR) recArgs) →
                      FVarsOrdered S RecTyInst ∧ FVarsOrdered S CtorTyInst ∧ FVarsOrdered S MajPrep ∧
                      (∀ a ∈ recArgs.take (majorIdx.toNat + 1), FVarsOrdered S a) ∧
                      (∀ a ∈ MajPrep.getAppArgs, FVarsOrdered S a) ∧
                      FVarsOrdered S (Expr.mkAppN RhsApp (recArgs.drop (majorIdx.toNat + 1))) := by
                    intro S hAppO
                    rw [fVarsOrdered_mkAppN_iff_mr] at hAppO
                    have hRecArgsO : ∀ a ∈ recArgs, FVarsOrdered S a := hAppO.2
                    have hRecTyO : FVarsOrdered S RecTyInst := by
                      have hcl := (hst.envSim.storeClosed st.taskLimit).type hRfind0
                      have hRawO : FVarsOrdered S (RecTyRaw.instantiateLevelParams (List.range usR.length) usR) := by
                        rw [hRecInst0 usR (by rw [husRLen, hnl, hcs, hcv0Len])]
                        exact fVarsOrdered_instantiateLevelParams _ _ (fVarsOrdered_of_not_hasFvar _ hcl)
                      exact (fVarsOrdered_levelEquiv_mr hRecInstLE).mp hRawO
                    have hCtorTyO : FVarsOrdered S CtorTyInst := by
                      have hcl := (hst.envSim.storeClosed st.taskLimit).type hCfind0
                      have hRawO : FVarsOrdered S (CtorTyRaw.instantiateLevelParams (List.range usC.length) usC) := by
                        rw [hCtorInst0 usC (by rw [husCLen, hcnl, hcs, hctorCid, hcvj0Len])]
                        exact fVarsOrdered_instantiateLevelParams _ _ (fVarsOrdered_of_not_hasFvar _ hcl)
                      exact (fVarsOrdered_levelEquiv_mr hCtorInstLE).mp hRawO
                    have hRhsInstO : FVarsOrdered S RhsInst := by
                      have hcl := ((hst.envSim.storeClosed st.taskLimit).rhs hRfind0 rl0
                        (List.mem_of_find?_eq_some hrlFind0)).1
                      have hRawO : FVarsOrdered S (RhsRaw.instantiateLevelParams (List.range usR.length) usR) := by
                        rw [hRhsInst0 usR (by rw [husRLen, hnl, hcs, hcv0Len])]
                        exact fVarsOrdered_instantiateLevelParams _ _ (fVarsOrdered_of_not_hasFvar _ hcl)
                      exact (fVarsOrdered_levelEquiv_mr hRhsInstLE).mp hRawO
                    have hMajPrepO : FVarsOrdered S MajPrep :=
                      hMajOrd S (hRecArgsO _ (List.getElem_mem (by omega)))
                    have hMajEq : MajPrep = Expr.mkAppN (.const (st.arena.env.keyOfCid ctorCid) usC) MajPrep.getAppArgs := by
                      rw [← hmajHeadEq]; exact (mkAppN_getAppFn_getAppArgs MajPrep).symm
                    have hMajArgsO : ∀ a ∈ MajPrep.getAppArgs, FVarsOrdered S a := by
                      have h0 := hMajPrepO; rw [hMajEq, fVarsOrdered_mkAppN_iff_mr] at h0; exact h0.2
                    have hRhsAppO : FVarsOrdered S (Expr.mkAppN RhsApp (recArgs.drop (majorIdx.toNat + 1))) := by
                      dsimp only [RhsApp]
                      rw [fVarsOrdered_mkAppN_iff_mr, fVarsOrdered_mkAppN_iff_mr]
                      refine ⟨⟨hRhsInstO, fun a ha => ?_⟩, fun a ha => hRecArgsO a (List.mem_of_mem_drop ha)⟩
                      rcases List.mem_append.mp ha with h1 | h2
                      · exact hRecArgsO a (List.mem_of_mem_take h1)
                      · exact hMajArgsO a (List.mem_of_mem_drop h2)
                    exact ⟨hRecTyO, hCtorTyO, hMajPrepO,
                           fun a ha => hRecArgsO a (List.mem_of_mem_take ha), hMajArgsO, hRhsAppO⟩
                  refine ite_elim (fun hall => ?_) (fun _ => ?_)
                  · have ⟨h123, h4⟩ := (Bool.and_eq_true _ _).mp hall
                    have ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp h123
                    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
                    have hnpF : ((rFlags &&& rflagParamsBlind) == (0 : UInt32) && ctorParams != (0 : UInt32)) = false := by
                      cases hb : ((rFlags &&& rflagParamsBlind) == (0 : UInt32) && ctorParams != (0 : UInt32)) with
                      | false => rfl | true => rw [hb] at h1; exact Bool.noConfusion h1
                    have hniF : (majorIdx != rulePrefix) = false := by
                      cases hb : (majorIdx != rulePrefix) with
                      | false => rfl | true => rw [hb] at h2; exact Bool.noConfusion h2
                    have hwmDoneWF : (wm5.setArgSp (majArgBase - needArgs)).WellFormed :=
                      WmArea.setArgSp_wf hwm5WF (by
                        change (majArgBase - needArgs).toNat ≤ wm4.argCap.toNat
                        rw [haC4']; change _ ≤ wm2.argCap.toNat; rw [haC2, haC4]
                        have := hst.wmWF.1; omega)
                    refine ⟨hext05, hst4.withArenaWm hext45' hi5 hwmDoneWF, hep4, htl4, htc4, hmrLe4,
                            haC4'.trans (haC2.trans haC4), hpC4'.trans (hpC2.trans hpC4),
                            fun idx hidx => haKeep4' idx (by omega), hpKeep4',
                            hpSp4'.trans (hpSp2.trans hpSp4), ?_⟩
                    dsimp only; rw [prop_ite_false hAppD.ne_null]
                    refine ⟨majorIdx.toNat + 1, RhsApp, hneedLe, hrecABNat, hoABleRec,
                            fun idx hidx => haKeep4' idx (by change idx.toNat < (majArgBase - needArgs).toNat at hidx; omega),
                            hAppD,
                            hRemArgsD.agree (Nat.le_refl _) (fun _ _ => rfl),
                            fun S hAppO => (hfvIota S hAppO).2.2.2.2.2,
                            fun lim caps d hlim2 hcomp hcsLim => ?_⟩
                    exact hiotaRule hniF lim caps d hlim2 hcomp hcsLim
                      (telescopeSlotsAllNever_sound a5 majArity.toNat ctorTyInst MajPrep.getAppArgs
                        (by rw [hmajArgsLen, hmajArNat]) hCtorInstD5 h4)
                      (fun h => by rw [hnpF] at h; exact Bool.noConfusion h)
                      (telescopeSlotsAllNever_sound a5 needArgs.toNat recTyInst
                        (recArgs.take majorIdx.toNat ++ [MajPrep])
                        (by rw [List.length_append, List.length_take, List.length_singleton,
                                Nat.min_eq_left (by omega), hneedNat])
                        hRecInstD5 h3)
                  · refine ⟨hext05, hst4.withArenaWm hext45' hi5 hwm5WF, hep4, htl4, htc4, hmrLe4,
                            haC4'.trans (haC2.trans haC4), hpC4'.trans (hpC2.trans hpC4),
                            fun idx hidx => haKeep4' idx (by omega), hpKeep4',
                            hpSp4'.trans (hpSp2.trans hpSp4),
                            rfl, rfl, hmajAB, haKeep4', hneedLe, hrecABNat, hoABleRec, hrecAdd,
                            hCPleRP', hRPleMI', hCPNF32',
                            by rw [hwm5Sp, hmajAB]; have := hmajArgsD.2.2.1; omega,
                            fun hidxF => by
                              cases hb : (majorIdx == rulePrefix) with
                              | true => exact (beqU32_eq_true _ _).mp hb
                              | false =>
                                have : (majorIdx != rulePrefix) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
                                rw [this] at hidxF; exact Bool.noConfusion hidxF,
                            RecTyInst, CtorTyInst, MajPrep, RhsApp, MajPrep.getAppArgs,
                            hRecInstD5, hCtorInstD5, hMajPrepD5, hAppD,
                            hRemArgsD, hHeadArgsD, hMajArgsD5, hfvIota, hiotaRule⟩

private theorem wmIotaAfterMajor_sound {envAt : UInt32 → Env .anon} {st st1 : WmState}
    {fUnw fInst : Nat} {cs : ConstSoA}
    {recHead majW recCid majorIdx rulePrefix needArgs numLvls recTop outerArgBase outerProjBase : UInt32}
    {usR : List Level} {recArgs : List (Expr .anon)} {MajW : Expr .anon}
    (hcs : cs = st.arena.env.consts)
    (hrecTop : recTop = st.wm.argSp - (1 : UInt32))
    (hmI : majorIdx = hi16 (cs.aux0At recCid))
    (hrP : rulePrefix = lo16 (cs.aux0At recCid))
    (hneed : needArgs = majorIdx + (1 : UInt32))
    (hnl : numLvls = cmetaNumLvls (cs.meta0At recCid))
    (hst : WmFullStateInv envAt st) (hst1 : WmFullStateInv envAt st1)
    (hext01 : ArenaExt st.arena st1.arena)
    (hep1 : st1.curEpoch = st.curEpoch)
    (htl1 : st1.taskLimit = st.taskLimit) (htc1 : st1.taskCaps = st.taskCaps)
    (hmrLe1 : st.maxReadLim.toNat ≤ st1.maxReadLim.toNat)
    (haSp1 : st1.wm.argSp = st.wm.argSp)
    (haC1 : st1.wm.argCap = st.wm.argCap) (hpC1 : st1.wm.projCap = st.wm.projCap)
    (hpSp1 : st1.wm.projSp = st.wm.projSp)
    (haKeep1 : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st1.wm.argAt idx = st.wm.argAt idx)
    (hpKeep1 : ∀ idx : Nat, idx < st.wm.projSp.toNat →
      st1.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
      st1.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
      st1.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0)
    (hvisR : cs.isVisibleAt recCid st.taskLimit = true)
    (hkindR : cmetaKind (cs.meta0At recCid) = ckindRec)
    (hRRead : (cs.declLimitAt recCid + (1 : UInt32)).toNat ≤ st1.maxReadLim.toNat)
    (hrecHeadD : ExprDenotes st1.arena recHead (.const (st.arena.env.keyOfCid recCid) usR))
    (husRLen : usR.length = numLvls.toNat)
    (_husRD : ∀ (j : Nat) (_ : j < usR.length), LvlDenotes st1.arena (st1.arena.exprConstLvlAt recHead j) usR[j]!)
    (hrecArgsD : ArgStackDenotes st1.arena st1.wm outerArgBase st.wm.argSp recArgs)
    (hneedLe : majorIdx.toNat + 1 ≤ recArgs.length)
    (hmajWD : ExprDenotes st1.arena majW MajW)
    (hMajWOrd : ∀ S : Nat → Prop, FVarsOrdered S recArgs[majorIdx.toNat] → FVarsOrdered S MajW)
    (hMajWRed : ∀ (lim caps : UInt32) (d : Nat),
      st1.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible st.taskCaps caps = true →
      CapsSound st.arena.env envAt lim caps →
      KhmRedLE (envAt lim) d recArgs[majorIdx.toNat] MajW) :
    WmIotaPost envAt st recCid usR recArgs outerArgBase outerProjBase
      (wmIotaAfterMajor fUnw fInst st1 cs recHead majW recCid majorIdx rulePrefix needArgs numLvls recTop
        outerArgBase outerProjBase) := by
  have hoABle : outerArgBase.toNat ≤ st.wm.argSp.toNat := hrecArgsD.1
  have hnlc := wmNatLitToCtor_sound hst1 hmajWD
  unfold wmIotaAfterMajor
  rcases hrn : wmNatLitToCtor st1 majW with ⟨st2, majPrep⟩
  rw [hrn] at hnlc
  obtain ⟨hext12, hst2, hwm12, hep12, htl12, htc12, hmrLe12, hokPrep⟩ := hnlc
  have hext02 : ArenaExt st.arena st2.arena := hext01.trans hext12
  have hep2 : st2.curEpoch = st.curEpoch := hep12.trans hep1
  have htl2 : st2.taskLimit = st.taskLimit := htl12.trans htl1
  have htc2 : st2.taskCaps = st.taskCaps := htc12.trans htc1
  have hmrLe2 : st.maxReadLim.toNat ≤ st2.maxReadLim.toNat := Nat.le_trans hmrLe1 hmrLe12
  have haSp2 : st2.wm.argSp = st.wm.argSp := (congrArg WmArea.argSp hwm12).trans haSp1
  have haC2 : st2.wm.argCap = st.wm.argCap := (congrArg WmArea.argCap hwm12).trans haC1
  have hpC2 : st2.wm.projCap = st.wm.projCap := (congrArg WmArea.projCap hwm12).trans hpC1
  have hpSp2 : st2.wm.projSp = st.wm.projSp := (congrArg WmArea.projSp hwm12).trans hpSp1
  have haKeep2 : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st2.wm.argAt idx = st.wm.argAt idx := by
    intro idx hidx; rw [hwm12]; exact haKeep1 idx hidx
  have hpKeep2 : ∀ idx : Nat, idx < st.wm.projSp.toNat →
      st2.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
      st2.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
      st2.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
    intro idx hidx; rw [hwm12]; exact hpKeep1 idx hidx
  refine ite_elim (fun _ => ?_) (fun hsPrep => ?_)
  · exact ⟨hext02, hst2, hep2, htl2, htc2, hmrLe2, haC2, hpC2,
           fun idx hidx => haKeep2 idx (by omega), hpKeep2, hpSp2, haSp2⟩
  · obtain ⟨MajPrep, hMajPrepD, hPrepOrd, hPrepRed⟩ := hokPrep hsPrep
    have hunw := unwindAppToStackLoop_spec st2.arena fUnw st2.wm majPrep hst2.wmWF hMajPrepD
    rcases hru : unwindAppToStackLoop st2.arena fUnw st2.wm majPrep with ⟨wm1, cHead, okUnw⟩
    rw [hru] at hunw; dsimp only at hunw
    obtain ⟨hwm1, haC1', _, _, _, hpSt1', hpFd1', hpMk1', hpSp1', hpC1', _, _, _, haLe1', haKeep1', hokU⟩ := hunw
    have hwmReset : (wm1.setArgSp st2.wm.argSp).WellFormed :=
      WmArea.setArgSp_wf hwm1 (by rw [haC1']; exact hst2.wmWF.1)
    have haKeep1'' : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → wm1.argAt idx = st.wm.argAt idx := by
      intro idx hidx; exact (haKeep1' idx (by rw [haSp2]; exact hidx)).trans (haKeep2 idx hidx)
    have hpKeep1'' : ∀ idx : Nat, idx < st.wm.projSp.toNat →
        wm1.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
        wm1.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
        wm1.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
      intro idx hidx; rw [hpSt1', hpFd1', hpMk1']; exact hpKeep2 idx hidx
    have hstuck : WmIotaPost envAt st recCid usR recArgs outerArgBase outerProjBase
        ({ st2 with wm := wm1.setArgSp st2.wm.argSp }, .done nullHandle) :=
      ⟨hext02, hst2.withWm hwmReset, hep2, htl2, htc2, hmrLe2,
       haC1'.trans haC2, hpC1'.trans hpC2, fun idx hidx => haKeep1'' idx (by omega),
       hpKeep1'', hpSp1'.trans hpSp2,
       by dsimp only; rw [prop_ite_true rfl]; exact ⟨haSp2, haKeep1''⟩⟩
    have hfall : WmIotaPost envAt st recCid usR recArgs outerArgBase outerProjBase
        ({ st2 with wm := wm1.setArgSp st2.wm.argSp }, .fallback) :=
      ⟨hext02, hst2.withWm hwmReset, hep2, htl2, htc2, hmrLe2,
       haC1'.trans haC2, hpC1'.trans hpC2, fun idx hidx => haKeep1'' idx (by omega),
       hpKeep1'', hpSp1'.trans hpSp2, haSp2⟩
    refine ite_not_elim (fun _ => hfall) (fun hokUT => ?_)
    obtain ⟨hcHeadD, hmajArgsD⟩ := hokU hokUT
    refine ite_not_elim (fun _ => hstuck) (fun hct => ?_)
    refine ite_elim (fun _ => hstuck) (fun hrOk => ?_)
    have ⟨hriNe, hvisC⟩ := Bool.or_eq_false_iff.mp hrOk
    have hriNe' : findRecRuleLoop st2.arena.env.recRules (st2.arena.exprArg0 cHead)
        (recRulesCount (cs.aux1At recCid)) (recRulesStart (cs.aux1At recCid)) ≠ notFound32 := fun h =>
      Bool.noConfusion (((beqU32_eq_true _ _).mpr h).symm.trans hriNe)
    have hvisC' : cs.isVisibleAt (st2.arena.exprArg0 cHead) st.taskLimit = true := by
      cases hb : cs.isVisibleAt (st2.arena.exprArg0 cHead) st2.taskLimit with
      | true => rw [htl2] at hb; exact hb
      | false => rw [hb] at hvisC; exact Bool.noConfusion hvisC
    have hrlB := findRecRuleLoop_sound st2.arena.env.recRules (st2.arena.exprArg0 cHead)
      (recRulesCount (cs.aux1At recCid)) (recRulesStart (cs.aux1At recCid)) hriNe'
      (recRulesStart_add_count_lt _)
    refine ite_elim (fun _ => hfall) (fun hflOk => ?_)
    have ⟨hnInertB, hPlainB⟩ := Bool.or_eq_false_iff.mp hflOk
    refine ite_elim (fun _ => hstuck) (fun harOk => ?_)
    refine ite_elim (fun _ => hstuck) (fun hlvOk => ?_)
    have ⟨hclEqB, hltLvB⟩ := Bool.or_eq_false_iff.mp hlvOk
    refine ite_not_elim (fun _ => hfall) (fun hoffB => ?_)
    let ctorCid := st2.arena.exprArg0 cHead
    let ri := (findRecRuleLoop st2.arena.env.recRules ctorCid
      (recRulesCount (cs.aux1At recCid)) (recRulesStart (cs.aux1At recCid))).toNat
    have hrrEq : st2.arena.env.recRules = st.arena.env.recRules := by rw [hext02.env_eq_get]
    have hctorEq : ctorCid = (st.arena.env.recRules.ctorCid.getD ri 0) ||| 0 := by
      rw [← hrrEq]; exact hrlB.2.2.symm
    have hnInert : (((st.arena.env.recRules.flags.getD ri 0) ||| 0) &&& rflagInert) = (0 : UInt32) := by
      rw [← hrrEq]
      cases hb : (((st2.arena.env.recRules.flags.getD ri 0 ||| 0) &&& rflagInert) == (0 : UInt32)) with
      | true => exact (beqU32_eq_true _ _).mp hb
      | false =>
        have : (((st2.arena.env.recRules.flags.getD ri 0 ||| 0) &&& rflagInert) != (0 : UInt32)) = true := by
          show (!beqU32 _ _) = true; exact congrArg (!·) hb
        rw [this] at hnInertB; exact Bool.noConfusion hnInertB
    have hPlain : (((st.arena.env.recRules.flags.getD ri 0) ||| 0) &&& rflagPlain) ≠ (0 : UInt32) := by
      rw [← hrrEq]; intro h0
      exact Bool.noConfusion (((beqU32_eq_true _ _).mpr h0).symm.trans hPlainB)
    have hmajArEq : wm1.argSp - st2.wm.argSp =
        ((st.arena.env.recRules.ctorParams.getD ri 0) ||| 0) +
        ((st.arena.env.recRules.nfields.getD ri 0) ||| 0) := by
      have hrrP := congrArg RecRuleSoA.ctorParams hrrEq
      have hrrN := congrArg RecRuleSoA.nfields hrrEq
      rw [← hrrP, ← hrrN]
      cases hb : (wm1.argSp - st2.wm.argSp ==
          ((st2.arena.env.recRules.ctorParams.getD ri 0 ||| 0) + (st2.arena.env.recRules.nfields.getD ri 0 ||| 0))) with
      | true => exact (beqU32_eq_true _ _).mp hb
      | false =>
        have : (wm1.argSp - st2.wm.argSp !=
            ((st2.arena.env.recRules.ctorParams.getD ri 0 ||| 0) + (st2.arena.env.recRules.nfields.getD ri 0 ||| 0))) = true := by
          show (!beqU32 _ _) = true; exact congrArg (!·) hb
        rw [this] at harOk; exact Bool.noConfusion harOk
    have hclCnt : st2.arena.exprConstLvlCount cHead = (cmetaNumLvls (cs.meta0At ctorCid)).toNat := by
      cases hb : Nat.beq (st2.arena.exprConstLvlCount cHead) (cmetaNumLvls (cs.meta0At ctorCid)).toNat with
      | true => exact Nat.eq_of_beq_eq_true hb
      | false => rw [hb] at hclEqB; exact Bool.noConfusion hclEqB
    have hcnlLe : (cmetaNumLvls (cs.meta0At ctorCid)).toNat ≤ numLvls.toNat := by
      by_cases h0 : (cmetaNumLvls (cs.meta0At ctorCid)).toNat ≤ numLvls.toNat
      · exact h0
      · exfalso
        have : u32Lt numLvls (cmetaNumLvls (cs.meta0At ctorCid)) = true := (u32Lt_eq_true _ _).mpr (by omega)
        rw [this] at hltLvB; exact Bool.noConfusion hltLvB
    have hoffLe : numLvls.toNat - (cmetaNumLvls (cs.meta0At ctorCid)).toNat ≤ 1 :=
      (nat_ble_eq_true _ _).mp hoffB
    obtain ⟨usC, hMajHeadEq, husCLen, husCD⟩ := hcHeadD.const_inv hct
    rw [hext02.env_eq_get] at hMajHeadEq
    have hcHeadD' : ExprDenotes st2.arena cHead (.const (st.arena.env.keyOfCid ctorCid) usC) := by
      rw [← hMajHeadEq]; exact hcHeadD
    have hlimC := declLimit_succ_le_of_visible hvisC'
    have hnr := noteReadLim_spec (hst2.withWm hwm1) (by rw [htl2]; exact hlimC.2)
    generalize hst3Eq : ({ st2 with wm := wm1 }).noteReadLim (cs.declLimitAt ctorCid + (1 : UInt32)) = st3
    rw [hst3Eq] at hnr
    obtain ⟨ha3, hwm3, _, hep3, htl3, htc3, hmrLe3, hCRead, hst3⟩ := hnr
    have hrecHeadD2 : ExprDenotes st2.arena recHead (.const (st.arena.env.keyOfCid recCid) usR) :=
      hrecHeadD.mono hext12
    have husRD2 : ∀ (j : Nat) (_ : j < usR.length), LvlDenotes st2.arena (st2.arena.exprConstLvlAt recHead j) usR[j]! :=
      fun j hj => hrecHeadD2.const_lvl_denotes j hj
    have husCD2 : ∀ (j : Nat) (_ : j < usC.length), LvlDenotes st2.arena (st2.arena.exprConstLvlAt cHead j) usC[j]! :=
      fun j hj => hcHeadD'.const_lvl_denotes j hj
    have hrrF := congrArg RecRuleSoA.flags hrrEq
    have hrrP := congrArg RecRuleSoA.ctorParams hrrEq
    have hrrN := congrArg RecRuleSoA.nfields hrrEq
    have hrrR := congrArg RecRuleSoA.rhs hrrEq
    exact wmIotaAfterCtor_sound (ri := ri) hcs haSp2 hrecTop hmI hrP hneed hnl rfl
      (by rw [hwm3]) (by rw [hrrP, hrrN]; exact hmajArEq) hctorEq
      (by rw [hrrF]) (by rw [hrrP]) (by rw [hrrN]) (by rw [hrrR])
      hrlB.1 hrlB.2.1 (by rw [hrrF]; exact hnInert) (by rw [hrrF]; exact hPlain) hcnlLe rfl hoffLe
      hst hst3 (ha3 ▸ hext02) (hep3.trans hep2) (htl3.trans htl2) (htc3.trans htc2)
      (Nat.le_trans hmrLe2 hmrLe3)
      (by rw [hwm3, ← haSp2]; exact haLe1')
      (by rw [hwm3]; exact haC1'.trans haC2) (by rw [hwm3]; exact hpC1'.trans hpC2)
      (by rw [hwm3]; exact hpSp1'.trans hpSp2)
      (by intro idx hidx; rw [hwm3]; exact haKeep1'' idx hidx)
      (by intro idx hidx; rw [hwm3]; exact hpKeep1'' idx hidx)
      hvisR hkindR hvisC' (Nat.le_trans hRRead (Nat.le_trans hmrLe12 hmrLe3)) hCRead
      (by rw [ha3]; exact hrecHeadD2) husRLen (by rw [ha3]; exact husRD2)
      (by
        rw [ha3, hwm3]
        exact (hrecArgsD.mono hext12).agree (by rw [← haSp2]; exact haLe1')
          (fun idx hidx => by rw [haKeep1' idx (by rw [haSp2]; exact hidx), hwm12]))
      hneedLe (by rw [ha3]; exact hMajPrepD) (by rw [ha3]; exact hcHeadD') hMajHeadEq
      (husCLen.trans hclCnt) (by rw [ha3]; exact husCD2) (by rw [ha3, hwm3, ← haSp2]; exact hmajArgsD)
      (fun S hM0 => hPrepOrd S (hMajWOrd S hM0))
      (fun lim caps d hlim3 hcomp hcsLim =>
        (hMajWRed lim caps d (Nat.le_trans (Nat.le_trans hmrLe12 hmrLe3) hlim3) hcomp hcsLim).trans
          (hst.envSim.storeNoLetE lim)
          (hPrepRed lim caps d (Nat.le_trans hmrLe3 hlim3) (htc1 ▸ hcomp) (hext01.env_eq_get ▸ hcsLim)))

/-! ### 7.5 4-Way Mutual Krivine Head Machine (`wmNatLit`, `wmIota`, `wmFinishStuck`, `wmRunLoop`, `wmRun`) -/

/-- Postcondition of `wmNatLit` (`Red.natSucc`, `Red.natPred`, `Red.natOp`). -/
@[expose] def WmNatLitPost (envAt : UInt32 → Env .anon) (st : WmState)
    (argBase : UInt32) (Head : Expr .anon) (args : List (Expr .anon))
    (res : WmState × ExprId) : Prop :=
  let (st', r) := res
  ArenaExt st.arena st'.arena ∧
  WmFullStateInv envAt st' ∧
  st'.curEpoch = st.curEpoch ∧ st'.taskLimit = st.taskLimit ∧
  st'.taskCaps = st.taskCaps ∧ st.maxReadLim.toNat ≤ st'.maxReadLim.toNat ∧
  st'.wm.argCap = st.wm.argCap ∧
  st'.wm.projCap = st.wm.projCap ∧
  st'.wm.projSp = st.wm.projSp ∧
  (∀ idx : Nat, idx < st.wm.projSp.toNat →
    st'.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
    st'.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
    st'.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0) ∧
  if r = notFound32 then
    st'.wm.argSp = st.wm.argSp ∧
    (∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st'.wm.argAt idx = st.wm.argAt idx)
  else if isSentinel32 r = true then
    ∀ idx : UInt32, idx.toNat < argBase.toNat → st'.wm.argAt idx = st.wm.argAt idx
  else
    ∃ (nConsumed : Nat) (Out : Expr .anon),
      nConsumed ≤ args.length ∧
      st'.wm.argSp.toNat = st.wm.argSp.toNat - nConsumed ∧
      argBase.toNat ≤ st'.wm.argSp.toNat ∧
      (∀ idx : UInt32, idx.toNat < st'.wm.argSp.toNat → st'.wm.argAt idx = st.wm.argAt idx) ∧
      ExprDenotes st'.arena r Out ∧
      ArgStackDenotes st'.arena st'.wm argBase st'.wm.argSp (args.drop nConsumed) ∧
      (∀ S : Nat → Prop, FVarsOrdered S Out) ∧
      ∀ (lim caps : UInt32) (d : Nat),
        st'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible st.taskCaps caps = true →
        CapsSound st.arena.env envAt lim caps →
        KhmRedLE (envAt lim) d (Expr.mkAppN Head args) (Expr.mkAppN Out (args.drop nConsumed))

/-- Unified postcondition of `wmRunLoop` and `wmFinishStuck` covering all 5 `WmStepRes` outcomes. -/
@[expose] def WmStepPost (envAt : UInt32 → Env .anon) (st : WmState)
    (rootArgBase projBase : UInt32) (Target : Expr .anon)
    (res : WmState × WmStepRes) : Prop :=
  let (st', sr) := res
  ArenaExt st.arena st'.arena ∧
  WmFullStateInv envAt st' ∧
  st'.curEpoch = st.curEpoch ∧ st'.taskLimit = st.taskLimit ∧
  st'.taskCaps = st.taskCaps ∧ st.maxReadLim.toNat ≤ st'.maxReadLim.toNat ∧
  st'.wm.argCap = st.wm.argCap ∧
  st'.wm.projCap = st.wm.projCap ∧
  (∀ idx : UInt32, idx.toNat < rootArgBase.toNat → st'.wm.argAt idx = st.wm.argAt idx) ∧
  (∀ idx : Nat, idx < projBase.toNat →
    st'.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
    st'.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
    st'.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0) ∧
  match sr with
  | .done out =>
    st'.wm.argSp = rootArgBase ∧
    st'.wm.projSp = projBase ∧
    ∃ Out, ExprDenotes st'.arena out Out ∧
      (∀ S : Nat → Prop, FVarsOrdered S Target → FVarsOrdered S Out) ∧
      ∀ (lim caps : UInt32) (d : Nat),
        st'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible st.taskCaps caps = true →
        CapsSound st.arena.env envAt lim caps →
        KhmRedLE (envAt lim) d Target Out
  | .needBeta ty body arg ab pb =>
    pb = projBase ∧
    rootArgBase.toNat ≤ ab.toNat ∧
    ab.toNat ≤ st'.wm.argSp.toNat ∧
    projBase.toNat ≤ st'.wm.projSp.toNat ∧
    ∃ (Dom Body Arg : Expr .anon) (remArgs : List (Expr .anon)) (curCtx : Expr .anon → Expr .anon),
      ExprDenotes st'.arena ty Dom ∧
      ExprDenotes st'.arena body Body ∧
      ExprDenotes st'.arena arg Arg ∧
      ArgStackDenotes st'.arena st'.wm ab st'.wm.argSp remArgs ∧
      ProjStackDenotes st'.arena st'.wm projBase rootArgBase st'.wm.projSp ab curCtx ∧
      (∀ S : Nat → Prop, FVarsOrdered S Target →
        FVarsOrdered S Dom ∧ FVarsOrdered S Body ∧ FVarsOrdered S Arg ∧
        (∀ X : Expr .anon, FVarsOrdered S X → FVarsOrdered S (curCtx (Expr.mkAppN X remArgs)))) ∧
      ∀ (lim caps : UInt32) (d : Nat) (Ta : Expr .anon),
        st'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible st.taskCaps caps = true →
        CapsSound st.arena.env envAt lim caps →
        KhmInfer (envAt lim) .io d (zeta Arg) Ta →
        KhmDefEq (envAt lim) d Ta (zeta Dom) →
        zeta (Body.instantiate1 Arg 0) = (zeta Body).instantiate1 (zeta Arg) 0 →
        KhmRedLE (envAt lim) d Target (curCtx (Expr.mkAppN (Body.instantiate1 Arg 0) remArgs))
  | .needProjCert ctorTy cBase cCount fVal oAB oPB =>
    oPB = projBase ∧
    rootArgBase.toNat ≤ oAB.toNat ∧
    oAB.toNat ≤ cBase.toNat ∧
    st'.wm.argSp.toNat = cBase.toNat + cCount.toNat ∧
    projBase.toNat ≤ st'.wm.projSp.toNat ∧
    ∃ (CtorTy FVal : Expr .anon) (cArgs outerArgs : List (Expr .anon)) (curCtx : Expr .anon → Expr .anon),
      ExprDenotes st'.arena ctorTy CtorTy ∧
      ExprDenotes st'.arena fVal FVal ∧
      ArgStackDenotes st'.arena st'.wm cBase st'.wm.argSp cArgs ∧
      ArgStackDenotes st'.arena st'.wm oAB cBase outerArgs ∧
      ProjStackDenotes st'.arena st'.wm projBase rootArgBase st'.wm.projSp oAB curCtx ∧
      (∀ S : Nat → Prop, FVarsOrdered S Target →
        FVarsOrdered S CtorTy ∧ (∀ a ∈ cArgs, FVarsOrdered S a) ∧
        FVarsOrdered S (curCtx (Expr.mkAppN FVal outerArgs))) ∧
      ∀ (lim caps : UInt32) (d : Nat),
        st'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible st.taskCaps caps = true →
        CapsSound st.arena.env envAt lim caps →
        KhmCerts (envAt lim) d true (zeta CtorTy) (cArgs.map zeta) →
        KhmRedLE (envAt lim) d Target (curCtx (Expr.mkAppN FVal outerArgs))
  | .needIotaCert recTy ctorTy recArgBase majorIdx rulePrefix
      majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB =>
    oPB = projBase ∧
    rootArgBase.toNat ≤ oAB.toNat ∧
    oAB.toNat ≤ recArgBase.toNat ∧
    recArgBase + (majorIdx + (1 : UInt32)) = majArgBase ∧
    recArgBase.toNat + (majorIdx.toNat + 1) = majArgBase.toNat ∧
    ctorParams.toNat ≤ rulePrefix.toNat ∧
    rulePrefix.toNat ≤ majorIdx.toNat ∧
    ctorParams.toNat + nfields.toNat < 2 ^ 32 ∧
    st'.wm.argSp.toNat = majArgBase.toNat + (ctorParams.toNat + nfields.toNat) ∧
    projBase.toNat ≤ st'.wm.projSp.toNat ∧
    ∃ (RecTy CtorTy MajPrep RhsApp : Expr .anon)
      (remRecArgs headRecArgs majArgs : List (Expr .anon))
      (curCtx : Expr .anon → Expr .anon),
      ExprDenotes st'.arena recTy RecTy ∧
      ExprDenotes st'.arena ctorTy CtorTy ∧
      ExprDenotes st'.arena majPrep MajPrep ∧
      ExprDenotes st'.arena rhsApp RhsApp ∧
      headRecArgs.length = majorIdx.toNat + 1 ∧
      ArgStackDenotes st'.arena st'.wm oAB recArgBase remRecArgs ∧
      ArgStackDenotes st'.arena st'.wm recArgBase majArgBase headRecArgs ∧
      ArgStackDenotes st'.arena st'.wm majArgBase st'.wm.argSp majArgs ∧
      ProjStackDenotes st'.arena st'.wm projBase rootArgBase st'.wm.projSp oAB curCtx ∧
      (∀ S : Nat → Prop, FVarsOrdered S Target →
        FVarsOrdered S RecTy ∧ FVarsOrdered S CtorTy ∧ FVarsOrdered S MajPrep ∧
        (∀ a ∈ headRecArgs, FVarsOrdered S a) ∧
        (∀ a ∈ majArgs, FVarsOrdered S a) ∧
        FVarsOrdered S (curCtx (Expr.mkAppN RhsApp remRecArgs))) ∧
      (needIdxEq = false →
        ∀ (lim caps : UInt32) (d : Nat),
          st'.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible st.taskCaps caps = true →
          CapsSound st.arena.env envAt lim caps →
          KhmCerts (envAt lim) d true (zeta CtorTy) (majArgs.map zeta) →
          (needParamsEq = true →
            KhmDefEqList (envAt lim) d
              ((headRecArgs.take ctorParams.toNat).map zeta)
              ((majArgs.take ctorParams.toNat).map zeta)) →
          KhmCerts (envAt lim) d true (zeta RecTy)
            ((headRecArgs.take majorIdx.toNat ++ [MajPrep]).map zeta) →
          KhmRedLE (envAt lim) d Target (curCtx (Expr.mkAppN RhsApp remRecArgs)))
  | .fallback => True

/-- Compose a single head-reduction transition `st → st1` (`Target ↦ Target'`) before a
recursive `WmStepPost` result across all 5 `WmStepRes` variants. -/
theorem WmStepPost.prepend_step {envAt : UInt32 → Env .anon} {st st1 : WmState}
    {rootArgBase projBase : UInt32} {Target Target' : Expr .anon} {res : WmState × WmStepRes}
    (hst : WmFullStateInv envAt st)
    (hext01 : ArenaExt st.arena st1.arena)
    (hep1 : st1.curEpoch = st.curEpoch) (htl1 : st1.taskLimit = st.taskLimit)
    (htc1 : st1.taskCaps = st.taskCaps) (hmr1 : st.maxReadLim.toNat ≤ st1.maxReadLim.toNat)
    (haC1 : st1.wm.argCap = st.wm.argCap) (hpC1 : st1.wm.projCap = st.wm.projCap)
    (haKeep1 : ∀ idx : UInt32, idx.toNat < rootArgBase.toNat → st1.wm.argAt idx = st.wm.argAt idx)
    (hpKeep1 : ∀ idx : Nat, idx < projBase.toNat →
      st1.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
      st1.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
      st1.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0)
    (hstepRaw : ∀ S : Nat → Prop, FVarsOrdered S Target → FVarsOrdered S Target')
    (hstep : ∀ (lim caps : UInt32) (d : Nat),
      st1.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible st.taskCaps caps = true →
      CapsSound st.arena.env envAt lim caps →
      KhmRedLE (envAt lim) d Target Target')
    (hpost : WmStepPost envAt st1 rootArgBase projBase Target' res) :
    WmStepPost envAt st rootArgBase projBase Target res := by
  rcases res with ⟨st', sr⟩
  obtain ⟨hext1', hst', hep', htl', htc', hmr', haC', hpC', haK', hpK', hsr⟩ := hpost
  refine ⟨hext01.trans hext1', hst', hep'.trans hep1, htl'.trans htl1, htc'.trans htc1,
          Nat.le_trans hmr1 hmr', haC'.trans haC1, hpC'.trans hpC1,
          fun idx hidx => (haK' idx hidx).trans (haKeep1 idx hidx),
          fun idx hidx =>
            ⟨(hpK' idx hidx).1.trans (hpKeep1 idx hidx).1,
             (hpK' idx hidx).2.1.trans (hpKeep1 idx hidx).2.1,
             (hpK' idx hidx).2.2.trans (hpKeep1 idx hidx).2.2⟩, ?_⟩
  cases sr with
  | fallback => exact trivial
  | done out =>
    obtain ⟨haSp, hpSp, Out, hOutD, hOutOrd, hRed⟩ := hsr
    exact ⟨haSp, hpSp, Out, hOutD, fun S hTO => hOutOrd S (hstepRaw S hTO),
      fun lim caps d hlim hcomp hcsLim =>
      (hstep lim caps d (Nat.le_trans hmr' hlim) hcomp hcsLim).trans
        (hst.envSim.storeNoLetE lim)
        (hRed lim caps d hlim (htc1 ▸ hcomp) (hext01.env_eq_get ▸ hcsLim))⟩
  | needBeta ty body arg ab pb =>
    obtain ⟨h1, h2, h3, h4, Dom, Body, Arg, remArgs, curCtx, hd1, hd2, hd3, haS, hpS, hfv, hRed⟩ := hsr
    exact ⟨h1, h2, h3, h4, Dom, Body, Arg, remArgs, curCtx, hd1, hd2, hd3, haS, hpS,
      fun S hTO => hfv S (hstepRaw S hTO),
      fun lim caps d Ta hlim hcomp hcsLim hInf hDE hZ =>
        (hstep lim caps d (Nat.le_trans hmr' hlim) hcomp hcsLim).trans
          (hst.envSim.storeNoLetE lim)
          (hRed lim caps d Ta hlim (htc1 ▸ hcomp) (hext01.env_eq_get ▸ hcsLim) hInf hDE hZ)⟩
  | needProjCert ctorTy cBase cCount fVal oAB oPB =>
    obtain ⟨h1, h2, h3, h4, h5, CtorTy, FVal, cArgs, outerArgs, curCtx, hd1, hd2, ha1, ha2, hpS, hfv, hRed⟩ := hsr
    exact ⟨h1, h2, h3, h4, h5, CtorTy, FVal, cArgs, outerArgs, curCtx, hd1, hd2, ha1, ha2, hpS,
      fun S hTO => hfv S (hstepRaw S hTO),
      fun lim caps d hlim hcomp hcsLim hCert =>
        (hstep lim caps d (Nat.le_trans hmr' hlim) hcomp hcsLim).trans
          (hst.envSim.storeNoLetE lim)
          (hRed lim caps d hlim (htc1 ▸ hcomp) (hext01.env_eq_get ▸ hcsLim) hCert)⟩
  | needIotaCert recTy ctorTy recArgBase majorIdx rulePrefix
      majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
            RecTy, CtorTy, MajPrep, RhsApp, remRecArgs, headRecArgs, majArgs, curCtx,
            hd1, hd2, hd3, hd4, hlen, ha1, ha2, ha3, hpS, hfv, hRed⟩ := hsr
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      RecTy, CtorTy, MajPrep, RhsApp, remRecArgs, headRecArgs, majArgs, curCtx,
      hd1, hd2, hd3, hd4, hlen, ha1, ha2, ha3, hpS,
      fun S hTO => hfv S (hstepRaw S hTO),
      fun hniF lim caps d hlim hcomp hcsLim hC1 hP hC2 =>
        (hstep lim caps d (Nat.le_trans hmr' hlim) hcomp hcsLim).trans
          (hst.envSim.storeNoLetE lim)
          (hRed hniF lim caps d hlim (htc1 ▸ hcomp) (hext01.env_eq_get ▸ hcsLim) hC1 hP hC2)⟩

private theorem brec_succ_4_step {A B C D : Type}
    (f1 : ∀ t, Nat.below (motive := fun _ => PProd A (PProd B (PProd C D))) t → A)
    (f2 : ∀ t, Nat.below (motive := fun _ => PProd A (PProd B (PProd C D))) t → B)
    (f3 : ∀ t, Nat.below (motive := fun _ => PProd A (PProd B (PProd C D))) t → C)
    (f4 : ∀ t, Nat.below (motive := fun _ => PProd A (PProd B (PProd C D))) t → D)
    (n : Nat) :
    let M : Nat → Type := fun _ => PProd A (PProd B (PProd C D))
    let F : ∀ t, Nat.below (motive := M) t → M t := fun t h => ⟨f1 t h, ⟨f2 t h, ⟨f3 t h, f4 t h⟩⟩⟩
    ∃ rest : Nat.below (motive := M) n,
      Nat.brecOn (motive := M) (n + 1) F =
      F (n + 1) ⟨⟨(Nat.brecOn (motive := M) n F).1,
                 ⟨(Nat.brecOn (motive := M) n F).2.1,
                 ⟨(Nat.brecOn (motive := M) n F).2.2.1,
                  (Nat.brecOn (motive := M) n F).2.2.2⟩⟩⟩, rest⟩ := by
  let M : Nat → Type := fun _ => PProd A (PProd B (PProd C D))
  let F : ∀ t, Nat.below (motive := M) t → M t := fun t h => ⟨f1 t h, ⟨f2 t h, ⟨f3 t h, f4 t h⟩⟩⟩
  have h0 : ∃ rest : Nat.below (motive := M) n,
      Nat.brecOn (motive := M) (n + 1) F = F (n + 1) ⟨Nat.brecOn (motive := M) n F, rest⟩ := ⟨_, rfl⟩
  obtain ⟨rest, hr⟩ := h0
  refine ⟨rest, ?_⟩
  have heta : ∀ x : PProd A (PProd B (PProd C D)), x = ⟨x.1, ⟨x.2.1, ⟨x.2.2.1, x.2.2.2⟩⟩⟩ :=
    fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ => rfl
  exact hr.trans (congrArg (fun p => F (n + 1) ⟨p, rest⟩) (heta (Nat.brecOn (motive := M) n F)))

private theorem wmNatLit_zero (st : WmState) (h : ExprId) (n : UInt32) :
    wmNatLit 0 st h n = (st, fallbackSentinel32) := by delta wmNatLit; rfl

private theorem wmIota_zero (st : WmState) (h : ExprId) (n ab pb : UInt32) :
    wmIota 0 st h n ab pb = (st, .fallback) := by delta wmIota; rfl

private theorem wmFinishStuck_zero (az : Bool) (st : WmState) (cur ab pb : UInt32) :
    wmFinishStuck 0 az st cur ab pb =
      ({ st with wm := (st.wm.setArgSp ab).setProjSp pb }, .fallback) := by delta wmFinishStuck; rfl

private theorem wmRunLoop_zero (dd az : Bool) (st : WmState) (cur ab pb : UInt32) :
    wmRunLoop 0 dd az st cur ab pb =
      ({ st with wm := (st.wm.setArgSp ab).setProjSp pb }, .fallback) := by delta wmRunLoop; rfl

private theorem wmNatLit_succ (fuel : Nat) (st : WmState) (headExpr : ExprId) (nArgs : UInt32) :
    wmNatLit (fuel + 1) st headExpr nArgs =
      if (st.arena.exprTag headExpr != etagConst0) = true then (st, notFound32)
      else if (st.arena.exprArg0 headExpr == cidNatSucc && u32Le (1 : UInt32) nArgs && capsHasNat st.taskCaps) = true then
        Prod.casesOn (wmRunLoop fuel true false st (st.wm.argAt (st.wm.argSp - (1 : UInt32))) st.wm.argSp st.wm.projSp) fun st1 r0 =>
          match r0 with
          | .done w0 =>
            match wmRawNatLit? st1.arena w0 with
            | some n =>
              Prod.casesOn ((st1.noteReadLim (st1.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32))).arena.mkNatLit
                  (n + 1) (st1.noteReadLim (st1.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32))).curEpoch) fun a1 res =>
                let st2 := st1.noteReadLim (st1.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32))
                if isSentinel32 res = true then ({ st2 with arena := a1 }, fallbackSentinel32)
                else ({ st2 with arena := a1, wm := st2.wm.setArgSp (st2.wm.argSp - (1 : UInt32)) }, res)
            | none => (st1, notFound32)
          | _ => ({ st1 with wm := (st1.wm.setArgSp st.wm.argSp).setProjSp st.wm.projSp }, notFound32)
      else if (natOpIdxOfCid (st.arena.exprArg0 headExpr) == notFound32 ||
               !capsHasNatOp st.taskCaps (natOpIdxOfCid (st.arena.exprArg0 headExpr))) = true then (st, notFound32)
      else if (!st.arena.env.consts.isVisibleAt (st.arena.exprArg0 headExpr) st.taskLimit) = true then (st, notFound32)
      else if (st.arena.exprArg0 headExpr == cidNatPred && u32Le (1 : UInt32) nArgs) = true then
        Prod.casesOn (wmRunLoop fuel true false st (st.wm.argAt (st.wm.argSp - (1 : UInt32))) st.wm.argSp st.wm.projSp) fun st1 r0 =>
          match r0 with
          | .done w0 =>
            match wmRawNatLit? st1.arena w0 with
            | some n =>
              Prod.casesOn (wmNatOpEval (st1.noteReadLim (st1.arena.env.consts.declLimitAt (st.arena.exprArg0 headExpr) + (1 : UInt32)))
                  (st.arena.exprArg0 headExpr) n 0) fun st3 res =>
                if (res == notFound32 || isSentinel32 res) = true then (st3, res)
                else ({ st3 with wm := st3.wm.setArgSp (st3.wm.argSp - (1 : UInt32)) }, res)
            | none => (st1, notFound32)
          | _ => ({ st1 with wm := (st1.wm.setArgSp st.wm.argSp).setProjSp st.wm.projSp }, notFound32)
      else if (st.arena.exprArg0 headExpr != cidNatPred && u32Le (2 : UInt32) nArgs) = true then
        Prod.casesOn (wmRunLoop fuel true false st (st.wm.argAt (st.wm.argSp - (1 : UInt32))) st.wm.argSp st.wm.projSp) fun st1 r0 =>
          match r0 with
          | .done w0 =>
            match wmRawNatLit? st1.arena w0 with
            | some n1 =>
              Prod.casesOn (wmRunLoop fuel true false st1 (st.wm.argAt (st.wm.argSp - (2 : UInt32))) st1.wm.argSp st1.wm.projSp) fun st2 r1 =>
                match r1 with
                | .done w1 =>
                  match wmRawNatLit? st2.arena w1 with
                  | some n2 =>
                    Prod.casesOn (wmNatOpEval (st2.noteReadLim (st2.arena.env.consts.declLimitAt (st.arena.exprArg0 headExpr) + (1 : UInt32)))
                        (st.arena.exprArg0 headExpr) n1 n2) fun st4 res =>
                      if (res == notFound32 || isSentinel32 res) = true then (st4, res)
                      else ({ st4 with wm := st4.wm.setArgSp (st4.wm.argSp - (2 : UInt32)) }, res)
                  | none => (st2, notFound32)
                | _ => ({ st2 with wm := (st2.wm.setArgSp st.wm.argSp).setProjSp st.wm.projSp }, notFound32)
            | none => (st1, notFound32)
          | _ => ({ st1 with wm := (st1.wm.setArgSp st.wm.argSp).setProjSp st.wm.projSp }, notFound32)
      else (st, notFound32) := by
  obtain ⟨rest, h⟩ := brec_succ_4_step wmNatLit._f wmRunLoop._f wmFinishStuck._f wmIota._f fuel
  have h1 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).1 = wmNatLit fuel := by
    funext a b c; delta wmNatLit; rfl
  have h2 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.1 = wmRunLoop fuel := by
    funext a b c d e g; delta wmRunLoop; rfl
  have h3 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.1 = wmFinishStuck fuel := by
    funext a b c d e; delta wmFinishStuck; rfl
  have h4 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.2 = wmIota fuel := by
    funext a b c d e; delta wmIota; rfl
  have hstep : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) (fuel + 1)
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).1 =
      wmNatLit._f (fuel + 1) ⟨⟨wmNatLit fuel, ⟨wmRunLoop fuel, ⟨wmFinishStuck fuel, wmIota fuel⟩⟩⟩, rest⟩ := by
    rw [congrArg PProd.fst h, h1, h2, h3, h4]
  have h0 : wmNatLit (fuel + 1) st headExpr nArgs =
      (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) (fuel + 1)
        (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).1 st headExpr nArgs := by
    delta wmNatLit; rfl
  exact h0.trans (congrFun (congrFun (congrFun hstep st) headExpr) nArgs)

private theorem wmIota_succ (fuel : Nat) (st : WmState) (recHead : ExprId)
    (nArgs outerArgBase outerProjBase : UInt32) :
    wmIota (fuel + 1) st recHead nArgs outerArgBase outerProjBase =
      if (!st.arena.env.consts.isVisibleAt (st.arena.exprArg0 recHead) st.taskLimit) = true then (st, .done nullHandle)
      else if (cmetaKind (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead)) != ckindRec) = true then (st, .done nullHandle)
      else if (u32Lt nArgs (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)) + (1 : UInt32)) ||
               !Nat.beq (st.arena.exprConstLvlCount recHead)
                 (cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead))).toNat) = true then
        (st, .done nullHandle)
      else
        let st0 := st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 recHead) + (1 : UInt32))
        Prod.casesOn (wmRunLoop fuel true false st0
            (st0.wm.argAt (st0.wm.argSp - (1 : UInt32) - hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead))))
            st0.wm.argSp st0.wm.projSp) fun st1 rMaj =>
          match rMaj with
          | .done majW =>
            wmIotaAfterMajor 1024 512 st1 st.arena.env.consts recHead majW (st.arena.exprArg0 recHead)
              (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)))
              (lo16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)))
              (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)) + (1 : UInt32))
              (cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead)))
              (st0.wm.argSp - (1 : UInt32)) outerArgBase outerProjBase
          | _ => ({ st1 with wm := (st1.wm.setArgSp st0.wm.argSp).setProjSp st0.wm.projSp }, .fallback) := by
  obtain ⟨rest, h⟩ := brec_succ_4_step wmNatLit._f wmRunLoop._f wmFinishStuck._f wmIota._f fuel
  have h1 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).1 = wmNatLit fuel := by
    funext a b c; delta wmNatLit; rfl
  have h2 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.1 = wmRunLoop fuel := by
    funext a b c d e g; delta wmRunLoop; rfl
  have h3 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.1 = wmFinishStuck fuel := by
    funext a b c d e; delta wmFinishStuck; rfl
  have h4 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.2 = wmIota fuel := by
    funext a b c d e; delta wmIota; rfl
  have hstep : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) (fuel + 1)
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.2 =
      wmIota._f (fuel + 1) ⟨⟨wmNatLit fuel, ⟨wmRunLoop fuel, ⟨wmFinishStuck fuel, wmIota fuel⟩⟩⟩, rest⟩ := by
    rw [congrArg (fun x => x.2.2.2) h, h1, h2, h3, h4]
  have h0 : wmIota (fuel + 1) st recHead nArgs outerArgBase outerProjBase =
      (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) (fuel + 1)
        (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.2
        st recHead nArgs outerArgBase outerProjBase := by
    delta wmIota; rfl
  exact h0.trans (congrFun (congrFun (congrFun (congrFun (congrFun hstep st) recHead) nArgs) outerArgBase) outerProjBase)

private theorem wmFinishStuck_succ (fuel : Nat) (allowZeta : Bool) (st : WmState) (cur : ExprId)
    (argBase projBase : UInt32) :
    wmFinishStuck (fuel + 1) allowZeta st cur argBase projBase =
      Prod.casesOn (rebuildArgsLoop argBase st.curEpoch 1024 st.arena st.wm cur) fun a1 rest1 =>
        Prod.casesOn rest1 fun wm1 rebuilt =>
          if isSentinel32 rebuilt = true then
            ({ st with arena := a1, wm := (wm1.setArgSp argBase).setProjSp projBase }, .fallback)
          else if u32Lt projBase wm1.projSp = true then
            Prod.casesOn (wmProj { st with arena := a1, wm := wm1.setProjSp (wm1.projSp - (1 : UInt32)) }
              ((wm1.projStruct.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32))
              (((wm1.projField.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32)) &&& (0x7FFFFFFF : UInt32))
              rebuilt
              ((wm1.projArgMark.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32))
              projBase) fun stP pRes =>
              match pRes with
              | .done fVal =>
                if (fVal != nullHandle) = true then
                  wmRunLoop fuel
                    ((((wm1.projField.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32)) &&& (0x80000000 : UInt32)) != (0 : UInt32))
                    allowZeta stP fVal
                    ((wm1.projArgMark.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32))
                    projBase
                else
                  Prod.casesOn (stP.arena.mkProj
                    ((wm1.projStruct.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32))
                    (((wm1.projField.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32)) &&& (0x7FFFFFFF : UInt32))
                    rebuilt stP.curEpoch) fun a2 stuckProj =>
                    if isSentinel32 stuckProj = true then
                      ({ stP with arena := a2, wm := (stP.wm.setArgSp ((wm1.projArgMark.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32))).setProjSp projBase }, .fallback)
                    else
                      wmFinishStuck fuel allowZeta { stP with arena := a2 } stuckProj
                        ((wm1.projArgMark.getD (wm1.projSp - (1 : UInt32)).toNat (0 : UInt32)) ||| (0 : UInt32))
                        projBase
              | other => (stP, other)
          else
            ({ st with arena := a1, wm := wm1 }, .done rebuilt) := by
  obtain ⟨rest, h⟩ := brec_succ_4_step wmNatLit._f wmRunLoop._f wmFinishStuck._f wmIota._f fuel
  have h1 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).1 = wmNatLit fuel := by
    funext a b c; delta wmNatLit; rfl
  have h2 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.1 = wmRunLoop fuel := by
    funext a b c d e g; delta wmRunLoop; rfl
  have h3 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.1 = wmFinishStuck fuel := by
    funext a b c d e; delta wmFinishStuck; rfl
  have h4 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.2 = wmIota fuel := by
    funext a b c d e; delta wmIota; rfl
  have hstep : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) (fuel + 1)
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.1 =
      wmFinishStuck._f (fuel + 1) ⟨⟨wmNatLit fuel, ⟨wmRunLoop fuel, ⟨wmFinishStuck fuel, wmIota fuel⟩⟩⟩, rest⟩ := by
    rw [congrArg (fun x => x.2.2.1) h, h1, h2, h3, h4]
  have h0 : wmFinishStuck (fuel + 1) allowZeta st cur argBase projBase =
      (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) (fuel + 1)
        (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.1
        allowZeta st cur argBase projBase := by
    delta wmFinishStuck; rfl
  exact h0.trans (congrFun (congrFun (congrFun (congrFun (congrFun hstep allowZeta) st) cur) argBase) projBase)

private theorem wmRunLoop_succ (fuel : Nat) (doDelta allowZeta : Bool) (st : WmState) (cur : ExprId)
    (argBase projBase : UInt32) :
    wmRunLoop (fuel + 1) doDelta allowZeta st cur argBase projBase =
      if (!isValidHandle32 cur) = true then
        ({ st with wm := (st.wm.setArgSp argBase).setProjSp projBase }, .fallback)
      else if (st.arena.exprTag cur == etagApp) = true then
        Prod.casesOn (st.wm.pushArg (st.arena.exprArg1 cur)) fun wm1 ok =>
          if (!ok) = true then ({ st with wm := (wm1.setArgSp argBase).setProjSp projBase }, .fallback)
          else wmRunLoop fuel doDelta allowZeta { st with wm := wm1 } (st.arena.exprArg0 cur) argBase projBase
      else if (st.arena.exprTag cur == etagProj) = true then
        if (!u32Lt (st.arena.extra0At (st.arena.exprArg1 cur)) (0x80000000 : UInt32)) = true then
          ({ st with wm := (st.wm.setArgSp argBase).setProjSp projBase }, .fallback)
        else
          Prod.casesOn (st.wm.pushProj (st.arena.exprArg0 cur)
            (st.arena.extra0At (st.arena.exprArg1 cur) ||| (if doDelta = true then (0x80000000 : UInt32) else (0 : UInt32)))
            argBase) fun wm1 ok =>
            if (!ok) = true then ({ st with wm := (wm1.setArgSp argBase).setProjSp projBase }, .fallback)
            else wmRunLoop fuel true allowZeta { st with wm := wm1 } (st.arena.extra1At (st.arena.exprArg1 cur)) wm1.argSp projBase
      else if (st.arena.exprTag cur == etagLetE) = true then
        Prod.casesOn (wmZeta st cur allowZeta 1024) fun st1 rZ =>
          match rZ with
          | .done red => wmRunLoop fuel doDelta allowZeta st1 red argBase projBase
          | _ => ({ st1 with wm := (st1.wm.setArgSp argBase).setProjSp projBase }, .fallback)
      else if (st.arena.exprTag cur == etagLam && u32Lt argBase st.wm.argSp) = true then
        Prod.casesOn st.wm.popArg fun wm1 arg =>
          Prod.casesOn (wmBeta { st with wm := wm1 } cur arg argBase projBase 1024) fun st1 rB =>
            match rB with
            | .done red => wmRunLoop fuel doDelta allowZeta st1 red argBase projBase
            | .needBeta ty body a ab pb => (st1, .needBeta ty body a ab pb)
            | _ => ({ st1 with wm := (st1.wm.setArgSp argBase).setProjSp projBase }, .fallback)
      else if isConstTag (st.arena.exprTag cur) = true then
        Prod.casesOn (if ((st.wm.argSp - argBase) != (0 : UInt32)) = true then wmNatLit fuel st cur (st.wm.argSp - argBase) else (st, notFound32)) fun stN natRes =>
          if (isSentinel32 natRes && natRes != notFound32) = true then
            ({ stN with wm := (stN.wm.setArgSp argBase).setProjSp projBase }, .fallback)
          else if (natRes != notFound32) = true then
            wmRunLoop fuel doDelta allowZeta stN natRes argBase projBase
          else
            Prod.casesOn (if (cmetaKind (stN.arena.env.consts.meta0At (stN.arena.exprArg0 cur)) == ckindRec &&
                              (st.wm.argSp - argBase) != (0 : UInt32)) = true then
                wmIota fuel stN cur (st.wm.argSp - argBase) argBase projBase
              else (stN, .done nullHandle)) fun stI iotaRes =>
              match iotaRes with
              | .done rIota =>
                if (rIota != nullHandle) = true then
                  wmRunLoop fuel doDelta allowZeta stI rIota argBase projBase
                else
                  Prod.casesOn (if doDelta = true then wmDelta stI cur 1024 else (stI, notFound32)) fun stD dRes =>
                    if (isSentinel32 dRes && dRes != notFound32) = true then
                      ({ stD with wm := (stD.wm.setArgSp argBase).setProjSp projBase }, .fallback)
                    else if (dRes != notFound32) = true then
                      wmRunLoop fuel doDelta allowZeta stD dRes argBase projBase
                    else
                      wmFinishStuck fuel allowZeta stD cur argBase projBase
              | other => (stI, other)
      else
        wmFinishStuck fuel allowZeta st cur argBase projBase := by
  obtain ⟨rest, h⟩ := brec_succ_4_step wmNatLit._f wmRunLoop._f wmFinishStuck._f wmIota._f fuel
  have h1 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).1 = wmNatLit fuel := by
    funext a b c; delta wmNatLit; rfl
  have h2 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.1 = wmRunLoop fuel := by
    funext a b c d e g; delta wmRunLoop; rfl
  have h3 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.1 = wmFinishStuck fuel := by
    funext a b c d e; delta wmFinishStuck; rfl
  have h4 : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) fuel
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.2.2 = wmIota fuel := by
    funext a b c d e; delta wmIota; rfl
  have hstep : (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) (fuel + 1)
      (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.1 =
      wmRunLoop._f (fuel + 1) ⟨⟨wmNatLit fuel, ⟨wmRunLoop fuel, ⟨wmFinishStuck fuel, wmIota fuel⟩⟩⟩, rest⟩ := by
    rw [congrArg (fun x => x.2.1) h, h1, h2, h3, h4]
  have h0 : wmRunLoop (fuel + 1) doDelta allowZeta st cur argBase projBase =
      (Nat.brecOn (motive := fun _ => PProd _ (PProd _ (PProd _ _))) (fuel + 1)
        (fun t h => ⟨wmNatLit._f t h, ⟨wmRunLoop._f t h, ⟨wmFinishStuck._f t h, wmIota._f t h⟩⟩⟩)).2.1
        doDelta allowZeta st cur argBase projBase := by
    delta wmRunLoop; rfl
  exact h0.trans (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hstep doDelta) allowZeta) st) cur) argBase) projBase)

/-- Inductive hypothesis bundle at fuel `f` for the 4-way mutual Krivine Head Machine. -/
@[expose] def WmMutualIH (envAt : UInt32 → Env .anon) (f : Nat) : Prop :=
  (∀ (st : WmState) (headExpr : ExprId) (argBase nArgs : UInt32)
     (Head : Expr .anon) (args : List (Expr .anon)),
    WmFullStateInv envAt st → ExprDenotes st.arena headExpr Head →
    ArgStackDenotes st.arena st.wm argBase st.wm.argSp args →
    nArgs = st.wm.argSp - argBase →
    WmNatLitPost envAt st argBase Head args (wmNatLit f st headExpr nArgs)) ∧
  (∀ (st : WmState) (recHead : ExprId) (nArgs outerArgBase outerProjBase : UInt32)
     (recCid : ConstId) (us : List Level) (recArgs : List (Expr .anon)),
    WmFullStateInv envAt st →
    isConstTag (st.arena.exprTag recHead) = true →
    st.arena.exprArg0 recHead = recCid →
    ExprDenotes st.arena recHead (.const (st.arena.env.keyOfCid recCid) us) →
    ArgStackDenotes st.arena st.wm outerArgBase st.wm.argSp recArgs →
    nArgs = st.wm.argSp - outerArgBase →
    WmIotaPost envAt st recCid us recArgs outerArgBase outerProjBase
      (wmIota f st recHead nArgs outerArgBase outerProjBase)) ∧
  (∀ (allowZeta : Bool) (st : WmState) (cur : ExprId) (argBase projBase rootArgBase : UInt32)
     (Cur : Expr .anon) (args : List (Expr .anon)) (ctx : Expr .anon → Expr .anon),
    WmFullStateInv envAt st → ExprDenotes st.arena cur Cur →
    ArgStackDenotes st.arena st.wm argBase st.wm.argSp args →
    ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx →
    WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
      (wmFinishStuck f allowZeta st cur argBase projBase)) ∧
  (∀ (doDelta allowZeta : Bool) (st : WmState) (cur : ExprId) (argBase projBase rootArgBase : UInt32)
     (Cur : Expr .anon) (args : List (Expr .anon)) (ctx : Expr .anon → Expr .anon),
    WmFullStateInv envAt st → ExprDenotes st.arena cur Cur →
    ArgStackDenotes st.arena st.wm argBase st.wm.argSp args →
    ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx →
    WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
      (wmRunLoop f doDelta allowZeta st cur argBase projBase))

private theorem natOpResult_noLetE {n : Key .anon} {a b : Nat} {e : Expr .anon}
    (h : natOpResult n a b = some e) : NoLetE e := by
  have hm : (natOpResult n a b).map (fun x => NoLetE x) =
      (natOpResult n a b).map (fun _ => True) := by
    simp only [natOpResult, apply_ite (Option.map _), Option.map_some, Option.map_none, NoLetE]
  rw [h] at hm
  exact of_eq_true (Option.some.inj hm)

private theorem natOpResult_noFVar {n : Key .anon} {a b : Nat} {e : Expr .anon}
    (h : natOpResult n a b = some e) : e.hasFvar = false := by
  have hm : (natOpResult n a b).map (fun x => x.hasFvar) =
      (natOpResult n a b).map (fun _ => false) := by
    simp only [natOpResult, apply_ite (Option.map _), Option.map_some, Option.map_none, Expr.hasFvar]
  rw [h] at hm
  exact Option.some.inj hm

private theorem wmNatLit_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ihRun : ∀ (doDelta allowZeta : Bool) (st : WmState) (cur : ExprId) (argBase projBase rootArgBase : UInt32)
      (Cur : Expr .anon) (args : List (Expr .anon)) (ctx : Expr .anon → Expr .anon),
      WmFullStateInv envAt st → ExprDenotes st.arena cur Cur →
      ArgStackDenotes st.arena st.wm argBase st.wm.argSp args →
      ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx →
      WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
        (wmRunLoop fuel doDelta allowZeta st cur argBase projBase))
    {st : WmState} {headExpr : ExprId} {argBase nArgs : UInt32}
    {Head : Expr .anon} {args : List (Expr .anon)}
    (hst : WmFullStateInv envAt st) (hhead : ExprDenotes st.arena headExpr Head)
    (hargs : ArgStackDenotes st.arena st.wm argBase st.wm.argSp args)
    (hnArgs : nArgs = st.wm.argSp - argBase) :
    WmNatLitPost envAt st argBase Head args (wmNatLit (fuel + 1) st headExpr nArgs) := by
  have hmiss : WmNatLitPost envAt st argBase Head args (st, notFound32) :=
    ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl,
     fun _ _ => ⟨rfl, rfl, rfl⟩, by rw [prop_ite_true rfl]; exact ⟨rfl, fun _ _ => rfl⟩⟩
  have hnArgsNat : nArgs.toNat = args.length := by
    rw [hnArgs, u32_sub_toNat hargs.1, hargs.2.2.1]
  rw [wmNatLit_succ]
  refine ite_elim (fun _ => hmiss) (fun htagF => ?_)
  have htagEq : st.arena.exprTag headExpr = etagConst0 := by
    cases hb : (st.arena.exprTag headExpr == etagConst0) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (st.arena.exprTag headExpr != etagConst0) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at htagF; exact Bool.noConfusion htagF
  have hHeadEq : Head = .const (st.arena.env.keyOfCid (st.arena.exprArg0 headExpr)) [] := by
    cases hhead with
    | const0 _ _ ha0 => rw [ha0]
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _ | const _ ht _ _ _ _ _
    | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _
    | natImm _ ht _ _ | natBig _ ht _ _ | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htagEq] at ht; exact absurd ht (by decide)
  let cid := st.arena.exprArg0 headExpr
  -- Branch 1: `Nat.succ`
  refine ite_elim (fun hsucc => ?_) (fun _ => ?_)
  · have ⟨h12, hcapNat⟩ := (Bool.and_eq_true _ _).mp hsucc
    have ⟨hcidB, hge1B⟩ := (Bool.and_eq_true _ _).mp h12
    have hcidEq : cid = cidNatSucc := (beqU32_eq_true _ _).mp hcidB
    have hge1 : 1 ≤ args.length := by
      have h0 := (u32Le_eq_true _ _).mp hge1B
      change 1 ≤ nArgs.toNat at h0; omega
    have harg0D : ExprDenotes st.arena (st.wm.argAt (st.wm.argSp - (1 : UInt32))) args[0] := by
      have h0 := hargs.2.2.2 0 hge1
      have hsub0 : st.wm.argSp - (1 : UInt32) - UInt32.ofNat 0 = st.wm.argSp - (1 : UInt32) := by
        apply u32_eq_of_toNat_eq; rw [u32_sub_toNat (by show (0 : UInt32).toNat ≤ _; exact Nat.zero_le _)]; simp
      rwa [hsub0] at h0
    have hrun := ihRun true false st (st.wm.argAt (st.wm.argSp - (1 : UInt32)))
      st.wm.argSp st.wm.projSp st.wm.argSp args[0] [] id hst harg0D
      (ArgStackDenotes.nil (Nat.le_refl _)) (ProjStackDenotes.nil (Nat.le_refl _) (Nat.le_refl _))
    rcases hr0 : wmRunLoop fuel true false st (st.wm.argAt (st.wm.argSp - (1 : UInt32)))
        st.wm.argSp st.wm.projSp with ⟨st1, r0⟩
    rw [hr0] at hrun; rw [prod_casesOn_mk]
    obtain ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, haK1, hpK1, hsr0⟩ := hrun
    have hwmR1WF : ((st1.wm.setArgSp st.wm.argSp).setProjSp st.wm.projSp).WellFormed :=
      WmArea.setProjSp_wf (WmArea.setArgSp_wf hst1.wmWF (by rw [haC1]; exact hst.wmWF.1))
        (by change st.wm.projSp.toNat ≤ st1.wm.projCap.toNat; rw [hpC1]; exact hst.wmWF.2.2.2.2.1)
    have hmissR : WmNatLitPost envAt st argBase Head args
        ({ st1 with wm := (st1.wm.setArgSp st.wm.argSp).setProjSp st.wm.projSp }, notFound32) :=
      ⟨hext1, hst1.withWm hwmR1WF, hep1, htl1, htc1, hmr1, haC1, hpC1, rfl, hpK1,
       by rw [prop_ite_true rfl]; exact ⟨rfl, haK1⟩⟩
    cases r0 with
    | needBeta _ _ _ _ _ | needProjCert _ _ _ _ _ _ | needIotaCert _ _ _ _ _ _ _ _ _ _ _ _ _ _ | fallback =>
      exact hmissR
    | done w0 =>
      dsimp only
      obtain ⟨haSp1, hpSp1, W0, hW0D, _, hW0Red⟩ := hsr0
      cases hraw : wmRawNatLit? st1.arena w0 with
      | none =>
        dsimp only
        exact ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, hpSp1, hpK1,
               by rw [prop_ite_true rfl]; exact ⟨haSp1, haK1⟩⟩
      | some n =>
        dsimp only
        have hvisSucc := (hst.capsSound.natLit hcapNat).2
        have hnr := noteReadLim_spec (lim := st1.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32))
          hst1 (by rw [htl1, hext1.env_eq_get]; exact (declLimit_succ_le_of_visible hvisSucc).2)
        generalize hst2Eq : st1.noteReadLim (st1.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32)) = st2
        rw [hst2Eq] at hnr
        obtain ⟨ha2, hwm2, _, hep2, htl2, htc2, hmr2, _, hst2⟩ := hnr
        have hml := mkNatLit_spec st2.arena (n + 1) st2.curEpoch hst2.arenaInv
        rcases hrm : st2.arena.mkNatLit (n + 1) st2.curEpoch with ⟨a1, res⟩
        rw [hrm] at hml; dsimp only at hml
        obtain ⟨hext2, hi1, hresD⟩ := hml
        have hsp2 : st2.wm.argSp = st.wm.argSp := (congrArg WmArea.argSp hwm2).trans haSp1
        have hsub1 : (st2.wm.argSp - (1 : UInt32)).toNat = st.wm.argSp.toNat - 1 := by
          rw [hsp2, u32_sub_toNat (by show 1 ≤ st.wm.argSp.toNat; have := hargs.1; have := hargs.2.2.1; omega)]; rfl
        have hwmPopWF : (st2.wm.setArgSp (st2.wm.argSp - (1 : UInt32))).WellFormed :=
          WmArea.setArgSp_wf hst2.wmWF (by rw [hsub1]; have := hst2.wmWF.1; rw [hsp2] at this; omega)
        have hkeepPop : ∀ idx : UInt32, idx.toNat < (st2.wm.argSp - (1 : UInt32)).toNat →
            st2.wm.argAt idx = st.wm.argAt idx := by
          intro idx hidx; rw [hwm2]; exact haK1 idx (by omega)
        refine ite_elim (fun _ => ?_) (fun hs => ?_)
        · refine ⟨(hext1.trans (ha2 ▸ ArenaExt.refl _)).trans hext2,
                  hst2.withArena hext2 hi1,
                  hep2.trans hep1, htl2.trans htl1, htc2.trans htc1, Nat.le_trans hmr1 hmr2,
                  (congrArg WmArea.argCap hwm2).trans haC1, (congrArg WmArea.projCap hwm2).trans hpC1,
                  (congrArg WmArea.projSp hwm2).trans hpSp1,
                  fun idx hidx => by rw [hwm2]; exact hpK1 idx hidx, ?_⟩
          rw [prop_ite_false (by decide), prop_ite_true isSentinel32_fallback]
          intro idx hidx; rw [hwm2]; exact haK1 idx (by have := hargs.1; omega)
        · have hneNF : res ≠ notFound32 := fun h0 => by
            rw [h0, show isSentinel32 notFound32 = true by decide] at hs; exact Bool.noConfusion hs
          have hsplit := argStack_split_top (n := 1)
            ((hargs.mono ((hext1.trans (ha2 ▸ ArenaExt.refl _)).trans hext2)).agree
              (by rw [hsp2]; exact Nat.le_refl _) (fun idx hidx => by rw [hwm2]; exact haK1 idx hidx))
            hge1
          have hremD : ArgStackDenotes a1 (st2.wm.setArgSp (st2.wm.argSp - (1 : UInt32)))
              argBase (st2.wm.argSp - (1 : UInt32)) (args.drop 1) := by
            have h0 := hsplit.2.2.2.agree (wm' := st2.wm.setArgSp (st2.wm.argSp - (1 : UInt32)))
              (by change (st.wm.argSp - (1 : UInt32)).toNat ≤ (st2.wm.argSp - (1 : UInt32)).toNat; rw [hsp2]; exact Nat.le_refl _)
              (fun _ _ => rfl)
            rwa [← hsp2] at h0
          refine ⟨(hext1.trans (ha2 ▸ ArenaExt.refl _)).trans hext2,
                  hst2.withArenaWm hext2 hi1 hwmPopWF,
                  hep2.trans hep1, htl2.trans htl1, htc2.trans htc1, Nat.le_trans hmr1 hmr2,
                  (congrArg WmArea.argCap hwm2).trans haC1, (congrArg WmArea.projCap hwm2).trans hpC1,
                  (congrArg WmArea.projSp hwm2).trans hpSp1,
                  fun idx hidx => by rw [hwm2]; exact hpK1 idx hidx, ?_⟩
          rw [prop_ite_false hneNF, prop_ite_false (by rw [hs]; decide)]
          refine ⟨1, .lit (.natVal (n + 1)), hge1, hsub1,
                  by change argBase.toNat ≤ (st2.wm.argSp - (1 : UInt32)).toNat; rw [hsub1]; have := hargs.1; have := hargs.2.2.1; omega,
                  hkeepPop, hresD hs, hremD, fun _ => trivial, fun lim caps d hlim hcomp hcsLim => ?_⟩
          obtain ⟨K, hKR, hKLE⟩ := hW0Red lim caps d (Nat.le_trans hmr2 hlim) hcomp hcsLim
          have hrawW0 := wmRawNatLit?_sound (hext1.env_eq_get ▸ hst.envSim) hW0D hraw
          have hrawK : rawNatLit? K = some n := (LevelEquivExpr.rawNatLit?_eq hKLE).trans hrawW0
          have hnatSup := (hcsLim.natLit (capsCompatible_hasNat hcomp hcapNat)).1
          have hStep : KhmRedLE (envAt lim) d (.app Head args[0]) (.lit (.natVal (n + 1))) := by
            apply KhmRedLE.of_red
            rw [hHeadEq, show st.arena.env.keyOfCid cid = natSuccName from
              by rw [hcidEq, hst.envSim.pinnedRoles cidNatSucc .natSucc rfl]]
            exact .natSucc hnatSup hKR hrawK
          cases args with
          | nil => simp at hge1
          | cons a0 rest => exact hStep.mkAppN_fn rest
  -- Branch 2: `Nat` ops (`Nat.pred` or binary)
  · refine ite_elim (fun _ => hmiss) (fun hopOk => ?_)
    have ⟨hopNe, hcapOp⟩ := Bool.or_eq_false_iff.mp hopOk
    have hopNe' : natOpIdxOfCid cid ≠ notFound32 := fun h =>
      Bool.noConfusion (((beqU32_eq_true _ _).mpr h).symm.trans hopNe)
    have hcapOp' : capsHasNatOp st.taskCaps (natOpIdxOfCid cid) = true := by
      cases hb : capsHasNatOp st.taskCaps (natOpIdxOfCid cid) with | true => rfl | false => rw [hb] at hcapOp; exact Bool.noConfusion hcapOp
    refine ite_not_elim (fun _ => hmiss) (fun hvisOp => ?_)
    -- Branch 2a: `Nat.pred`
    refine ite_elim (fun hpred => ?_) (fun _ => ?_)
    · have ⟨hcidB, hge1B⟩ := (Bool.and_eq_true _ _).mp hpred
      have hcidEq : cid = cidNatPred := (beqU32_eq_true _ _).mp hcidB
      have hge1 : 1 ≤ args.length := by
        have h0 := (u32Le_eq_true _ _).mp hge1B
        change 1 ≤ nArgs.toNat at h0; omega
      have harg0D : ExprDenotes st.arena (st.wm.argAt (st.wm.argSp - (1 : UInt32))) args[0] := by
        have h0 := hargs.2.2.2 0 hge1
        have hsub0 : st.wm.argSp - (1 : UInt32) - UInt32.ofNat 0 = st.wm.argSp - (1 : UInt32) := by
          apply u32_eq_of_toNat_eq; rw [u32_sub_toNat (by show (0 : UInt32).toNat ≤ _; exact Nat.zero_le _)]; simp
        rwa [hsub0] at h0
      have hrun := ihRun true false st (st.wm.argAt (st.wm.argSp - (1 : UInt32)))
        st.wm.argSp st.wm.projSp st.wm.argSp args[0] [] id hst harg0D
        (ArgStackDenotes.nil (Nat.le_refl _)) (ProjStackDenotes.nil (Nat.le_refl _) (Nat.le_refl _))
      rcases hr0 : wmRunLoop fuel true false st (st.wm.argAt (st.wm.argSp - (1 : UInt32)))
          st.wm.argSp st.wm.projSp with ⟨st1, r0⟩
      rw [hr0] at hrun; rw [prod_casesOn_mk]
      obtain ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, haK1, hpK1, hsr0⟩ := hrun
      have hwmR1WF : ((st1.wm.setArgSp st.wm.argSp).setProjSp st.wm.projSp).WellFormed :=
        WmArea.setProjSp_wf (WmArea.setArgSp_wf hst1.wmWF (by rw [haC1]; exact hst.wmWF.1))
          (by change st.wm.projSp.toNat ≤ st1.wm.projCap.toNat; rw [hpC1]; exact hst.wmWF.2.2.2.2.1)
      have hmissR : WmNatLitPost envAt st argBase Head args
          ({ st1 with wm := (st1.wm.setArgSp st.wm.argSp).setProjSp st.wm.projSp }, notFound32) :=
        ⟨hext1, hst1.withWm hwmR1WF, hep1, htl1, htc1, hmr1, haC1, hpC1, rfl, hpK1,
         by rw [prop_ite_true rfl]; exact ⟨rfl, haK1⟩⟩
      cases r0 with
      | needBeta _ _ _ _ _ | needProjCert _ _ _ _ _ _ | needIotaCert _ _ _ _ _ _ _ _ _ _ _ _ _ _ | fallback =>
        exact hmissR
      | done w0 =>
        dsimp only
        obtain ⟨haSp1, hpSp1, W0, hW0D, _, hW0Red⟩ := hsr0
        cases hraw : wmRawNatLit? st1.arena w0 with
        | none =>
          dsimp only
          exact ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, hpSp1, hpK1,
                 by rw [prop_ite_true rfl]; exact ⟨haSp1, haK1⟩⟩
        | some n =>
          dsimp only
          have hlimOp := declLimit_succ_le_of_visible hvisOp
          have hnr := noteReadLim_spec (lim := st1.arena.env.consts.declLimitAt cid + (1 : UInt32))
            hst1 (by rw [htl1, hext1.env_eq_get]; exact hlimOp.2)
          generalize hst2Eq : st1.noteReadLim (st1.arena.env.consts.declLimitAt cid + (1 : UInt32)) = st2
          rw [hst2Eq] at hnr
          obtain ⟨ha2, hwm2, _, hep2, htl2, htc2, hmr2, hOpRead, hst2⟩ := hnr
          have hev := wmNatOpEval_sound cid n 0 hst2
          rcases hre : wmNatOpEval st2 cid n 0 with ⟨st3, res⟩
          rw [hre] at hev
          obtain ⟨hext3, hst3, hwm3, hep3, htl3, htc3, hmr3, hresOk⟩ := hev
          have hext03 : ArenaExt st.arena st3.arena := (hext1.trans (ha2 ▸ ArenaExt.refl _)).trans hext3
          have hsp3 : st3.wm.argSp = st.wm.argSp := (congrArg WmArea.argSp (hwm3.trans hwm2)).trans haSp1
          have haC3 : st3.wm.argCap = st.wm.argCap := (congrArg WmArea.argCap (hwm3.trans hwm2)).trans haC1
          have hpC3 : st3.wm.projCap = st.wm.projCap := (congrArg WmArea.projCap (hwm3.trans hwm2)).trans hpC1
          have hpSp3 : st3.wm.projSp = st.wm.projSp := (congrArg WmArea.projSp (hwm3.trans hwm2)).trans hpSp1
          have haK3 : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st3.wm.argAt idx = st.wm.argAt idx := by
            intro idx hidx; rw [hwm3, hwm2]; exact haK1 idx hidx
          have hpK3 : ∀ idx : Nat, idx < st.wm.projSp.toNat →
              st3.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
              st3.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
              st3.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
            intro idx hidx; rw [hwm3, hwm2]; exact hpK1 idx hidx
          refine ite_elim (fun hbad => ?_) (fun hgood => ?_)
          · refine ⟨hext03, hst3, hep3.trans (hep2.trans hep1), htl3.trans (htl2.trans htl1),
                    htc3.trans (htc2.trans htc1), hmr3 ▸ Nat.le_trans hmr1 hmr2,
                    haC3, hpC3, hpSp3, hpK3, ?_⟩
            by_cases hnf : res = notFound32
            · rw [prop_ite_true hnf]; exact ⟨hsp3, haK3⟩
            · rw [prop_ite_false hnf]
              have hsT : isSentinel32 res = true := by
                rcases (Bool.or_eq_true _ _).mp hbad with h1 | h2
                · exact absurd ((beqU32_eq_true _ _).mp h1) hnf
                · exact h2
              rw [prop_ite_true hsT]
              intro idx hidx; exact haK3 idx (by have := hargs.1; omega)
          · have ⟨hnfB, hnsB⟩ := Bool.or_eq_false_iff.mp hgood
            have hnf : res ≠ notFound32 := fun h => Bool.noConfusion (((beqU32_eq_true _ _).mpr h).symm.trans hnfB)
            obtain ⟨Out, hOutD, hOpRes, _⟩ := hresOk hnsB
            have hsub1 : (st3.wm.argSp - (1 : UInt32)).toNat = st.wm.argSp.toNat - 1 := by
              rw [hsp3, u32_sub_toNat (by show 1 ≤ st.wm.argSp.toNat; have := hargs.1; have := hargs.2.2.1; omega)]; rfl
            have hwmPopWF : (st3.wm.setArgSp (st3.wm.argSp - (1 : UInt32))).WellFormed :=
              WmArea.setArgSp_wf hst3.wmWF (by rw [hsub1]; have := hst3.wmWF.1; rw [hsp3] at this; omega)
            have hsplit := argStack_split_top (n := 1)
              ((hargs.mono hext03).agree (by rw [hsp3]; exact Nat.le_refl _) haK3) hge1
            have hremD : ArgStackDenotes st3.arena (st3.wm.setArgSp (st3.wm.argSp - (1 : UInt32)))
                argBase (st3.wm.argSp - (1 : UInt32)) (args.drop 1) := by
              have h0 := hsplit.2.2.2.agree (wm' := st3.wm.setArgSp (st3.wm.argSp - (1 : UInt32)))
                (by change (st.wm.argSp - (1 : UInt32)).toNat ≤ (st3.wm.argSp - (1 : UInt32)).toNat; rw [hsp3]; exact Nat.le_refl _)
                (fun _ _ => rfl)
              rwa [← hsp3] at h0
            refine ⟨hext03, hst3.withWm hwmPopWF, hep3.trans (hep2.trans hep1),
                    htl3.trans (htl2.trans htl1), htc3.trans (htc2.trans htc1),
                    hmr3 ▸ Nat.le_trans hmr1 hmr2, haC3, hpC3, hpSp3, hpK3, ?_⟩
            rw [prop_ite_false hnf, prop_ite_false (by rw [hnsB]; decide)]
            refine ⟨1, Out, hge1, hsub1,
                    by change argBase.toNat ≤ (st3.wm.argSp - (1 : UInt32)).toNat; rw [hsub1]; have := hargs.1; have := hargs.2.2.1; omega,
                    fun idx hidx => haK3 idx (by change idx.toNat < (st3.wm.argSp - (1 : UInt32)).toNat at hidx; rw [hsub1] at hidx; omega),
                    hOutD, hremD, fun S => fVarsOrdered_of_not_hasFvar S (natOpResult_noFVar hOpRes),
                    fun lim caps d hlim hcomp hcsLim => ?_⟩
            obtain ⟨K, hKR, hKLE⟩ := hW0Red lim caps d (Nat.le_trans hmr2 (hmr3 ▸ hlim)) hcomp hcsLim
            have hrawK : rawNatLit? K = some n :=
              (LevelEquivExpr.rawNatLit?_eq hKLE).trans (wmRawNatLit?_sound (hext1.env_eq_get ▸ hst.envSim) hW0D hraw)
            have hvisLim : st.arena.env.consts.isVisibleAt cid lim = true :=
              isVisibleAt_of_declLimit_succ_le hvisOp (Nat.le_trans (hext1.env_eq_get ▸ hOpRead) (hmr3 ▸ hlim))
            have hstored := hcsLim.natOp cid hopNe' (capsCompatible_hasNatOp hcomp hcapOp') hvisLim
            have hpredName : st.arena.env.keyOfCid cid = natPredName := by
              rw [hcidEq, hst.envSim.pinnedRoles cidNatPred .natPred rfl]
            rw [hpredName] at hstored
            have hOutEq : Out = .lit (.natVal (n - 1)) := by
              rw [ha2, hext1.env_eq_get, hpredName] at hOpRes
              simp [natOpResult, natPredName] at hOpRes; exact hOpRes.symm
            have hStep : KhmRedLE (envAt lim) d (.app Head args[0]) Out := by
              apply KhmRedLE.of_red
              rw [hHeadEq, hpredName, hOutEq]
              exact .natPred hstored hKR hrawK
            cases args with
            | nil => simp at hge1
            | cons a0 rest => exact hStep.mkAppN_fn rest
    -- Branch 2b: binary `Nat` ops
    · refine ite_elim (fun hbin => ?_) (fun _ => hmiss)
      have ⟨hnePredB, hge2B⟩ := (Bool.and_eq_true _ _).mp hbin
      have hnePred : cid ≠ cidNatPred := (bneU32_eq_true _ _).mp hnePredB
      have hge2 : 2 ≤ args.length := by
        have h0 := (u32Le_eq_true _ _).mp hge2B
        change 2 ≤ nArgs.toNat at h0; omega
      have harg0D : ExprDenotes st.arena (st.wm.argAt (st.wm.argSp - (1 : UInt32))) args[0] := by
        have h0 := hargs.2.2.2 0 (by omega)
        have hsub0 : st.wm.argSp - (1 : UInt32) - UInt32.ofNat 0 = st.wm.argSp - (1 : UInt32) := by
          apply u32_eq_of_toNat_eq; rw [u32_sub_toNat (by show (0 : UInt32).toNat ≤ _; exact Nat.zero_le _)]; simp
        rwa [hsub0] at h0
      have harg1D : ExprDenotes st.arena (st.wm.argAt (st.wm.argSp - (2 : UInt32))) args[1] := by
        have h1 := hargs.2.2.2 1 (by omega)
        have hsub1 : st.wm.argSp - (1 : UInt32) - UInt32.ofNat 1 = st.wm.argSp - (2 : UInt32) := by
          apply u32_eq_of_toNat_eq
          have hge : 2 ≤ st.wm.argSp.toNat := by have := hargs.1; have := hargs.2.2.1; omega
          have h1u : UInt32.ofNat 1 = (1 : UInt32) := rfl
          have h1n : (1 : UInt32).toNat = 1 := rfl
          have h2n : (2 : UInt32).toNat = 2 := rfl
          have hs1 : (st.wm.argSp - (1 : UInt32)).toNat = st.wm.argSp.toNat - 1 := u32_sub_toNat (by omega)
          rw [h1u, u32_sub_toNat (by rw [hs1, h1n]; omega), hs1,
              u32_sub_toNat (by rw [h2n]; omega), h1n, h2n]; omega
        rwa [hsub1] at h1
      have hrun0 := ihRun true false st (st.wm.argAt (st.wm.argSp - (1 : UInt32)))
        st.wm.argSp st.wm.projSp st.wm.argSp args[0] [] id hst harg0D
        (ArgStackDenotes.nil (Nat.le_refl _)) (ProjStackDenotes.nil (Nat.le_refl _) (Nat.le_refl _))
      rcases hr0 : wmRunLoop fuel true false st (st.wm.argAt (st.wm.argSp - (1 : UInt32)))
          st.wm.argSp st.wm.projSp with ⟨st1, r0⟩
      rw [hr0] at hrun0; rw [prod_casesOn_mk]
      obtain ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, haK1, hpK1, hsr0⟩ := hrun0
      have hwmR1WF : ((st1.wm.setArgSp st.wm.argSp).setProjSp st.wm.projSp).WellFormed :=
        WmArea.setProjSp_wf (WmArea.setArgSp_wf hst1.wmWF (by rw [haC1]; exact hst.wmWF.1))
          (by change st.wm.projSp.toNat ≤ st1.wm.projCap.toNat; rw [hpC1]; exact hst.wmWF.2.2.2.2.1)
      have hmissR1 : WmNatLitPost envAt st argBase Head args
          ({ st1 with wm := (st1.wm.setArgSp st.wm.argSp).setProjSp st.wm.projSp }, notFound32) :=
        ⟨hext1, hst1.withWm hwmR1WF, hep1, htl1, htc1, hmr1, haC1, hpC1, rfl, hpK1,
         by rw [prop_ite_true rfl]; exact ⟨rfl, haK1⟩⟩
      cases r0 with
      | needBeta _ _ _ _ _ | needProjCert _ _ _ _ _ _ | needIotaCert _ _ _ _ _ _ _ _ _ _ _ _ _ _ | fallback =>
        exact hmissR1
      | done w0 =>
        dsimp only
        obtain ⟨haSp1, hpSp1, W0, hW0D, _, hW0Red⟩ := hsr0
        cases hraw0 : wmRawNatLit? st1.arena w0 with
        | none =>
          dsimp only
          exact ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, hpSp1, hpK1,
                 by rw [prop_ite_true rfl]; exact ⟨haSp1, haK1⟩⟩
        | some n1 =>
          dsimp only
          have hrun1 := ihRun true false st1 (st.wm.argAt (st.wm.argSp - (2 : UInt32)))
            st1.wm.argSp st1.wm.projSp st1.wm.argSp args[1] [] id hst1 (harg1D.mono hext1)
            (ArgStackDenotes.nil (Nat.le_refl _)) (ProjStackDenotes.nil (Nat.le_refl _) (Nat.le_refl _))
          rcases hr1 : wmRunLoop fuel true false st1 (st.wm.argAt (st.wm.argSp - (2 : UInt32)))
              st1.wm.argSp st1.wm.projSp with ⟨st2, r1⟩
          rw [hr1] at hrun1; dsimp only
          obtain ⟨hext2, hst2, hep2, htl2, htc2, hmr2, haC2, hpC2, haK2, hpK2, hsr1⟩ := hrun1
          have hext02 : ArenaExt st.arena st2.arena := hext1.trans hext2
          have haK02 : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st2.wm.argAt idx = st.wm.argAt idx :=
            fun idx hidx => (haK2 idx (haSp1.symm ▸ hidx)).trans (haK1 idx hidx)
          have hpK02 : ∀ idx : Nat, idx < st.wm.projSp.toNat →
              st2.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
              st2.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
              st2.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 :=
            fun idx hidx =>
              ⟨(hpK2 idx (hpSp1.symm ▸ hidx)).1.trans (hpK1 idx hidx).1,
               (hpK2 idx (hpSp1.symm ▸ hidx)).2.1.trans (hpK1 idx hidx).2.1,
               (hpK2 idx (hpSp1.symm ▸ hidx)).2.2.trans (hpK1 idx hidx).2.2⟩
          have hwmR2WF : ((st2.wm.setArgSp st.wm.argSp).setProjSp st.wm.projSp).WellFormed :=
            WmArea.setProjSp_wf (WmArea.setArgSp_wf hst2.wmWF (by rw [haC2, haC1]; exact hst.wmWF.1))
              (by change st.wm.projSp.toNat ≤ st2.wm.projCap.toNat; rw [hpC2, hpC1]; exact hst.wmWF.2.2.2.2.1)
          have hmissR2 : WmNatLitPost envAt st argBase Head args
              ({ st2 with wm := (st2.wm.setArgSp st.wm.argSp).setProjSp st.wm.projSp }, notFound32) :=
            ⟨hext02, hst2.withWm hwmR2WF, hep2.trans hep1, htl2.trans htl1, htc2.trans htc1,
             Nat.le_trans hmr1 hmr2, haC2.trans haC1, hpC2.trans hpC1, rfl, hpK02,
             by rw [prop_ite_true rfl]; exact ⟨rfl, haK02⟩⟩
          cases r1 with
          | needBeta _ _ _ _ _ | needProjCert _ _ _ _ _ _ | needIotaCert _ _ _ _ _ _ _ _ _ _ _ _ _ _ | fallback =>
            exact hmissR2
          | done w1 =>
            dsimp only
            obtain ⟨haSp2, hpSp2, W1, hW1D, _, hW1Red⟩ := hsr1
            have haSp02 : st2.wm.argSp = st.wm.argSp := haSp2.trans haSp1
            have hpSp02 : st2.wm.projSp = st.wm.projSp := hpSp2.trans hpSp1
            cases hraw1 : wmRawNatLit? st2.arena w1 with
            | none =>
              dsimp only
              exact ⟨hext02, hst2, hep2.trans hep1, htl2.trans htl1, htc2.trans htc1,
                     Nat.le_trans hmr1 hmr2, haC2.trans haC1, hpC2.trans hpC1, hpSp02, hpK02,
                     by rw [prop_ite_true rfl]; exact ⟨haSp02, haK02⟩⟩
            | some n2 =>
              dsimp only
              have hlimOp := declLimit_succ_le_of_visible hvisOp
              have hnr := noteReadLim_spec (lim := st2.arena.env.consts.declLimitAt cid + (1 : UInt32))
                hst2 (by rw [htl2, htl1, hext02.env_eq_get]; exact hlimOp.2)
              generalize hst3Eq : st2.noteReadLim (st2.arena.env.consts.declLimitAt cid + (1 : UInt32)) = st3
              rw [hst3Eq] at hnr
              obtain ⟨ha3, hwm3, _, hep3, htl3, htc3, hmr3, hOpRead, hst3⟩ := hnr
              have hev := wmNatOpEval_sound cid n1 n2 hst3
              rcases hre : wmNatOpEval st3 cid n1 n2 with ⟨st4, res⟩
              rw [hre] at hev
              obtain ⟨hext4, hst4, hwm4, hep4, htl4, htc4, hmr4, hresOk⟩ := hev
              have hext04 : ArenaExt st.arena st4.arena := (hext02.trans (ha3 ▸ ArenaExt.refl _)).trans hext4
              have hsp4 : st4.wm.argSp = st.wm.argSp := (congrArg WmArea.argSp (hwm4.trans hwm3)).trans haSp02
              have haC4 : st4.wm.argCap = st.wm.argCap := (congrArg WmArea.argCap (hwm4.trans hwm3)).trans (haC2.trans haC1)
              have hpC4 : st4.wm.projCap = st.wm.projCap := (congrArg WmArea.projCap (hwm4.trans hwm3)).trans (hpC2.trans hpC1)
              have hpSp4 : st4.wm.projSp = st.wm.projSp := (congrArg WmArea.projSp (hwm4.trans hwm3)).trans hpSp02
              have haK4 : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st4.wm.argAt idx = st.wm.argAt idx := by
                intro idx hidx; rw [hwm4, hwm3]; exact haK02 idx hidx
              have hpK4 : ∀ idx : Nat, idx < st.wm.projSp.toNat →
                  st4.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
                  st4.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
                  st4.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
                intro idx hidx; rw [hwm4, hwm3]; exact hpK02 idx hidx
              refine ite_elim (fun hbad => ?_) (fun hgood => ?_)
              · refine ⟨hext04, hst4, hep4.trans (hep3.trans (hep2.trans hep1)),
                        htl4.trans (htl3.trans (htl2.trans htl1)),
                        htc4.trans (htc3.trans (htc2.trans htc1)),
                        hmr4 ▸ Nat.le_trans (Nat.le_trans hmr1 hmr2) hmr3,
                        haC4, hpC4, hpSp4, hpK4, ?_⟩
                by_cases hnf : res = notFound32
                · rw [prop_ite_true hnf]; exact ⟨hsp4, haK4⟩
                · rw [prop_ite_false hnf]
                  have hsT : isSentinel32 res = true := by
                    rcases (Bool.or_eq_true _ _).mp hbad with h1 | h2
                    · exact absurd ((beqU32_eq_true _ _).mp h1) hnf
                    · exact h2
                  rw [prop_ite_true hsT]
                  intro idx hidx; exact haK4 idx (by have := hargs.1; omega)
              · have ⟨hnfB, hnsB⟩ := Bool.or_eq_false_iff.mp hgood
                have hnf : res ≠ notFound32 := fun h => Bool.noConfusion (((beqU32_eq_true _ _).mpr h).symm.trans hnfB)
                obtain ⟨Out, hOutD, hOpRes, hOpBin⟩ := hresOk hnsB
                have hsub2 : (st4.wm.argSp - (2 : UInt32)).toNat = st.wm.argSp.toNat - 2 := by
                  rw [hsp4, u32_sub_toNat (by have := hargs.1; have := hargs.2.2.1; show 2 ≤ _; omega)]; rfl
                have hwmPopWF : (st4.wm.setArgSp (st4.wm.argSp - (2 : UInt32))).WellFormed :=
                  WmArea.setArgSp_wf hst4.wmWF (by rw [hsub2]; have := hst4.wmWF.1; rw [hsp4] at this; omega)
                have hsplit := argStack_split_top (n := 2)
                  ((hargs.mono hext04).agree (by rw [hsp4]; exact Nat.le_refl _) haK4) hge2
                have hremD : ArgStackDenotes st4.arena (st4.wm.setArgSp (st4.wm.argSp - (2 : UInt32)))
                    argBase (st4.wm.argSp - (2 : UInt32)) (args.drop 2) := by
                  have h0 := hsplit.2.2.2.agree (wm' := st4.wm.setArgSp (st4.wm.argSp - (2 : UInt32)))
                    (by change (st.wm.argSp - (2 : UInt32)).toNat ≤ (st4.wm.argSp - (2 : UInt32)).toNat; rw [hsp4]; exact Nat.le_refl _)
                    (fun _ _ => rfl)
                  rwa [← hsp4] at h0
                refine ⟨hext04, hst4.withWm hwmPopWF,
                        hep4.trans (hep3.trans (hep2.trans hep1)),
                        htl4.trans (htl3.trans (htl2.trans htl1)),
                        htc4.trans (htc3.trans (htc2.trans htc1)),
                        hmr4 ▸ Nat.le_trans (Nat.le_trans hmr1 hmr2) hmr3,
                        haC4, hpC4, hpSp4, hpK4, ?_⟩
                rw [prop_ite_false hnf, prop_ite_false (by rw [hnsB]; decide)]
                refine ⟨2, Out, hge2, hsub2,
                        by change argBase.toNat ≤ (st4.wm.argSp - (2 : UInt32)).toNat; rw [hsub2]; have := hargs.1; have := hargs.2.2.1; omega,
                        fun idx hidx => haK4 idx (by change idx.toNat < (st4.wm.argSp - (2 : UInt32)).toNat at hidx; rw [hsub2] at hidx; omega),
                        hOutD, hremD, fun S => fVarsOrdered_of_not_hasFvar S (natOpResult_noFVar hOpRes),
                        fun lim caps d hlim hcomp hcsLim => ?_⟩
                obtain ⟨K0, hK0R, hK0LE⟩ := hW0Red lim caps d
                  (Nat.le_trans (Nat.le_trans hmr2 hmr3) (hmr4 ▸ hlim)) hcomp hcsLim
                obtain ⟨K1, hK1R, hK1LE⟩ := hW1Red lim caps d
                  (Nat.le_trans hmr3 (hmr4 ▸ hlim)) (htc1 ▸ hcomp) (hext1.env_eq_get ▸ hcsLim)
                have hrawK0 : rawNatLit? K0 = some n1 :=
                  (LevelEquivExpr.rawNatLit?_eq hK0LE).trans (wmRawNatLit?_sound (hext1.env_eq_get ▸ hst.envSim) hW0D hraw0)
                have hrawK1 : rawNatLit? K1 = some n2 :=
                  (LevelEquivExpr.rawNatLit?_eq hK1LE).trans (wmRawNatLit?_sound (hext02.env_eq_get ▸ hst.envSim) hW1D hraw1)
                have hvisLim : st.arena.env.consts.isVisibleAt cid lim = true :=
                  isVisibleAt_of_declLimit_succ_le hvisOp (Nat.le_trans (hext02.env_eq_get ▸ hOpRead) (hmr4 ▸ hlim))
                have hstored := hcsLim.natOp cid hopNe' (capsCompatible_hasNatOp hcomp hcapOp') hvisLim
                rw [ha3, hext02.env_eq_get] at hOpRes hOpBin
                have hOutZeta : zeta Out = Out := zeta_of_noLetE (natOpResult_noLetE hOpRes)
                have hStep : KhmRedLE (envAt lim) d (.app (.app Head args[0]) args[1]) Out := by
                  apply KhmRedLE.of_red
                  rw [hHeadEq, hOutZeta]
                  exact .natOp (hOpBin hnePred) hstored hK0R hrawK0 hK1R hrawK1 hOpRes
                cases args with
                | nil => simp at hge2
                | cons a0 tl => cases tl with
                  | nil => simp at hge2
                  | cons a1 rest => exact hStep.mkAppN_fn rest

private theorem wmIota_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ihRun : ∀ (doDelta allowZeta : Bool) (st : WmState) (cur : ExprId) (argBase projBase rootArgBase : UInt32)
      (Cur : Expr .anon) (args : List (Expr .anon)) (ctx : Expr .anon → Expr .anon),
      WmFullStateInv envAt st → ExprDenotes st.arena cur Cur →
      ArgStackDenotes st.arena st.wm argBase st.wm.argSp args →
      ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx →
      WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
        (wmRunLoop fuel doDelta allowZeta st cur argBase projBase))
    {st : WmState} {recHead : ExprId} {nArgs outerArgBase outerProjBase : UInt32}
    {recCid : ConstId} {us : List Level} {recArgs : List (Expr .anon)}
    (hst : WmFullStateInv envAt st)
    (hct : isConstTag (st.arena.exprTag recHead) = true)
    (hrcid : st.arena.exprArg0 recHead = recCid)
    (hhead : ExprDenotes st.arena recHead (.const (st.arena.env.keyOfCid recCid) us))
    (hargs : ArgStackDenotes st.arena st.wm outerArgBase st.wm.argSp recArgs)
    (hnArgs : nArgs = st.wm.argSp - outerArgBase) :
    WmIotaPost envAt st recCid us recArgs outerArgBase outerProjBase
      (wmIota (fuel + 1) st recHead nArgs outerArgBase outerProjBase) := by
  subst hrcid
  have hstuck : WmIotaPost envAt st (st.arena.exprArg0 recHead) us recArgs outerArgBase outerProjBase (st, .done nullHandle) :=
    ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl,
     fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl,
     by dsimp only; rw [prop_ite_true rfl]; exact ⟨rfl, fun _ _ => rfl⟩⟩
  rw [wmIota_succ]
  refine ite_not_elim (fun _ => hstuck) (fun hvisR => ?_)
  refine ite_elim (fun _ => hstuck) (fun hkindB => ?_)
  have hkindR : cmetaKind (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead)) = ckindRec := by
    cases hb : (cmetaKind (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead)) == ckindRec) with
    | true => exact (beqU32_eq_true _ _).mp hb
    | false =>
      have : (cmetaKind (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead)) != ckindRec) = true := by
        show (!beqU32 _ _) = true; exact congrArg (!·) hb
      rw [this] at hkindB; exact Bool.noConfusion hkindB
  refine ite_elim (fun _ => hstuck) (fun hchk => ?_)
  have ⟨hltA, hlvB⟩ := Bool.or_eq_false_iff.mp hchk
  have hneedNat : (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)) + (1 : UInt32)).toNat =
      (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead))).toNat + 1 := by
    have := hi16_lt (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead))
    rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hneedLe : (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead))).toNat + 1 ≤ recArgs.length := by
    have hnNat : nArgs.toNat = recArgs.length := by rw [hnArgs, u32_sub_toNat hargs.1, hargs.2.2.1]
    by_cases h0 : (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead))).toNat + 1 ≤ recArgs.length
    · exact h0
    · exfalso
      have : u32Lt nArgs (hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead)) + (1 : UInt32)) = true :=
        (u32Lt_eq_true _ _).mpr (by rw [hneedNat, hnNat]; omega)
      rw [this] at hltA; exact Bool.noConfusion hltA
  obtain ⟨us', hEqU, husLen, _⟩ := hhead.const_inv hct
  have husEq : us = us' := by injection hEqU
  subst husEq
  have hlvEq : us.length = (cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead))).toNat := by
    rw [husLen]
    cases hb : Nat.beq (st.arena.exprConstLvlCount recHead)
        (cmetaNumLvls (st.arena.env.consts.meta0At (st.arena.exprArg0 recHead))).toNat with
    | true => exact Nat.eq_of_beq_eq_true hb
    | false => rw [hb] at hlvB; exact Bool.noConfusion hlvB
  have hlimR := declLimit_succ_le_of_visible hvisR
  have hnr := noteReadLim_spec hst hlimR.2
  generalize hst0Eq : st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 recHead) + (1 : UInt32)) = st0
  rw [hst0Eq] at hnr
  obtain ⟨ha0, hwm0, _, hep0, htl0, htc0, hmr0, hRRead, hst0⟩ := hnr
  let majorIdx := hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 recHead))
  have hmajD : ExprDenotes st0.arena (st0.wm.argAt (st0.wm.argSp - (1 : UInt32) - majorIdx)) recArgs[majorIdx.toNat] := by
    rw [ha0, hwm0]
    have h0 := hargs.2.2.2 majorIdx.toNat (by dsimp only [majorIdx]; omega)
    have hmu : UInt32.ofNat majorIdx.toNat = majorIdx := u32_eq_of_toNat_eq (u32_ofNat_toNat (UInt32.toNat_lt majorIdx))
    rwa [hmu] at h0
  have hrun := ihRun true false st0 (st0.wm.argAt (st0.wm.argSp - (1 : UInt32) - majorIdx))
    st0.wm.argSp st0.wm.projSp st0.wm.argSp recArgs[majorIdx.toNat] [] id hst0 hmajD
    (ArgStackDenotes.nil (Nat.le_refl _)) (ProjStackDenotes.nil (Nat.le_refl _) (Nat.le_refl _))
  dsimp only
  rcases hrm : wmRunLoop fuel true false st0
      (st0.wm.argAt (st0.wm.argSp - (1 : UInt32) - majorIdx)) st0.wm.argSp st0.wm.projSp with ⟨st1, rMaj⟩
  rw [hrm] at hrun
  obtain ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, haK1, hpK1, hsrM⟩ := hrun
  have hext01 : ArenaExt st.arena st1.arena := ha0 ▸ hext1
  have hwmR1WF : ((st1.wm.setArgSp st0.wm.argSp).setProjSp st0.wm.projSp).WellFormed :=
    WmArea.setProjSp_wf (WmArea.setArgSp_wf hst1.wmWF (by rw [haC1, hwm0]; exact hst.wmWF.1))
      (by change st0.wm.projSp.toNat ≤ st1.wm.projCap.toNat; rw [hpC1, hwm0]; exact hst.wmWF.2.2.2.2.1)
  have hfallR : WmIotaPost envAt st (st.arena.exprArg0 recHead) us recArgs outerArgBase outerProjBase
      ({ st1 with wm := (st1.wm.setArgSp st0.wm.argSp).setProjSp st0.wm.projSp }, .fallback) :=
    ⟨hext01, hst1.withWm hwmR1WF, hep1.trans hep0, htl1.trans htl0, htc1.trans htc0,
     Nat.le_trans hmr0 hmr1, haC1.trans (congrArg WmArea.argCap hwm0),
     hpC1.trans (congrArg WmArea.projCap hwm0),
     fun idx hidx => (haK1 idx (by rw [hwm0]; have := hargs.1; omega)).trans (by rw [hwm0]),
     fun idx hidx => by rw [hwm0] at hpK1; exact hpK1 idx hidx,
     by change st0.wm.projSp = _; rw [hwm0],
     by change st0.wm.argSp = _; rw [hwm0]⟩
  cases rMaj with
  | needBeta _ _ _ _ _ | needProjCert _ _ _ _ _ _ | needIotaCert _ _ _ _ _ _ _ _ _ _ _ _ _ _ | fallback =>
    exact hfallR
  | done majW =>
    obtain ⟨haSp1, hpSp1, MajW, hMajWD, hMajWOrd, hMajWRed⟩ := hsrM
    have hrecHeadD1 : ExprDenotes st1.arena recHead (.const (st.arena.env.keyOfCid (st.arena.exprArg0 recHead)) us) :=
      hhead.mono hext01
    exact wmIotaAfterMajor_sound rfl (by rw [hwm0]) rfl rfl rfl rfl
      hst hst1 hext01 (hep1.trans hep0) (htl1.trans htl0) (htc1.trans htc0)
      (Nat.le_trans hmr0 hmr1) (haSp1.trans (congrArg WmArea.argSp hwm0))
      (haC1.trans (congrArg WmArea.argCap hwm0)) (hpC1.trans (congrArg WmArea.projCap hwm0))
      (hpSp1.trans (congrArg WmArea.projSp hwm0))
      (fun idx hidx => (haK1 idx (by rw [hwm0]; exact hidx)).trans (by rw [hwm0]))
      (fun idx hidx => by rw [hwm0] at hpK1; exact hpK1 idx hidx)
      hvisR hkindR (Nat.le_trans hRRead hmr1)
      hrecHeadD1 hlvEq (fun j hj => hrecHeadD1.const_lvl_denotes j hj)
      ((hargs.mono hext01).agree (by rw [haSp1, hwm0]; exact Nat.le_refl _)
        (fun idx hidx => (haK1 idx (by rw [hwm0]; exact hidx)).trans (by rw [hwm0])))
      hneedLe hMajWD hMajWOrd
      (fun lim caps d hlim hcomp hcsLim =>
        hMajWRed lim caps d hlim (htc0 ▸ hcomp) (ha0 ▸ hcsLim))

private theorem wmFinishStuck_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ihRun : ∀ (doDelta allowZeta : Bool) (st : WmState) (cur : ExprId) (argBase projBase rootArgBase : UInt32)
      (Cur : Expr .anon) (args : List (Expr .anon)) (ctx : Expr .anon → Expr .anon),
      WmFullStateInv envAt st → ExprDenotes st.arena cur Cur →
      ArgStackDenotes st.arena st.wm argBase st.wm.argSp args →
      ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx →
      WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
        (wmRunLoop fuel doDelta allowZeta st cur argBase projBase))
    (ihFin : ∀ (allowZeta : Bool) (st : WmState) (cur : ExprId) (argBase projBase rootArgBase : UInt32)
      (Cur : Expr .anon) (args : List (Expr .anon)) (ctx : Expr .anon → Expr .anon),
      WmFullStateInv envAt st → ExprDenotes st.arena cur Cur →
      ArgStackDenotes st.arena st.wm argBase st.wm.argSp args →
      ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx →
      WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
        (wmFinishStuck fuel allowZeta st cur argBase projBase))
    {allowZeta : Bool} {st : WmState} {cur : ExprId} {argBase projBase rootArgBase : UInt32}
    {Cur : Expr .anon} {args : List (Expr .anon)} {ctx : Expr .anon → Expr .anon}
    (hst : WmFullStateInv envAt st) (hcur : ExprDenotes st.arena cur Cur)
    (hargs : ArgStackDenotes st.arena st.wm argBase st.wm.argSp args)
    (hproj : ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx) :
    WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
      (wmFinishStuck (fuel + 1) allowZeta st cur argBase projBase) := by
  have ⟨hpLo, hpHi, hrLo, _⟩ := hproj.bounds
  rw [wmFinishStuck_succ]
  have hreb := rebuildArgsLoop_spec argBase st.curEpoch 1024 st.arena st.wm cur
    hst.arenaInv hst.wmWF hcur hargs
  rcases hrr : rebuildArgsLoop argBase st.curEpoch 1024 st.arena st.wm cur with ⟨a1, wm1, rebuilt⟩
  rw [hrr] at hreb; dsimp only at hreb
  obtain ⟨hext1, hi1, hwm1, haS1, haSp1, haC1, _, _, _, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, hrebOk⟩ := hreb
  have haK1 : ∀ idx : UInt32, idx.toNat < rootArgBase.toNat → wm1.argAt idx = st.wm.argAt idx := by
    intro idx _; unfold WmArea.argAt; rw [haS1]
  have hpK1 : ∀ idx : Nat, idx < projBase.toNat →
      wm1.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
      wm1.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
      wm1.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
    intro idx _; rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩
  refine ite_elim (fun _ => ?_) (fun hnsReb => ?_)
  · have hwmRWF : ((wm1.setArgSp argBase).setProjSp projBase).WellFormed :=
      WmArea.setProjSp_wf (WmArea.setArgSp_wf hwm1 (by rw [← haSp1]; exact hwm1.1))
        (by change projBase.toNat ≤ wm1.projCap.toNat; rw [hpC1]; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
    exact ⟨hext1, hst.withArenaWm hext1 hi1 hwmRWF, rfl, rfl, rfl, Nat.le_refl _,
           haC1, hpC1, haK1, hpK1, trivial⟩
  · have hRebD := hrebOk hnsReb
    refine ite_elim (fun hltP => ?_) (fun hgeP => ?_)
    · have hltNat : projBase.toNat < st.wm.projSp.toNat := by
        rw [← hpSp1]; exact (u32Lt_eq_true _ _).mp hltP
      have hpop := hproj.pop_top hltNat
      dsimp only at hpop
      obtain ⟨outerArgs, outerCtx, hpLo', hpHi', hrLo', hoABle, hOuterArgs, hOuterProj, hctxEq⟩ := hpop
      let topP := wm1.projSp - (1 : UInt32)
      have htopPEq : topP = st.wm.projSp - (1 : UInt32) := by dsimp only [topP]; rw [hpSp1]
      have hwmPopWF : (wm1.setProjSp topP).WellFormed :=
        WmArea.setProjSp_wf hwm1 (by rw [htopPEq, hpC1]; exact Nat.le_trans (Nat.le_of_lt hpHi') hst.wmWF.2.2.2.2.1)
      let stPre : WmState := { st with arena := a1, wm := wm1.setProjSp topP }
      have hstPre : WmFullStateInv envAt stPre := hst.withArenaWm hext1 hi1 hwmPopWF
      let pStruct := (wm1.projStruct.getD topP.toNat (0 : UInt32)) ||| (0 : UInt32)
      let pFieldRaw := (wm1.projField.getD topP.toNat (0 : UInt32)) ||| (0 : UInt32)
      let pField := pFieldRaw &&& (0x7FFFFFFF : UInt32)
      let outerArgBase := (wm1.projArgMark.getD topP.toNat (0 : UInt32)) ||| (0 : UInt32)
      have hpSEq : pStruct = (st.wm.projStruct.getD (st.wm.projSp - (1 : UInt32)).toNat 0) ||| 0 := by
        dsimp only [pStruct]; rw [hpSt1, htopPEq]
      have hpFEq : pField = ((st.wm.projField.getD (st.wm.projSp - (1 : UInt32)).toNat 0) ||| 0) &&& (0x7FFFFFFF : UInt32) := by
        dsimp only [pField, pFieldRaw]; rw [hpFd1, htopPEq]
      have hoABEq : outerArgBase = (st.wm.projArgMark.getD (st.wm.projSp - (1 : UInt32)).toNat 0) ||| 0 := by
        dsimp only [outerArgBase]; rw [hpMk1, htopPEq]
      have hprojCall := wmProj_sound (structCid := pStruct) (fieldIdx := pField)
        (outerArgBase := outerArgBase) (outerProjBase := projBase) hstPre hRebD
      rcases hrp : wmProj stPre pStruct pField rebuilt outerArgBase projBase with ⟨stP, pRes⟩
      rw [hrp] at hprojCall
      obtain ⟨hextP, hstP, hepP, htlP, htcP, hmrP, haLeP, haCP, haKP, hpStP, hpFdP, hpMkP, hpSpP, hpCP, hsrP⟩ := hprojCall
      have hext0P : ArenaExt st.arena stP.arena := hext1.trans hextP
      have haKP0 : ∀ idx : UInt32, idx.toNat < argBase.toNat → stP.wm.argAt idx = st.wm.argAt idx := by
        intro idx hidx
        have h1 := haKP idx (by change idx.toNat < wm1.argSp.toNat; rw [haSp1]; exact hidx)
        exact h1.trans (by unfold WmArea.argAt; dsimp only [stPre, WmArea.setProjSp]; rw [haS1])
      have hpKP0 : ∀ idx : Nat, idx < (st.wm.projSp - (1 : UInt32)).toNat →
          stP.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
          stP.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
          stP.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
        intro idx _; rw [hpStP, hpFdP, hpMkP]; dsimp only [stPre, WmArea.setProjSp]
        rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩
      have hOuterArgsP : ArgStackDenotes stP.arena stP.wm outerArgBase argBase outerArgs := by
        rw [hoABEq]
        exact (hOuterArgs.mono hext0P).agree (by rw [← haSp1]; exact haLeP) haKP0
      have hOuterProjP : ProjStackDenotes stP.arena stP.wm projBase rootArgBase stP.wm.projSp outerArgBase outerCtx := by
        have h0 := (hOuterProj.mono hext0P).agree (by rw [hpSpP]; change (st.wm.projSp - (1 : UInt32)).toNat ≤ topP.toNat; rw [htopPEq]; exact Nat.le_refl _)
          (Nat.le_trans hoABle (by rw [← haSp1]; exact haLeP))
          (fun idx hidx => haKP0 idx (by omega)) hpKP0
        rw [hpSpP, hoABEq]; change ProjStackDenotes stP.arena stP.wm projBase rootArgBase topP _ outerCtx
        rwa [htopPEq]
      have hctxReb : ctx (Expr.mkAppN Cur args) =
          outerCtx (Expr.mkAppN (.proj (st.arena.env.keyOfCid pStruct) pField.toNat (Expr.mkAppN Cur args)) outerArgs) := by
        rw [hpSEq, hpFEq]; exact hctxEq (Expr.mkAppN Cur args)
      cases pRes with
      | needBeta _ _ _ _ _ | needIotaCert _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hsrP
      | fallback =>
        exact ⟨hext0P, hstP, hepP, htlP, htcP, hmrP,
               haCP.trans haC1, hpCP.trans hpC1,
               fun idx hidx => haKP0 idx (by omega),
               fun idx hidx => hpKP0 idx (by omega), trivial⟩
      | needProjCert ctorTy cBase cCount fVal oAB oPB =>
        obtain ⟨hcB, hoAB, hoPB, hspC, CtorTy, FVal, cArgs, hCtorD, hFValD, hcArgsD, hfvP, hprojRule⟩ := hsrP
        have hcBEq : cBase = argBase := hcB.trans haSp1
        refine ⟨hext0P, hstP, hepP, htlP, htcP, hmrP,
                haCP.trans haC1, hpCP.trans hpC1,
                fun idx hidx => haKP0 idx (by omega),
                fun idx hidx => hpKP0 idx (by omega),
                hoPB, by rw [hoAB, hoABEq]; exact hrLo', by rw [hoAB, hoABEq, hcBEq]; exact hoABle,
                by rw [hcB]; exact hspC,
                by rw [hpSpP]; change projBase.toNat ≤ topP.toNat; rw [htopPEq]; exact hpLo',
                CtorTy, FVal, cArgs, outerArgs, outerCtx, hCtorD, hFValD, hcArgsD,
                by rw [hoAB, hcBEq]; exact hOuterArgsP,
                by rw [hoAB]; exact hOuterProjP,
                fun S hTO => ?_,
                fun lim caps d hlim _ _ hCert => ?_⟩
        · rw [hctxReb] at hTO
          have ⟨hIn, hWrap⟩ := hOuterProjP.fVarsOrdered_iff_raw _ hTO
          rw [fVarsOrdered_mkAppN_iff_mr] at hIn
          have ⟨hCtorO, hcArgsO, hFValO⟩ := hfvP S hIn.1
          exact ⟨hCtorO, hcArgsO, hWrap _ ((fVarsOrdered_mkAppN_iff_mr _ _).mpr ⟨hFValO, hIn.2⟩)⟩
        · rw [hctxReb, ← hext1.env_eq_get]
          exact hOuterProjP.congr_redLE ((hprojRule lim d hlim hCert).mkAppN_fn outerArgs)
      | done fVal =>
        obtain ⟨haSpP, hokF⟩ := hsrP
        have haSpPEq : stP.wm.argSp = argBase := haSpP.trans haSp1
        refine ite_elim (fun hne0 => ?_) (fun heq0 => ?_)
        · obtain ⟨FVal, hFValD, hFValOrd, hFValRed⟩ := hokF ((bneU32_eq_true _ _).mp hne0)
          have hcall := ihRun ((pFieldRaw &&& (0x80000000 : UInt32)) != (0 : UInt32)) allowZeta
            stP fVal outerArgBase projBase rootArgBase FVal outerArgs outerCtx hstP hFValD
            (by rw [haSpPEq]; exact hOuterArgsP) hOuterProjP
          exact WmStepPost.prepend_step hst hext0P hepP htlP htcP hmrP
            (haCP.trans haC1) (hpCP.trans hpC1)
            (fun idx hidx => haKP0 idx (by omega))
            (fun idx hidx => hpKP0 idx (by omega))
            (fun S hTO => by
              rw [hctxReb] at hTO
              have ⟨hIn, hWrap⟩ := hOuterProjP.fVarsOrdered_iff_raw _ hTO
              rw [fVarsOrdered_mkAppN_iff_mr] at hIn
              exact hWrap _ ((fVarsOrdered_mkAppN_iff_mr _ _).mpr ⟨hFValOrd S hIn.1, hIn.2⟩))
            (fun lim caps d hlim _ _ => by
              rw [hctxReb, ← hext1.env_eq_get]
              exact hOuterProjP.congr_redLE ((hFValRed lim d hlim).mkAppN_fn outerArgs))
            hcall
        · have hmp := mkProj_spec stP.arena pStruct pField rebuilt stP.curEpoch hstP.arenaInv (hRebD.mono hextP)
          rcases hrm : stP.arena.mkProj pStruct pField rebuilt stP.curEpoch with ⟨a2, stuckProj⟩
          rw [hrm] at hmp; dsimp only at hmp
          obtain ⟨hext2, hi2, hokMP⟩ := hmp
          have hext02 : ArenaExt st.arena a2 := hext0P.trans hext2
          refine ite_elim (fun _ => ?_) (fun hnsMP => ?_)
          · have hwmR2WF : ((stP.wm.setArgSp outerArgBase).setProjSp projBase).WellFormed :=
              WmArea.setProjSp_wf (WmArea.setArgSp_wf hstP.wmWF
                (by rw [hoABEq]; exact Nat.le_trans hoABle (by rw [← haSpPEq]; exact hstP.wmWF.1)))
                (by change projBase.toNat ≤ stP.wm.projCap.toNat; rw [hpCP]; change projBase.toNat ≤ wm1.projCap.toNat; rw [hpC1]; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
            exact ⟨hext02, hstP.withArenaWm hext2 hi2 hwmR2WF, hepP, htlP, htcP, hmrP,
                   haCP.trans haC1, hpCP.trans hpC1,
                   fun idx hidx => haKP0 idx (by omega),
                   fun idx hidx => hpKP0 idx (by omega), trivial⟩
          · have hStuckD : ExprDenotes a2 stuckProj (.proj (st.arena.env.keyOfCid pStruct) pField.toNat (Expr.mkAppN Cur args)) := by
              rw [← hext0P.env_eq_get]; exact hokMP hnsMP
            have hcall := ihFin allowZeta { stP with arena := a2 } stuckProj outerArgBase projBase rootArgBase
              (.proj (st.arena.env.keyOfCid pStruct) pField.toNat (Expr.mkAppN Cur args)) outerArgs outerCtx
              (hstP.withArena hext2 hi2) hStuckD
              (by rw [haSpPEq]; exact hOuterArgsP.mono hext2) (hOuterProjP.mono hext2)
            rw [hctxReb]
            exact WmStepPost.prepend_step (st1 := { stP with arena := a2 }) hst hext02 hepP htlP htcP hmrP
              (haCP.trans haC1) (hpCP.trans hpC1)
              (fun idx hidx => haKP0 idx (by omega))
              (fun idx hidx => hpKP0 idx (by omega))
              (fun _ h => h)
              (fun _ _ _ _ _ _ => KhmRedLE.refl _) hcall
    · have hpEq : st.wm.projSp = projBase := by
        apply u32_eq_of_toNat_eq
        by_cases h0 : projBase.toNat < st.wm.projSp.toNat
        · exfalso; rw [← hpSp1] at h0; rw [(u32Lt_eq_true _ _).mpr h0] at hgeP; exact Bool.noConfusion hgeP
        · omega
      generalize hpsp : st.wm.projSp = psp at hproj hpEq
      cases hproj with
      | nil _ _ =>
        exact ⟨hext1, hst.withArenaWm hext1 hi1 hwm1, rfl, rfl, rfl, Nat.le_refl _,
               haC1, hpC1, haK1, hpK1, haSp1, hpSp1.trans (hpsp.trans hpEq),
               Expr.mkAppN Cur args, hRebD, fun _ h => h, fun _ _ _ _ _ _ => KhmRedLE.refl _⟩
      | @cons topP0 _ _ _ _ h1 h2 _ _ _ _ _ _ =>
        exfalso
        have hlt32 := UInt32.toNat_lt st.wm.projSp
        have hadd : (topP0 + (1 : UInt32)).toNat = topP0.toNat + 1 := by
          rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        have := congrArg UInt32.toNat hpEq
        omega

private theorem wmRunLoop_step {envAt : UInt32 → Env .anon} {fuel : Nat}
    (ih : WmMutualIH envAt fuel)
    {doDelta allowZeta : Bool} {st : WmState} {cur : ExprId} {argBase projBase rootArgBase : UInt32}
    {Cur : Expr .anon} {args : List (Expr .anon)} {ctx : Expr .anon → Expr .anon}
    (hst : WmFullStateInv envAt st) (hcur : ExprDenotes st.arena cur Cur)
    (hargs : ArgStackDenotes st.arena st.wm argBase st.wm.argSp args)
    (hproj : ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx) :
    WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
      (wmRunLoop (fuel + 1) doDelta allowZeta st cur argBase projBase) := by
  obtain ⟨ihNat, ihIota, ihFin, ihRun⟩ := ih
  have ⟨hpLo, hpHi, hrLo, hrHi⟩ := hproj.bounds
  have hwmResetSelf : ((st.wm.setArgSp argBase).setProjSp projBase).WellFormed :=
    WmArea.setProjSp_wf (WmArea.setArgSp_wf hst.wmWF (Nat.le_trans hargs.1 hst.wmWF.1))
      (by change projBase.toNat ≤ st.wm.projCap.toNat; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
  have hfallSelf : WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
      ({ st with wm := (st.wm.setArgSp argBase).setProjSp projBase }, .fallback) :=
    ⟨ArenaExt.refl _, hst.withWm hwmResetSelf, rfl, rfl, rfl, Nat.le_refl _,
     rfl, rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, trivial⟩
  rw [wmRunLoop_succ]
  refine ite_not_elim (fun _ => hfallSelf) (fun _ => ?_)
  -- 1. `etagApp`
  refine ite_elim (fun htApp => ?_) (fun _ => ?_)
  · have htEq := (beqU32_eq_true _ _).mp htApp
    cases hcur with
    | @app _ f x F X _ _ ha0 ha1 hf hx =>
      rw [ha0, ha1]
      have hp := WmArea.pushArg_spec hst.wmWF x
      rcases hrp : st.wm.pushArg x with ⟨wm1, ok⟩
      rw [hrp] at hp; dsimp only at hp
      obtain ⟨hwm1, haC1, _, _, _, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, hfail1, hok1⟩ := hp
      refine ite_not_elim (fun hokF => ?_) (fun hokT => ?_)
      · rw [hfail1 hokF]; exact hfallSelf
      · obtain ⟨haSp1, htop1, hkeep1⟩ := hok1 hokT
        have hargs1 : ArgStackDenotes st.arena wm1 argBase wm1.argSp (X :: args) := by
          refine ⟨by have := hargs.1; omega, Nat.le_refl _,
                  by simp [hargs.2.2.1]; have := hargs.1; omega, fun k hk => ?_⟩
          cases k with
          | zero =>
            have hidx : wm1.argSp - (1 : UInt32) - UInt32.ofNat 0 = st.wm.argSp := by
              apply u32_eq_of_toNat_eq
              have h1n : (1 : UInt32).toNat = 1 := rfl
              have h0n : (UInt32.ofNat 0).toNat = 0 := rfl
              rw [u32_sub_toNat (by rw [h0n]; exact Nat.zero_le _),
                  u32_sub_toNat (by rw [h1n]; omega), h1n, h0n]; omega
            rw [hidx, htop1]; exact hx
          | succ k' =>
            have hk' : k' < args.length := by simp at hk; omega
            have h1n : (1 : UInt32).toNat = 1 := rfl
            have hidx : wm1.argSp - (1 : UInt32) - UInt32.ofNat (k' + 1) =
                st.wm.argSp - (1 : UInt32) - UInt32.ofNat k' := by
              apply u32_eq_of_toNat_eq
              have hlt32 := UInt32.toNat_lt wm1.argSp
              have hlen := hargs.2.2.1; have hlo := hargs.1
              have hs1 : (wm1.argSp - (1 : UInt32)).toNat = st.wm.argSp.toNat := by
                rw [u32_sub_toNat (by rw [h1n]; omega), h1n]; omega
              have hs2 : (st.wm.argSp - (1 : UInt32)).toNat = st.wm.argSp.toNat - 1 :=
                u32_sub_toNat (by rw [h1n]; omega)
              rw [u32_sub_toNat (by rw [hs1, u32_ofNat_toNat (by omega)]; omega),
                  hs1, u32_ofNat_toNat (by omega),
                  u32_sub_toNat (by rw [hs2, u32_ofNat_toNat (by omega)]; omega),
                  hs2, u32_ofNat_toNat (by omega)]
              omega
            have hltSp : (st.wm.argSp - (1 : UInt32) - UInt32.ofNat k').toNat < st.wm.argSp.toNat := by
              have hlt32 := UInt32.toNat_lt st.wm.argSp
              have hlen := hargs.2.2.1; have hlo := hargs.1
              have hs2 : (st.wm.argSp - (1 : UInt32)).toNat = st.wm.argSp.toNat - 1 :=
                u32_sub_toNat (by rw [h1n]; omega)
              rw [u32_sub_toNat (by rw [hs2, u32_ofNat_toNat (by omega)]; omega),
                  hs2, u32_ofNat_toNat (by omega)]
              omega
            rw [hidx, hkeep1 _ hltSp]; exact hargs.2.2.2 k' hk'
        have hproj1 : ProjStackDenotes st.arena wm1 projBase rootArgBase wm1.projSp argBase ctx := by
          have h0 := hproj.agree (by rw [hpSp1]; exact Nat.le_refl _)
            (by have := hargs.1; omega)
            (fun idx hidx => hkeep1 idx (by have := hargs.1; omega))
            (fun idx _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩)
          rwa [← hpSp1] at h0
        have hcall := ihRun doDelta allowZeta { st with wm := wm1 } f argBase projBase rootArgBase
          F (X :: args) ctx (hst.withWm hwm1) hf hargs1 hproj1
        exact WmStepPost.prepend_step (st1 := { st with wm := wm1 }) hst (ArenaExt.refl _) rfl rfl rfl (Nat.le_refl _)
          haC1 hpC1 (fun idx hidx => hkeep1 idx (by omega))
          (fun idx _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩)
          (fun _ h => h)
          (fun _ _ _ _ _ _ => KhmRedLE.refl _) hcall
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htEq] at ht; exact absurd ht (by decide)
  -- 2. `etagProj`
  refine ite_elim (fun htProj => ?_) (fun _ => ?_)
  · have htEq := (beqU32_eq_true _ _).mp htProj
    cases hcur with
    | @proj _ scid ex fidx sub Sub _ _ ha0 ha1 _ hx0 hx1 hsub =>
      rw [ha0, ha1, hx0, hx1]
      refine ite_not_elim (fun _ => hfallSelf) (fun hfLt => ?_)
      have hfLtNat : fidx.toNat < 2 ^ 31 := (u32Lt_eq_true _ _).mp hfLt
      let fieldEncoded := fidx ||| (if doDelta then (0x80000000 : UInt32) else (0 : UInt32))
      have hp := WmArea.pushProj_spec hst.wmWF scid fieldEncoded argBase
      rcases hrp : st.wm.pushProj scid fieldEncoded argBase with ⟨wm1, ok⟩
      rw [hrp] at hp; dsimp only at hp
      obtain ⟨hwm1, haS1, haSp1, haC1, _, _, _, hpC1, _, _, _, hfail1, hok1⟩ := hp
      refine ite_not_elim (fun hokF => ?_) (fun hokT => ?_)
      · rw [hfail1 hokF]; exact hfallSelf
      · obtain ⟨hpSp1, htopS, htopF, htopM, hkeepP⟩ := hok1 hokT
        have htopPEq : wm1.projSp = st.wm.projSp + (1 : UInt32) := by
          apply u32_eq_of_toNat_eq
          have hlt32 := UInt32.toNat_lt wm1.projSp
          rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]; exact hpSp1
        have hproj0 : ProjStackDenotes st.arena wm1 projBase rootArgBase st.wm.projSp argBase ctx :=
          hproj.agree (by omega) (by rw [haSp1]; exact hargs.1)
            (fun idx _ => by unfold WmArea.argAt; rw [haS1]) hkeepP
        have hargs1 : ArgStackDenotes st.arena wm1 argBase wm1.argSp args := by
          have h0 := hargs.agree (by rw [haSp1]; exact Nat.le_refl _) (fun idx _ => by unfold WmArea.argAt; rw [haS1])
          rwa [← haSp1] at h0
        have hproj1 := ProjStackDenotes.cons hpLo (by omega) hrLo (by rw [haSp1]; exact hargs.1)
          (Nat.le_refl _) hargs1 htopM hproj0
        have hfieldDecode : (((wm1.projField.getD st.wm.projSp.toNat 0) ||| 0) &&& (0x7FFFFFFF : UInt32)) = fidx := by
          rw [htopF]; exact u32_or_msb_and_low31 fidx doDelta hfLtNat
        have hproj1' : ProjStackDenotes st.arena wm1 projBase rootArgBase wm1.projSp wm1.argSp
            (fun inner => ctx (Expr.mkAppN (.proj (st.arena.env.keyOfCid scid) fidx.toNat inner) args)) := by
          rw [htopPEq]
          simpa only [htopS, hfieldDecode] using hproj1
        have hcall := ihRun true allowZeta { st with wm := wm1 } sub wm1.argSp projBase rootArgBase
          Sub [] _ (hst.withWm hwm1) hsub (ArgStackDenotes.nil (Nat.le_refl _)) hproj1'
        exact WmStepPost.prepend_step (st1 := { st with wm := wm1 }) hst (ArenaExt.refl _) rfl rfl rfl (Nat.le_refl _)
          haC1 hpC1 (fun idx _ => by unfold WmArea.argAt; rw [haS1])
          (fun idx hidx => hkeepP idx (by omega))
          (fun _ h => h)
          (fun _ _ _ _ _ _ => KhmRedLE.refl _) hcall
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | natImm _ ht _ _ | natBig _ ht _ _ | strLit _ ht _ _ _ | letE _ ht _ _ _ _ _ _ _ _ =>
      rw [htEq] at ht; exact absurd ht (by decide)
  -- 3. `etagLetE`
  refine ite_elim (fun htLet => ?_) (fun _ => ?_)
  · have htEq := (beqU32_eq_true _ _).mp htLet
    cases hcur with
    | @letE _ ty ex val body Ty V B _ ht _ _ _ _ _ _ _ _ =>
      have hletOrig : ExprDenotes st.arena cur (.letE Ty V B { nonDep := false }) :=
        .letE ‹_› ht ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      have hz := wmZeta_sound (allowZeta := allowZeta) (instFuel := 1024) hst hletOrig (by decide)
      rcases hrz : wmZeta st cur allowZeta 1024 with ⟨st1, rZ⟩
      rw [hrz] at hz; dsimp only
      obtain ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haS1, haSp1, haC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hsrZ⟩ := hz
      have hwmR1WF : ((st1.wm.setArgSp argBase).setProjSp projBase).WellFormed :=
        WmArea.setProjSp_wf (WmArea.setArgSp_wf hst1.wmWF (by rw [haC1]; exact Nat.le_trans hargs.1 hst.wmWF.1))
          (by change projBase.toNat ≤ st1.wm.projCap.toNat; rw [hpC1]; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
      have hfallZ : WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN (.letE Ty V B { nonDep := false }) args))
          ({ st1 with wm := (st1.wm.setArgSp argBase).setProjSp projBase }, .fallback) :=
        ⟨hext1, hst1.withWm hwmR1WF, hep1, htl1, htc1, hmr1 ▸ Nat.le_refl _,
         haC1, hpC1, fun idx _ => by dsimp only [WmArea.argAt, WmArea.setArgSp, WmArea.setProjSp]; rw [haS1],
         fun idx _ => by dsimp only [WmArea.setArgSp, WmArea.setProjSp]; rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩, trivial⟩
      cases rZ with
      | needBeta _ _ _ _ _ | needProjCert _ _ _ _ _ _ | needIotaCert _ _ _ _ _ _ _ _ _ _ _ _ _ _ | fallback =>
        exact hfallZ
      | done red =>
        obtain ⟨hredD, hredR⟩ := hsrZ
        have hargs1 : ArgStackDenotes st1.arena st1.wm argBase st1.wm.argSp args := by
          have h0 := (hargs.mono hext1).agree (by rw [haSp1]; exact Nat.le_refl _) (fun idx _ => by unfold WmArea.argAt; rw [haS1])
          rwa [← haSp1] at h0
        have hproj1 : ProjStackDenotes st1.arena st1.wm projBase rootArgBase st1.wm.projSp argBase ctx := by
          have h0 := (hproj.mono hext1).agree (by rw [hpSp1]; exact Nat.le_refl _)
            (by rw [haSp1]; exact hargs.1) (fun idx _ => by unfold WmArea.argAt; rw [haS1])
            (fun idx _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩)
          rwa [← hpSp1] at h0
        have hcall := ihRun doDelta allowZeta st1 red argBase projBase rootArgBase
          (B.instantiate1 V 0) args ctx hst1 hredD hargs1 hproj1
        exact WmStepPost.prepend_step hst hext1 hep1 htl1 htc1 (hmr1 ▸ Nat.le_refl _)
          haC1 hpC1 (fun idx _ => by unfold WmArea.argAt; rw [haS1])
          (fun idx _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩)
          (fun S hTO => by
            have ⟨hIn, hWrap⟩ := hproj.fVarsOrdered_iff_raw _ hTO
            rw [fVarsOrdered_mkAppN_iff_mr] at hIn
            exact hWrap _ ((fVarsOrdered_mkAppN_iff_mr _ _).mpr ⟨fVarsOrdered_instantiate1 hIn.1.2.1 0 hIn.1.2.2, hIn.2⟩))
          (fun lim _ d _ _ _ => hproj.congr_redLE ((hredR lim d).mkAppN_fn args)) hcall
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
    | natImm _ ht _ _ | natBig _ ht _ _ | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htEq] at ht; exact absurd ht (by decide)
  -- 4. `etagLam && u32Lt argBase st.wm.argSp`
  refine ite_elim (fun hlamCond => ?_) (fun _ => ?_)
  · have ⟨htLam, hltArg⟩ := (Bool.and_eq_true _ _).mp hlamCond
    have htEq := (beqU32_eq_true _ _).mp htLam
    have hltNat : argBase.toNat < st.wm.argSp.toNat := (u32Lt_eq_true _ _).mp hltArg
    have hne0 : st.wm.argSp ≠ (0 : UInt32) := fun h0 => by
      have := congrArg UInt32.toNat h0; change st.wm.argSp.toNat = 0 at this; omega
    cases hcur with
    | @lam _ dom body Dom Body _ ht _ _ _ _ =>
      have hlamOrig : ExprDenotes st.arena cur (.lam Dom Body { pw := decodePwCode8 (st.arena.exprPwCode cur) }) :=
        .lam ‹_› ht ‹_› ‹_› ‹_› ‹_›
      cases args with
      | nil => have := hargs.2.2.1; simp at this; omega
      | cons Arg remArgs =>
        have hpop := WmArea.popArg_spec hst.wmWF hne0
        rcases hrp : st.wm.popArg with ⟨wm1, arg⟩
        rw [hrp] at hpop; dsimp only at hpop; rw [prod_casesOn_mk]
        obtain ⟨hwm1, haSp1, haSp1N, hargEq, haS1, haC1, _, _, _, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _⟩ := hpop
        have hargD : ExprDenotes st.arena arg Arg := by
          have h0 := hargs.2.2.2 0 (by simp)
          have hsub0 : st.wm.argSp - (1 : UInt32) - UInt32.ofNat 0 = st.wm.argSp - (1 : UInt32) := by
            apply u32_eq_of_toNat_eq; rw [u32_sub_toNat (by show (0 : UInt32).toNat ≤ _; exact Nat.zero_le _)]; simp
          rw [hsub0, ← hargEq] at h0; exact h0
        have hremArgs : ArgStackDenotes st.arena wm1 argBase wm1.argSp remArgs := by
          have hsplit := argStack_split_top (n := 1) hargs (by simp)
          have h1u : UInt32.ofNat 1 = (1 : UInt32) := rfl
          rw [h1u] at hsplit
          have h0 := hsplit.2.2.2.agree (by rw [haSp1]; exact Nat.le_refl _) (fun idx _ => by unfold WmArea.argAt; rw [haS1])
          rwa [← haSp1] at h0
        have hprojPop : ProjStackDenotes st.arena wm1 projBase rootArgBase wm1.projSp argBase ctx := by
          have h0 := hproj.agree (by rw [hpSp1]; exact Nat.le_refl _)
            (by omega) (fun idx _ => by unfold WmArea.argAt; rw [haS1])
            (fun idx _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩)
          rwa [← hpSp1] at h0
        have hb := wmBeta_sound (argBase := argBase) (projBase := projBase) (instFuel := 1024)
          (hst.withWm hwm1) hlamOrig hargD (by decide)
        rcases hrb : wmBeta { st with wm := wm1 } cur arg argBase projBase 1024 with ⟨st1, rB⟩
        rw [hrb] at hb; dsimp only
        obtain ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haS2, haSp2, haC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, hsrB⟩ := hb
        have hwmR1WF : ((st1.wm.setArgSp argBase).setProjSp projBase).WellFormed :=
          WmArea.setProjSp_wf (WmArea.setArgSp_wf hst1.wmWF (by rw [haC2, haC1]; exact Nat.le_trans hargs.1 hst.wmWF.1))
            (by change projBase.toNat ≤ st1.wm.projCap.toNat; rw [hpC2, hpC1]; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
        have hfallB : WmStepPost envAt st rootArgBase projBase
            (ctx (Expr.mkAppN (.lam Dom Body { pw := decodePwCode8 (st.arena.exprPwCode cur) }) (Arg :: remArgs)))
            ({ st1 with wm := (st1.wm.setArgSp argBase).setProjSp projBase }, .fallback) :=
          ⟨hext1, hst1.withWm hwmR1WF, hep1, htl1, htc1, hmr1 ▸ Nat.le_refl _,
           haC2.trans haC1, hpC2.trans hpC1,
           fun idx _ => by dsimp only [WmArea.argAt, WmArea.setArgSp, WmArea.setProjSp]; rw [haS2, haS1],
           fun idx _ => by dsimp only [WmArea.setArgSp, WmArea.setProjSp]; rw [hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩, trivial⟩
        cases rB with
        | needProjCert _ _ _ _ _ _ | needIotaCert _ _ _ _ _ _ _ _ _ _ _ _ _ _ | fallback => exact hfallB
        | done red =>
          obtain ⟨hredD, hredR⟩ := hsrB
          have hargs2 : ArgStackDenotes st1.arena st1.wm argBase st1.wm.argSp remArgs := by
            have h0 := (hremArgs.mono hext1).agree (by rw [haSp2]; exact Nat.le_refl _) (fun idx _ => by unfold WmArea.argAt; rw [haS2])
            rwa [← haSp2] at h0
          have hproj2 : ProjStackDenotes st1.arena st1.wm projBase rootArgBase st1.wm.projSp argBase ctx := by
            have h0 := (hprojPop.mono hext1).agree (by rw [hpSp2]; exact Nat.le_refl _)
              (by rw [haSp2]; change argBase.toNat ≤ wm1.argSp.toNat; omega)
              (fun idx _ => by unfold WmArea.argAt; rw [haS2])
              (fun idx _ => by rw [hpSt2, hpFd2, hpMk2]; exact ⟨rfl, rfl, rfl⟩)
            rwa [← hpSp2] at h0
          have hcall := ihRun doDelta allowZeta st1 red argBase projBase rootArgBase
            (Body.instantiate1 Arg 0) remArgs ctx hst1 hredD hargs2 hproj2
          exact WmStepPost.prepend_step hst hext1 hep1 htl1 htc1 (hmr1 ▸ Nat.le_refl _)
            (haC2.trans haC1) (hpC2.trans hpC1)
            (fun idx _ => by unfold WmArea.argAt; rw [haS2, haS1])
            (fun idx _ => by rw [hpSt2, hpFd2, hpMk2, hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩)
            (fun S hTO => by
              have ⟨hIn, hWrap⟩ := hproj.fVarsOrdered_iff_raw _ hTO
              rw [Expr.mkAppN, fVarsOrdered_mkAppN_iff_mr] at hIn
              exact hWrap _ ((fVarsOrdered_mkAppN_iff_mr _ _).mpr ⟨fVarsOrdered_instantiate1 hIn.1.2 0 hIn.1.1.2, hIn.2⟩))
            (fun lim _ d _ _ _ => hproj.congr_redLE ((hredR lim d).mkAppN_fn remArgs)) hcall
        | needBeta ty body a ab pb =>
          obtain ⟨hstEq, htyD, hbodyD, rfl, rfl, rfl⟩ := hsrB
          subst hstEq
          refine ⟨ArenaExt.refl _, hst.withWm hwm1, rfl, rfl, rfl, Nat.le_refl _,
                  haC1, hpC1, fun idx _ => by unfold WmArea.argAt; rw [haS1],
                  fun idx _ => by rw [hpSt1, hpFd1, hpMk1]; exact ⟨rfl, rfl, rfl⟩,
                  rfl, hrLo, by change ab.toNat ≤ wm1.argSp.toNat; omega, by rw [hpSp1]; exact hpLo,
                  Dom, Body, Arg, remArgs, ctx, htyD, hbodyD, hargD, hremArgs, hprojPop,
                  fun S hTO => ?_,
                  fun lim _ d Ta _ _ _ hInf hDE hZeta => ?_⟩
          · have ⟨hIn, hWrap⟩ := hproj.fVarsOrdered_iff_raw _ hTO
            rw [Expr.mkAppN, fVarsOrdered_mkAppN_iff_mr] at hIn
            exact ⟨hIn.1.1.1, hIn.1.1.2, hIn.1.2,
                   fun X hXO => hWrap _ ((fVarsOrdered_mkAppN_iff_mr _ _).mpr ⟨hXO, hIn.2⟩)⟩
          · have hStep : KhmRedLE (envAt lim) d
                (.app (.lam Dom Body { pw := decodePwCode8 (st.arena.exprPwCode cur) }) Arg)
                (Body.instantiate1 Arg 0) := by
              apply KhmRedLE.of_red
              rw [hZeta]
              exact .beta hInf hDE
            exact hproj.congr_redLE (hStep.mkAppN_fn remArgs)
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _
    | natImm _ ht _ _ | natBig _ ht _ _ | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htEq] at ht; exact absurd ht (by decide)
  -- 5. `isConstTag t`
  refine ite_elim (fun hct => ?_) (fun _ => ihFin allowZeta st cur argBase projBase rootArgBase Cur args ctx hst hcur hargs hproj)
  obtain ⟨us, hCurEq, _, _⟩ := hcur.const_inv hct
  subst hCurEq
  let nArgs := st.wm.argSp - argBase
  have hnatSpec : WmNatLitPost envAt st argBase (.const (st.arena.env.keyOfCid (st.arena.exprArg0 cur)) us) args
      (if nArgs != (0 : UInt32) then wmNatLit fuel st cur nArgs else (st, notFound32)) :=
    ite_elim (fun _ => ihNat st cur argBase nArgs _ args hst hcur hargs rfl)
      (fun _ => ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl,
                 fun _ _ => ⟨rfl, rfl, rfl⟩, by rw [prop_ite_true rfl]; exact ⟨rfl, fun _ _ => rfl⟩⟩)
  rcases hrn : (if nArgs != (0 : UInt32) then wmNatLit fuel st cur nArgs else (st, notFound32)) with ⟨stN, natRes⟩
  rw [hrn] at hnatSpec
  obtain ⟨hextN, hstN, hepN, htlN, htcN, hmrN, haCN, hpCN, hpSpN, hpKN, hnatBody⟩ := hnatSpec
  refine ite_elim (fun hsentN => ?_) (fun hnsentN => ?_)
  · have ⟨hsN, hneNF⟩ := (Bool.and_eq_true _ _).mp hsentN
    have hnf' : natRes ≠ notFound32 := (bneU32_eq_true _ _).mp hneNF
    rw [prop_ite_false hnf', prop_ite_true hsN] at hnatBody
    have hwmRNWF : ((stN.wm.setArgSp argBase).setProjSp projBase).WellFormed :=
      WmArea.setProjSp_wf (WmArea.setArgSp_wf hstN.wmWF (by rw [haCN]; exact Nat.le_trans hargs.1 hst.wmWF.1))
        (by change projBase.toNat ≤ stN.wm.projCap.toNat; rw [hpCN]; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
    exact ⟨hextN, hstN.withWm hwmRNWF, hepN, htlN, htcN, hmrN, haCN, hpCN,
           fun idx hidx => hnatBody idx (by omega),
           fun idx hidx => hpKN idx (by omega), trivial⟩
  · refine ite_elim (fun hneNF => ?_) (fun heqNF => ?_)
    · have hnf' : natRes ≠ notFound32 := (bneU32_eq_true _ _).mp hneNF
      have hsF : isSentinel32 natRes = false := by
        cases hb : isSentinel32 natRes with
        | false => rfl
        | true => rw [hb, hneNF] at hnsentN; exact Bool.noConfusion hnsentN
      rw [prop_ite_false hnf', prop_ite_false (by rw [hsF]; decide)] at hnatBody
      obtain ⟨nCons, Out, hleC, hspN, habLeN, haKN, hOutD, hremArgsN, hOutOrd, hNatRed⟩ := hnatBody
      have hprojN : ProjStackDenotes stN.arena stN.wm projBase rootArgBase stN.wm.projSp argBase ctx := by
        have h0 := (hproj.mono hextN).agree (by rw [hpSpN]; exact Nat.le_refl _)
          habLeN (fun idx hidx => haKN idx (by omega)) hpKN
        rwa [← hpSpN] at h0
      have hcall := ihRun doDelta allowZeta stN natRes argBase projBase rootArgBase
        Out (args.drop nCons) ctx hstN hOutD hremArgsN hprojN
      exact WmStepPost.prepend_step hst hextN hepN htlN htcN hmrN haCN hpCN
        (fun idx hidx => haKN idx (by omega)) (fun idx hidx => hpKN idx (by omega))
        (fun S hTO => by
          have ⟨hIn, hWrap⟩ := hproj.fVarsOrdered_iff_raw _ hTO
          rw [fVarsOrdered_mkAppN_iff_mr] at hIn
          exact hWrap _ ((fVarsOrdered_mkAppN_iff_mr _ _).mpr ⟨hOutOrd S, fun a ha => hIn.2 a (List.mem_of_mem_drop ha)⟩))
        (fun lim caps d hlim hcomp hcsLim => hproj.congr_redLE (hNatRed lim caps d hlim hcomp hcsLim)) hcall
    · have hnfEq : natRes = notFound32 := by
        cases hb : (natRes == notFound32) with
        | true => exact (beqU32_eq_true _ _).mp hb
        | false =>
          have : (natRes != notFound32) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
          rw [this] at heqNF; exact Bool.noConfusion heqNF
      rw [prop_ite_true hnfEq] at hnatBody
      obtain ⟨haSpN, haKN⟩ := hnatBody
      have hcurN : ExprDenotes stN.arena cur (.const (stN.arena.env.keyOfCid (stN.arena.exprArg0 cur)) us) := by
        rw [hextN.env_eq_get, hextN.exprArg0_eq hcur.live]; exact hcur.mono hextN
      have hargsN : ArgStackDenotes stN.arena stN.wm argBase stN.wm.argSp args := by
        have h0 := (hargs.mono hextN).agree (by rw [haSpN]; exact Nat.le_refl _) haKN
        rwa [← haSpN] at h0
      have hprojN : ProjStackDenotes stN.arena stN.wm projBase rootArgBase stN.wm.projSp argBase ctx := by
        have h0 := (hproj.mono hextN).agree (by rw [hpSpN]; exact Nat.le_refl _)
          (by rw [haSpN]; exact hargs.1) (fun idx hidx => haKN idx (by have := hargs.1; omega)) hpKN
        rwa [← hpSpN] at h0
      let cid := stN.arena.exprArg0 cur
      have hcidEq : cid = st.arena.exprArg0 cur := hextN.exprArg0_eq hcur.live
      have hiotaSpec : WmIotaPost envAt stN cid us args argBase projBase
          (if cmetaKind (stN.arena.env.consts.meta0At cid) == ckindRec && nArgs != (0 : UInt32) then
            wmIota fuel stN cur nArgs argBase projBase
           else (stN, .done nullHandle)) :=
        ite_elim
          (fun _ => ihIota stN cur nArgs argBase projBase cid us args hstN
            (by rw [hextN.exprTag_eq hcur.live]; exact hct) rfl hcurN hargsN (by rw [haSpN]))
          (fun _ => ⟨ArenaExt.refl _, hstN, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl,
                     fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl,
                     by dsimp only; rw [prop_ite_true rfl]; exact ⟨rfl, fun _ _ => rfl⟩⟩)
      rcases hri : (if cmetaKind (stN.arena.env.consts.meta0At cid) == ckindRec && nArgs != (0 : UInt32) then
            wmIota fuel stN cur nArgs argBase projBase
           else (stN, .done nullHandle)) with ⟨stI, iotaRes⟩
      rw [hri] at hiotaSpec
      obtain ⟨hextI, hstI, hepI, htlI, htcI, hmrI, haCI, hpCI, haKI, hpKI, hpSpI, hsrI⟩ := hiotaSpec
      have hext0I : ArenaExt st.arena stI.arena := hextN.trans hextI
      have haKI0 : ∀ idx : UInt32, idx.toNat < rootArgBase.toNat → stI.wm.argAt idx = st.wm.argAt idx :=
        fun idx hidx => (haKI idx (by omega)).trans (haKN idx (by have := hargs.1; omega))
      have hpKI0 : ∀ idx : Nat, idx < projBase.toNat →
          stI.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
          stI.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
          stI.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 :=
        fun idx hidx =>
          ⟨(hpKI idx (by rw [hpSpN]; omega)).1.trans (hpKN idx (by omega)).1,
           (hpKI idx (by rw [hpSpN]; omega)).2.1.trans (hpKN idx (by omega)).2.1,
           (hpKI idx (by rw [hpSpN]; omega)).2.2.trans (hpKN idx (by omega)).2.2⟩
      cases iotaRes with
      | needBeta _ _ _ _ _ | needProjCert _ _ _ _ _ _ => exact False.elim hsrI
      | fallback =>
        exact ⟨hext0I, hstI, hepI.trans hepN, htlI.trans htlN, htcI.trans htcN,
               Nat.le_trans hmrN hmrI, haCI.trans haCN, hpCI.trans hpCN, haKI0, hpKI0, trivial⟩
      | needIotaCert recTy ctorTy recArgBase majorIdx rulePrefix
          majArgBase ctorParams nfields majPrep rhsApp needParamsEq needIdxEq oAB oPB =>
        obtain ⟨hoAB, hoPB, hmajAB, haKIAll, hneedLe, hrecABNat, hoABleRec, hrecAdd,
                hcpLe, hrpLe, hcpnf32, hspI, _,
                RecTy, CtorTy, MajPrep, RhsApp, majArgs,
                hRecD, hCtorD, hMajD, hAppD, hRemD, hHeadD, hMajArgsD, hfvI, hIotaRed⟩ := hsrI
        have hprojI : ProjStackDenotes stI.arena stI.wm projBase rootArgBase stI.wm.projSp oAB ctx := by
          have h0 := (hprojN.mono hextI).agree (by rw [hpSpI]; exact Nat.le_refl _)
            (by rw [hspI, hmajAB, haSpN]; have := hargs.1; omega)
            (fun idx hidx => haKI idx hidx) hpKI
          rw [hoAB]; rwa [← hpSpI] at h0
        refine ⟨hext0I, hstI, hepI.trans hepN, htlI.trans htlN, htcI.trans htcN,
                Nat.le_trans hmrN hmrI, haCI.trans haCN, hpCI.trans hpCN, haKI0, hpKI0,
                hoPB, by rw [hoAB]; exact hrLo, by rw [hoAB]; exact hoABleRec,
                hrecAdd,
                by rw [hrecABNat, hmajAB]; have := hargsN.1; have := hargsN.2.2.1; omega,
                hcpLe, hrpLe, hcpnf32, hspI, by rw [hpSpI, hpSpN]; exact hpLo,
                RecTy, CtorTy, MajPrep, RhsApp,
                args.drop (majorIdx.toNat + 1), args.take (majorIdx.toNat + 1), majArgs, ctx,
                hRecD, hCtorD, hMajD, hAppD,
                by rw [List.length_take, Nat.min_eq_left hneedLe],
                by rw [hoAB]; exact hRemD, hHeadD, hMajArgsD, hprojI,
                fun S hTO => ?_,
                fun hniF lim caps d hlim hcomp hcsLim hC1 hP hC2 => ?_⟩
        · have ⟨hIn, hWrap⟩ := hproj.fVarsOrdered_iff_raw _ hTO
          rw [← hextN.env_eq_get, ← hcidEq] at hIn
          have ⟨h1, h2, h3, h4, h5, h6⟩ := hfvI S hIn
          exact ⟨h1, h2, h3, h4, h5, hWrap _ h6⟩
        · have hTakeEq : (args.take (majorIdx.toNat + 1)).take ctorParams.toNat = args.take ctorParams.toNat := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          have hTakeMI : (args.take (majorIdx.toNat + 1)).take majorIdx.toNat = args.take majorIdx.toNat := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [hTakeEq] at hP; rw [hTakeMI] at hC2
          have hR := hIotaRed hniF lim caps d hlim (htcN ▸ hcomp) (hextN.env_eq_get ▸ hcsLim) hC1 hP hC2
          rw [hextN.env_eq_get, hcidEq] at hR
          exact hproj.congr_redLE hR
      | done rIota =>
        dsimp only at hsrI
        refine ite_elim (fun hrNe0 => ?_) (fun hrEq0 => ?_)
        · have hrNe0' : rIota ≠ nullHandle := (bneU32_eq_true _ _).mp hrNe0
          rw [prop_ite_false hrNe0'] at hsrI
          obtain ⟨nCons, RhsApp, hleC, hspI, habLeI, haKI', hAppD, hremArgsI, hIotaOrd, hIotaRed⟩ := hsrI
          have hprojI : ProjStackDenotes stI.arena stI.wm projBase rootArgBase stI.wm.projSp argBase ctx := by
            have h0 := (hprojN.mono hextI).agree (by rw [hpSpI]; exact Nat.le_refl _)
              habLeI (fun idx hidx => haKI idx hidx) hpKI
            rwa [← hpSpI] at h0
          have hcall := ihRun doDelta allowZeta stI rIota argBase projBase rootArgBase
            RhsApp (args.drop nCons) ctx hstI hAppD hremArgsI hprojI
          exact WmStepPost.prepend_step hst hext0I (hepI.trans hepN) (htlI.trans htlN)
            (htcI.trans htcN) (Nat.le_trans hmrN hmrI) (haCI.trans haCN) (hpCI.trans hpCN)
            haKI0 hpKI0
            (fun S hTO => by
              have ⟨hIn, hWrap⟩ := hproj.fVarsOrdered_iff_raw _ hTO
              rw [← hextN.env_eq_get, ← hcidEq] at hIn
              exact hWrap _ (hIotaOrd S hIn))
            (fun lim caps d hlim hcomp hcsLim => by
              have hR := hIotaRed lim caps d hlim (htcN ▸ hcomp) (hextN.env_eq_get ▸ hcsLim)
              rw [hextN.env_eq_get, hcidEq] at hR
              exact hproj.congr_redLE hR) hcall
        · have hrEq0' : rIota = nullHandle := by
            cases hb : (rIota == nullHandle) with
            | true => exact (beqU32_eq_true _ _).mp hb
            | false =>
              have : (rIota != nullHandle) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
              rw [this] at hrEq0; exact Bool.noConfusion hrEq0
          rw [prop_ite_true hrEq0'] at hsrI
          obtain ⟨haSpI, haKIAll⟩ := hsrI
          have hcurI : ExprDenotes stI.arena cur (.const (st.arena.env.keyOfCid (st.arena.exprArg0 cur)) us) :=
            hcur.mono hext0I
          have hargsI : ArgStackDenotes stI.arena stI.wm argBase stI.wm.argSp args := by
            have h0 := (hargsN.mono hextI).agree (by rw [haSpI]; exact Nat.le_refl _) haKIAll
            rwa [← haSpI] at h0
          have hprojI : ProjStackDenotes stI.arena stI.wm projBase rootArgBase stI.wm.projSp argBase ctx := by
            have h0 := (hprojN.mono hextI).agree (by rw [hpSpI]; exact Nat.le_refl _)
              (by rw [haSpI, haSpN]; exact hargs.1) (fun idx hidx => haKI idx hidx) hpKI
            rwa [← hpSpI] at h0
          have hdelSpec : WmDeltaPost envAt stI (st.arena.env.keyOfCid (st.arena.exprArg0 cur)) us
              (if doDelta then wmDelta stI cur 1024 else (stI, notFound32)) :=
            ite_elim
              (fun _ => wmDelta_sound hstI hcurI (by rw [hext0I.exprTag_eq hcur.live]; exact hct))
              (fun _ => ⟨ArenaExt.refl _, hstI, rfl, rfl, rfl, Nat.le_refl _,
                         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                         fun h => by rw [show isSentinel32 notFound32 = true by decide] at h; exact Bool.noConfusion h⟩)
          rcases hrd : (if doDelta then wmDelta stI cur 1024 else (stI, notFound32)) with ⟨stD, dRes⟩
          rw [hrd] at hdelSpec
          obtain ⟨hextD, hstD, hepD, htlD, htcD, hmrD, haSD, haSpD, haCD, hpStD, hpFdD, hpMkD, hpSpD, hpCD, hdOk⟩ := hdelSpec
          have hext0D : ArenaExt st.arena stD.arena := hext0I.trans hextD
          have haKD0 : ∀ idx : UInt32, idx.toNat < rootArgBase.toNat → stD.wm.argAt idx = st.wm.argAt idx :=
            fun idx hidx => (by unfold WmArea.argAt; rw [haSD] : stD.wm.argAt idx = stI.wm.argAt idx).trans (haKI0 idx hidx)
          have hpKD0 : ∀ idx : Nat, idx < projBase.toNat →
              stD.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
              stD.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
              stD.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 :=
            fun idx hidx => by rw [hpStD, hpFdD, hpMkD]; exact hpKI0 idx hidx
          have hargsD : ArgStackDenotes stD.arena stD.wm argBase stD.wm.argSp args := by
            have h0 := (hargsI.mono hextD).agree (by rw [haSpD]; exact Nat.le_refl _) (fun idx _ => by unfold WmArea.argAt; rw [haSD])
            rwa [← haSpD] at h0
          have hprojD : ProjStackDenotes stD.arena stD.wm projBase rootArgBase stD.wm.projSp argBase ctx := by
            have h0 := (hprojI.mono hextD).agree (by rw [hpSpD]; exact Nat.le_refl _)
              (by rw [haSpD, haSpI, haSpN]; exact hargs.1)
              (fun idx _ => by unfold WmArea.argAt; rw [haSD])
              (fun idx _ => by rw [hpStD, hpFdD, hpMkD]; exact ⟨rfl, rfl, rfl⟩)
            rwa [← hpSpD] at h0
          refine ite_elim (fun _ => ?_) (fun hnsD => ?_)
          · have hwmRDWF : ((stD.wm.setArgSp argBase).setProjSp projBase).WellFormed :=
              WmArea.setProjSp_wf (WmArea.setArgSp_wf hstD.wmWF
                (by rw [haCD, haCI, haCN]; exact Nat.le_trans hargs.1 hst.wmWF.1))
                (by change projBase.toNat ≤ stD.wm.projCap.toNat; rw [hpCD, hpCI, hpCN]; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
            exact ⟨hext0D, hstD.withWm hwmRDWF, hepD.trans (hepI.trans hepN),
                   htlD.trans (htlI.trans htlN), htcD.trans (htcI.trans htcN),
                   Nat.le_trans (Nat.le_trans hmrN hmrI) hmrD,
                   haCD.trans (haCI.trans haCN), hpCD.trans (hpCI.trans hpCN),
                   haKD0, hpKD0, trivial⟩
          · refine ite_elim (fun hdNeNF => ?_) (fun _ => ?_)
            · have hsDF : isSentinel32 dRes = false := by
                cases hb : isSentinel32 dRes with
                | false => rfl
                | true => rw [hb, hdNeNF] at hnsD; exact Bool.noConfusion hnsD
              obtain ⟨Out, hOutD, hOutOrd, hDelRed⟩ := hdOk hsDF
              have hcall := ihRun doDelta allowZeta stD dRes argBase projBase rootArgBase
                Out args ctx hstD hOutD hargsD hprojD
              exact WmStepPost.prepend_step hst hext0D
                (hepD.trans (hepI.trans hepN)) (htlD.trans (htlI.trans htlN))
                (htcD.trans (htcI.trans htcN)) (Nat.le_trans (Nat.le_trans hmrN hmrI) hmrD)
                (haCD.trans (haCI.trans haCN)) (hpCD.trans (hpCI.trans hpCN))
                haKD0 hpKD0
                (fun S hTO => by
                  have ⟨hIn, hWrap⟩ := hproj.fVarsOrdered_iff_raw _ hTO
                  rw [fVarsOrdered_mkAppN_iff_mr] at hIn
                  exact hWrap _ ((fVarsOrdered_mkAppN_iff_mr _ _).mpr ⟨hOutOrd S, hIn.2⟩))
                (fun lim _ d hlim _ _ => hproj.congr_redLE ((hDelRed lim d hlim).mkAppN_fn args)) hcall
            · have hcall := ihFin allowZeta stD cur argBase projBase rootArgBase
                (.const (st.arena.env.keyOfCid (st.arena.exprArg0 cur)) us) args ctx
                hstD (hcurI.mono hextD) hargsD hprojD
              exact WmStepPost.prepend_step hst hext0D
                (hepD.trans (hepI.trans hepN)) (htlD.trans (htlI.trans htlN))
                (htcD.trans (htcI.trans htcN)) (Nat.le_trans (Nat.le_trans hmrN hmrI) hmrD)
                (haCD.trans (haCI.trans haCN)) (hpCD.trans (hpCI.trans hpCN))
                haKD0 hpKD0 (fun _ h => h) (fun _ _ _ _ _ _ => KhmRedLE.refl _) hcall

theorem wmMutual_sound (envAt : UInt32 → Env .anon) : ∀ fuel : Nat, WmMutualIH envAt fuel
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro st h ab n H args hst _ hargs _
      rw [wmNatLit_zero]
      refine ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl,
              fun _ _ => ⟨rfl, rfl, rfl⟩, ?_⟩
      rw [prop_ite_false (by decide), prop_ite_true isSentinel32_fallback]
      intro _ _; rfl
    · intro st h n ab pb rcid us args hst _ _ _ _ _
      rw [wmIota_zero]
      exact ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl,
             fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    · intro az st cur ab pb rab Cur args ctx hst _ hargs hproj
      have ⟨hpLo, hpHi, _, _⟩ := hproj.bounds
      rw [wmFinishStuck_zero]
      have hwmR : ((st.wm.setArgSp ab).setProjSp pb).WellFormed :=
        WmArea.setProjSp_wf (WmArea.setArgSp_wf hst.wmWF (Nat.le_trans hargs.1 hst.wmWF.1))
          (by change pb.toNat ≤ st.wm.projCap.toNat; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
      exact ⟨ArenaExt.refl _, hst.withWm hwmR, rfl, rfl, rfl, Nat.le_refl _,
             rfl, rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, trivial⟩
    · intro dd az st cur ab pb rab Cur args ctx hst _ hargs hproj
      have ⟨hpLo, hpHi, _, _⟩ := hproj.bounds
      rw [wmRunLoop_zero]
      have hwmR : ((st.wm.setArgSp ab).setProjSp pb).WellFormed :=
        WmArea.setProjSp_wf (WmArea.setArgSp_wf hst.wmWF (Nat.le_trans hargs.1 hst.wmWF.1))
          (by change pb.toNat ≤ st.wm.projCap.toNat; exact Nat.le_trans hpLo (Nat.le_trans hpHi hst.wmWF.2.2.2.2.1))
      exact ⟨ArenaExt.refl _, hst.withWm hwmR, rfl, rfl, rfl, Nat.le_refl _,
             rfl, rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, trivial⟩
  | fuel + 1 => by
    have ih := wmMutual_sound envAt fuel
    exact ⟨fun _ _ _ _ _ _ h1 h2 h3 h4 => wmNatLit_step ih.2.2.2 h1 h2 h3 h4,
           fun _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => wmIota_step ih.2.2.2 h1 h2 h3 h4 h5 h6,
           fun _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 => wmFinishStuck_step ih.2.2.2 ih.2.2.1 h1 h2 h3 h4,
           fun _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 => wmRunLoop_step ih h1 h2 h3 h4⟩

/-- **Main Krivine Head Machine Soundness (`wmRunLoop`):**
Every non-fallback outcome (`.done`, `.needBeta`, `.needProjCert`, `.needIotaCert`)
preserves `WmFullStateInv`, extends the arena monotonically, preserves LIFO stack slices
below `(rootArgBase, projBase)`, and establishes `KhmRedLE` for every `(lim, caps)`
satisfying `st'.maxReadLim ≤ lim` and `capsCompatible st.taskCaps caps`. -/
theorem wmRunLoop_sound {envAt : UInt32 → Env .anon} {fuel : Nat}
    {doDelta allowZeta : Bool} {st : WmState} {cur : ExprId}
    {argBase projBase rootArgBase : UInt32}
    {Cur : Expr .anon} {args : List (Expr .anon)} {ctx : Expr .anon → Expr .anon}
    (hst : WmFullStateInv envAt st) (hcur : ExprDenotes st.arena cur Cur)
    (hargs : ArgStackDenotes st.arena st.wm argBase st.wm.argSp args)
    (hproj : ProjStackDenotes st.arena st.wm projBase rootArgBase st.wm.projSp argBase ctx) :
    WmStepPost envAt st rootArgBase projBase (ctx (Expr.mkAppN Cur args))
      (wmRunLoop fuel doDelta allowZeta st cur argBase projBase) :=
  (wmMutual_sound envAt fuel).2.2.2 doDelta allowZeta st cur argBase projBase rootArgBase Cur args ctx
    hst hcur hargs hproj

/-- Top-level resumable step soundness (`wmRunStep`). -/
theorem wmRunStep_sound {envAt : UInt32 → Env .anon} {fuel : Nat}
    {doDelta allowZeta : Bool} {st : WmState} {e : ExprId} {E : Expr .anon}
    (hst : WmFullStateInv envAt st) (he : ExprDenotes st.arena e E) :
    WmStepPost envAt st st.wm.argSp st.wm.projSp E
      (wmRunStep fuel doDelta allowZeta st e) :=
  wmRunLoop_sound hst he (ArgStackDenotes.nil (Nat.le_refl _))
    (ProjStackDenotes.nil (Nat.le_refl _) (Nat.le_refl _))

/-- Standalone Krivine Head Machine soundness (`wmRun`):
whenever `wmRun` returns a non-sentinel `out`, `out` denotes `Out` with
`KhmRedLE (envAt lim) d E Out` for every `(lim, caps)` with `st'.maxReadLim ≤ lim`
and `capsCompatible st.taskCaps caps`, restoring `wm.argSp` and `wm.projSp`. -/
theorem wmRun_sound {envAt : UInt32 → Env .anon} {fuel : Nat}
    {doDelta allowZeta : Bool} {st : WmState} {e : ExprId} {E : Expr .anon}
    (hst : WmFullStateInv envAt st) (he : ExprDenotes st.arena e E) :
    let (st', out) := wmRun fuel doDelta allowZeta st e
    ArenaExt st.arena st'.arena ∧
    WmFullStateInv envAt st' ∧
    st'.curEpoch = st.curEpoch ∧ st'.taskLimit = st.taskLimit ∧
    st'.taskCaps = st.taskCaps ∧ st.maxReadLim.toNat ≤ st'.maxReadLim.toNat ∧
    st'.wm.argSp = st.wm.argSp ∧ st'.wm.projSp = st.wm.projSp ∧
    (∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st'.wm.argAt idx = st.wm.argAt idx) ∧
    (∀ idx : Nat, idx < st.wm.projSp.toNat →
      st'.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
      st'.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
      st'.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0) ∧
    (isSentinel32 out = false →
      ∃ Out, ExprDenotes st'.arena out Out ∧
        ∀ (lim caps : UInt32) (d : Nat),
          st'.maxReadLim.toNat ≤ lim.toNat →
          capsCompatible st.taskCaps caps = true →
          CapsSound st.arena.env envAt lim caps →
          KhmRedLE (envAt lim) d E Out) := by
  unfold wmRun; dsimp only
  have hrun := wmRunLoop_sound (fuel := fuel) (doDelta := doDelta) (allowZeta := allowZeta)
    hst he (ArgStackDenotes.nil (Nat.le_refl _)) (ProjStackDenotes.nil (Nat.le_refl _) (Nat.le_refl _))
  rcases hrl : wmRunLoop fuel doDelta allowZeta st e st.wm.argSp st.wm.projSp with ⟨st1, res⟩
  rw [hrl] at hrun
  obtain ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haC1, hpC1, haK1, hpK1, hsr⟩ := hrun
  have hwmRWF : ((st1.wm.setArgSp st.wm.argSp).setProjSp st.wm.projSp).WellFormed :=
    WmArea.setProjSp_wf (WmArea.setArgSp_wf hst1.wmWF (by rw [haC1]; exact hst.wmWF.1))
      (by change st.wm.projSp.toNat ≤ st1.wm.projCap.toNat; rw [hpC1]; exact hst.wmWF.2.2.2.2.1)
  cases res with
  | done out =>
    obtain ⟨haSp1, hpSp1, Out, hOutD, _, hRed⟩ := hsr
    exact ⟨hext1, hst1, hep1, htl1, htc1, hmr1, haSp1, hpSp1, haK1, hpK1,
           fun _ => ⟨Out, hOutD, hRed⟩⟩
  | needBeta _ _ _ _ _ | needProjCert _ _ _ _ _ _ | needIotaCert _ _ _ _ _ _ _ _ _ _ _ _ _ _ | fallback =>
    exact ⟨hext1, hst1.withWm hwmRWF, hep1, htl1, htc1, hmr1, rfl, rfl, haK1, hpK1,
           fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩

/-! ### 7.6 Unconditional `WmArea.envExprs` / `envSp` / `envCap` LIFO Preservation -/

/-- LIFO preservation of `WmArea.envExprs` below `wm.envSp` (required by `Fast.inferSpineWalkKhm`,
which holds a live lazy substitution slice on `wm.envExprs` across recursive `whnfKhm` calls). -/
@[expose] def WmEnvKept (wm wm' : WmArea) : Prop :=
  wm'.envSp = wm.envSp ∧ wm'.envCap = wm.envCap ∧
  ∀ idx : UInt32, idx.toNat < wm.envSp.toNat → wm'.envAt idx = wm.envAt idx

theorem WmEnvKept.refl (wm : WmArea) : WmEnvKept wm wm := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem WmEnvKept.trans {w₁ w₂ w₃ : WmArea} (h1 : WmEnvKept w₁ w₂) (h2 : WmEnvKept w₂ w₃) :
    WmEnvKept w₁ w₃ :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1,
   fun idx hidx => (h2.2.2 idx (h1.1.symm ▸ hidx)).trans (h1.2.2 idx hidx)⟩

private theorem wmEnvKept_of_fields {w₁ w₂ : WmArea}
    (hs : w₂.envSp = w₁.envSp) (hc : w₂.envCap = w₁.envCap) (he : w₂.envExprs = w₁.envExprs) :
    WmEnvKept w₁ w₂ :=
  ⟨hs, hc, fun idx _ => by unfold WmArea.envAt; rw [he]⟩

private theorem wmInst1_envKept (fuel : Nat) (a : ConIxArena) (wm : WmArea) (body arg ep : UInt32) :
    WmEnvKept wm (wmInst1 fuel a wm body arg ep).2.1 := by
  unfold wmInst1
  split; · exact .refl _
  split; · exact .refl _
  split; · exact .refl _
  dsimp only
  unfold WmArea.pushEnv
  split
  · simp only [Bool.not_false, ↓reduceIte]; exact .refl _
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only [WmArea.setEnvSp]
    refine ⟨rfl, rfl, fun idx hidx => ?_⟩
    unfold WmArea.envAt
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    have hne : wm.envSp.toNat ≠ idx.toNat := by omega
    simp [hne]

private theorem wmBeta_envKept (st : WmState) (lam arg ab pb : UInt32) (f : Nat) :
    WmEnvKept st.wm (wmBeta st lam arg ab pb f).1.wm := by
  unfold wmBeta
  split
  · dsimp only
    rcases hr : wmInst1 f st.arena st.wm (st.arena.exprArg1 lam) arg st.curEpoch with ⟨a1, wm1, red⟩
    have h := wmInst1_envKept f st.arena st.wm (st.arena.exprArg1 lam) arg st.curEpoch
    rw [hr] at h
    split <;> exact h
  · dsimp only; exact .refl _

private theorem wmZeta_envKept (st : WmState) (e : ExprId) (az : Bool) (f : Nat) :
    WmEnvKept st.wm (wmZeta st e az f).1.wm := by
  unfold wmZeta
  split
  · exact .refl _
  · dsimp only
    rcases hr : wmInst1 f st.arena st.wm (st.arena.extra1At (st.arena.exprArg1 e))
        (st.arena.extra0At (st.arena.exprArg1 e)) st.curEpoch with ⟨a1, wm1, red⟩
    have h := wmInst1_envKept f st.arena st.wm (st.arena.extra1At (st.arena.exprArg1 e))
        (st.arena.extra0At (st.arena.exprArg1 e)) st.curEpoch
    rw [hr] at h
    split <;> exact h

private theorem pushConstLvlsLoop_envFields (a : ConIxArena) (e : ExprId) (n : Nat) :
    ∀ (rem i : Nat) (wm : WmArea),
      let wm' := (pushConstLvlsLoop a e n rem i wm).1
      wm'.envSp = wm.envSp ∧ wm'.envCap = wm.envCap ∧ wm'.envExprs = wm.envExprs
  | 0, _, _ => ⟨rfl, rfl, rfl⟩
  | rem + 1, i, wm => by
    unfold pushConstLvlsLoop
    split; · exact ⟨rfl, rfl, rfl⟩
    dsimp only
    have hp : (wm.pushLvl (a.exprConstLvlAt e i)).1.envSp = wm.envSp ∧
              (wm.pushLvl (a.exprConstLvlAt e i)).1.envCap = wm.envCap ∧
              (wm.pushLvl (a.exprConstLvlAt e i)).1.envExprs = wm.envExprs := by
      unfold WmArea.pushLvl; split <;> exact ⟨rfl, rfl, rfl⟩
    split
    · exact hp
    · have ih := pushConstLvlsLoop_envFields a e n rem (i + 1) (wm.pushLvl (a.exprConstLvlAt e i)).1
      exact ⟨ih.1.trans hp.1, ih.2.1.trans hp.2.1, ih.2.2.trans hp.2.2⟩

private theorem unwindAppToStackLoop_envFields (a : ConIxArena) :
    ∀ (f : Nat) (wm : WmArea) (e : ExprId),
      let wm' := (unwindAppToStackLoop a f wm e).1
      wm'.envSp = wm.envSp ∧ wm'.envCap = wm.envCap ∧ wm'.envExprs = wm.envExprs
  | 0, _, _ => ⟨rfl, rfl, rfl⟩
  | f + 1, wm, e => by
    unfold unwindAppToStackLoop
    split
    · dsimp only
      have hp : (wm.pushArg (a.exprArg1 e)).1.envSp = wm.envSp ∧
                (wm.pushArg (a.exprArg1 e)).1.envCap = wm.envCap ∧
                (wm.pushArg (a.exprArg1 e)).1.envExprs = wm.envExprs := by
        unfold WmArea.pushArg; split <;> exact ⟨rfl, rfl, rfl⟩
      split
      · exact hp
      · have ih := unwindAppToStackLoop_envFields a f (wm.pushArg (a.exprArg1 e)).1 (a.exprArg0 e)
        exact ⟨ih.1.trans hp.1, ih.2.1.trans hp.2.1, ih.2.2.trans hp.2.2⟩
    · exact ⟨rfl, rfl, rfl⟩

private theorem rebuildArgsLoop_envFields (ab ep : UInt32) :
    ∀ (f : Nat) (a : ConIxArena) (wm : WmArea) (cur : ExprId),
      let wm' := (rebuildArgsLoop ab ep f a wm cur).2.1
      wm'.envSp = wm.envSp ∧ wm'.envCap = wm.envCap ∧ wm'.envExprs = wm.envExprs
  | 0, _, _, _ => ⟨rfl, rfl, rfl⟩
  | f + 1, a, wm, cur => by
    unfold rebuildArgsLoop
    split; · exact ⟨rfl, rfl, rfl⟩
    dsimp only
    have hp : wm.popArg.1.envSp = wm.envSp ∧ wm.popArg.1.envCap = wm.envCap ∧ wm.popArg.1.envExprs = wm.envExprs := by
      unfold WmArea.popArg; split <;> exact ⟨rfl, rfl, rfl⟩
    split
    · exact hp
    · have ih := rebuildArgsLoop_envFields ab ep f (a.mkApp cur wm.popArg.2 ep).1 wm.popArg.1 (a.mkApp cur wm.popArg.2 ep).2
      exact ⟨ih.1.trans hp.1, ih.2.1.trans hp.2.1, ih.2.2.trans hp.2.2⟩

private theorem wmNoteReadLim_wm (st : WmState) (x : UInt32) : (st.noteReadLim x).wm = st.wm := by
  unfold WmState.noteReadLim; split <;> rfl

private abbrev WmEq {α : Type} (wm : WmArea) (res : WmState × α) : Prop := res.1.wm = wm
private abbrev WmEK {α : Type} (wm : WmArea) (res : WmState × α) : Prop := WmEnvKept wm res.1.wm

private theorem wmEK_arena_prod {wm : WmArea} {st : WmState} (h : WmEnvKept wm st.wm)
    (p : ConIxArena × ExprId) :
    WmEK wm (Prod.casesOn (motive := fun _ => WmState × ExprId) p (fun a r => ({ st with arena := a }, r))) := by
  rcases p with ⟨a, r⟩; exact h

private theorem lvlLeqCoreInner_wm
    {fSplit : WmState → UInt32 → LevelId → Nat → LevelId → Nat → WmState × Bool}
    {fCore : WmState → LevelId → Nat → LevelId → Nat → WmState × Bool}
    (hSplit : ∀ st p u ku v kv, WmEq st.wm (fSplit st p u ku v kv))
    (hCore : ∀ st u ku v kv, WmEq st.wm (fCore st u ku v kv))
    (st : WmState) (u : LevelId) (ku : Nat) (v : LevelId) (kv : Nat) :
    WmEq st.wm (lvlLeqCoreInner fSplit fCore st u ku v kv) := by
  unfold lvlLeqCoreInner
  refine ite_elim (fun _ => ?_) (fun _ => ?_)
  · rcases hr : fCore st (st.arena.lvlArg0 u) ku v kv with ⟨st1, ok1⟩
    have h1 : st1.wm = st.wm := by have := hCore st (st.arena.lvlArg0 u) ku v kv; rwa [hr] at this
    rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => (hCore st1 _ ku v kv).trans h1)
  refine ite_elim (fun _ => ?_) (fun _ => ?_)
  · refine ite_elim (fun _ => hCore st 0 ku v kv) (fun _ => ?_)
    refine ite_elim (fun _ => ?_) (fun _ => ?_)
    · rcases hr : fCore st (st.arena.lvlArg0 u) ku v kv with ⟨st1, ok1⟩
      have h1 : st1.wm = st.wm := by have := hCore st (st.arena.lvlArg0 u) ku v kv; rwa [hr] at this
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => (hCore st1 _ ku v kv).trans h1)
    refine ite_elim (fun _ => hSplit st _ u ku v kv) (fun _ => ?_)
    refine ite_elim (fun _ => ?_) (fun _ => ?_)
    · rcases hr1 : st.arena.mkLvlIMax (st.arena.lvlArg0 u) (st.arena.lvlArg0 (st.arena.lvlArg1 u)) st.curEpoch with ⟨a1, ia⟩
      rw [prod_casesOn_mk]
      rcases hr2 : a1.mkLvlIMax (st.arena.lvlArg0 u) (st.arena.lvlArg1 (st.arena.lvlArg1 u)) st.curEpoch with ⟨a2, ib⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => rfl) (fun _ => ?_)
      rcases hrc : fCore { st with arena := a2 } ia ku v kv with ⟨st1, ok1⟩
      have h1 : st1.wm = st.wm := by have := hCore { st with arena := a2 } ia ku v kv; rwa [hrc] at this
      dsimp only [Prod.fst, Prod.snd]; refine ite_elim (fun _ => h1) (fun _ => (hCore st1 ib ku v kv).trans h1)
    refine ite_elim (fun _ => ?_) (fun _ => rfl)
    · rcases hr1 : st.arena.mkLvlIMax (st.arena.lvlArg0 u) (st.arena.lvlArg1 (st.arena.lvlArg1 u)) st.curEpoch with ⟨a1, ia⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => rfl) (fun _ => ?_)
      rcases hrc : fCore { st with arena := a1 } ia ku v kv with ⟨st1, ok1⟩
      have h1 : st1.wm = st.wm := by have := hCore { st with arena := a1 } ia ku v kv; rwa [hrc] at this
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => (hCore st1 _ ku v kv).trans h1)
  refine ite_elim (fun _ => ?_) (fun _ => ?_)
  · rcases hr1 : fCore st u ku (st.arena.lvlArg0 v) kv with ⟨st1, ok1⟩
    have h1 : st1.wm = st.wm := by have := hCore st u ku (st.arena.lvlArg0 v) kv; rwa [hr1] at this
    rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => ?_)
    rcases hr2 : fCore st1 u ku (st.arena.lvlArg1 v) kv with ⟨st2, ok2⟩
    have h2 : st2.wm = st1.wm := by have := hCore st1 u ku (st.arena.lvlArg1 v) kv; rwa [hr2] at this
    rw [prod_casesOn_mk]; refine ite_elim (fun _ => h2.trans h1) (fun _ => ?_)
    refine ite_elim (fun _ => h2.trans h1) (fun _ => (hSplit st2 _ u ku v kv).trans (h2.trans h1))
  refine ite_elim (fun _ => ?_) (fun _ => rfl)
  · refine ite_elim (fun _ => hCore st u ku 0 kv) (fun _ => ?_)
    refine ite_elim (fun _ => ?_) (fun _ => ?_)
    · rcases hr1 : fCore st u ku (st.arena.lvlArg0 v) kv with ⟨st1, ok1⟩
      have h1 : st1.wm = st.wm := by have := hCore st u ku (st.arena.lvlArg0 v) kv; rwa [hr1] at this
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => (hCore st1 u ku _ kv).trans h1)
    refine ite_elim (fun _ => hSplit st _ u ku v kv) (fun _ => ?_)
    refine ite_elim (fun _ => ?_) (fun _ => ?_)
    · rcases hr1 : st.arena.mkLvlIMax (st.arena.lvlArg0 v) (st.arena.lvlArg0 (st.arena.lvlArg1 v)) st.curEpoch with ⟨a1, ia⟩
      rw [prod_casesOn_mk]
      rcases hr2 : a1.mkLvlIMax (st.arena.lvlArg0 v) (st.arena.lvlArg1 (st.arena.lvlArg1 v)) st.curEpoch with ⟨a2, ib⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => rfl) (fun _ => ?_)
      rcases hrc : fCore { st with arena := a2 } u ku ia kv with ⟨st1, ok1⟩
      have h1 : st1.wm = st.wm := by have := hCore { st with arena := a2 } u ku ia kv; rwa [hrc] at this
      dsimp only [Prod.fst, Prod.snd]; refine ite_elim (fun _ => h1) (fun _ => (hCore st1 u ku ib kv).trans h1)
    refine ite_elim (fun _ => ?_) (fun _ => rfl)
    · rcases hr1 : st.arena.mkLvlIMax (st.arena.lvlArg0 v) (st.arena.lvlArg1 (st.arena.lvlArg1 v)) st.curEpoch with ⟨a1, ia⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => rfl) (fun _ => ?_)
      rcases hrc : fCore { st with arena := a1 } u ku ia kv with ⟨st1, ok1⟩
      have h1 : st1.wm = st.wm := by have := hCore { st with arena := a1 } u ku ia kv; rwa [hrc] at this
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => (hCore st1 u ku _ kv).trans h1)

private theorem lvlLeq_mutual_wm : ∀ f : Nat,
    (∀ st p u ku v kv, WmEq st.wm (lvlLeqSplitParam f st p u ku v kv)) ∧
    (∀ st u ku v kv, WmEq st.wm (lvlLeqCore f st u ku v kv))
  | 0 => ⟨fun _ _ _ _ _ _ => by rw [lvlLeqSplitParam_zero], fun _ _ _ _ _ => by rw [lvlLeqCore_zero]⟩
  | f + 1 => by
    obtain ⟨ihS, ihC⟩ := lvlLeq_mutual_wm f
    refine ⟨fun st p u ku v kv => ?_, fun st u ku v kv => ?_⟩
    · rw [lvlLeqSplitParam_succ]
      rcases h1 : lvlSubstParamGo p 0 st.curEpoch 64 st.arena u with ⟨a1, uz⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => rfl) (fun _ => ?_)
      rcases h2 : lvlSubstParamGo p 0 st.curEpoch 64 a1 v with ⟨a2, vz⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => rfl) (fun _ => ?_)
      rcases hc1 : lvlLeqCore f { st with arena := a2 } uz ku vz kv with ⟨st1, okZ⟩
      have hwm1 : st1.wm = st.wm := by have := ihC { st with arena := a2 } uz ku vz kv; rwa [hc1] at this
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => hwm1) (fun _ => ?_)
      rcases h3 : st1.arena.mkLvlParam p st.curEpoch with ⟨a3, lp⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => hwm1) (fun _ => ?_)
      rcases h4 : a3.mkLvlSucc lp st.curEpoch with ⟨a4, lps⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => hwm1) (fun _ => ?_)
      rcases h5 : lvlSubstParamGo p lps st.curEpoch 64 a4 u with ⟨a5, us⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => hwm1) (fun _ => ?_)
      rcases h6 : lvlSubstParamGo p lps st.curEpoch 64 a5 v with ⟨a6, vs⟩
      rw [prod_casesOn_mk]; refine ite_elim (fun _ => hwm1) (fun _ => ?_)
      exact (ihC { st1 with arena := a6 } us ku vs kv).trans hwm1
    · rw [lvlLeqCore_succ]
      rcases hp1 : peelLvlSucc st.arena u with ⟨u0, du⟩
      rcases hp2 : peelLvlSucc st.arena v with ⟨v0, dv⟩
      rw [prod_casesOn_mk, prod_casesOn_mk]
      refine ite_elim (fun _ => rfl) (fun _ => ite_elim (fun _ => rfl) (fun _ => ite_elim (fun _ => rfl) (fun _ => ?_)))
      refine ite_elim (fun _ => rfl) (fun _ => ?_)
      rcases hi : lvlLeqCoreInner (lvlLeqSplitParam f) (lvlLeqCore f) st u0
          (ku + du - natMin (ku + du) (kv + dv)) v0 (kv + dv - natMin (ku + du) (kv + dv)) with ⟨st1, ok⟩
      have h1 : st1.wm = st.wm := by
        have := lvlLeqCoreInner_wm ihS ihC st u0 (ku + du - natMin (ku + du) (kv + dv)) v0 (kv + dv - natMin (ku + du) (kv + dv))
        rwa [hi] at this
      dsimp only [Prod.fst, Prod.snd]; refine ite_elim (fun _ => ite_elim (fun _ => h1) (fun _ => h1)) (fun _ => h1)

private theorem lvlIsEquiv_wm (st : WmState) (a b : LevelId) (f : Nat) :
    WmEq st.wm (lvlIsEquiv st a b f) := by
  unfold lvlIsEquiv
  refine ite_elim (fun _ => rfl) (fun _ => ?_)
  have h1 := (lvlLeq_mutual_wm f).2 st a 0 b 0
  rcases hr : lvlLeqCore f st a 0 b 0 with ⟨st1, ok1⟩
  rw [hr] at h1
  dsimp only
  refine ite_elim (fun _ => h1) (fun _ => ((lvlLeq_mutual_wm f).2 st1 b 0 a 0).trans h1)

private theorem wmIotaCheckLvls_wm (cH rH : ExprId) (n off : Nat) :
    ∀ (rem j : Nat) (st : WmState), WmEq st.wm (wmIotaCheckLvls cH rH n off rem j st)
  | 0, _, _ => rfl
  | rem + 1, j, st => by
    unfold wmIotaCheckLvls
    refine ite_elim (fun _ => rfl) (fun _ => ?_)
    dsimp only
    have h1 := lvlIsEquiv_wm st (st.arena.exprConstLvlAt cH j) (st.arena.exprConstLvlAt rH (off + j)) 64
    rcases hr : lvlIsEquiv st (st.arena.exprConstLvlAt cH j) (st.arena.exprConstLvlAt rH (off + j)) 64 with ⟨st1, ok⟩
    rw [hr] at h1
    dsimp only
    refine ite_elim (fun _ => h1) (fun _ => (wmIotaCheckLvls_wm cH rH n off rem (j + 1) st1).trans h1)

private theorem wmDelta_envKept (st : WmState) (e : ExprId) (f : Nat) :
    WmEK st.wm (wmDelta st e f) := by
  unfold wmDelta
  refine ite_elim (fun _ => .refl _) (fun _ => ite_elim (fun _ => .refl _) (fun _ => ite_elim (fun _ => .refl _) (fun _ => ite_elim (fun _ => .refl _) (fun _ => ?_))))
  generalize hst1 : st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 e) + 1) = st1
  have hw1 : st1.wm = st.wm := hst1 ▸ wmNoteReadLim_wm st _
  refine ite_elim (fun _ => by change WmEnvKept st.wm st1.wm; rw [hw1]; exact .refl _) (fun _ => ?_)
  have hp := pushConstLvlsLoop_envFields st1.arena e (st.arena.exprConstLvlCount e) (st.arena.exprConstLvlCount e) 0 st1.wm
  rcases hr : pushConstLvlsLoop st1.arena e (st.arena.exprConstLvlCount e) (st.arena.exprConstLvlCount e) 0 st1.wm with ⟨wm1, ok⟩
  rw [hr, hw1] at hp
  have h1 : WmEnvKept st.wm wm1 := wmEnvKept_of_fields hp.1 hp.2.1 hp.2.2
  dsimp only
  refine ite_elim (fun _ => h1) (fun _ => ?_)
  rcases hri : exprInstLevels wm1 st1.wm.lvlSp (UInt32.ofNat (st.arena.exprConstLvlCount e)) st1.curEpoch f st1.arena (st.arena.env.consts.valAt (st.arena.exprArg0 e)) with ⟨a1, res⟩
  exact h1

private theorem wmNatOpEval_envKept (st : WmState) (cid : ConstId) (n1 n2 : Nat) :
    WmEK st.wm (wmNatOpEval st cid n1 n2) := by
  unfold wmNatOpEval
  repeat
    refine ite_elim (fun _ => ?_) (fun _ => ?_)
    · first
      | exact wmEK_arena_prod (.refl _) _
      | exact ite_elim (fun _ => .refl _) (fun _ => wmEK_arena_prod (.refl _) _)
      | exact .refl _
  exact .refl _

private theorem wmProjAfterNote_envKept (fLvl fBody : Nat) (st1 : WmState)
    (cs : ConstSoA) (pt : ProjTableSoA) (ti : Nat)
    (fieldIdx ctorCid numParams numLvls ctorArgBase cHead cArity ab pb : UInt32) :
    WmEK st1.wm (wmProjAfterNote fLvl fBody st1 cs pt ti fieldIdx ctorCid numParams numLvls
      ctorArgBase cHead cArity ab pb) := by
  unfold wmProjAfterNote
  have hp := pushConstLvlsLoop_envFields st1.arena cHead numLvls.toNat numLvls.toNat 0 st1.wm
  rcases hrp : pushConstLvlsLoop st1.arena cHead numLvls.toNat numLvls.toNat 0 st1.wm with ⟨wm2, okL⟩
  rw [hrp] at hp
  have he2 : WmEnvKept st1.wm wm2 := wmEnvKept_of_fields hp.1 hp.2.1 hp.2.2
  dsimp only
  refine ite_elim (fun _ => he2) (fun _ => ?_)
  rcases hrf : (if !st1.arena.lvlIsAlwaysZero ((pt.structSort.getD ti 0) ||| 0) then (st1.arena, true)
      else
        let gIdx := ((pt.guardStart.getD ti 0) ||| 0).toNat + fieldIdx.toNat
        let guardLvl := (pt.guards.getD gIdx 0) ||| 0
        let (aG, instG) := lvlInstFromBufGo wm2 st1.wm.lvlSp numLvls st1.curEpoch fLvl st1.arena guardLvl
        if isSentinel32 instG then (aG, false) else (aG, aG.lvlIsAlwaysZero instG)) with ⟨a1, fireOk⟩
  dsimp only
  refine ite_elim (fun _ => he2) (fun _ => ?_)
  refine ite_elim (fun _ => he2) (fun _ => ?_)
  rcases hri : exprInstLevels wm2 st1.wm.lvlSp numLvls st1.curEpoch fBody a1 (cs.typeIdAt ctorCid) with ⟨a2, cti⟩
  dsimp only
  refine ite_elim (fun _ => he2) (fun _ => he2)

private theorem wmProj_envKept (st : WmState) (sCid fIdx scr ab pb : UInt32) :
    WmEK st.wm (wmProj st sCid fIdx scr ab pb) := by
  unfold wmProj wmProjCore
  refine ite_elim (fun _ => .refl _) (fun _ => ite_elim (fun _ => .refl _) (fun _ => ite_elim (fun _ => .refl _) (fun _ => ?_)))
  have hu := unwindAppToStackLoop_envFields st.arena 1024 st.wm scr
  rcases hru : unwindAppToStackLoop st.arena 1024 st.wm scr with ⟨wm1, cHead, okU⟩
  rw [hru] at hu
  have he1 : WmEnvKept st.wm wm1 := wmEnvKept_of_fields hu.1 hu.2.1 hu.2.2
  dsimp only
  refine ite_elim (fun _ => he1) (fun _ => ite_elim (fun _ => he1) (fun _ => ?_))
  refine he1.trans ?_
  have h := wmProjAfterNote_envKept 64 512
    ({ st with wm := wm1 }.noteReadLim (u32Max (st.arena.env.consts.declLimitAt sCid + 1)
      (st.arena.env.consts.declLimitAt ((st.arena.env.projTbls.ctorCid.getD (st.arena.env.consts.aux1At sCid).toNat 0) ||| 0) + 1)))
    st.arena.env.consts st.arena.env.projTbls (st.arena.env.consts.aux1At sCid).toNat fIdx
    ((st.arena.env.projTbls.ctorCid.getD (st.arena.env.consts.aux1At sCid).toNat 0) ||| 0)
    ((st.arena.env.projTbls.numParams.getD (st.arena.env.consts.aux1At sCid).toNat 0) ||| 0)
    ((st.arena.env.projTbls.numLvls.getD (st.arena.env.consts.aux1At sCid).toNat 0) ||| 0)
    st.wm.argSp cHead (wm1.argSp - st.wm.argSp) ab pb
  rwa [wmNoteReadLim_wm] at h

private theorem wmIotaAfterCtorTy_envKept (st4 : WmState) (a3 : ConIxArena) (wm5 : WmArea)
    (rhsInst recTyInst ctorTyInst majPrep majorIdx rulePrefix needArgs
     recTop majArgBase majArity ctorParams nfields rFlags outerArgBase outerProjBase : UInt32) :
    WmEK wm5 (wmIotaAfterCtorTy st4 a3 wm5 rhsInst recTyInst ctorTyInst majPrep majorIdx
      rulePrefix needArgs recTop majArgBase majArity ctorParams nfields rFlags
      outerArgBase outerProjBase) := by
  unfold wmIotaAfterCtorTy
  split
  refine ite_elim (fun _ => .refl _) (fun _ => ?_)
  split
  refine ite_elim (fun _ => .refl _) (fun _ => ?_)
  dsimp only
  refine ite_elim (fun _ => .refl _) (fun _ => .refl _)

private theorem wmIotaAfterRec_envKept (fInst : Nat) (st4 : WmState) (cs : ConstSoA) (a2 : ConIxArena)
    (wm3 : WmArea) (cHead rhsInst recTyInst majPrep ctorCid majorIdx rulePrefix needArgs ctorNumLvls
     recTop majArgBase majArity ctorParams nfields rFlags lvlBase outerArgBase outerProjBase : UInt32) :
    WmEK wm3 (wmIotaAfterRec fInst st4 cs a2 wm3 cHead rhsInst recTyInst majPrep ctorCid majorIdx
      rulePrefix needArgs ctorNumLvls recTop majArgBase majArity ctorParams nfields rFlags lvlBase
      outerArgBase outerProjBase) := by
  unfold wmIotaAfterRec
  have hp2 := pushConstLvlsLoop_envFields a2 cHead ctorNumLvls.toNat ctorNumLvls.toNat 0 wm3
  split; rename_i wm4 okCL hcl
  rw [hcl] at hp2
  have he2 : WmEnvKept wm3 wm4 := wmEnvKept_of_fields hp2.1 hp2.2.1 hp2.2.2
  refine ite_elim (fun _ => he2) (fun _ => ?_)
  split
  refine ite_elim (fun _ => he2) (fun _ => ?_)
  exact he2.trans (wmIotaAfterCtorTy_envKept st4 _ (wm4.setLvlSp lvlBase) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

private theorem wmIotaAfterCtor_envKept (fInst : Nat) (st3 : WmState) (cs : ConstSoA)
    (recHead cHead majPrep recCid ctorCid majorIdx rulePrefix needArgs numLvls ctorNumLvls
     recTop majArgBase majArity ctorParams nfields rFlags rhsRaw outerArgBase outerProjBase : UInt32)
    (lvlOff : Nat) :
    WmEK st3.wm (wmIotaAfterCtor fInst st3 cs recHead cHead majPrep recCid ctorCid majorIdx rulePrefix
      needArgs numLvls ctorNumLvls recTop majArgBase majArity ctorParams nfields rFlags rhsRaw
      outerArgBase outerProjBase lvlOff) := by
  unfold wmIotaAfterCtor
  have hcl := wmIotaCheckLvls_wm cHead recHead ctorNumLvls.toNat lvlOff ctorNumLvls.toNat 0 st3
  split; rename_i st4 lvlsOk hrcl
  rw [hrcl] at hcl
  refine ite_elim (fun _ => by change WmEnvKept st3.wm (st4.wm.setArgSp majArgBase); dsimp only [WmArea.setArgSp]; rw [hcl]; exact .refl _) (fun _ => ?_)
  have hp1 := pushConstLvlsLoop_envFields st4.arena recHead numLvls.toNat numLvls.toNat 0 st4.wm
  split; rename_i wm2 okRL hrp1
  rw [hrp1, hcl] at hp1
  have he1 : WmEnvKept st3.wm wm2 := wmEnvKept_of_fields hp1.1 hp1.2.1 hp1.2.2
  refine ite_elim (fun _ => he1) (fun _ => ?_)
  split
  refine ite_elim (fun _ => he1) (fun _ => ?_)
  split
  refine ite_elim (fun _ => he1) (fun _ => ?_)
  exact he1.trans (wmIotaAfterRec_envKept fInst st4 cs _ (wm2.setLvlSp st4.wm.lvlSp) cHead _ _ majPrep ctorCid majorIdx
    rulePrefix needArgs ctorNumLvls recTop majArgBase majArity ctorParams nfields rFlags _
    outerArgBase outerProjBase)

private theorem wmNatLitToCtor_wm (st : WmState) (e : ExprId) :
    WmEq st.wm (wmNatLitToCtor st e) := by
  unfold wmNatLitToCtor
  refine ite_elim (fun _ => rfl) (fun _ => ?_)
  generalize hst1 : st.noteReadLim (st.arena.env.consts.declLimitAt cidNatSucc + 1) = st1
  have hw1 : st1.wm = st.wm := hst1 ▸ wmNoteReadLim_wm st _
  cases st.arena.exprNatVal e with
  | zero =>
    dsimp only
    rcases st1.arena.mkConst0 cidNatZero st1.curEpoch with ⟨a1, r⟩
    exact hw1
  | succ k =>
    dsimp only
    rcases st1.arena.mkConst0 cidNatSucc st1.curEpoch with ⟨a1, sHead⟩
    dsimp only
    refine ite_elim (fun _ => hw1) (fun _ => ?_)
    rcases a1.mkNatLit k st1.curEpoch with ⟨a2, kLit⟩
    dsimp only
    refine ite_elim (fun _ => hw1) (fun _ => ?_)
    rcases a2.mkApp sHead kLit st1.curEpoch with ⟨a3, r⟩
    exact hw1

private theorem wmIotaAfterMajor_envKept (fUnw fInst : Nat) (st1 : WmState) (cs : ConstSoA)
    (recHead majW recCid majorIdx rulePrefix needArgs numLvls recTop outerArgBase outerProjBase : UInt32) :
    WmEK st1.wm (wmIotaAfterMajor fUnw fInst st1 cs recHead majW recCid majorIdx rulePrefix
      needArgs numLvls recTop outerArgBase outerProjBase) := by
  unfold wmIotaAfterMajor
  have h2 := wmNatLitToCtor_wm st1 majW
  rcases hnc : wmNatLitToCtor st1 majW with ⟨st2, majPrep⟩
  rw [hnc] at h2
  dsimp only
  refine ite_elim (fun _ => by change WmEnvKept st1.wm st2.wm; rw [h2]; exact .refl _) (fun _ => ?_)
  have hu := unwindAppToStackLoop_envFields st2.arena fUnw st2.wm majPrep
  rcases hru : unwindAppToStackLoop st2.arena fUnw st2.wm majPrep with ⟨wm1, cHead, okU⟩
  rw [hru, h2] at hu
  have he1 : WmEnvKept st1.wm wm1 := wmEnvKept_of_fields hu.1 hu.2.1 hu.2.2
  dsimp only
  refine ite_elim (fun _ => he1) (fun _ => ite_elim (fun _ => he1) (fun _ => ite_elim (fun _ => he1) (fun _ => ?_)))
  refine ite_elim (fun _ => he1) (fun _ => ite_elim (fun _ => he1) (fun _ => ite_elim (fun _ => he1) (fun _ => ite_elim (fun _ => he1) (fun _ => ?_))))
  refine he1.trans ?_
  have h := wmIotaAfterCtor_envKept fInst
    ({ st2 with wm := wm1 }.noteReadLim (cs.declLimitAt (st2.arena.exprArg0 cHead) + 1))
    cs recHead cHead majPrep recCid (st2.arena.exprArg0 cHead) majorIdx rulePrefix needArgs numLvls
    (cmetaNumLvls (cs.meta0At (st2.arena.exprArg0 cHead))) recTop st2.wm.argSp (wm1.argSp - st2.wm.argSp)
    ((st2.arena.env.recRules.ctorParams.getD (findRecRuleLoop st2.arena.env.recRules (st2.arena.exprArg0 cHead) (recRulesCount (cs.aux1At recCid)) (recRulesStart (cs.aux1At recCid))).toNat 0) ||| 0)
    ((st2.arena.env.recRules.nfields.getD (findRecRuleLoop st2.arena.env.recRules (st2.arena.exprArg0 cHead) (recRulesCount (cs.aux1At recCid)) (recRulesStart (cs.aux1At recCid))).toNat 0) ||| 0)
    ((st2.arena.env.recRules.flags.getD (findRecRuleLoop st2.arena.env.recRules (st2.arena.exprArg0 cHead) (recRulesCount (cs.aux1At recCid)) (recRulesStart (cs.aux1At recCid))).toNat 0) ||| 0)
    ((st2.arena.env.recRules.rhs.getD (findRecRuleLoop st2.arena.env.recRules (st2.arena.exprArg0 cHead) (recRulesCount (cs.aux1At recCid)) (recRulesStart (cs.aux1At recCid))).toNat nullHandle) ||| 0)
    outerArgBase outerProjBase (numLvls.toNat - (cmetaNumLvls (cs.meta0At (st2.arena.exprArg0 cHead))).toNat)
  rwa [wmNoteReadLim_wm] at h

private theorem wmMutual_envKept : ∀ fuel : Nat,
    (∀ st h n, WmEK st.wm (wmNatLit fuel st h n)) ∧
    (∀ st h n ab pb, WmEK st.wm (wmIota fuel st h n ab pb)) ∧
    (∀ az st c ab pb, WmEK st.wm (wmFinishStuck fuel az st c ab pb)) ∧
    (∀ dd az st c ab pb, WmEK st.wm (wmRunLoop fuel dd az st c ab pb))
  | 0 => ⟨fun _ _ _ => by rw [wmNatLit_zero]; exact .refl _,
          fun _ _ _ _ _ => by rw [wmIota_zero]; exact .refl _,
          fun _ _ _ _ _ => by rw [wmFinishStuck_zero]; exact .refl _,
          fun _ _ _ _ _ _ => by rw [wmRunLoop_zero]; exact .refl _⟩
  | fuel + 1 => by
    obtain ⟨ihNat, ihIota, ihFin, ihRun⟩ := wmMutual_envKept fuel
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro st h n
      rw [wmNatLit_succ]
      refine ite_elim (fun _ => .refl _) (fun _ => ?_)
      refine ite_elim (fun _ => ?_) (fun _ => ?_)
      · rcases hr0 : wmRunLoop fuel true false st (st.wm.argAt (st.wm.argSp - 1)) st.wm.argSp st.wm.projSp with ⟨st1, r0⟩
        have h1 : WmEnvKept st.wm st1.wm := by have := ihRun true false st (st.wm.argAt (st.wm.argSp - 1)) st.wm.argSp st.wm.projSp; rwa [hr0] at this
        rw [prod_casesOn_mk]
        cases r0 with
        | done w0 =>
          dsimp only
          cases wmRawNatLit? st1.arena w0 with
          | none => exact h1
          | some k =>
            dsimp only
            rcases hmk : (st1.noteReadLim (st1.arena.env.consts.declLimitAt cidNatSucc + 1)).arena.mkNatLit (k + 1)
                (st1.noteReadLim (st1.arena.env.consts.declLimitAt cidNatSucc + 1)).curEpoch with ⟨a1, res⟩
            dsimp only [Prod.fst, Prod.snd]
            refine ite_elim
              (fun _ => by change WmEnvKept st.wm (st1.noteReadLim _).wm; rwa [wmNoteReadLim_wm])
              (fun _ => by change WmEnvKept st.wm ((st1.noteReadLim _).wm.setArgSp _); dsimp only [WmArea.setArgSp]; rwa [wmNoteReadLim_wm])
        | _ => exact h1
      · refine ite_elim (fun _ => .refl _) (fun _ => ite_elim (fun _ => .refl _) (fun _ => ?_))
        refine ite_elim (fun _ => ?_) (fun _ => ite_elim (fun _ => ?_) (fun _ => .refl _))
        · rcases hr0 : wmRunLoop fuel true false st (st.wm.argAt (st.wm.argSp - 1)) st.wm.argSp st.wm.projSp with ⟨st1, r0⟩
          have h1 : WmEnvKept st.wm st1.wm := by have := ihRun true false st (st.wm.argAt (st.wm.argSp - 1)) st.wm.argSp st.wm.projSp; rwa [hr0] at this
          rw [prod_casesOn_mk]
          cases r0 with
          | done w0 =>
            dsimp only
            cases wmRawNatLit? st1.arena w0 with
            | none => exact h1
            | some k =>
              dsimp only
              have hev := wmNatOpEval_envKept (st1.noteReadLim (st1.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)) (st.arena.exprArg0 h) k 0
              rcases hrev : wmNatOpEval (st1.noteReadLim (st1.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)) (st.arena.exprArg0 h) k 0 with ⟨st3, res⟩
              rw [hrev, wmNoteReadLim_wm] at hev
              dsimp only [Prod.fst, Prod.snd]
              refine ite_elim (fun _ => h1.trans hev) (fun _ => h1.trans hev)
          | _ => exact h1
        · rcases hr0 : wmRunLoop fuel true false st (st.wm.argAt (st.wm.argSp - 1)) st.wm.argSp st.wm.projSp with ⟨st1, r0⟩
          have h1 : WmEnvKept st.wm st1.wm := by have := ihRun true false st (st.wm.argAt (st.wm.argSp - 1)) st.wm.argSp st.wm.projSp; rwa [hr0] at this
          rw [prod_casesOn_mk]
          cases r0 with
          | done w0 =>
            dsimp only
            cases wmRawNatLit? st1.arena w0 with
            | none => exact h1
            | some k1 =>
              dsimp only
              rcases hr1 : wmRunLoop fuel true false st1 (st.wm.argAt (st.wm.argSp - 2)) st1.wm.argSp st1.wm.projSp with ⟨st2, r1⟩
              have h2 : WmEnvKept st1.wm st2.wm := by have := ihRun true false st1 (st.wm.argAt (st.wm.argSp - 2)) st1.wm.argSp st1.wm.projSp; rwa [hr1] at this
              dsimp only [Prod.fst, Prod.snd]
              cases r1 with
              | done w1 =>
                dsimp only
                cases wmRawNatLit? st2.arena w1 with
                | none => exact h1.trans h2
                | some k2 =>
                  dsimp only
                  have hev := wmNatOpEval_envKept (st2.noteReadLim (st2.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)) (st.arena.exprArg0 h) k1 k2
                  rcases hrev : wmNatOpEval (st2.noteReadLim (st2.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)) (st.arena.exprArg0 h) k1 k2 with ⟨st4, res⟩
                  rw [hrev, wmNoteReadLim_wm] at hev
                  dsimp only [Prod.fst, Prod.snd]
                  refine ite_elim (fun _ => (h1.trans h2).trans hev) (fun _ => (h1.trans h2).trans hev)
              | _ => exact h1.trans h2
          | _ => exact h1
    · intro st h n ab pb
      rw [wmIota_succ]
      refine ite_elim (fun _ => .refl _) (fun _ => ite_elim (fun _ => .refl _) (fun _ => ite_elim (fun _ => .refl _) (fun _ => ?_)))
      dsimp only
      have hw0 : (st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)).wm = st.wm := wmNoteReadLim_wm st _
      have hrun := ihRun true false (st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1))
          ((st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)).wm.argAt
            ((st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)).wm.argSp - 1 - hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 h))))
          (st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)).wm.argSp
          (st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)).wm.projSp
      rcases hr0 : wmRunLoop fuel true false (st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1))
          ((st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)).wm.argAt
            ((st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)).wm.argSp - 1 - hi16 (st.arena.env.consts.aux0At (st.arena.exprArg0 h))))
          (st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)).wm.argSp
          (st.noteReadLim (st.arena.env.consts.declLimitAt (st.arena.exprArg0 h) + 1)).wm.projSp with ⟨st1, rMaj⟩
      rw [hr0, hw0] at hrun
      try rw [prod_casesOn_mk]
      dsimp only [Prod.fst, Prod.snd]
      cases rMaj with
      | done majW =>
        exact hrun.trans (wmIotaAfterMajor_envKept 1024 512 st1 st.arena.env.consts h majW _ _ _ _ _ _ ab pb)
      | _ => exact hrun
    · intro az st cur ab pb
      rw [wmFinishStuck_succ]
      rcases hrb : rebuildArgsLoop ab st.curEpoch 1024 st.arena st.wm cur with ⟨a1, wm1, rebuilt⟩
      have h1 : WmEnvKept st.wm wm1 := by
        have hf := rebuildArgsLoop_envFields ab st.curEpoch 1024 st.arena st.wm cur
        rw [hrb] at hf; exact wmEnvKept_of_fields hf.1 hf.2.1 hf.2.2
      rw [prod_casesOn_mk, prod_casesOn_mk]
      refine ite_elim (fun _ => h1) (fun _ => ite_elim (fun _ => ?_) (fun _ => h1))
      let wm2 := wm1.setProjSp (wm1.projSp - (1 : UInt32))
      rcases hrp : wmProj { st with arena := a1, wm := wm2 }
          (wm1.projStruct.getD (wm1.projSp - 1).toNat 0 ||| 0)
          ((wm1.projField.getD (wm1.projSp - 1).toNat 0 ||| 0) &&& 2147483647) rebuilt
          (wm1.projArgMark.getD (wm1.projSp - 1).toNat 0 ||| 0) pb with ⟨stP, pRes⟩
      have h2 : WmEnvKept wm1 stP.wm := by
        have := wmProj_envKept { st with arena := a1, wm := wm2 }
          (wm1.projStruct.getD (wm1.projSp - 1).toNat 0 ||| 0)
          ((wm1.projField.getD (wm1.projSp - 1).toNat 0 ||| 0) &&& 2147483647) rebuilt
          (wm1.projArgMark.getD (wm1.projSp - 1).toNat 0 ||| 0) pb
        rw [hrp] at this; exact this
      dsimp only [Prod.fst, Prod.snd]
      cases pRes with
      | done val =>
        refine ite_elim (fun _ => (h1.trans h2).trans (ihRun _ az stP val _ pb)) (fun _ => ?_)
        rcases hmp : stP.arena.mkProj (wm1.projStruct.getD (wm1.projSp - 1).toNat 0 ||| 0)
            ((wm1.projField.getD (wm1.projSp - 1).toNat 0 ||| 0) &&& 2147483647) rebuilt stP.curEpoch with ⟨a2, sp⟩
        dsimp only [Prod.fst, Prod.snd]
        refine ite_elim (fun _ => h1.trans h2) (fun _ => (h1.trans h2).trans (ihFin az { stP with arena := a2 } sp _ pb))
      | needProjCert _ _ _ _ _ _ => exact h1.trans h2
      | _ => exact h1.trans h2
    · intro dd az st cur ab pb
      rw [wmRunLoop_succ]
      refine ite_elim (fun _ => .refl _) (fun _ => ?_)
      refine ite_elim (fun _ => ?_) (fun _ => ?_)
      · rcases hp : st.wm.pushArg (st.arena.exprArg1 cur) with ⟨wm1, ok⟩
        have h1 : WmEnvKept st.wm wm1 := by
          unfold WmArea.pushArg at hp; split at hp <;> (rcases Prod.mk.inj hp with ⟨rfl, _⟩; exact .refl _)
        rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => h1.trans (ihRun dd az { st with wm := wm1 } (st.arena.exprArg0 cur) ab pb))
      refine ite_elim (fun _ => ?_) (fun _ => ?_)
      · refine ite_elim (fun _ => .refl _) (fun _ => ?_)
        rcases hp : st.wm.pushProj (st.arena.exprArg0 cur)
            ((st.arena.extra0At (st.arena.exprArg1 cur)) ||| (if dd = true then (2147483648 : UInt32) else (0 : UInt32))) ab with ⟨wm1, ok⟩
        have h1 : WmEnvKept st.wm wm1 := by
          unfold WmArea.pushProj at hp; split at hp <;> (rcases Prod.mk.inj hp with ⟨rfl, _⟩; exact .refl _)
        rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => h1.trans (ihRun true az { st with wm := wm1 } (st.arena.extra1At (st.arena.exprArg1 cur)) wm1.argSp pb))
      refine ite_elim (fun _ => ?_) (fun _ => ?_)
      · rcases hrz : wmZeta st cur az 1024 with ⟨st1, rZ⟩
        have h1 : WmEnvKept st.wm st1.wm := by have := wmZeta_envKept st cur az 1024; rwa [hrz] at this
        rw [prod_casesOn_mk]; cases rZ with
        | done red => exact h1.trans (ihRun dd az st1 red ab pb)
        | _ => exact h1
      refine ite_elim (fun _ => ?_) (fun _ => ?_)
      · rcases hp : st.wm.popArg with ⟨wm1, arg⟩
        have h1 : WmEnvKept st.wm wm1 := by
          unfold WmArea.popArg at hp; split at hp <;> (rcases Prod.mk.inj hp with ⟨rfl, _⟩; exact .refl _)
        rw [prod_casesOn_mk]
        rcases hrb : wmBeta { st with wm := wm1 } cur arg ab pb 1024 with ⟨st1, rB⟩
        have h2 : WmEnvKept wm1 st1.wm := by have := wmBeta_envKept { st with wm := wm1 } cur arg ab pb 1024; rwa [hrb] at this
        dsimp only [Prod.fst, Prod.snd]; cases rB with
        | done red => exact (h1.trans h2).trans (ihRun dd az st1 red ab pb)
        | _ => exact h1.trans h2
      refine ite_elim (fun _ => ?_) (fun _ => ihFin az st cur ab pb)
      · rcases hrn : (if (st.wm.argSp - ab != 0) = true then wmNatLit fuel st cur (st.wm.argSp - ab) else (st, notFound32)) with ⟨stN, nRes⟩
        have h1 : WmEnvKept st.wm stN.wm := by
          have : WmEK st.wm (if (st.wm.argSp - ab != 0) = true then wmNatLit fuel st cur (st.wm.argSp - ab) else (st, notFound32)) :=
            ite_elim (fun _ => ihNat st cur (st.wm.argSp - ab)) (fun _ => .refl _)
          rwa [hrn] at this
        rw [prod_casesOn_mk]; refine ite_elim (fun _ => h1) (fun _ => ?_)
        refine ite_elim (fun _ => h1.trans (ihRun dd az stN nRes ab pb)) (fun _ => ?_)
        rcases hri : (if (cmetaKind (stN.arena.env.consts.meta0At (stN.arena.exprArg0 cur)) == ckindRec && st.wm.argSp - ab != 0) = true then wmIota fuel stN cur (st.wm.argSp - ab) ab pb else (stN, .done nullHandle)) with ⟨stI, iRes⟩
        have h2 : WmEnvKept stN.wm stI.wm := by
          have : WmEK stN.wm (if (cmetaKind (stN.arena.env.consts.meta0At (stN.arena.exprArg0 cur)) == ckindRec && st.wm.argSp - ab != 0) = true then wmIota fuel stN cur (st.wm.argSp - ab) ab pb else (stN, .done nullHandle)) :=
            ite_elim (fun _ => ihIota stN cur (st.wm.argSp - ab) ab pb) (fun _ => .refl _)
          rwa [hri] at this
        rw [prod_casesOn_mk]; cases iRes with
        | done rIota =>
          refine ite_elim (fun _ => (h1.trans h2).trans (ihRun dd az stI rIota ab pb)) (fun _ => ?_)
          rcases hrd : (if dd = true then wmDelta stI cur 1024 else (stI, notFound32)) with ⟨stD, dRes⟩
          have h3 : WmEnvKept stI.wm stD.wm := by
            have : WmEK stI.wm (if dd = true then wmDelta stI cur 1024 else (stI, notFound32)) :=
              ite_elim (fun _ => wmDelta_envKept stI cur 1024) (fun _ => .refl _)
            rwa [hrd] at this
          rw [prod_casesOn_mk]; refine ite_elim (fun _ => (h1.trans h2).trans h3) (fun _ => ?_)
          refine ite_elim (fun _ => ((h1.trans h2).trans h3).trans (ihRun dd az stD dRes ab pb))
            (fun _ => ((h1.trans h2).trans h3).trans (ihFin az stD cur ab pb))
        | _ => exact h1.trans h2

/-- Unconditional LIFO preservation of `WmArea.envExprs`, `envSp`, and `envCap` across `wmRunLoop`. -/
theorem wmRunLoop_preserves_env (fuel : Nat) (doDelta allowZeta : Bool) (st : WmState)
    (cur argBase projBase : UInt32) :
    WmEnvKept st.wm (wmRunLoop fuel doDelta allowZeta st cur argBase projBase).1.wm :=
  (wmMutual_envKept fuel).2.2.2 doDelta allowZeta st cur argBase projBase

end Ix.ConIx.Verify


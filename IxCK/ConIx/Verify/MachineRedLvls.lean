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

theorem u32_testBit_iff_getLsbD (x : UInt32) (i : Nat) :
    x.toBitVec.getLsbD i = Nat.testBit x.toNat i := by
  rw [BitVec.getLsbD, UInt32.toNat_toBitVec]

theorem u32_shiftLeft_getLsbD (x y : UInt32) {i : Nat} (hi : i < 32) :
    (x <<< y).toBitVec.getLsbD i =
      (decide (y.toNat % 32 ≤ i) && x.toBitVec.getLsbD (i - y.toNat % 32)) := by
  rw [BitVec.getLsbD, UInt32.toNat_toBitVec, UInt32.toNat_shiftLeft,
      Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft,
      BitVec.getLsbD, UInt32.toNat_toBitVec]

theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem u32_ofNat_toNat {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem u8_ofNat_toNat {n : Nat} (h : n < 2 ^ 8) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem u32_sub_toNat {a b : UInt32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt32.toNat_sub_of_le a b (UInt32.le_iff_toNat_le.mpr h)

theorem isSentinel32_fallback : isSentinel32 fallbackSentinel32 = true := by decide

theorem eq_false_of_not_eq_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b with | false => rfl | true => exact absurd rfl h

private theorem eq_true_of_not_eq_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b with | true => rfl | false => exact absurd rfl h

theorem u32_and_mask_lt_m {x m : UInt32} {k : Nat} (hm : m.toNat = 2 ^ k - 1) (hx : x.toNat < 2 ^ k) :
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

theorem lvlDenotes_restrict {a a' : ConIxArena} (hext : ArenaExt a a')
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
  refine EpochMap64.insertSession_inv hc (fun _ _ => ?_)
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

theorem lvlLeqSplitParam_zero (st : WmState) (p u : LevelId) (ku : Nat) (v : LevelId) (kv : Nat) :
    lvlLeqSplitParam 0 st p u ku v kv = (st, false) := by
  delta lvlLeqSplitParam; rfl

theorem lvlLeqCore_zero (st : WmState) (u : LevelId) (ku : Nat) (v : LevelId) (kv : Nat) :
    lvlLeqCore 0 st u ku v kv = (st, false) := by
  delta lvlLeqCore; rfl

theorem prod_casesOn_mk {α β γ : Type _} (a : α) (b : β) (k : α → β → γ) :
    Prod.casesOn (motive := fun _ => γ) (a, b) k = k a b := rfl

theorem if_bool_true {α : Sort _} {b : Bool} {t e : α} (h : b = true) :
    (if b = true then t else e) = t := by rw [h]; rfl

theorem if_bool_false {α : Sort _} {b : Bool} {t e : α} (h : b = false) :
    (if b = true then t else e) = e := by rw [h]; rfl

theorem if_not_bool_false {α : Sort _} {b : Bool} {t e : α} (h : b = false) :
    (if (!b) = true then t else e) = t := by rw [h]; rfl

theorem if_not_bool_true {α : Sort _} {b : Bool} {t e : α} (h : b = true) :
    (if (!b) = true then t else e) = e := by rw [h]; rfl

theorem lvlLeqSplitParam_succ (fuel : Nat) (st : WmState) (p u : LevelId) (ku : Nat) (v : LevelId) (kv : Nat) :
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

def lvlLeqCoreInner (fSplit : WmState → UInt32 → LevelId → Nat → LevelId → Nat → WmState × Bool)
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

theorem lvlLeqCore_succ (fuel : Nat) (st : WmState) (uIn : LevelId) (kuIn : Nat) (vIn : LevelId) (kvIn : Nat) :
    lvlLeqCore (fuel + 1) st uIn kuIn vIn kvIn =
    (Prod.casesOn (peelLvlSucc st.arena uIn) fun u du =>
       Prod.casesOn (peelLvlSucc st.arena vIn) fun v dv =>
         let ku := (kuIn + du) - natMin (kuIn + du) (kvIn + dv)
         let kv := (kvIn + dv) - natMin (kuIn + du) (kvIn + dv)
         if (u == v) = true then (st, Nat.ble ku kv)
         else if ((st.arena.lvlTag u == ltagParam && st.arena.lvlTag v == ltagParam) &&
                  st.arena.lvlArg0 u == st.arena.lvlArg0 v) = true then (st, Nat.ble ku kv)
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
     else if ((st.arena.lvlTag u == ltagParam && st.arena.lvlTag v == ltagParam) &&
              st.arena.lvlArg0 u == st.arena.lvlArg0 v) = true then (st, Nat.ble ku kv)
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
    cases hpar : ((st.arena.lvlTag u == ltagParam && st.arena.lvlTag v == ltagParam) &&
                  st.arena.lvlArg0 u == st.arena.lvlArg0 v) with
    | true =>
      rw [if_bool_true rfl]
      have ⟨h12, harg⟩ := (Bool.and_eq_true _ _).mp hpar
      have ⟨htu, htv⟩ := (Bool.and_eq_true _ _).mp h12
      have htuE : st.arena.lvlTag u = ltagParam := (beqU32_eq_true _ _).mp htu
      have htvE : st.arena.lvlTag v = ltagParam := (beqU32_eq_true _ _).mp htv
      have hargE : st.arena.lvlArg0 u = st.arena.lvlArg0 v := (beqU32_eq_true _ _).mp harg
      have hLuLv : Lu' = Lv' := by
        cases hu with
        | param _ _ hp1 =>
          cases hv with
          | param _ _ hp2 => congr 1; rw [← hp1, ← hp2, hargE]
          | zero _ ht | succ _ ht _ | max _ ht _ _ | imax _ ht _ _ =>
            rw [htvE] at ht; exact absurd ht (by decide)
        | zero _ ht | succ _ ht _ | max _ ht _ _ | imax _ ht _ _ =>
          rw [htuE] at ht; exact absurd ht (by decide)
      subst hLuLv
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

theorem ite_elim_dc {α : Sort _} {P : α → Prop} {b : Bool} {t e : α}
    (ht : b = true → P t) (hf : b = false → P e) : P (if b = true then t else e) := by
  cases b with | true => exact ht rfl | false => exact hf rfl

theorem ite_elim {α : Sort _} {P : α → Prop} {b : Bool} {t e : α}
    (ht : b = true → P t) (hf : b = false → P e) : P (if b = true then t else e) := by
  cases b with | true => exact ht rfl | false => exact hf rfl

theorem ite_not_elim {α : Sort _} {P : α → Prop} {b : Bool} {t e : α}
    (hf : b = false → P t) (ht : b = true → P e) : P (if (!b) = true then t else e) := by
  cases b with | false => exact hf rfl | true => exact ht rfl

abbrev WmCachesEq {α : Type} (c : EpochMap32 × EpochMap32 × EpochMap64) (res : WmState × α) : Prop :=
  (res.1.rawWhnfC, res.1.deltaC, res.1.instC) = c

abbrev DcEq {α : Type} (dc : EpochMap32) (res : WmState × α) : Prop := res.1.deltaC = dc

private theorem lvlLeqCoreInner_caches
    {fSplit : WmState → UInt32 → LevelId → Nat → LevelId → Nat → WmState × Bool}
    {fCore : WmState → LevelId → Nat → LevelId → Nat → WmState × Bool}
    (hSplit : ∀ st p u ku v kv, WmCachesEq (st.rawWhnfC, st.deltaC, st.instC) (fSplit st p u ku v kv))
    (hCore : ∀ st u ku v kv, WmCachesEq (st.rawWhnfC, st.deltaC, st.instC) (fCore st u ku v kv))
    (st : WmState) (u : LevelId) (ku : Nat) (v : LevelId) (kv : Nat) :
    WmCachesEq (st.rawWhnfC, st.deltaC, st.instC) (lvlLeqCoreInner fSplit fCore st u ku v kv) := by
  unfold lvlLeqCoreInner
  refine ite_elim_dc (fun _ => ?_) (fun _ => ?_)
  · rcases hr : fCore st (st.arena.lvlArg0 u) ku v kv with ⟨st1, ok1⟩
    have h1 : (st1.rawWhnfC, st1.deltaC, st1.instC) = (st.rawWhnfC, st.deltaC, st.instC) := by
      have := hCore st (st.arena.lvlArg0 u) ku v kv; rwa [hr] at this
    rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => h1) (fun _ => (hCore st1 _ ku v kv).trans h1)
  refine ite_elim_dc (fun _ => ?_) (fun _ => ?_)
  · refine ite_elim_dc (fun _ => hCore st 0 ku v kv) (fun _ => ?_)
    refine ite_elim_dc (fun _ => ?_) (fun _ => ?_)
    · rcases hr : fCore st (st.arena.lvlArg0 u) ku v kv with ⟨st1, ok1⟩
      have h1 : (st1.rawWhnfC, st1.deltaC, st1.instC) = (st.rawWhnfC, st.deltaC, st.instC) := by
        have := hCore st (st.arena.lvlArg0 u) ku v kv; rwa [hr] at this
      rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => h1) (fun _ => (hCore st1 _ ku v kv).trans h1)
    refine ite_elim_dc (fun _ => hSplit st _ u ku v kv) (fun _ => ?_)
    refine ite_elim_dc (fun _ => ?_) (fun _ => ?_)
    · rcases hr1 : st.arena.mkLvlIMax (st.arena.lvlArg0 u) (st.arena.lvlArg0 (st.arena.lvlArg1 u)) st.curEpoch with ⟨a1, ia⟩
      rw [prod_casesOn_mk]
      rcases hr2 : a1.mkLvlIMax (st.arena.lvlArg0 u) (st.arena.lvlArg1 (st.arena.lvlArg1 u)) st.curEpoch with ⟨a2, ib⟩
      rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => rfl) (fun _ => ?_)
      rcases hrc : fCore { st with arena := a2 } ia ku v kv with ⟨st1, ok1⟩
      have h1 : (st1.rawWhnfC, st1.deltaC, st1.instC) = (st.rawWhnfC, st.deltaC, st.instC) := by
        have := hCore { st with arena := a2 } ia ku v kv; rwa [hrc] at this
      dsimp only [Prod.fst, Prod.snd]; refine ite_elim_dc (fun _ => h1) (fun _ => (hCore st1 ib ku v kv).trans h1)
    refine ite_elim_dc (fun _ => ?_) (fun _ => rfl)
    · rcases hr1 : st.arena.mkLvlIMax (st.arena.lvlArg0 u) (st.arena.lvlArg1 (st.arena.lvlArg1 u)) st.curEpoch with ⟨a1, ia⟩
      rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => rfl) (fun _ => ?_)
      rcases hrc : fCore { st with arena := a1 } ia ku v kv with ⟨st1, ok1⟩
      have h1 : (st1.rawWhnfC, st1.deltaC, st1.instC) = (st.rawWhnfC, st.deltaC, st.instC) := by
        have := hCore { st with arena := a1 } ia ku v kv; rwa [hrc] at this
      rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => h1) (fun _ => (hCore st1 _ ku v kv).trans h1)
  refine ite_elim_dc (fun _ => ?_) (fun _ => ?_)
  · rcases hr1 : fCore st u ku (st.arena.lvlArg0 v) kv with ⟨st1, ok1⟩
    have h1 : (st1.rawWhnfC, st1.deltaC, st1.instC) = (st.rawWhnfC, st.deltaC, st.instC) := by
      have := hCore st u ku (st.arena.lvlArg0 v) kv; rwa [hr1] at this
    rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => h1) (fun _ => ?_)
    rcases hr2 : fCore st1 u ku (st.arena.lvlArg1 v) kv with ⟨st2, ok2⟩
    have h2 : (st2.rawWhnfC, st2.deltaC, st2.instC) = (st1.rawWhnfC, st1.deltaC, st1.instC) := by
      have := hCore st1 u ku (st.arena.lvlArg1 v) kv; rwa [hr2] at this
    rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => h2.trans h1) (fun _ => ?_)
    refine ite_elim_dc (fun _ => h2.trans h1) (fun _ => (hSplit st2 _ u ku v kv).trans (h2.trans h1))
  refine ite_elim_dc (fun _ => ?_) (fun _ => rfl)
  · refine ite_elim_dc (fun _ => hCore st u ku 0 kv) (fun _ => ?_)
    refine ite_elim_dc (fun _ => ?_) (fun _ => ?_)
    · rcases hr1 : fCore st u ku (st.arena.lvlArg0 v) kv with ⟨st1, ok1⟩
      have h1 : (st1.rawWhnfC, st1.deltaC, st1.instC) = (st.rawWhnfC, st.deltaC, st.instC) := by
        have := hCore st u ku (st.arena.lvlArg0 v) kv; rwa [hr1] at this
      rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => h1) (fun _ => (hCore st1 u ku _ kv).trans h1)
    refine ite_elim_dc (fun _ => hSplit st _ u ku v kv) (fun _ => ?_)
    refine ite_elim_dc (fun _ => ?_) (fun _ => ?_)
    · rcases hr1 : st.arena.mkLvlIMax (st.arena.lvlArg0 v) (st.arena.lvlArg0 (st.arena.lvlArg1 v)) st.curEpoch with ⟨a1, ia⟩
      rw [prod_casesOn_mk]
      rcases hr2 : a1.mkLvlIMax (st.arena.lvlArg0 v) (st.arena.lvlArg1 (st.arena.lvlArg1 v)) st.curEpoch with ⟨a2, ib⟩
      rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => rfl) (fun _ => ?_)
      rcases hrc : fCore { st with arena := a2 } u ku ia kv with ⟨st1, ok1⟩
      have h1 : (st1.rawWhnfC, st1.deltaC, st1.instC) = (st.rawWhnfC, st.deltaC, st.instC) := by
        have := hCore { st with arena := a2 } u ku ia kv; rwa [hrc] at this
      dsimp only [Prod.fst, Prod.snd]; refine ite_elim_dc (fun _ => h1) (fun _ => (hCore st1 u ku ib kv).trans h1)
    refine ite_elim_dc (fun _ => ?_) (fun _ => rfl)
    · rcases hr1 : st.arena.mkLvlIMax (st.arena.lvlArg0 v) (st.arena.lvlArg1 (st.arena.lvlArg1 v)) st.curEpoch with ⟨a1, ia⟩
      rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => rfl) (fun _ => ?_)
      rcases hrc : fCore { st with arena := a1 } u ku ia kv with ⟨st1, ok1⟩
      have h1 : (st1.rawWhnfC, st1.deltaC, st1.instC) = (st.rawWhnfC, st.deltaC, st.instC) := by
        have := hCore { st with arena := a1 } u ku ia kv; rwa [hrc] at this
      rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => h1) (fun _ => (hCore st1 u ku _ kv).trans h1)

private theorem lvlLeq_mutual_caches : ∀ f : Nat,
    (∀ st p u ku v kv, WmCachesEq (st.rawWhnfC, st.deltaC, st.instC) (lvlLeqSplitParam f st p u ku v kv)) ∧
    (∀ st u ku v kv, WmCachesEq (st.rawWhnfC, st.deltaC, st.instC) (lvlLeqCore f st u ku v kv))
  | 0 => ⟨fun _ _ _ _ _ _ => by rw [lvlLeqSplitParam_zero], fun _ _ _ _ _ => by rw [lvlLeqCore_zero]⟩
  | f + 1 => by
    obtain ⟨ihS, ihC⟩ := lvlLeq_mutual_caches f
    refine ⟨fun st p u ku v kv => ?_, fun st u ku v kv => ?_⟩
    · rw [lvlLeqSplitParam_succ]
      rcases h1 : lvlSubstParamGo p 0 st.curEpoch 64 st.arena u with ⟨a1, uz⟩
      rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => rfl) (fun _ => ?_)
      rcases h2 : lvlSubstParamGo p 0 st.curEpoch 64 a1 v with ⟨a2, vz⟩
      rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => rfl) (fun _ => ?_)
      rcases hc1 : lvlLeqCore f { st with arena := a2 } uz ku vz kv with ⟨st1, okZ⟩
      have hdc1 : (st1.rawWhnfC, st1.deltaC, st1.instC) = (st.rawWhnfC, st.deltaC, st.instC) := by
        have := ihC { st with arena := a2 } uz ku vz kv; rwa [hc1] at this
      rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => hdc1) (fun _ => ?_)
      rcases h3 : st1.arena.mkLvlParam p st.curEpoch with ⟨a3, lp⟩
      rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => hdc1) (fun _ => ?_)
      rcases h4 : a3.mkLvlSucc lp st.curEpoch with ⟨a4, lps⟩
      rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => hdc1) (fun _ => ?_)
      rcases h5 : lvlSubstParamGo p lps st.curEpoch 64 a4 u with ⟨a5, us⟩
      rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => hdc1) (fun _ => ?_)
      rcases h6 : lvlSubstParamGo p lps st.curEpoch 64 a5 v with ⟨a6, vs⟩
      rw [prod_casesOn_mk]; refine ite_elim_dc (fun _ => hdc1) (fun _ => ?_)
      exact (ihC { st1 with arena := a6 } us ku vs kv).trans hdc1
    · rw [lvlLeqCore_succ]
      rcases hp1 : peelLvlSucc st.arena u with ⟨u0, du⟩
      rcases hp2 : peelLvlSucc st.arena v with ⟨v0, dv⟩
      rw [prod_casesOn_mk, prod_casesOn_mk]
      refine ite_elim_dc (fun _ => rfl) (fun _ => ite_elim_dc (fun _ => rfl) (fun _ => ite_elim_dc (fun _ => rfl) (fun _ => ite_elim_dc (fun _ => rfl) (fun _ => ?_))))
      refine ite_elim_dc (fun _ => rfl) (fun _ => ?_)
      rcases hi : lvlLeqCoreInner (lvlLeqSplitParam f) (lvlLeqCore f) st u0
          (ku + du - natMin (ku + du) (kv + dv)) v0 (kv + dv - natMin (ku + du) (kv + dv)) with ⟨st1, ok⟩
      have h1 : (st1.rawWhnfC, st1.deltaC, st1.instC) = (st.rawWhnfC, st.deltaC, st.instC) := by
        have := lvlLeqCoreInner_caches ihS ihC st u0 (ku + du - natMin (ku + du) (kv + dv)) v0 (kv + dv - natMin (ku + du) (kv + dv))
        rwa [hi] at this
      dsimp only [Prod.fst, Prod.snd]; refine ite_elim_dc (fun _ => ite_elim_dc (fun _ => h1) (fun _ => h1)) (fun _ => h1)

theorem lvlIsEquiv_caches (st : WmState) (a b : LevelId) (f : Nat) :
    WmCachesEq (st.rawWhnfC, st.deltaC, st.instC) (lvlIsEquiv st a b f) := by
  unfold lvlIsEquiv
  refine ite_elim_dc (fun _ => rfl) (fun _ => ?_)
  have h1 := (lvlLeq_mutual_caches f).2 st a 0 b 0
  rcases hr : lvlLeqCore f st a 0 b 0 with ⟨st1, ok1⟩
  rw [hr] at h1; dsimp only
  refine ite_elim_dc (fun _ => h1) (fun _ => ((lvlLeq_mutual_caches f).2 st1 b 0 a 0).trans h1)

theorem lvlIsEquiv_deltaC (st : WmState) (a b : LevelId) (f : Nat) :
    DcEq st.deltaC (lvlIsEquiv st a b f) :=
  (Prod.mk.inj (Prod.mk.inj (lvlIsEquiv_caches st a b f)).2).1


end Ix.ConIx.Verify

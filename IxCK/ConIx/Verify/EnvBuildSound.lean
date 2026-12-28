module

public import IxCK.ConIx.Order
public import IxCK.ConIx.Fallback
public import IxCK.ConIx.Verify.FastSound
public import IxCK.Kernel.Verify.Native

public section

/-!
# Shared Phase-A `ConIxEnv` Construction, `ConIxWorker.ofEnv`, Decoder, & Permutation Soundness

Reusable verified infrastructure shared by `IxCK.ConIx.Verify.IxeV6Sound` and
`IxCK.ConIx.Verify.CfkFastSound`:
1. `EnvExprPagesInv`, `EnvSoAInv`, `ConIxEnv.empty_inv`, `ConIxArena.ofEnv_arenaInv`,
   and `ConIxWorker.ofEnv_workerInv`.
2. `ConIxArena.mkStrLit_spec` (Phase-B scratch string literals).
3. `toLevel?_spec`, `toHExpr?_spec`, `arenaToHExpr?_wf`, `rules_infer_full_constsResolve`,
   and zero-Mathlib pigeonhole `isPermBijection_surjective` / `scheduleEnvTasks_surjective`.
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (Env Expr HExpr Key Level LevelParam Literal BinderMeta ConstantInfo ConstantVal
  EnvExt StoreClosed)
open Ix.Kernel.Rules (Grade Infer)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## Section 1: Small Array & Arithmetic Helpers -/

theorem envBox_wrap_get (ce : ConIxEnv) : (ConIxEnvBox.wrap ce).get = ce := by
  unfold ConIxEnvBox.wrap; split <;> rfl

@[simp] theorem env_ofEnv (ce : ConIxEnv) (ec lc : Nat) :
    (ConIxArena.ofEnv ce ec lc).env = ce :=
  envBox_wrap_get ce

private theorem emptyU8_size (n : Nat) : (emptyU8 n).size = 0 := by
  unfold emptyU8; exact Array.size_empty

private theorem emptyNat_size (n d : Nat) : (emptyNat n d).size = 0 := by
  unfold emptyNat; exact Array.size_empty

private theorem envEmptyU32_size (n : Nat) : (envEmptyU32 n).size = 0 := by
  unfold envEmptyU32; exact Array.size_empty

theorem mkFillU8Loop_size (v : UInt8) : ∀ (n : Nat) (acc : Array UInt8),
    (mkFillU8Loop v n acc).size = acc.size + n
  | 0, acc => by simp [mkFillU8Loop]
  | 1, acc => by simp [mkFillU8Loop]
  | n + 2, acc => by
    unfold mkFillU8Loop
    dsimp only
    rw [u8_or_zero, mkFillU8Loop_size v n]
    simp; omega

theorem mkFillU8_size (n : Nat) (v : UInt8) : (mkFillU8 n v).size = n := by
  unfold mkFillU8; rw [mkFillU8Loop_size, emptyU8_size]; omega

theorem mkFillU8Loop_getElem! (v : UInt8) : ∀ (n : Nat) (acc : Array UInt8) (i : Nat),
    i < acc.size + n →
    (mkFillU8Loop v n acc)[i]! = if i < acc.size then acc[i]! else v
  | 0, acc, i, hi => by
    unfold mkFillU8Loop
    simp only [show i < acc.size by omega, ↓reduceIte]
  | 1, acc, i, hi => by
    unfold mkFillU8Loop
    rw [u8_or_zero]
    by_cases h : i < acc.size
    · simp only [h, ↓reduceIte]
      rw [getElem!_pos (acc.push v) i (by simp; omega), Array.getElem_push_lt h, ← getElem!_pos acc i h]
    · have heq : i = acc.size := by omega
      subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte]
      rw [getElem!_pos (acc.push v) acc.size (by simp), Array.getElem_push_eq]
  | n + 2, acc, i, hi => by
    unfold mkFillU8Loop
    dsimp only
    rw [u8_or_zero, mkFillU8Loop_getElem! v n _ i (by simp; omega)]
    by_cases h1 : i < acc.size
    · have h2 : i < ((acc.push v).push v).size := by simp; omega
      simp only [h1, h2, ↓reduceIte]
      rw [getElem!_pos ((acc.push v).push v) i h2, Array.getElem_push_lt (by simp; omega),
          Array.getElem_push_lt h1, ← getElem!_pos acc i h1]
    · by_cases h2 : i < ((acc.push v).push v).size
      · simp only [h1, h2, ↓reduceIte]
        rw [getElem!_pos ((acc.push v).push v) i h2]
        by_cases heq1 : i = acc.size
        · subst heq1
          rw [Array.getElem_push_lt (by simp), Array.getElem_push_eq]
        · have heq2 : i = (acc.push v).size := by simp at h2 ⊢; omega
          simp only [heq2, Array.getElem_push_eq]
      · simp only [h1, h2, ↓reduceIte]

theorem mkFillU8_getElem! {n i : Nat} (v : UInt8) (hi : i < n) :
    (mkFillU8 n v)[i]! = v := by
  unfold mkFillU8
  rw [u8_or_zero, mkFillU8Loop_getElem! v n _ i (by rw [emptyU8_size]; omega), emptyU8_size]
  simp

theorem mkFillNatLoop_size : ∀ (n : Nat) (acc : Array Nat) (v : Nat),
    (mkFillNatLoop n acc v).size = acc.size + n
  | 0, acc, _ => by simp [mkFillNatLoop]
  | 1, acc, _ => by simp [mkFillNatLoop]
  | n + 2, acc, v => by
    unfold mkFillNatLoop
    rw [mkFillNatLoop_size n]
    simp; omega

theorem mkFillNat_size (n : Nat) (v : Nat) : (mkFillNat n v).size = n := by
  unfold mkFillNat; rw [mkFillNatLoop_size, emptyNat_size]; omega

theorem mkEnvFill32Loop_size (v : UInt32) : ∀ (n : Nat) (acc : Array UInt32),
    (mkEnvFill32Loop acc n v).size = acc.size + n
  | 0, acc => by simp [mkEnvFill32Loop]
  | 1, acc => by simp [mkEnvFill32Loop]
  | n + 2, acc => by
    unfold mkEnvFill32Loop
    dsimp only
    rw [u32_or_zero, mkEnvFill32Loop_size v n]
    simp; omega

theorem mkEnvFill32_size (n : Nat) (v : UInt32) : (mkEnvFill32 n v).size = n := by
  unfold mkEnvFill32; rw [mkEnvFill32Loop_size, envEmptyU32_size]; omega

theorem mkEnvFill32Loop_getElem! (v : UInt32) : ∀ (n : Nat) (acc : Array UInt32) (i : Nat),
    i < acc.size + n →
    (mkEnvFill32Loop acc n v)[i]! = if i < acc.size then acc[i]! else v
  | 0, acc, i, hi => by
    unfold mkEnvFill32Loop
    simp only [show i < acc.size by omega, ↓reduceIte]
  | 1, acc, i, hi => by
    unfold mkEnvFill32Loop
    rw [u32_or_zero]
    by_cases h : i < acc.size
    · simp only [h, ↓reduceIte]
      rw [getElem!_pos (acc.push v) i (by simp; omega), Array.getElem_push_lt h, ← getElem!_pos acc i h]
    · have heq : i = acc.size := by omega
      subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte]
      rw [getElem!_pos (acc.push v) acc.size (by simp), Array.getElem_push_eq]
  | n + 2, acc, i, hi => by
    unfold mkEnvFill32Loop
    dsimp only
    rw [u32_or_zero, mkEnvFill32Loop_getElem! v n _ i (by simp; omega)]
    by_cases h1 : i < acc.size
    · have h2 : i < ((acc.push v).push v).size := by simp; omega
      simp only [h1, h2, ↓reduceIte]
      rw [getElem!_pos ((acc.push v).push v) i h2, Array.getElem_push_lt (by simp; omega),
          Array.getElem_push_lt h1, ← getElem!_pos acc i h1]
    · by_cases h2 : i < ((acc.push v).push v).size
      · simp only [h1, h2, ↓reduceIte]
        rw [getElem!_pos ((acc.push v).push v) i h2]
        by_cases heq1 : i = acc.size
        · subst heq1
          rw [Array.getElem_push_lt (by simp), Array.getElem_push_eq]
        · have heq2 : i = (acc.push v).size := by simp at h2 ⊢; omega
          simp only [heq2, Array.getElem_push_eq]
      · simp only [h1, h2, ↓reduceIte]

theorem mkEnvFill32_getElem! {n i : Nat} (v : UInt32) (hi : i < n) :
    (mkEnvFill32 n v)[i]! = v := by
  unfold mkEnvFill32
  rw [u32_or_zero, mkEnvFill32Loop_getElem! v n _ i (by rw [envEmptyU32_size]; omega), envEmptyU32_size]
  simp

theorem appendBytesU8Loop_size (src : Array UInt8) : ∀ (rem i : Nat) (acc : Array UInt8),
    i + rem = src.size → (ConIxEnv.appendBytesU8Loop src rem i acc).size = acc.size + rem
  | 0, _, acc, _ => by simp [ConIxEnv.appendBytesU8Loop]
  | rem + 1, i, acc, h => by
    unfold ConIxEnv.appendBytesU8Loop
    have hnb : Nat.ble src.size i = false := by
      cases hb : Nat.ble src.size i with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true hb; omega
    simp only [hnb, Bool.false_eq_true, ↓reduceIte]
    rw [appendBytesU8Loop_size src rem (i + 1) _ (by omega)]
    simp; omega

theorem appendBytesU8Loop_getElem! (src : Array UInt8) : ∀ (rem i : Nat) (acc : Array UInt8) (k : Nat),
    i + rem = src.size → k < acc.size + rem →
    (ConIxEnv.appendBytesU8Loop src rem i acc)[k]! =
      if k < acc.size then acc[k]! else src.getD (i + (k - acc.size)) (0 : UInt8)
  | 0, _, acc, k, _, hk => by
    unfold ConIxEnv.appendBytesU8Loop
    simp only [show k < acc.size by omega, ↓reduceIte]
  | rem + 1, i, acc, k, h, hk => by
    unfold ConIxEnv.appendBytesU8Loop
    have hnb : Nat.ble src.size i = false := by
      cases hb : Nat.ble src.size i with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true hb; omega
    simp only [hnb, Bool.false_eq_true, ↓reduceIte]
    rw [u8_or_zero, appendBytesU8Loop_getElem! src rem (i + 1) _ k (by omega) (by simp; omega)]
    by_cases h1 : k < acc.size
    · have h2 : k < (acc.push (src.getD i (0 : UInt8))).size := by simp; omega
      simp only [h1, h2, ↓reduceIte]
      rw [getElem!_pos (acc.push (src.getD i (0 : UInt8))) k h2, Array.getElem_push_lt h1,
          ← getElem!_pos acc k h1]
    · by_cases hEq : k = acc.size
      · subst hEq
        have h2 : acc.size < (acc.push (src.getD i (0 : UInt8))).size := by simp
        simp only [Nat.lt_irrefl, h2, ↓reduceIte, Nat.sub_self, Nat.add_zero]
        rw [getElem!_pos (acc.push (src.getD i (0 : UInt8))) acc.size h2, Array.getElem_push_eq]
      · have h2 : ¬ (k < (acc.push (src.getD i (0 : UInt8))).size) := by simp; omega
        simp only [h1, h2, ↓reduceIte]
        have hidx : i + 1 + (k - (acc.push (src.getD i (0 : UInt8))).size) = i + (k - acc.size) := by
          simp; omega
        rw [hidx]

theorem writeScratchBytesLoop_size (src : Array UInt8) (dstBase : Nat) :
    ∀ (rem i : Nat) (dst : Array UInt8),
      (ConIxArena.writeScratchBytesLoop src dstBase rem i dst).size = dst.size
  | 0, _, dst => rfl
  | rem + 1, i, dst => by
    unfold ConIxArena.writeScratchBytesLoop
    split
    · rfl
    · rw [writeScratchBytesLoop_size src dstBase rem (i + 1)]; simp

theorem writeScratchBytesLoop_getElem! (src : Array UInt8) (dstBase : Nat) :
    ∀ (rem i : Nat) (dst : Array UInt8) (k : Nat),
      i + rem = src.size → dstBase + src.size ≤ dst.size → k < dst.size →
      (ConIxArena.writeScratchBytesLoop src dstBase rem i dst)[k]! =
        if dstBase + i ≤ k ∧ k < dstBase + src.size then src.getD (k - dstBase) (0 : UInt8)
        else dst[k]!
  | 0, i, dst, k, h, _, _ => by
    unfold ConIxArena.writeScratchBytesLoop
    have hno : ¬ (dstBase + i ≤ k ∧ k < dstBase + src.size) := by omega
    simp [hno]
  | rem + 1, i, dst, k, h, hle, hk => by
    unfold ConIxArena.writeScratchBytesLoop
    have hnb : Nat.ble src.size i = false := by
      cases hb : Nat.ble src.size i with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true hb; omega
    simp only [hnb, Bool.false_eq_true, ↓reduceIte]
    rw [u8_or_zero, writeScratchBytesLoop_getElem! src dstBase rem (i + 1) _ k (by omega)
        (by simp; omega) (by simp; omega)]
    by_cases hhi : dstBase + (i + 1) ≤ k ∧ k < dstBase + src.size
    · have hlo : dstBase + i ≤ k ∧ k < dstBase + src.size := ⟨by omega, hhi.2⟩
      simp [hhi, hlo]
    · by_cases heq : k = dstBase + i
      · subst heq
        have hlo : dstBase + i ≤ dstBase + i ∧ dstBase + i < dstBase + src.size := ⟨Nat.le_refl _, by omega⟩
        simp only [eq_false hhi, eq_true hlo, ↓reduceIte]
        rw [array_setIfInBounds_getElem! dst (dstBase + i) (dstBase + i) _ (by omega)]
        simp
      · have hlo : ¬ (dstBase + i ≤ k ∧ k < dstBase + src.size) := by omega
        simp only [hhi, hlo, ↓reduceIte]
        rw [array_setIfInBounds_getElem! dst (dstBase + i) k _ (by omega)]
        simp [heq]

/-! ## Section 2: `EnvExprPagesInv`, `EnvSoAInv`, `ConIxEnv.empty_inv`, & `ConIxWorker.ofEnv_workerInv` -/

/-- Structural page-table invariant for Phase-A `EnvExprSoA`. -/
structure EnvExprPagesInv (ea : EnvExprSoA) : Prop where
  pagesPos     : 0 < ea.pages.size
  totalGe2     : 2 ≤ ea.totalSize.toNat
  totalLtMax   : ea.totalSize.toNat < maxPhaseAHandles
  pageColsEq   : ∀ p, p < ea.pages.size →
    let pg := ea.pages[p]!
    pg.arg0.size = pg.info.size ∧ pg.arg1.size = pg.info.size ∧
    pg.hash32.size = pg.info.size ∧ pg.bvarMaskLo.size = pg.info.size ∧
    pg.bvarMaskHi.size = pg.info.size ∧ pg.info.size ≤ exprPageSize
  fullPages    : ∀ p, p + 1 < ea.pages.size → ea.pages[p]!.info.size = exprPageSize
  totalEq      : ea.totalSize.toNat = (ea.pages.size - 1) * exprPageSize + ea.pages[ea.pages.size - 1]!.info.size
  nullZero     : ea.infoAt (0 : UInt32) = (0 : UInt32)
  blankInfo    : ea.infoAt blankHandle = packInfo etagSort false false false true pwCodeAlways (0 : UInt32)
  blankArg0    : ea.arg0At blankHandle = (0 : UInt32)
  blankMaskLo  : ea.maskLoAt blankHandle = (0 : UInt32)
  blankMaskHi  : ea.maskHiAt blankHandle = (0 : UInt32)
  extraEq      : ea.extra0.size = ea.extra1.size

theorem EnvExprSoA.readPageField_eq (ea : EnvExprSoA) (e : ExprId) (fld : UInt32) :
    ea.readPageField e fld 0 = ea.readPageFieldBody e fld := rfl

theorem EnvExprSoA.page_off_lt {ea : EnvExprSoA} (hp : EnvExprPagesInv ea)
    {e : ExprId} (he : e.toNat < ea.totalSize.toNat) :
    (e >>> exprPageShift).toNat < ea.pages.size ∧
    EnvExprSoA.offOf e < ea.pages[(e >>> exprPageShift).toNat]!.info.size ∧
    (e >>> exprPageShift).toNat = e.toNat / exprPageSize ∧
    EnvExprSoA.offOf e = e.toNat % exprPageSize := by
  have hsh : (e >>> exprPageShift).toNat = e.toNat / exprPageSize := by
    rw [UInt32.toNat_shiftRight]
    have h22 : exprPageShift.toNat % 32 = 22 := by decide
    have hsz : exprPageSize = 2 ^ 22 := by decide
    rw [h22, hsz, Nat.shiftRight_eq_div_pow]
  have hoff : EnvExprSoA.offOf e = e.toNat % exprPageSize := by
    unfold EnvExprSoA.offOf
    rw [UInt32.toNat_and]
    have hm : exprPageMask.toNat = 2 ^ 22 - 1 := by decide
    have hsz : exprPageSize = 2 ^ 22 := by decide
    rw [hm, hsz, Nat.and_two_pow_sub_one_eq_mod]
  have hltDiv : e.toNat / exprPageSize < ea.pages.size := by
    have hpos := hp.pagesPos
    have h1 := hp.totalEq
    have h2 := (hp.pageColsEq (ea.pages.size - 1) (by omega)).2.2.2.2.2
    have hmul : ea.totalSize.toNat ≤ exprPageSize * ea.pages.size := by
      have hcomm : (ea.pages.size - 1) * exprPageSize + exprPageSize = exprPageSize * ea.pages.size := by
        cases hps : ea.pages.size with
        | zero => omega
        | succ k => rw [Nat.add_sub_cancel, Nat.mul_comm, Nat.mul_succ]
      omega
    exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le he hmul)
  have hltMod : e.toNat % exprPageSize < ea.pages[e.toNat / exprPageSize]!.info.size := by
    by_cases hlast : e.toNat / exprPageSize = ea.pages.size - 1
    · rw [hlast]
      have h1 := hp.totalEq
      have hdm : (ea.pages.size - 1) * exprPageSize + e.toNat % exprPageSize = e.toNat := by
        rw [Nat.mul_comm, ← hlast, Nat.div_add_mod]
      have hlt : (ea.pages.size - 1) * exprPageSize + e.toNat % exprPageSize <
          (ea.pages.size - 1) * exprPageSize + ea.pages[ea.pages.size - 1]!.info.size := by
        rw [hdm, ← h1]; exact he
      exact Nat.lt_of_add_lt_add_left hlt
    · rw [hp.fullPages (e.toNat / exprPageSize) (by omega)]
      exact Nat.mod_lt _ (by decide)
  exact ⟨hsh ▸ hltDiv, by rw [hoff, hsh]; exact hltMod, hsh, hoff⟩

/-- Complete Phase-A `ConIxEnv` well-formedness & metadata soundness invariant. -/
structure EnvSoAInv (ce : ConIxEnv) : Prop where
  wf         : ce.wellFormed
  lvlsMax    : ce.levels.info.size < 2 ^ 29
  pagesInv   : EnvExprPagesInv ce.exprs
  lvlClosed  : ArenaLvlClosed (ConIxArena.ofEnv ce 64 64)
  lvlFlags   : LvlFlagsSound (ConIxArena.ofEnv ce 64 64)
  exprClosed : ArenaExprClosed (ConIxArena.ofEnv ce 64 64)
  metaOk     : ∀ {e E}, ExprDenotes (ConIxArena.ofEnv ce 64 64) e E →
    ExprMetaOk (ConIxArena.ofEnv ce 64 64) e E

theorem ScratchLevelSoA.empty_sizesOk {cap : Nat} (hcap : cap < 2 ^ 29) :
    ScratchLvlSizesOk (ScratchLevelSoA.empty cap) := by
  unfold ScratchLevelSoA.empty ScratchLvlSizesOk
  dsimp only
  have hcLt : (if Nat.blt cap 64 = true then 64 else cap) < 2 ^ 29 := by
    split <;> omega
  have hto : (UInt32.ofNat (if Nat.blt cap 64 = true then 64 else cap)).toNat =
      (if Nat.blt cap 64 = true then 64 else cap) :=
    u32_ofNat_toNat (by omega)
  refine ⟨by rw [hto]; exact hcLt, Nat.zero_le _, ?_, ?_, ?_⟩ <;>
    rw [mkFill32_size, hto]

theorem ScratchExprSoA.empty_sizesOk {cap : Nat} (hcap : cap < 2 ^ 29) :
    ScratchExprSizesOk (ScratchExprSoA.empty cap) := by
  unfold ScratchExprSoA.empty ScratchExprSizesOk
  dsimp only
  let ec := if Nat.blt cap 64 = true then 64 else cap
  let sc := natMax 64 (ec / 4)
  let xc := natMax 64 (ec / 4)
  let nc := natMax 32 (ec / 16)
  let bc := natMax 256 (ec / 2)
  have hecLt : ec < 2 ^ 29 := by dsimp [ec]; split <;> omega
  have hecGe : 64 ≤ ec := by
    dsimp [ec]; cases hb : Nat.blt cap 64 with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h : cap < 64
      · exfalso; have : Nat.blt cap 64 = true := by unfold Nat.blt; exact Nat.ble_eq_true_of_le h
        rw [this] at hb; exact Bool.noConfusion hb
      · omega
  have hnatMax : ∀ a b, natMax a b = if a ≤ b then b else a := fun a b => by
    unfold natMax; cases hb : Nat.ble a b with
    | true => simp [Nat.le_of_ble_eq_true hb]
    | false =>
      have : ¬ (a ≤ b) := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; exact Bool.noConfusion hb
      simp [this]
  have hscLt : sc < 2 ^ 29 := by dsimp [sc]; rw [hnatMax]; split <;> omega
  have hxcLt : xc < 2 ^ 29 := by dsimp [xc]; rw [hnatMax]; split <;> omega
  have hncLt : nc < 2 ^ 29 := by dsimp [nc]; rw [hnatMax]; split <;> omega
  have hbcLt : bc < 2 ^ 29 := by dsimp [bc]; rw [hnatMax]; split <;> omega
  have h1 : (UInt32.ofNat ec).toNat = ec := u32_ofNat_toNat (by omega)
  have h2 : (UInt32.ofNat sc).toNat = sc := u32_ofNat_toNat (by omega)
  have h3 : (UInt32.ofNat xc).toNat = xc := u32_ofNat_toNat (by omega)
  have h4 : (UInt32.ofNat nc).toNat = nc := u32_ofNat_toNat (by omega)
  have h5 : (UInt32.ofNat bc).toNat = bc := u32_ofNat_toNat (by omega)
  have hf2 : firstNodeHandle.toNat = 2 := by decide
  refine ⟨by rw [h1]; exact hecLt, by rw [hf2, h1]; omega,
    by rw [mkFill32_size, h1], by rw [mkFill32_size, h1], by rw [mkFill32_size, h1],
    by rw [mkFill32_size, h1], by rw [mkFill32_size, h1], by rw [mkFill32_size, h1],
    by rw [h3]; exact hxcLt, Nat.zero_le _, by rw [mkFill32_size, h3], by rw [mkFill32_size, h3],
    Nat.zero_le _, by rw [mkFill32_size, h2],
    by rw [h4]; exact hncLt, Nat.zero_le _, by rw [mkFillNat_size, h4],
    by rw [h4]; exact hncLt, Nat.zero_le _, by rw [mkFill32_size, h4],
    Nat.zero_le _, by rw [mkFillU8_size, h5]⟩

private theorem ofEnv_scr_counts (ce : ConIxEnv) (ec lc : Nat) :
    (ConIxArena.ofEnv ce ec lc).scratchLvls.count.toNat = 0 ∧
    (ConIxArena.ofEnv ce ec lc).scratchExprs.exprCount.toNat = 2 ∧
    (ConIxArena.ofEnv ce ec lc).scratchExprs.extraCount.toNat = 0 ∧
    (ConIxArena.ofEnv ce ec lc).scratchExprs.lvlSliceCount.toNat = 0 ∧
    (ConIxArena.ofEnv ce ec lc).scratchExprs.natCount.toNat = 0 ∧
    (ConIxArena.ofEnv ce ec lc).scratchExprs.strOffCount.toNat = 0 := by
  have hf2 : firstNodeHandle.toNat = 2 := by decide
  unfold ConIxArena.ofEnv ScratchLevelSoA.empty ScratchExprSoA.empty
  exact ⟨rfl, hf2, rfl, rfl, rfl, rfl⟩

private theorem ofEnv_liveLvl_iff {ce : ConIxEnv} (ec lc : Nat) (u : LevelId) :
    LiveLvlHandle (ConIxArena.ofEnv ce ec lc) u ↔
      (isScratchHandle u = false ∧ u.toNat < ce.levels.info.size) := by
  have hc0 := (ofEnv_scr_counts ce ec lc).1
  unfold LiveLvlHandle
  cases hs : isScratchHandle u with
  | true =>
    simp only [↓reduceIte, Bool.true_eq_false, false_and, iff_false]
    rw [hc0]; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, true_and, env_ofEnv]

private theorem ofEnv_realExpr_iff {ce : ConIxEnv} (ec lc : Nat) (e : ExprId) :
    RealExprHandle (ConIxArena.ofEnv ce ec lc) e ↔
      (isScratchHandle e = false ∧ 1 ≤ e.toNat ∧ e.toNat < ce.exprs.totalSize.toNat) := by
  have hc2 := (ofEnv_scr_counts ce ec lc).2.1
  unfold RealExprHandle
  cases hs : isScratchHandle e with
  | true =>
    simp only [↓reduceIte, Bool.true_eq_false, false_and, iff_false]
    rw [hc2]; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, true_and, env_ofEnv]

private theorem ofEnv_lvlDenotes_iff {ce : ConIxEnv} (ec₁ lc₁ ec₂ lc₂ : Nat) {u : LevelId} {L : Level} :
    LvlDenotes (ConIxArena.ofEnv ce ec₁ lc₁) u L ↔ LvlDenotes (ConIxArena.ofEnv ce ec₂ lc₂) u L := by
  have h1 : ∀ a b c d u L, LvlDenotes (ConIxArena.ofEnv ce a b) u L → LvlDenotes (ConIxArena.ofEnv ce c d) u L := by
    intro a b c d u L hd
    induction hd with
    | @zero u hl ht =>
      have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff a b u).mp hl
      exact .zero ((ofEnv_liveLvl_iff c d u).mpr ⟨hns, hlt⟩)
        (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
    | @succ u x L' hl ht ha0 _ ih =>
      have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff a b u).mp hl
      exact .succ ((ofEnv_liveLvl_iff c d u).mpr ⟨hns, hlt⟩)
        (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.lvlArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0) ih
    | @max u x y Lx Ly hl ht ha0 ha1 _ _ ih0 ih1 =>
      have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff a b u).mp hl
      exact .max ((ofEnv_liveLvl_iff c d u).mpr ⟨hns, hlt⟩)
        (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.lvlArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0)
        (by unfold ConIxArena.lvlArg1 at ha1 ⊢; simpa [hns, env_ofEnv] using ha1) ih0 ih1
    | @imax u x y Lx Ly hl ht ha0 ha1 _ _ ih0 ih1 =>
      have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff a b u).mp hl
      exact .imax ((ofEnv_liveLvl_iff c d u).mpr ⟨hns, hlt⟩)
        (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.lvlArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0)
        (by unfold ConIxArena.lvlArg1 at ha1 ⊢; simpa [hns, env_ofEnv] using ha1) ih0 ih1
    | @param u p hl ht ha0 =>
      have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff a b u).mp hl
      exact .param ((ofEnv_liveLvl_iff c d u).mpr ⟨hns, hlt⟩)
        (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.lvlArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0)
  exact ⟨h1 ec₁ lc₁ ec₂ lc₂ u L, h1 ec₂ lc₂ ec₁ lc₁ u L⟩

private theorem ofEnv_exprDenotes_iff {ce : ConIxEnv} (ec₁ lc₁ ec₂ lc₂ : Nat) {e : ExprId} {E : Expr .anon} :
    ExprDenotes (ConIxArena.ofEnv ce ec₁ lc₁) e E ↔ ExprDenotes (ConIxArena.ofEnv ce ec₂ lc₂) e E := by
  have hliveEx : ∀ a b c d h, LiveExtraHandle (ConIxArena.ofEnv ce a b) h →
      isScratchHandle h = false ∧ LiveExtraHandle (ConIxArena.ofEnv ce c d) h := by
    intro a b c d h hl
    have hc := (ofEnv_scr_counts ce a b).2.2.1
    unfold LiveExtraHandle at hl ⊢
    cases hs : isScratchHandle h with
    | true => simp only [hs, ↓reduceIte, hc] at hl; omega
    | false => exact ⟨rfl, by simpa [hs, env_ofEnv] using hl⟩
  have hliveNat : ∀ a b c d h, LiveNatHandle (ConIxArena.ofEnv ce a b) h →
      isScratchHandle h = false ∧ LiveNatHandle (ConIxArena.ofEnv ce c d) h := by
    intro a b c d h hl
    have hc := (ofEnv_scr_counts ce a b).2.2.2.2.1
    unfold LiveNatHandle at hl ⊢
    cases hs : isScratchHandle h with
    | true => simp only [hs, ↓reduceIte, hc] at hl; omega
    | false => exact ⟨rfl, by simpa [hs, env_ofEnv] using hl⟩
  have hliveSl : ∀ a b c d p, LiveLvlSlice (ConIxArena.ofEnv ce a b) p →
      LiveLvlSlice (ConIxArena.ofEnv ce c d) p := by
    intro a b c d p hl
    have hc1 := (ofEnv_scr_counts ce a b).2.2.2.1
    have hc2 := (ofEnv_scr_counts ce c d).2.2.2.1
    unfold LiveLvlSlice at hl ⊢; dsimp only at hl ⊢
    cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
    | true => simp only [hb, ↓reduceIte, hc1, hc2] at hl ⊢; exact hl
    | false => simpa [hb, env_ofEnv] using hl
  have hliveStr : ∀ a b c d h l, LiveStrHandle (ConIxArena.ofEnv ce a b) h l →
      isScratchHandle h = false ∧ LiveStrHandle (ConIxArena.ofEnv ce c d) h l := by
    intro a b c d h l hl
    have hc := (ofEnv_scr_counts ce a b).2.2.2.2.2
    unfold LiveStrHandle at hl ⊢
    cases hs : isScratchHandle h with
    | true => simp only [hs, ↓reduceIte, hc] at hl; omega
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv, ConIxArena.strOffAt] at hl ⊢
      exact ⟨trivial, hl⟩
  have h1 : ∀ a b c d e E, ExprDenotes (ConIxArena.ofEnv ce a b) e E → ExprDenotes (ConIxArena.ofEnv ce c d) e E := by
    intro a b c d e E hd
    induction hd with
    | @bvar e idx hr ht ha0 =>
      have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff a b e).mp hr
      exact .bvar ((ofEnv_realExpr_iff c d e).mpr ⟨hns, h1, h2⟩)
        (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.exprArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0)
    | @fvar e fid ty Ty hr ht ha0 ha1 _ ih =>
      have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff a b e).mp hr
      exact .fvar ((ofEnv_realExpr_iff c d e).mpr ⟨hns, h1, h2⟩)
        (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.exprArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0)
        (by unfold ConIxArena.exprArg1 at ha1 ⊢; simpa [hns, env_ofEnv] using ha1) ih
    | @sort e u L hr ht ha0 hu =>
      have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff a b e).mp hr
      exact .sort ((ofEnv_realExpr_iff c d e).mpr ⟨hns, h1, h2⟩)
        (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.exprArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0)
        ((ofEnv_lvlDenotes_iff a b c d).mp hu)
    | @const0 e cid hr ht ha0 =>
      have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff a b e).mp hr
      have hKey : (ConIxArena.ofEnv ce a b).env.keyOfCid cid = (ConIxArena.ofEnv ce c d).env.keyOfCid cid := by
        simp [env_ofEnv]
      rw [hKey]
      exact .const0 ((ofEnv_realExpr_iff c d e).mpr ⟨hns, h1, h2⟩)
        (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.exprArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0)
    | @const1 e cid u L hr ht ha0 ha1 hu =>
      have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff a b e).mp hr
      have hKey : (ConIxArena.ofEnv ce a b).env.keyOfCid cid = (ConIxArena.ofEnv ce c d).env.keyOfCid cid := by
        simp [env_ofEnv]
      rw [hKey]
      exact .const1 ((ofEnv_realExpr_iff c d e).mpr ⟨hns, h1, h2⟩)
        (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.exprArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0)
        (by unfold ConIxArena.exprArg1 at ha1 ⊢; simpa [hns, env_ofEnv] using ha1)
        ((ofEnv_lvlDenotes_iff a b c d).mp hu)
    | @const e cid sl us hr ht ha0 ha1 hsl hlen hus =>
      have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff a b e).mp hr
      have hKey : (ConIxArena.ofEnv ce a b).env.keyOfCid cid = (ConIxArena.ofEnv ce c d).env.keyOfCid cid := by
        simp [env_ofEnv]
      rw [hKey]
      refine .const ((ofEnv_realExpr_iff c d e).mpr ⟨hns, h1, h2⟩)
        (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.exprArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0)
        (by unfold ConIxArena.exprArg1 at ha1 ⊢; simpa [hns, env_ofEnv] using ha1)
        (hliveSl a b c d sl hsl) hlen (fun i hi => ?_)
      have hElem : (ConIxArena.ofEnv ce c d).lvlSliceElemAt sl i = (ConIxArena.ofEnv ce a b).lvlSliceElemAt sl i := by
        have hc := (ofEnv_scr_counts ce a b).2.2.2.1
        unfold ConIxArena.lvlSliceElemAt; unfold LiveLvlSlice at hsl; dsimp only at hsl ⊢
        cases hb : Nat.ble 0x02000000 (lvlSliceStart sl) with
        | true => simp only [hb, ↓reduceIte, hc] at hsl; omega
        | false => simp [env_ofEnv]
      rw [hElem]; exact (ofEnv_lvlDenotes_iff a b c d).mp (hus i hi)
    | @app e f x F X hr ht ha0 ha1 _ _ ih0 ih1 =>
      have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff a b e).mp hr
      exact .app ((ofEnv_realExpr_iff c d e).mpr ⟨hns, h1, h2⟩)
        (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.exprArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0)
        (by unfold ConIxArena.exprArg1 at ha1 ⊢; simpa [hns, env_ofEnv] using ha1) ih0 ih1
    | @lam e ty bd Ty Bd hr ht ha0 ha1 _ _ ih0 ih1 =>
      have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff a b e).mp hr
      have hpw : (ConIxArena.ofEnv ce c d).exprPwCode e = (ConIxArena.ofEnv ce a b).exprPwCode e := by
        unfold ConIxArena.exprPwCode ConIxArena.exprInfo; simp [hns, env_ofEnv]
      rw [← hpw]
      exact .lam ((ofEnv_realExpr_iff c d e).mpr ⟨hns, h1, h2⟩)
        (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.exprArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0)
        (by unfold ConIxArena.exprArg1 at ha1 ⊢; simpa [hns, env_ofEnv] using ha1) ih0 ih1
    | @forallE e ty bd Ty Bd hr ht ha0 ha1 _ _ ih0 ih1 =>
      have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff a b e).mp hr
      have hpw : (ConIxArena.ofEnv ce c d).exprPwCode e = (ConIxArena.ofEnv ce a b).exprPwCode e := by
        unfold ConIxArena.exprPwCode ConIxArena.exprInfo; simp [hns, env_ofEnv]
      rw [← hpw]
      exact .forallE ((ofEnv_realExpr_iff c d e).mpr ⟨hns, h1, h2⟩)
        (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.exprArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0)
        (by unfold ConIxArena.exprArg1 at ha1 ⊢; simpa [hns, env_ofEnv] using ha1) ih0 ih1
    | @letE e ty ex vl bd Ty V B hr ht ha0 ha1 hex hx0 hx1 _ _ _ iht ihv ihb =>
      have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff a b e).mp hr
      have ⟨hnsEx, hex'⟩ := hliveEx a b c d ex hex
      exact .letE ((ofEnv_realExpr_iff c d e).mpr ⟨hns, h1, h2⟩)
        (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.exprArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0)
        (by unfold ConIxArena.exprArg1 at ha1 ⊢; simpa [hns, env_ofEnv] using ha1)
        hex'
        (by unfold ConIxArena.extra0At at hx0 ⊢; simpa [hnsEx, env_ofEnv] using hx0)
        (by unfold ConIxArena.extra1At at hx1 ⊢; simpa [hnsEx, env_ofEnv] using hx1) iht ihv ihb
    | @natImm e lo hi hr ht ha0 ha1 =>
      have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff a b e).mp hr
      exact .natImm ((ofEnv_realExpr_iff c d e).mpr ⟨hns, h1, h2⟩)
        (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.exprArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0)
        (by unfold ConIxArena.exprArg1 at ha1 ⊢; simpa [hns, env_ofEnv] using ha1)
    | @natBig e nh hr ht ha0 hnat =>
      have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff a b e).mp hr
      have ⟨hnsN, hnat'⟩ := hliveNat a b c d nh hnat
      have hne : (ConIxArena.ofEnv ce c d).natPoolAt nh = (ConIxArena.ofEnv ce a b).natPoolAt nh := by
        unfold ConIxArena.natPoolAt; simp [hnsN, env_ofEnv]
      rw [← hne]
      exact .natBig ((ofEnv_realExpr_iff c d e).mpr ⟨hns, h1, h2⟩)
        (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.exprArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0) hnat'
    | @strLit e sh len hr ht ha0 ha1 hstr =>
      have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff a b e).mp hr
      have ⟨hnsS, hstr'⟩ := hliveStr a b c d sh len.toNat hstr
      have hstrEq : (ConIxArena.ofEnv ce c d).strLitToString e = (ConIxArena.ofEnv ce a b).strLitToString e := by
        have harg0 : (ConIxArena.ofEnv ce c d).exprArg0 e = sh := by
          unfold ConIxArena.exprArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0
        have harg1 : (ConIxArena.ofEnv ce c d).exprArg1 e = len := by
          unfold ConIxArena.exprArg1 at ha1 ⊢; simpa [hns, env_ofEnv] using ha1
        unfold ConIxArena.strLitToString
        dsimp only
        rw [ha0, ha1, harg0, harg1, hnsS]
        have hoff : (ConIxArena.ofEnv ce c d).strOffAt sh = (ConIxArena.ofEnv ce a b).strOffAt sh := by
          unfold ConIxArena.strOffAt; simp [hnsS, env_ofEnv]
        rw [hoff]
        have hloop : ∀ r k acc, ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce c d) false
            ((ConIxArena.ofEnv ce a b).strOffAt sh).toNat len.toNat r k acc =
            ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce a b) false
            ((ConIxArena.ofEnv ce a b).strOffAt sh).toNat len.toNat r k acc := by
          intro r; induction r with
          | zero => intro _ _; rfl
          | succ r ih =>
            intro k acc; unfold ConIxArena.strLitBytesLoop; split
            · rfl
            · have hb : (ConIxArena.ofEnv ce c d).strByteAt false
                  (((ConIxArena.ofEnv ce a b).strOffAt sh).toNat + k) =
                (ConIxArena.ofEnv ce a b).strByteAt false
                  (((ConIxArena.ofEnv ce a b).strOffAt sh).toNat + k) := by
                unfold ConIxArena.strByteAt; simp [env_ofEnv]
              rw [hb]; exact ih (k + 1) _
        rw [hloop]
      rw [← hstrEq]
      exact .strLit ((ofEnv_realExpr_iff c d e).mpr ⟨hns, h1, h2⟩)
        (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.exprArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0)
        (by unfold ConIxArena.exprArg1 at ha1 ⊢; simpa [hns, env_ofEnv] using ha1) hstr'
    | @proj e scid ex fidx sub Sub hr ht ha0 ha1 hex hx0 hx1 _ ih =>
      have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff a b e).mp hr
      have ⟨hnsEx, hex'⟩ := hliveEx a b c d ex hex
      have hKey : (ConIxArena.ofEnv ce a b).env.keyOfCid scid = (ConIxArena.ofEnv ce c d).env.keyOfCid scid := by
        simp [env_ofEnv]
      rw [hKey]
      exact .proj ((ofEnv_realExpr_iff c d e).mpr ⟨hns, h1, h2⟩)
        (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simpa [hns, env_ofEnv] using ht)
        (by unfold ConIxArena.exprArg0 at ha0 ⊢; simpa [hns, env_ofEnv] using ha0)
        (by unfold ConIxArena.exprArg1 at ha1 ⊢; simpa [hns, env_ofEnv] using ha1)
        hex'
        (by unfold ConIxArena.extra0At at hx0 ⊢; simpa [hnsEx, env_ofEnv] using hx0)
        (by unfold ConIxArena.extra1At at hx1 ⊢; simpa [hnsEx, env_ofEnv] using hx1) ih
  exact ⟨h1 ec₁ lc₁ ec₂ lc₂ e E, h1 ec₂ lc₂ ec₁ lc₁ e E⟩

theorem ConIxArena.ofEnv_arenaInv {ce : ConIxEnv} {ec lc : Nat}
    (hce : EnvSoAInv ce) (hec : ec < 2 ^ 29) (hlc : lc < 2 ^ 29) :
    ArenaInv (ConIxArena.ofEnv ce ec lc) := by
  have hlInv : ArenaLvlInv (ConIxArena.ofEnv ce ec lc) := by
    refine ⟨by rw [env_ofEnv]; exact hce.wf.1, by rw [env_ofEnv]; exact hce.lvlsMax,
            by rw [env_ofEnv]; exact hce.wf.2.2.2.1, ScratchLevelSoA.empty_sizesOk hlc, ?_, ?_⟩
    · intro u hu
      have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff ec lc u).mp hu
      have hu64 := (ofEnv_liveLvl_iff 64 64 u).mpr ⟨hns, hlt⟩
      have hcl := hce.lvlClosed u hu64
      have ht : (ConIxArena.ofEnv ce ec lc).lvlTag u = (ConIxArena.ofEnv ce 64 64).lvlTag u := by
        unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hns, env_ofEnv]
      have ha0 : (ConIxArena.ofEnv ce ec lc).lvlArg0 u = (ConIxArena.ofEnv ce 64 64).lvlArg0 u := by
        unfold ConIxArena.lvlArg0; simp [hns, env_ofEnv]
      have ha1 : (ConIxArena.ofEnv ce ec lc).lvlArg1 u = (ConIxArena.ofEnv ce 64 64).lvlArg1 u := by
        unfold ConIxArena.lvlArg1; simp [hns, env_ofEnv]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [ha0]; exact (ofEnv_liveLvl_iff ec lc _).mpr ((ofEnv_liveLvl_iff 64 64 _).mp (hcl.1 (ht ▸ h)))
      · rw [ha0, ha1]
        have ⟨c0, c1⟩ := hcl.2 (ht ▸ h)
        exact ⟨(ofEnv_liveLvl_iff ec lc _).mpr ((ofEnv_liveLvl_iff 64 64 _).mp c0),
               (ofEnv_liveLvl_iff ec lc _).mpr ((ofEnv_liveLvl_iff 64 64 _).mp c1)⟩
    · intro u L hd
      have hd64 := (ofEnv_lvlDenotes_iff ec lc 64 64).mp hd
      have ⟨hns, _⟩ := (ofEnv_liveLvl_iff ec lc u).mp hd.live
      have hf := hce.lvlFlags hd64
      have hEq : (ConIxArena.ofEnv ce ec lc).lvlFlags u = (ConIxArena.ofEnv ce 64 64).lvlFlags u := by
        unfold ConIxArena.lvlFlags ConIxArena.lvlInfo; simp [hns, env_ofEnv]
      unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlIsNeverZero ConIxArena.lvlHasParam at hf ⊢
      rw [hEq]; exact hf
  have heCl : ArenaExprClosed (ConIxArena.ofEnv ce ec lc) := by
    intro e hr
    have ⟨hns, h1, h2⟩ := (ofEnv_realExpr_iff ec lc e).mp hr
    have hr64 := (ofEnv_realExpr_iff 64 64 e).mpr ⟨hns, h1, h2⟩
    have hcl := hce.exprClosed e hr64
    have ht : (ConIxArena.ofEnv ce ec lc).exprTag e = (ConIxArena.ofEnv ce 64 64).exprTag e := by
      unfold ConIxArena.exprTag ConIxArena.exprInfo; simp [hns, env_ofEnv]
    have ha0 : (ConIxArena.ofEnv ce ec lc).exprArg0 e = (ConIxArena.ofEnv ce 64 64).exprArg0 e := by
      unfold ConIxArena.exprArg0; simp [hns, env_ofEnv]
    have ha1 : (ConIxArena.ofEnv ce ec lc).exprArg1 e = (ConIxArena.ofEnv ce 64 64).exprArg1 e := by
      unfold ConIxArena.exprArg1; simp [hns, env_ofEnv]
    have hEx : ∀ h, LiveExtraHandle (ConIxArena.ofEnv ce 64 64) h →
        LiveExtraHandle (ConIxArena.ofEnv ce ec lc) h ∧
        (ConIxArena.ofEnv ce ec lc).extra0At h = (ConIxArena.ofEnv ce 64 64).extra0At h ∧
        (ConIxArena.ofEnv ce ec lc).extra1At h = (ConIxArena.ofEnv ce 64 64).extra1At h := by
      intro h hl
      have hc := (ofEnv_scr_counts ce 64 64).2.2.1
      unfold LiveExtraHandle at hl ⊢
      cases hs : isScratchHandle h with
      | true => simp only [hs, ↓reduceIte, hc] at hl; omega
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hl ⊢
        exact ⟨hl, by unfold ConIxArena.extra0At; simp [hs, env_ofEnv],
               by unfold ConIxArena.extra1At; simp [hs, env_ofEnv]⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
            fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [ha1]; exact (ofEnv_realExpr_iff ec lc _).mpr ((ofEnv_realExpr_iff 64 64 _).mp (hcl.1 (ht ▸ h)))
    · rw [ha0]; exact (ofEnv_liveLvl_iff ec lc _).mpr ((ofEnv_liveLvl_iff 64 64 _).mp (hcl.2.1 (ht ▸ h)))
    · rw [ha1]; exact (ofEnv_liveLvl_iff ec lc _).mpr ((ofEnv_liveLvl_iff 64 64 _).mp (hcl.2.2.1 (ht ▸ h)))
    · rw [ha1]
      obtain ⟨hsl, helems⟩ := hcl.2.2.2.1 (ht ▸ h)
      have hc1 := (ofEnv_scr_counts ce 64 64).2.2.2.1
      have hc2 := (ofEnv_scr_counts ce ec lc).2.2.2.1
      refine ⟨by unfold LiveLvlSlice at hsl ⊢; dsimp only at hsl ⊢
                 cases hb : Nat.ble 0x02000000 (lvlSliceStart _) with
                 | true => simp only [hb, ↓reduceIte, hc1, hc2] at hsl ⊢; exact hsl
                 | false => simpa [hb, env_ofEnv] using hsl,
              fun i hi => ?_⟩
      have hEl : (ConIxArena.ofEnv ce ec lc).lvlSliceElemAt ((ConIxArena.ofEnv ce 64 64).exprArg1 e) i =
          (ConIxArena.ofEnv ce 64 64).lvlSliceElemAt ((ConIxArena.ofEnv ce 64 64).exprArg1 e) i := by
        unfold ConIxArena.lvlSliceElemAt; unfold LiveLvlSlice at hsl; dsimp only at hsl ⊢
        cases hb : Nat.ble 0x02000000 (lvlSliceStart ((ConIxArena.ofEnv ce 64 64).exprArg1 e)) with
        | true => simp only [hb, ↓reduceIte, hc1] at hsl; omega
        | false => simp [env_ofEnv]
      rw [hEl]; exact (ofEnv_liveLvl_iff ec lc _).mpr ((ofEnv_liveLvl_iff 64 64 _).mp (helems i hi))
    · rw [ha0, ha1]
      have ⟨c0, c1⟩ := hcl.2.2.2.2.1 (ht ▸ h)
      exact ⟨(ofEnv_realExpr_iff ec lc _).mpr ((ofEnv_realExpr_iff 64 64 _).mp c0),
             (ofEnv_realExpr_iff ec lc _).mpr ((ofEnv_realExpr_iff 64 64 _).mp c1)⟩
    · rw [ha0, ha1]
      have ⟨c0, cx, cx0, cx1⟩ := hcl.2.2.2.2.2.1 (ht ▸ h)
      have ⟨cx', hx0', hx1'⟩ := hEx _ cx
      rw [hx0', hx1']
      exact ⟨(ofEnv_realExpr_iff ec lc _).mpr ((ofEnv_realExpr_iff 64 64 _).mp c0), cx',
             (ofEnv_realExpr_iff ec lc _).mpr ((ofEnv_realExpr_iff 64 64 _).mp cx0),
             (ofEnv_realExpr_iff ec lc _).mpr ((ofEnv_realExpr_iff 64 64 _).mp cx1)⟩
    · rw [ha0]
      have hn := hcl.2.2.2.2.2.2.1 (ht ▸ h)
      have hc := (ofEnv_scr_counts ce 64 64).2.2.2.2.1
      unfold LiveNatHandle at hn ⊢
      cases hs : isScratchHandle ((ConIxArena.ofEnv ce 64 64).exprArg0 e) with
      | true => simp only [hs, ↓reduceIte, hc] at hn; omega
      | false => simpa [hs, env_ofEnv] using hn
    · rw [ha0, ha1]
      have hs0 := hcl.2.2.2.2.2.2.2.1 (ht ▸ h)
      have hc := (ofEnv_scr_counts ce 64 64).2.2.2.2.2
      unfold LiveStrHandle at hs0 ⊢
      cases hs : isScratchHandle ((ConIxArena.ofEnv ce 64 64).exprArg0 e) with
      | true => simp only [hs, ↓reduceIte, hc] at hs0; omega
      | false => simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv, ConIxArena.strOffAt] at hs0 ⊢; exact hs0
    · rw [ha1]
      have ⟨cx, cx1⟩ := hcl.2.2.2.2.2.2.2.2 (ht ▸ h)
      have ⟨cx', _, hx1'⟩ := hEx _ cx
      rw [hx1']
      exact ⟨cx', (ofEnv_realExpr_iff ec lc _).mpr ((ofEnv_realExpr_iff 64 64 _).mp cx1)⟩
  have hMeta : ∀ {e E}, ExprDenotes (ConIxArena.ofEnv ce ec lc) e E →
      ExprMetaOk (ConIxArena.ofEnv ce ec lc) e E := by
    intro e E hd
    have hd64 := (ofEnv_exprDenotes_iff ec lc 64 64).mp hd
    have ⟨hns, _, _⟩ := (ofEnv_realExpr_iff ec lc e).mp hd.real
    have hm := hce.metaOk hd64
    have hinf : (ConIxArena.ofEnv ce ec lc).exprInfo e = (ConIxArena.ofEnv ce 64 64).exprInfo e := by
      unfold ConIxArena.exprInfo; simp [hns, env_ofEnv]
    have hlo : (ConIxArena.ofEnv ce ec lc).exprMaskLo e = (ConIxArena.ofEnv ce 64 64).exprMaskLo e := by
      unfold ConIxArena.exprMaskLo; simp [hns, env_ofEnv]
    have hhi : (ConIxArena.ofEnv ce ec lc).exprMaskHi e = (ConIxArena.ofEnv ce 64 64).exprMaskHi e := by
      unfold ConIxArena.exprMaskHi; simp [hns, env_ofEnv]
    refine ⟨by rw [hlo, hhi]; exact hm.mask,
            by unfold ConIxArena.exprBVarBound; rw [hinf]; exact hm.bvb,
            by unfold ConIxArena.exprHasFVar; rw [hinf]; exact hm.noFVar,
            by unfold ConIxArena.exprHasLP; rw [hinf]; exact hm.noLP,
            fun hpf => by
              rw [env_ofEnv]
              have hpf64 : (ConIxArena.ofEnv ce 64 64).exprIsProofFast e = true := by
                unfold ConIxArena.exprIsProofFast at hpf ⊢; rw [← hinf]; exact hpf
              simpa [env_ofEnv] using hm.proofFast hpf64⟩
  have hS0 : (ScratchExprSoA.empty ec).infoAt 0 = (0 : UInt32) := by
    unfold ScratchExprSoA.empty ScratchExprSoA.infoAt; dsimp only
    have hge : 0 < (mkFill32 (if Nat.blt ec 64 = true then 64 else ec) (0 : UInt32)).size := by
      rw [mkFill32_size]
      cases hb : Nat.blt ec 64 with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h : ec < 64
        · exfalso; have : Nat.blt ec 64 = true := by unfold Nat.blt; exact Nat.ble_eq_true_of_le h
          rw [this] at hb; exact Bool.noConfusion hb
        · omega
    rw [array_getD_eq_getElem! _ 0 _ hge, mkFill32_getElem! _ (by rw [mkFill32_size] at hge; exact hge)]; rfl
  have hS1 : (ScratchExprSoA.empty ec).infoAt 1 = (0 : UInt32) := by
    unfold ScratchExprSoA.empty ScratchExprSoA.infoAt; dsimp only
    have hge : 1 < (mkFill32 (if Nat.blt ec 64 = true then 64 else ec) (0 : UInt32)).size := by
      rw [mkFill32_size]
      cases hb : Nat.blt ec 64 with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h : ec < 64
        · exfalso; have : Nat.blt ec 64 = true := by unfold Nat.blt; exact Nat.ble_eq_true_of_le h
          rw [this] at hb; exact Bool.noConfusion hb
        · omega
    rw [array_getD_eq_getElem! _ 1 _ hge, mkFill32_getElem! _ (by rw [mkFill32_size] at hge; exact hge)]; rfl
  have hSubOk : SubstMemoSoAOk (ScratchExprSoA.empty ec) := by
    unfold SubstMemoSoAOk ScratchExprSoA.empty; dsimp only
    have hinv := EpochMap64.empty_inv (P := fun _ _ _ _ => True)
      (cap := roundUpPow2 ((if Nat.blt ec 64 = true then 64 else ec) / 8) 256 32768)
      (maxProbe := 4) (epoch := (1 : UInt32)) (by decide)
    exact ⟨hinv.1, hinv.2.1, by decide⟩
  exact ⟨hlInv, by rw [env_ofEnv]; exact hce.pagesInv.totalLtMax,
    by rw [env_ofEnv]; exact hce.pagesInv.nullZero,
    by change 2 ≤ firstNodeHandle.toNat; decide, hS0, hS1,
    ScratchExprSoA.empty_sizesOk hec, by rw [env_ofEnv]; exact hce.wf, heCl, hMeta, hSubOk⟩

theorem capsSound_zero (ce : ConIxEnv) (envAt : UInt32 → Env .anon) (lim : UInt32) :
    CapsSound ce envAt lim (0 : UInt32) := by
  refine ⟨fun h => by exfalso; revert h; decide,
          fun h => by exfalso; revert h; decide,
          fun h => by exfalso; revert h; decide,
          fun cid _ h _ => ?_⟩
  exfalso
  unfold capsHasNatOp at h
  have : ((0 : UInt32) &&& capBitNatOp (natOpIdxOfCid cid)) = (0 : UInt32) := by
    apply UInt32.eq_of_toBitVec_eq; simp
  rw [this] at h
  revert h; decide

/-- `ConIxWorker.ofEnv` establishes `WorkerInv` for any valid Phase-A `ce` satisfying `EnvSoAInv`
and `FastEnvSim` (with standard capacity bound `ec < 2^29`). -/
theorem ConIxWorker.ofEnv_workerInv {envAt : UInt32 → Env .anon} {ce : ConIxEnv}
    {ec cc mf : Nat}
    (hce : EnvSoAInv ce) (hsim : FastEnvSim ce envAt)
    (hec : ec < 2 ^ 29) :
    WorkerInv envAt (ConIxWorker.ofEnv ce ec cc mf) := by
  unfold ConIxWorker.ofEnv
  have hnatMax : ∀ a b, natMax a b = if a ≤ b then b else a := fun a b => by
    unfold natMax; cases hb : Nat.ble a b with
    | true => simp [Nat.le_of_ble_eq_true hb]
    | false =>
      have : ¬ (a ≤ b) := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; exact Bool.noConfusion hb
      simp [this]
  have hnatMin : ∀ a b, natMin a b = if a ≤ b then a else b := fun a b => by
    unfold natMin; cases hb : Nat.ble a b with
    | true => simp [Nat.le_of_ble_eq_true hb]
    | false =>
      have : ¬ (a ≤ b) := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; exact Bool.noConfusion hb
      simp [this]
  have hlc : natMax 256 (ec / 4) < 2 ^ 29 := by rw [hnatMax]; split <;> omega
  have hwmC : natMax 2048 (natMin 4096 (ec / 32)) < 2 ^ 32 := by
    rw [hnatMax, hnatMin]; split <;> split <;> omega
  have hfv := empty_scopeValid mf 1024 (by decide) initEpoch32
  have hfvEnt : FVarEntriesInv (ConIxArena.ofEnv ce ec (natMax 256 (ec / 4)))
      (ScopedFVarTable.empty mf 1024) := by
    refine ⟨?_, fun v h1 h2 => ?_⟩
    · unfold ScopedFVarTable.empty; dsimp only
      have : (if Nat.blt 1024 64 = true then 64 else 1024) = 1024 := by decide
      rw [this]; decide
    · unfold ScopedFVarTable.empty at h2; dsimp only at h2
      have : (1 : UInt32).toNat = 1 := rfl
      omega
  have hinitNe0 : initEpoch32 ≠ (0 : UInt32) := by decide
  refine ⟨hinitNe0, ConIxArena.ofEnv_arenaInv hce hec hlc,
    WmArea.empty_wf _ _ 1024 512 hwmC hwmC (by decide) (by decide),
    hfv.1, hfv.2, hfvEnt,
    EpochMap32.empty_inv _ _ _ hinitNe0,
    EpochMap32.empty_inv _ _ _ hinitNe0,
    EpochMap32.empty_inv _ _ _ hinitNe0,
    EpochMap32.empty_inv _ _ _ hinitNe0,
    EpochMap64.empty_inv _ _ _ hinitNe0,
    EpochMap32.empty_inv _ _ _ hinitNe0,
    EpochMap32.empty_inv _ _ _ hinitNe0,
    EpochMap64.empty_inv _ _ _ hinitNe0,
    EpochMap64.empty_inv _ _ _ hinitNe0,
    by rw [env_ofEnv]; exact hsim,
    by rw [env_ofEnv]; exact capsSound_zero ce envAt (0 : UInt32),
    Nat.zero_le _⟩

/-! ## Section 3: `ConIxEnv.empty_inv` -/

theorem ConstSoA.empty_wf (cap : Nat) : (ConstSoA.empty cap).wellFormed := by
  unfold ConstSoA.empty ConstSoA.wellFormed
  dsimp only
  refine ⟨by simp only [mkEnvFill32_size],
          by simp only [mkEnvFill32_size],
          by simp only [mkEnvFill32_size],
          by simp only [mkEnvFill32_size],
          by simp only [mkEnvFill32_size],
          by simp only [mkEnvFill32_size],
          by simp only [mkEnvFill32_size],
          by simp only [mkEnvFill32_size],
          by simp only [mkEnvFill32_size],
          fun i hi => ?_⟩
  rw [mkEnvFill32_size] at hi
  rw [mkEnvFill32_getElem! (0xFFFFFFFF : UInt32) hi, mkEnvFill32_getElem! nullHandle hi]
  exact ⟨by decide, fun _ => rfl⟩

private theorem push2_of_empty_getD_0 {a : Array UInt32} (ha : a.size = 0) (v0 v1 d : UInt32) :
    ((a.push v0).push v1).getD 0 d = v0 := by
  have h0 : (0 : Nat) < (a.push v0).size := by simp [ha]
  have h2 : (0 : Nat) < ((a.push v0).push v1).size := by simp [ha]
  rw [array_getD_eq_getElem! _ 0 _ h2, getElem!_pos ((a.push v0).push v1) 0 h2,
      Array.getElem_push_lt h0]
  have h1 : (0 : Nat) = a.size := ha.symm
  simp only [h1, Array.getElem_push_eq]

private theorem push2_of_empty_getD_1 {a : Array UInt32} (ha : a.size = 0) (v0 v1 d : UInt32) :
    ((a.push v0).push v1).getD 1 d = v1 := by
  have h2 : (1 : Nat) < ((a.push v0).push v1).size := by simp [ha]
  rw [array_getD_eq_getElem! _ 1 _ h2, getElem!_pos ((a.push v0).push v1) 1 h2]
  have h1 : (1 : Nat) = (a.push v0).size := by simp [ha]
  simp only [h1, Array.getElem_push_eq]

private theorem push1_of_empty_getD_0 {α : Type _} [Inhabited α] {a : Array α} (ha : a.size = 0)
    (x d : α) : (a.push x).getD 0 d = x := by
  have h1 : (0 : Nat) < (a.push x).size := by simp [ha]
  simp only [Array.getD, h1, ↓reduceDIte]
  change (a.push x)[0]'h1 = x
  have hlast : (a.push x)[0]'h1 = (a.push x)[a.size]'(by simp) := by congr 1; exact ha.symm
  rw [hlast, Array.getElem_push_eq]

private theorem push1_of_empty_getElem!_0 {α : Type _} [Inhabited α] {a : Array α} (ha : a.size = 0)
    (x : α) : (a.push x)[0]! = x := by
  have h1 : (0 : Nat) < (a.push x).size := by simp [ha]
  rw [getElem!_pos (a.push x) 0 h1]
  have h0 : (0 : Nat) = a.size := ha.symm
  simp only [h0, Array.getElem_push_eq]

theorem EnvExprSoA.empty_pagesInv (cap : Nat) : EnvExprPagesInv (EnvExprSoA.empty cap) := by
  unfold EnvExprSoA.empty EnvExprPage.pushNode EnvExprPage.empty
  dsimp only
  have hf2 : firstNodeHandle.toNat = 2 := by decide
  have hfMax : firstNodeHandle.toNat < maxPhaseAHandles := by decide
  have h0a : ((0 : UInt32) >>> exprPageShift).toNat = 0 := by decide
  have h0b : ((0 : UInt32) &&& exprPageMask).toNat = 0 := by decide
  have h1a : (blankHandle >>> exprPageShift).toNat = 0 := by decide
  have h1b : (blankHandle &&& exprPageMask).toNat = 1 := by decide
  have hEmpty35 : (Array.emptyWithCapacity (α := EnvExprPage) 35).size = 0 := by simp
  refine ⟨by simp, by change 2 ≤ firstNodeHandle.toNat; omega,
          by change firstNodeHandle.toNat < maxPhaseAHandles; exact hfMax,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [envEmptyU32_size]⟩
  · intro p hp
    change p < ((Array.emptyWithCapacity (α := EnvExprPage) 35).push _).size at hp
    rw [Array.size_push, hEmpty35] at hp
    have hp0 : p = 0 := by omega
    subst hp0
    change let pg := ((Array.emptyWithCapacity (α := EnvExprPage) 35).push _)[0]!
           pg.arg0.size = pg.info.size ∧ pg.arg1.size = pg.info.size ∧
           pg.hash32.size = pg.info.size ∧ pg.bvarMaskLo.size = pg.info.size ∧
           pg.bvarMaskHi.size = pg.info.size ∧ pg.info.size ≤ exprPageSize
    rw [push1_of_empty_getElem!_0 hEmpty35]
    exact ⟨by simp [envEmptyU32_size], by simp [envEmptyU32_size], by simp [envEmptyU32_size],
           by simp [envEmptyU32_size], by simp [envEmptyU32_size],
           by simp only [Array.size_push, envEmptyU32_size]; decide⟩
  · intro p hp
    change p + 1 < ((Array.emptyWithCapacity (α := EnvExprPage) 35).push _).size at hp
    rw [Array.size_push, hEmpty35] at hp; omega
  · change firstNodeHandle.toNat =
      (((Array.emptyWithCapacity (α := EnvExprPage) 35).push _).size - 1) * exprPageSize +
      ((Array.emptyWithCapacity (α := EnvExprPage) 35).push _)[
        ((Array.emptyWithCapacity (α := EnvExprPage) 35).push _).size - 1]!.info.size
    simp only [Array.size_push, hEmpty35, Nat.zero_add, Nat.sub_self, Nat.zero_mul]
    rw [push1_of_empty_getElem!_0 hEmpty35]
    simp only [Array.size_push, envEmptyU32_size, hf2]
  · unfold EnvExprSoA.infoAt EnvExprSoA.readPageField EnvExprSoA.readPageFieldBody
      EnvExprSoA.pageOf EnvExprSoA.offOf
    dsimp only
    rw [h0a, h0b, push1_of_empty_getD_0 hEmpty35]
    simp only [show ((0 : UInt32) == (0 : UInt32)) = true by decide, ↓reduceIte,
      push2_of_empty_getD_0 (envEmptyU32_size _), u32_or_zero]
  · unfold EnvExprSoA.infoAt EnvExprSoA.readPageField EnvExprSoA.readPageFieldBody
      EnvExprSoA.pageOf EnvExprSoA.offOf
    dsimp only
    rw [h1a, h1b, push1_of_empty_getD_0 hEmpty35]
    simp only [show ((0 : UInt32) == (0 : UInt32)) = true by decide, ↓reduceIte,
      push2_of_empty_getD_1 (envEmptyU32_size _), u32_or_zero]
  · unfold EnvExprSoA.arg0At EnvExprSoA.readPageField EnvExprSoA.readPageFieldBody
      EnvExprSoA.pageOf EnvExprSoA.offOf
    dsimp only
    rw [h1a, h1b, push1_of_empty_getD_0 hEmpty35]
    simp only [show ((1 : UInt32) == (0 : UInt32)) = false by decide,
      show ((1 : UInt32) == (1 : UInt32)) = true by decide, Bool.false_eq_true, ↓reduceIte,
      push2_of_empty_getD_1 (envEmptyU32_size _), u32_or_zero]
  · unfold EnvExprSoA.maskLoAt EnvExprSoA.readPageField EnvExprSoA.readPageFieldBody
      EnvExprSoA.pageOf EnvExprSoA.offOf
    dsimp only
    rw [h1a, h1b, push1_of_empty_getD_0 hEmpty35]
    simp only [show ((4 : UInt32) == (0 : UInt32)) = false by decide,
      show ((4 : UInt32) == (1 : UInt32)) = false by decide,
      show ((4 : UInt32) == (2 : UInt32)) = false by decide,
      show ((4 : UInt32) == (3 : UInt32)) = false by decide,
      show ((4 : UInt32) == (4 : UInt32)) = true by decide, Bool.false_eq_true, ↓reduceIte,
      push2_of_empty_getD_1 (envEmptyU32_size _), u32_or_zero]
  · unfold EnvExprSoA.maskHiAt EnvExprSoA.readPageField EnvExprSoA.readPageFieldBody
      EnvExprSoA.pageOf EnvExprSoA.offOf
    dsimp only
    rw [h1a, h1b, push1_of_empty_getD_0 hEmpty35]
    simp only [show ((5 : UInt32) == (0 : UInt32)) = false by decide,
      show ((5 : UInt32) == (1 : UInt32)) = false by decide,
      show ((5 : UInt32) == (2 : UInt32)) = false by decide,
      show ((5 : UInt32) == (3 : UInt32)) = false by decide,
      show ((5 : UInt32) == (4 : UInt32)) = false by decide, Bool.false_eq_true, ↓reduceIte,
      push2_of_empty_getD_1 (envEmptyU32_size _), u32_or_zero]

theorem ConIxEnv.empty_inv (constCap exprCap : Nat) :
    EnvSoAInv (ConIxEnv.empty constCap exprCap) := by
  let ce := ConIxEnv.empty constCap exprCap
  have hp := EnvExprSoA.empty_pagesInv exprCap
  have hLvlSz : ce.levels.info.size = 1 := by
    simp [ce, ConIxEnv.empty, EnvLevelSoA.empty, envEmptyU32_size]
  have hLvlInfo0 : ce.levels.infoAt 0 = packLvlInfo ltagZero lflagAlwaysZero := by
    unfold EnvLevelSoA.infoAt
    dsimp only [ce, ConIxEnv.empty, EnvLevelSoA.empty]
    rw [push1_of_empty_getD_0 (envEmptyU32_size _), u32_or_zero]
  have hLvlTag0 : ce.levels.tagAt 0 = ltagZero := by
    unfold EnvLevelSoA.tagAt; rw [hLvlInfo0]; decide
  have hWF : ce.wellFormed := by
    refine ⟨by omega,
      by simp [ce, ConIxEnv.empty, EnvLevelSoA.empty, envEmptyU32_size],
      by simp [ce, ConIxEnv.empty, EnvLevelSoA.empty, envEmptyU32_size],
      hLvlTag0, hp.totalGe2, hp.totalLtMax, ?_, ?_⟩
    · have hbi := hp.blankInfo
      change infoIsProofFast ((EnvExprSoA.empty exprCap).infoAt blankHandle) = true
      rw [hbi]; decide
    · exact ConstSoA.empty_wf _
  have hLC : ArenaLvlClosed (ConIxArena.ofEnv ce 64 64) := by
    intro u hu
    have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hu
    have hu0 : u = (0 : UInt32) := u32_eq_of_toNat_eq (by change u.toNat = 0; omega)
    subst hu0
    have htag : (ConIxArena.ofEnv ce 64 64).lvlTag (0 : UInt32) = ltagZero := by
      unfold ConIxArena.lvlTag ConIxArena.lvlInfo
      simp only [show isScratchHandle (0 : UInt32) = false by decide, Bool.false_eq_true, ↓reduceIte,
        env_ofEnv, u32_or_zero]; exact hLvlTag0
    exact ⟨fun h => by rw [htag] at h; exact absurd h (by decide),
           fun h => by rw [htag] at h; rcases h with h | h <;> exact absurd h (by decide)⟩
  have hLF : LvlFlagsSound (ConIxArena.ofEnv ce 64 64) := by
    intro u L hd
    have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hd.live
    have hu0 : u = (0 : UInt32) := u32_eq_of_toNat_eq (by change u.toNat = 0; omega)
    subst hu0
    have htag : (ConIxArena.ofEnv ce 64 64).lvlTag (0 : UInt32) = ltagZero := by
      unfold ConIxArena.lvlTag ConIxArena.lvlInfo
      simp only [show isScratchHandle (0 : UInt32) = false by decide, Bool.false_eq_true, ↓reduceIte,
        env_ofEnv, u32_or_zero]; exact hLvlTag0
    have hL : L = .zero := by
      cases hd with
      | zero _ _ => rfl
      | succ _ ht _ _ | max _ ht _ _ _ _ | imax _ ht _ _ _ _ | param _ ht _ =>
        rw [htag] at ht; exact absurd ht (by decide)
    subst hL
    have hfl : (ConIxArena.ofEnv ce 64 64).lvlFlags (0 : UInt32) = lflagAlwaysZero := by
      unfold ConIxArena.lvlFlags ConIxArena.lvlInfo
      simp only [show isScratchHandle (0 : UInt32) = false by decide, Bool.false_eq_true, ↓reduceIte,
        env_ofEnv, u32_or_zero]
      rw [show (0 : UInt32).toNat = 0 from rfl, hLvlInfo0]; decide
    refine ⟨fun _ _ => rfl,
            fun hnz => by unfold ConIxArena.lvlIsNeverZero at hnz; rw [hfl] at hnz; exact absurd hnz (by decide),
            fun _ _ _ => rfl⟩
  have hEC : ArenaExprClosed (ConIxArena.ofEnv ce 64 64) := by
    intro e hr
    have ⟨hns, hge1, hlt2⟩ := (ofEnv_realExpr_iff 64 64 e).mp hr
    have htot2 : ce.exprs.totalSize.toNat = 2 := by
      change firstNodeHandle.toNat = 2; decide
    have he1 : e = blankHandle := u32_eq_of_toNat_eq (by change e.toNat = 1; omega)
    subst he1
    have hbi : ce.exprs.infoAt blankHandle = packInfo etagSort false false false true pwCodeAlways (0 : UInt32) := hp.blankInfo
    have hba0 : ce.exprs.arg0At blankHandle = (0 : UInt32) := hp.blankArg0
    have htag : (ConIxArena.ofEnv ce 64 64).exprTag blankHandle = etagSort := by
      unfold ConIxArena.exprTag ConIxArena.exprInfo
      simp only [show isScratchHandle blankHandle = false by decide, Bool.false_eq_true, ↓reduceIte,
        env_ofEnv, u32_or_zero, hbi]; decide
    have ha0 : (ConIxArena.ofEnv ce 64 64).exprArg0 blankHandle = (0 : UInt32) := by
      unfold ConIxArena.exprArg0
      simp only [show isScratchHandle blankHandle = false by decide, Bool.false_eq_true, ↓reduceIte,
        env_ofEnv, u32_or_zero, hba0]
    refine ⟨fun h => by rw [htag] at h; exact absurd h (by decide),
            fun _ => by rw [ha0]; exact (ofEnv_liveLvl_iff 64 64 0).mpr ⟨by decide, by change 0 < ce.levels.info.size; omega⟩,
            fun h => by rw [htag] at h; exact absurd h (by decide),
            fun h => by rw [htag] at h; exact absurd h (by decide),
            fun h => by rw [htag] at h; rcases h with h | h | h <;> exact absurd h (by decide),
            fun h => by rw [htag] at h; exact absurd h (by decide),
            fun h => by rw [htag] at h; exact absurd h (by decide),
            fun h => by rw [htag] at h; exact absurd h (by decide),
            fun h => by rw [htag] at h; exact absurd h (by decide)⟩
  have hMO : ∀ {e E}, ExprDenotes (ConIxArena.ofEnv ce 64 64) e E →
      ExprMetaOk (ConIxArena.ofEnv ce 64 64) e E := by
    intro e E hd
    have ⟨hns, hge1, hlt2⟩ := (ofEnv_realExpr_iff 64 64 e).mp hd.real
    have htot2 : ce.exprs.totalSize.toNat = 2 := by change firstNodeHandle.toNat = 2; decide
    have he1 : e = blankHandle := u32_eq_of_toNat_eq (by change e.toNat = 1; omega)
    subst he1
    have hbi : ce.exprs.infoAt blankHandle = packInfo etagSort false false false true pwCodeAlways (0 : UInt32) := hp.blankInfo
    have hba0 : ce.exprs.arg0At blankHandle = (0 : UInt32) := hp.blankArg0
    have hmlo : ce.exprs.maskLoAt blankHandle = (0 : UInt32) := hp.blankMaskLo
    have hmhi : ce.exprs.maskHiAt blankHandle = (0 : UInt32) := hp.blankMaskHi
    have hinf : (ConIxArena.ofEnv ce 64 64).exprInfo blankHandle =
        packInfo etagSort false false false true pwCodeAlways (0 : UInt32) := by
      unfold ConIxArena.exprInfo
      simp only [show isScratchHandle blankHandle = false by decide, Bool.false_eq_true, ↓reduceIte,
        env_ofEnv, u32_or_zero, hbi]
    have htag : (ConIxArena.ofEnv ce 64 64).exprTag blankHandle = etagSort := by
      unfold ConIxArena.exprTag; rw [hinf]; decide
    have ha0 : (ConIxArena.ofEnv ce 64 64).exprArg0 blankHandle = (0 : UInt32) := by
      unfold ConIxArena.exprArg0
      simp only [show isScratchHandle blankHandle = false by decide, Bool.false_eq_true, ↓reduceIte,
        env_ofEnv, u32_or_zero, hba0]
    have hE : E = .sort .zero := by
      cases hd with
      | @sort _ _ L _ _ ha0' hu =>
        rw [ha0] at ha0'; subst ha0'
        have hL0 : L = Level.zero := by
          cases hu with
          | zero _ _ => rfl
          | succ _ ht _ _ | max _ ht _ _ _ _ | imax _ ht _ _ _ _ | param _ ht _ =>
            unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht
            simp only [show isScratchHandle (0 : UInt32) = false by decide, Bool.false_eq_true,
              ↓reduceIte, env_ofEnv, u32_or_zero] at ht
            rw [show (0 : UInt32).toNat = 0 from rfl, hLvlInfo0] at ht
            exact absurd ht (by decide)
        rw [hL0]
      | bvar _ ht _ | fvar _ ht _ _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
      | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
      | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
        rw [htag] at ht; exact absurd ht (by decide)
    subst hE
    have hlo : (ConIxArena.ofEnv ce 64 64).exprMaskLo blankHandle = (0 : UInt32) := by
      unfold ConIxArena.exprMaskLo
      simp only [show isScratchHandle blankHandle = false by decide, Bool.false_eq_true, ↓reduceIte,
        env_ofEnv, u32_or_zero, hmlo]
    have hhi : (ConIxArena.ofEnv ce 64 64).exprMaskHi blankHandle = (0 : UInt32) := by
      unfold ConIxArena.exprMaskHi
      simp only [show isScratchHandle blankHandle = false by decide, Bool.false_eq_true, ↓reduceIte,
        env_ofEnv, u32_or_zero, hmhi]
    exact ⟨by rw [hlo, hhi]; exact bVarMaskInv_sort .zero,
           fun _ => Nat.zero_le _, fun _ => rfl, fun _ _ _ => rfl,
           fun _ => Or.inl rfl⟩
  exact ⟨hWF, by change ce.levels.info.size < 2 ^ 29; omega, hp, hLC, hLF, hEC, hMO⟩

/-! ## Section 4: `ConIxArena.mkStrLit_spec` (Phase-B Scratch String Literals) -/

private theorem arenaExt_strLitToString_eq {a a' : ConIxArena} (hext : ArenaExt a a')
    {e : ExprId} (hl : LiveExprHandle a e)
    (hstr : LiveStrHandle a (a.exprArg0 e) (a.exprArg1 e).toNat) :
    a'.strLitToString e = a.strLitToString e := by
  unfold ConIxArena.strLitToString
  dsimp only
  rw [hext.exprArg0_eq hl, hext.exprArg1_eq hl, hext.strOffAt_eq hstr]
  have hloop : ∀ r k acc, k + r = (a.exprArg1 e).toNat →
      ConIxArena.strLitBytesLoop a' (isScratchHandle (a.exprArg0 e))
        (a.strOffAt (a.exprArg0 e)).toNat (a.exprArg1 e).toNat r k acc =
      ConIxArena.strLitBytesLoop a (isScratchHandle (a.exprArg0 e))
        (a.strOffAt (a.exprArg0 e)).toNat (a.exprArg1 e).toNat r k acc := by
    intro r; induction r with
    | zero => intro _ _ _; rfl
    | succ r ih =>
      intro k acc hkr
      unfold ConIxArena.strLitBytesLoop
      have hnb : Nat.ble (a.exprArg1 e).toNat k = false := by
        cases hb : Nat.ble (a.exprArg1 e).toNat k with
        | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega
      simp only [hnb, Bool.false_eq_true, ↓reduceIte]
      have hbyte : a'.strByteAt (isScratchHandle (a.exprArg0 e)) ((a.strOffAt (a.exprArg0 e)).toNat + k) =
          a.strByteAt (isScratchHandle (a.exprArg0 e)) ((a.strOffAt (a.exprArg0 e)).toNat + k) := by
        unfold ConIxArena.strByteAt; unfold LiveStrHandle at hstr
        cases hs : isScratchHandle (a.exprArg0 e) with
        | true =>
          simp only [hs, ↓reduceIte] at hstr ⊢
          exact congrArg (· ||| (0 : UInt8))
            (hext.exprExt.strByte_agree ((a.strOffAt (a.exprArg0 e)).toNat + k) (by omega))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hext.env_eq_get]
      rw [hbyte]; exact ih (k + 1) _ (by omega)
  rw [hloop (a.exprArg1 e).toNat 0 ByteArray.empty (Nat.zero_add _)]

private theorem exprDenotes_restrict_eb {a a' : ConIxArena} (hext : ArenaExt a a')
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
  | @const e cid sl us _ ht ha0 ha1 _ hlen hus =>
    intro hr
    have ht' : a.exprTag e = etagConst := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = cid := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = sl := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    obtain ⟨hsl, helems⟩ := (hecl e hr).2.2.2.1 ht'
    rw [ha1'] at hsl helems
    rw [hext.env_eq_get]
    refine .const hr ht' ha0' ha1' hsl hlen (fun i hi => ?_)
    have heq := hext.lvlSliceElemAt_eq hsl (hlen ▸ hi)
    exact lvlDenotes_restrict hext hlcl (heq ▸ hus i hi) (helems i (hlen ▸ hi))
  | @app e f x F X _ ht ha0 ha1 _ _ ih0 ih1 =>
    intro hr
    have ht' : a.exprTag e = etagApp := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = f := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = x := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have ⟨hf, hx⟩ := (hecl e hr).2.2.2.2.1 (Or.inl ht')
    exact .app hr ht' ha0' ha1' (ih0 (ha0' ▸ hf)) (ih1 (ha1' ▸ hx))
  | @lam e ty bd Ty Bd _ ht ha0 ha1 _ _ ih0 ih1 =>
    intro hr
    have ht' : a.exprTag e = etagLam := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = ty := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = bd := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have ⟨h0, h1⟩ := (hecl e hr).2.2.2.2.1 (Or.inr (Or.inl ht'))
    rw [hext.exprPwCode_eq hr.toLive]
    exact .lam hr ht' ha0' ha1' (ih0 (ha0' ▸ h0)) (ih1 (ha1' ▸ h1))
  | @forallE e ty bd Ty Bd _ ht ha0 ha1 _ _ ih0 ih1 =>
    intro hr
    have ht' : a.exprTag e = etagForallE := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = ty := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = bd := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have ⟨h0, h1⟩ := (hecl e hr).2.2.2.2.1 (Or.inr (Or.inr ht'))
    rw [hext.exprPwCode_eq hr.toLive]
    exact .forallE hr ht' ha0' ha1' (ih0 (ha0' ▸ h0)) (ih1 (ha1' ▸ h1))
  | @letE e ty ex vl bd Ty V B _ ht ha0 ha1 _ hx0 hx1 _ _ _ iht ihv ihb =>
    intro hr
    have ht' : a.exprTag e = etagLetE := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = ty := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = ex := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have ⟨h0, hcx, hcx0, hcx1⟩ := (hecl e hr).2.2.2.2.2.1 ht'
    rw [ha0'] at h0; rw [ha1'] at hcx hcx0 hcx1
    have hx0' : a.extra0At ex = vl := by rw [← hext.extra0At_eq hcx]; exact hx0
    have hx1' : a.extra1At ex = bd := by rw [← hext.extra1At_eq hcx]; exact hx1
    exact .letE hr ht' ha0' ha1' hcx hx0' hx1' (iht h0) (ihv (hx0' ▸ hcx0)) (ihb (hx1' ▸ hcx1))
  | @natImm e lo hi _ ht ha0 ha1 =>
    intro hr
    exact .natImm hr (by rw [← hext.exprTag_eq hr.toLive]; exact ht)
      (by rw [← hext.exprArg0_eq hr.toLive]; exact ha0)
      (by rw [← hext.exprArg1_eq hr.toLive]; exact ha1)
  | @natBig e nh _ ht ha0 _ =>
    intro hr
    have ht' : a.exprTag e = etagNatBig := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = nh := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have hnat := ha0' ▸ (hecl e hr).2.2.2.2.2.2.1 ht'
    rw [hext.natPoolAt_eq hnat]
    exact .natBig hr ht' ha0' hnat
  | @strLit e sh len _ ht ha0 ha1 _ =>
    intro hr
    have ht' : a.exprTag e = etagStrLit := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = sh := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = len := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have hstr := ha0' ▸ ha1' ▸ (hecl e hr).2.2.2.2.2.2.2.1 ht'
    rw [arenaExt_strLitToString_eq hext hr.toLive (ha0'.symm ▸ ha1'.symm ▸ hstr)]
    exact .strLit hr ht' ha0' ha1' hstr
  | @proj e scid ex fidx sub Sub _ ht ha0 ha1 _ hx0 hx1 _ ih =>
    intro hr
    have ht' : a.exprTag e = etagProj := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = scid := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = ex := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have ⟨hcx, hcx1⟩ := (hecl e hr).2.2.2.2.2.2.2.2 ht'
    rw [ha1'] at hcx hcx1
    have hx0' : a.extra0At ex = fidx := by rw [← hext.extra0At_eq hcx]; exact hx0
    have hx1' : a.extra1At ex = sub := by rw [← hext.extra1At_eq hcx]; exact hx1
    rw [hext.env_eq_get]
    exact .proj hr ht' ha0' ha1' hcx hx0' hx1' (ih (hx1' ▸ hcx1))

private theorem arenaInv_extend_one_eb {a a' : ConIxArena} {id : ExprId} {Enew : Expr .anon}
    (hi : ArenaInv a) (hext : ArenaExt a a') (hlInv : ArenaLvlInv a')
    (hsz : ScratchExprSizesOk a'.scratchExprs)
    (hid : id = mkScratchHandle a.scratchExprs.exprCount.toNat)
    (hcnt : a'.scratchExprs.exprCount.toNat = a.scratchExprs.exprCount.toNat + 1)
    (hden : ExprDenotes a' id Enew) (hmeta : ExprMetaOk a' id Enew)
    (hsubOk : SubstMemoSoAOk a'.scratchExprs)
    (hnewCl :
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
    ArenaInv a' := by
  have hsiId : scratchIndex id = a.scratchExprs.exprCount.toNat :=
    hid ▸ scratchIndex_mkScratchHandle (by have := hi.sizesOk.1; have := hi.sizesOk.2.1; omega)
  have hscrId : isScratchHandle id = true := hid ▸ isScratchHandle_mkScratchHandle _
  have hSplit : ∀ e, RealExprHandle a' e → RealExprHandle a e ∨
      (isScratchHandle e = true ∧ scratchIndex e = scratchIndex id) := by
    intro e hr
    unfold RealExprHandle at hr ⊢
    cases hs : isScratchHandle e with
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte, hext.env_eq_get] at hr ⊢
      exact Or.inl hr
    | true =>
      simp only [hs, ↓reduceIte] at hr ⊢
      by_cases hlt : scratchIndex e < a.scratchExprs.exprCount.toNat
      · exact Or.inl ⟨hr.1, hlt⟩
      · exact Or.inr ⟨trivial, by omega⟩
  refine ⟨hlInv, hext.env_eq_get ▸ hi.envMax, hext.env_eq_get ▸ hi.envNullZero,
    by have := hi.scrCountGe2; omega,
    by rw [hext.exprExt.info_agree 0 (by have := hi.scrCountGe2; omega)]; exact hi.scrSlot0Zero,
    by rw [hext.exprExt.info_agree 1 (by have := hi.scrCountGe2; omega)]; exact hi.scrSlot1Zero,
    hsz, hext.env_eq_get ▸ hi.envWF, ?_, ?_, hsubOk⟩
  · intro e hr
    rcases hSplit e hr with hr0 | ⟨hse, hsie⟩
    · have hcl := hi.exprClosed e hr0
      rw [hext.exprTag_eq hr0.toLive, hext.exprArg0_eq hr0.toLive, hext.exprArg1_eq hr0.toLive]
      refine ⟨fun h => hext.realExpr_mono (hcl.1 h),
              fun h => hext.liveLvl_mono (hcl.2.1 h),
              fun h => hext.liveLvl_mono (hcl.2.2.1 h),
              fun h => let ⟨hsl, hel⟩ := hcl.2.2.2.1 h; ⟨hext.liveLvlSlice_mono hsl, fun i hi' => by
                rw [hext.lvlSliceElemAt_eq hsl hi']; exact hext.liveLvl_mono (hel i hi')⟩,
              fun h => let ⟨c0, c1⟩ := hcl.2.2.2.2.1 h; ⟨hext.realExpr_mono c0, hext.realExpr_mono c1⟩,
              fun h => let ⟨c0, cx, cx0, cx1⟩ := hcl.2.2.2.2.2.1 h
                ⟨hext.realExpr_mono c0, hext.liveExtra_mono cx,
                 by rw [hext.extra0At_eq cx]; exact hext.realExpr_mono cx0,
                 by rw [hext.extra1At_eq cx]; exact hext.realExpr_mono cx1⟩,
              fun h => hext.liveNat_mono (hcl.2.2.2.2.2.2.1 h),
              fun h => hext.liveStr_mono (hcl.2.2.2.2.2.2.2.1 h),
              fun h => let ⟨cx, cx1⟩ := hcl.2.2.2.2.2.2.2.2 h
                ⟨hext.liveExtra_mono cx, by rw [hext.extra1At_eq cx]; exact hext.realExpr_mono cx1⟩⟩
    · have hinf : a'.exprInfo e = a'.exprInfo id := by unfold ConIxArena.exprInfo; simp [hse, hscrId, hsie]
      have ht : a'.exprTag e = a'.exprTag id := by unfold ConIxArena.exprTag; rw [hinf]
      have ha0 : a'.exprArg0 e = a'.exprArg0 id := by unfold ConIxArena.exprArg0; simp [hse, hscrId, hsie]
      have ha1 : a'.exprArg1 e = a'.exprArg1 id := by unfold ConIxArena.exprArg1; simp [hse, hscrId, hsie]
      rw [ht, ha0, ha1]; exact hnewCl
  · intro e E hd
    rcases hSplit e hd.real with hr0 | ⟨hse, hsie⟩
    · have hd0 := exprDenotes_restrict_eb hext hi.lvlInv.closed hi.exprClosed hd hr0
      have hm := hi.metaOk hd0
      exact ⟨by rw [hext.exprMaskLo_eq hr0.toLive, hext.exprMaskHi_eq hr0.toLive]; exact hm.mask,
             by rw [hext.exprBVarBound_eq hr0.toLive]; exact hm.bvb,
             by rw [hext.exprHasFVar_eq hr0.toLive]; exact hm.noFVar,
             by rw [hext.exprHasLP_eq hr0.toLive]; exact hm.noLP,
             by rw [hext.exprIsProofFast_eq hr0.toLive, hext.env_eq_get]; exact hm.proofFast⟩
    · have hinf : a'.exprInfo e = a'.exprInfo id := by unfold ConIxArena.exprInfo; simp [hse, hscrId, hsie]
      have ha0 : a'.exprArg0 e = a'.exprArg0 id := by unfold ConIxArena.exprArg0; simp [hse, hscrId, hsie]
      have ha1 : a'.exprArg1 e = a'.exprArg1 id := by unfold ConIxArena.exprArg1; simp [hse, hscrId, hsie]
      have hlo : a'.exprMaskLo e = a'.exprMaskLo id := by unfold ConIxArena.exprMaskLo; simp [hse, hscrId, hsie]
      have hhi : a'.exprMaskHi e = a'.exprMaskHi id := by unfold ConIxArena.exprMaskHi; simp [hse, hscrId, hsie]
      have hEeq : E = Enew := hd.det (exprDenotes_of_same_slot hd.real hinf ha0 ha1 hden)
      subst hEeq
      exact ⟨by rw [hlo, hhi]; exact hmeta.mask,
             by unfold ConIxArena.exprBVarBound; rw [hinf]; exact hmeta.bvb,
             by unfold ConIxArena.exprHasFVar; rw [hinf]; exact hmeta.noFVar,
             by unfold ConIxArena.exprHasLP; rw [hinf]; exact hmeta.noLP,
             by unfold ConIxArena.exprIsProofFast; rw [hinf]; exact hmeta.proofFast⟩

theorem ConIxArena.mkStrLit_spec (a : ConIxArena) (bs : Array UInt8) (epoch : UInt32)
    (hi : ArenaInv a) :
    let (a', id) := a.mkStrLit bs epoch
    ArenaExt a a' ∧ ArenaInv a' ∧
    (isSentinel32 id = false →
      ExprDenotes a' id (.lit (.strVal (a'.strLitToString id))) ∧
      (∀ s : String, bs = s.toUTF8.data → a'.strLitToString id = s)) := by
  rcases a with ⟨eb, sl, se⟩
  unfold ConIxArena.mkStrLit
  dsimp only
  cases hCap : (u32Le se.strOffCap se.strOffCount ||
      !Nat.ble (se.strByteCount.toNat + bs.size) se.strByteCap.toNat) with
  | true =>
    simp only [↓reduceIte]
    exact ⟨ArenaExt.refl _, hi, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hO, hB⟩ := Bool.or_eq_false_iff.mp hCap
    have hOffLt : se.strOffCount.toNat < se.strOffCap.toNat := by
      by_cases h : se.strOffCount.toNat < se.strOffCap.toNat
      · exact h
      · exfalso; rw [(u32Le_eq_true _ _).mpr (by omega)] at hO; exact Bool.noConfusion hO
    have hByLe : se.strByteCount.toNat + bs.size ≤ se.strByteCap.toNat := by
      cases hb : Nat.ble (se.strByteCount.toNat + bs.size) se.strByteCap.toNat with
      | true => exact Nat.le_of_ble_eq_true hb
      | false => rw [hb] at hB; exact Bool.noConfusion hB
    have hsz := hi.sizesOk
    have hByCapLt : se.strByteCap.toNat < 2 ^ 32 := UInt32.toNat_lt _
    have hBsLt : bs.size < 2 ^ 32 := by omega
    have hOffCapLt : se.strOffCap.toNat < 2 ^ 29 := hsz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hOffSz : se.strOff.size = se.strOffCap.toNat := hsz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hBySz : se.strBytes.size = se.strByteCap.toNat := hsz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hOffAdd : (se.strOffCount + (1 : UInt32)).toNat = se.strOffCount.toNat + 1 :=
      u32_add_toNat_fs (by show se.strOffCount.toNat + 1 < 2 ^ 32; omega)
    have hByAdd : (se.strByteCount + UInt32.ofNat bs.size).toNat = se.strByteCount.toNat + bs.size := by
      rw [UInt32.toNat_add, u32_ofNat_toNat hBsLt, Nat.mod_eq_of_lt (by omega)]
    let offIdx := se.strOffCount.toNat
    let byteStart := se.strByteCount.toNat
    let offHandle := mkScratchHandle offIdx
    let se1 : ScratchExprSoA := { se with
      strOff       := se.strOff.setIfInBounds offIdx (UInt32.ofNat byteStart)
      strBytes     := ConIxArena.writeScratchBytesLoop bs byteStart bs.size 0 se.strBytes
      strOffCount  := se.strOffCount + (1 : UInt32)
      strByteCount := se.strByteCount + UInt32.ofNat bs.size }
    have hsz1 : ScratchExprSizesOk se1 := by
      refine ⟨hsz.1, hsz.2.1, hsz.2.2.1, hsz.2.2.2.1, hsz.2.2.2.2.1, hsz.2.2.2.2.2.1,
              hsz.2.2.2.2.2.2.1, hsz.2.2.2.2.2.2.2.1, hsz.2.2.2.2.2.2.2.2.1,
              hsz.2.2.2.2.2.2.2.2.2.1, hsz.2.2.2.2.2.2.2.2.2.2.1, hsz.2.2.2.2.2.2.2.2.2.2.2.1,
              hsz.2.2.2.2.2.2.2.2.2.2.2.2.1, hsz.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hsz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hsz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hOffCapLt,
              by show (se.strOffCount + (1 : UInt32)).toNat ≤ se.strOffCap.toNat; omega,
              by show (se.strOff.setIfInBounds offIdx _).size = se.strOffCap.toNat; simp [hOffSz],
              by show (se.strByteCount + UInt32.ofNat bs.size).toNat ≤ se.strByteCap.toNat; omega,
              by show (ConIxArena.writeScratchBytesLoop bs byteStart bs.size 0 se.strBytes).size = se.strByteCap.toNat
                 rw [writeScratchBytesLoop_size, hBySz]⟩
    have hext1 : ScratchExprExt se se1 := by
      refine ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
              by show se.strOffCount.toNat ≤ (se.strOffCount + (1 : UInt32)).toNat; omega,
              by show se.strByteCount.toNat ≤ (se.strByteCount + UInt32.ofNat bs.size).toNat; omega,
              fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
              fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, id⟩
      · intro i hi'
        show (se.strOff.setIfInBounds offIdx (UInt32.ofNat byteStart)).getD i 0 = se.strOff.getD i 0
        rw [array_getD_eq_getElem! _ i _ (by simp [hOffSz]; omega),
            array_getD_eq_getElem! se.strOff i _ (by omega),
            array_setIfInBounds_getElem! se.strOff offIdx i _ (by omega)]
        have hne : i ≠ offIdx := by omega
        simp [hne]
      · intro i hi'
        show (ConIxArena.writeScratchBytesLoop bs byteStart bs.size 0 se.strBytes).getD i 0 = se.strBytes.getD i 0
        rw [array_getD_eq_getElem! _ i _ (by rw [writeScratchBytesLoop_size]; omega),
            array_getD_eq_getElem! se.strBytes i _ (by omega),
            writeScratchBytesLoop_getElem! bs byteStart bs.size 0 se.strBytes i (by omega) (by omega) (by omega)]
        have hno : ¬ (byteStart ≤ i ∧ i < byteStart + bs.size) := by omega
        simp [hno]
    let a1 : ConIxArena := ⟨eb, sl, se1⟩
    have hextA1 : ArenaExt ⟨eb, sl, se⟩ a1 := ⟨rfl, ScratchLvlExt.refl _, hext1⟩
    have hi1 : ArenaInv a1 := by
      refine ⟨arenaLvlInv_of_eq hi.lvlInv rfl rfl, hi.envMax, hi.envNullZero, hi.scrCountGe2,
              hi.scrSlot0Zero, hi.scrSlot1Zero, hsz1, hi.envWF, ?_, ?_, hi.substMemoOk⟩
      · intro e hr
        have hr0 : RealExprHandle ⟨eb, sl, se⟩ e := by
          unfold RealExprHandle at hr ⊢; cases hs : isScratchHandle e <;> simpa [hs, a1, ConIxArena.env] using hr
        have hcl := hi.exprClosed e hr0
        have ht : a1.exprTag e = (⟨eb, sl, se⟩ : ConIxArena).exprTag e := hextA1.exprTag_eq hr0.toLive
        have ha0 : a1.exprArg0 e = (⟨eb, sl, se⟩ : ConIxArena).exprArg0 e := hextA1.exprArg0_eq hr0.toLive
        have ha1 : a1.exprArg1 e = (⟨eb, sl, se⟩ : ConIxArena).exprArg1 e := hextA1.exprArg1_eq hr0.toLive
        rw [ht, ha0, ha1]
        refine ⟨fun h => hextA1.realExpr_mono (hcl.1 h),
                fun h => hextA1.liveLvl_mono (hcl.2.1 h),
                fun h => hextA1.liveLvl_mono (hcl.2.2.1 h),
                fun h => let ⟨hsl, hel⟩ := hcl.2.2.2.1 h; ⟨hextA1.liveLvlSlice_mono hsl, fun i hi' => by
                  rw [hextA1.lvlSliceElemAt_eq hsl hi']; exact hextA1.liveLvl_mono (hel i hi')⟩,
                fun h => let ⟨c0, c1⟩ := hcl.2.2.2.2.1 h; ⟨hextA1.realExpr_mono c0, hextA1.realExpr_mono c1⟩,
                fun h => let ⟨c0, cx, cx0, cx1⟩ := hcl.2.2.2.2.2.1 h
                  ⟨hextA1.realExpr_mono c0, hextA1.liveExtra_mono cx,
                   by rw [hextA1.extra0At_eq cx]; exact hextA1.realExpr_mono cx0,
                   by rw [hextA1.extra1At_eq cx]; exact hextA1.realExpr_mono cx1⟩,
                fun h => hextA1.liveNat_mono (hcl.2.2.2.2.2.2.1 h),
                fun h => hextA1.liveStr_mono (hcl.2.2.2.2.2.2.2.1 h),
                fun h => let ⟨cx, cx1⟩ := hcl.2.2.2.2.2.2.2.2 h
                  ⟨hextA1.liveExtra_mono cx, by rw [hextA1.extra1At_eq cx]; exact hextA1.realExpr_mono cx1⟩⟩
      · intro e E hd
        have hr0 : RealExprHandle ⟨eb, sl, se⟩ e := by
          have hr := hd.real; unfold RealExprHandle at hr ⊢
          cases hs : isScratchHandle e <;> simpa [hs, a1, ConIxArena.env] using hr
        have hd0 := exprDenotes_restrict_eb hextA1 hi.lvlInv.closed hi.exprClosed hd hr0
        have hm := hi.metaOk hd0
        exact ⟨by rw [hextA1.exprMaskLo_eq hr0.toLive, hextA1.exprMaskHi_eq hr0.toLive]; exact hm.mask,
               by rw [hextA1.exprBVarBound_eq hr0.toLive]; exact hm.bvb,
               by rw [hextA1.exprHasFVar_eq hr0.toLive]; exact hm.noFVar,
               by rw [hextA1.exprHasLP_eq hr0.toLive]; exact hm.noLP,
               by rw [hextA1.exprIsProofFast_eq hr0.toLive, hextA1.env_eq_get]; exact hm.proofFast⟩
    have hScrOff : isScratchHandle offHandle = true := isScratchHandle_mkScratchHandle _
    have hSiOff : scratchIndex offHandle = offIdx := scratchIndex_mkScratchHandle (by omega)
    have hOffAt1 : a1.strOffAt offHandle = UInt32.ofNat byteStart := by
      unfold ConIxArena.strOffAt; simp only [hScrOff, ↓reduceIte, hSiOff, u32_or_zero]
      show (se.strOff.setIfInBounds offIdx (UInt32.ofNat byteStart)).getD offIdx 0 = UInt32.ofNat byteStart
      rw [array_getD_eq_getElem! _ offIdx _ (by simp [hOffSz]; omega),
          array_setIfInBounds_getElem! se.strOff offIdx offIdx _ (by omega)]
      simp
    have hLiveStr1 : LiveStrHandle a1 offHandle bs.size := by
      unfold LiveStrHandle; simp only [hScrOff, ↓reduceIte, hSiOff, hOffAt1]
      refine ⟨by show offIdx < (se.strOffCount + (1 : UInt32)).toNat; omega, ?_⟩
      rw [u32_ofNat_toNat (by omega)]
      show byteStart + bs.size ≤ (se.strByteCount + UInt32.ofNat bs.size).toNat; omega
    let infoS := packInfo etagStrLit false false false false pwCodeUnknown (0 : UInt32)
    let hS := ConIxEnv.hashBytesU8Loop bs bs.size 0 (mixHash32 (47 : UInt32) (UInt32.ofNat bs.size))
    change let p := se1.allocNode infoS offHandle (UInt32.ofNat bs.size) hS (0 : UInt32) (0 : UInt32)
           ArenaExt ⟨eb, sl, se⟩ ⟨eb, sl, p.1⟩ ∧ ArenaInv ⟨eb, sl, p.1⟩ ∧
           (isSentinel32 p.2 = false →
             ExprDenotes ⟨eb, sl, p.1⟩ p.2 (.lit (.strVal (ConIxArena.mk eb sl p.1 |>.strLitToString p.2))) ∧
             (∀ s : String, bs = s.toUTF8.data → (ConIxArena.mk eb sl p.1 |>.strLitToString p.2) = s))
    by_cases hfull : se1.exprCount.toNat < se1.exprCap.toNat
    · have halN := allocNode_spec se1 infoS offHandle (UInt32.ofNat bs.size) hS (0 : UInt32) (0 : UInt32) hsz1 hfull
      rcases hn : se1.allocNode infoS offHandle (UInt32.ofNat bs.size) hS (0 : UInt32) (0 : UInt32) with ⟨se2, id⟩
      simp only [hn] at halN ⊢
      obtain ⟨hid, hcnt2, hsz2, hext2, hinf2, ha02, ha12, hlo2, hhi2⟩ := halN
      let a2 : ConIxArena := ⟨eb, sl, se2⟩
      have hext12 : ArenaExt a1 a2 := ⟨rfl, ScratchLvlExt.refl _, hext2⟩
      have hext02 : ArenaExt ⟨eb, sl, se⟩ a2 := hextA1.trans hext12
      have hScrId : isScratchHandle id = true := hid ▸ isScratchHandle_mkScratchHandle _
      have hSiId : scratchIndex id = se1.exprCount.toNat :=
        hid ▸ scratchIndex_mkScratchHandle (by have := hsz1.1; omega)
      have hrId : RealExprHandle a2 id := by
        unfold RealExprHandle; simp only [hScrId, ↓reduceIte, hSiId]
        exact ⟨hi1.scrCountGe2, by dsimp only [a2]; omega⟩
      have hinfoId : a2.exprInfo id = infoS := by
        unfold ConIxArena.exprInfo; simp only [hScrId, ↓reduceIte, u32_or_zero]; exact hinf2
      have htagId : a2.exprTag id = etagStrLit := by
        unfold ConIxArena.exprTag; rw [hinfoId]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
      have ha0Id : a2.exprArg0 id = offHandle := by
        unfold ConIxArena.exprArg0; simp only [hScrId, ↓reduceIte, u32_or_zero]; exact ha02
      have ha1Id : a2.exprArg1 id = UInt32.ofNat bs.size := by
        unfold ConIxArena.exprArg1; simp only [hScrId, ↓reduceIte, u32_or_zero]; exact ha12
      have hLiveStr2 : LiveStrHandle a2 offHandle (UInt32.ofNat bs.size).toNat := by
        rw [u32_ofNat_toNat hBsLt]; exact hext12.liveStr_mono hLiveStr1
      have hden : ExprDenotes a2 id (.lit (.strVal (a2.strLitToString id))) :=
        .strLit hrId htagId ha0Id ha1Id hLiveStr2
      have hmeta : ExprMetaOk a2 id (.lit (.strVal (a2.strLitToString id))) :=
        ⟨by unfold ConIxArena.exprMaskLo ConIxArena.exprMaskHi
            simp only [hScrId, ↓reduceIte, u32_or_zero]; rw [hlo2, hhi2]; exact bVarMaskInv_lit _,
         fun _ => Nat.zero_le _, fun _ => rfl, fun _ => trivial,
         fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hinfoId] at hpf; dsimp only [infoS] at hpf; rw [infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩
      have hi2 := arenaInv_extend_one_eb hi1 hext12 (arenaLvlInv_of_eq hi.lvlInv rfl rfl) hsz2 hid hcnt2 hden hmeta
        (hext2.substMemo_pres hi1.substMemoOk)
        ⟨fun ht => by rw [htagId] at ht; exact absurd ht (by decide),
         fun ht => by rw [htagId] at ht; exact absurd ht (by decide),
         fun ht => by rw [htagId] at ht; exact absurd ht (by decide),
         fun ht => by rw [htagId] at ht; exact absurd ht (by decide),
         fun ht => by rw [htagId] at ht; rcases ht with h | h | h <;> exact absurd h (by decide),
         fun ht => by rw [htagId] at ht; exact absurd ht (by decide),
         fun ht => by rw [htagId] at ht; exact absurd ht (by decide),
         fun _ => by rw [ha0Id, ha1Id]; exact hLiveStr2,
         fun ht => by rw [htagId] at ht; exact absurd ht (by decide)⟩
      refine ⟨hext02, hi2, fun _ => ⟨hden, fun s hbs => ?_⟩⟩
      unfold ConIxArena.strLitToString
      dsimp only
      rw [ha0Id, ha1Id, u32_ofNat_toNat hBsLt, hScrOff, hext12.strOffAt_eq hLiveStr1, hOffAt1,
          u32_ofNat_toNat (by omega)]
      have hBytesEq : ConIxArena.strLitBytesLoop a2 true byteStart bs.size bs.size 0 ByteArray.empty =
          ByteArray.mk bs := by
        have hgo : ∀ rem i (acc : ByteArray), i + rem = bs.size →
            acc.data.size = i → (∀ k < i, acc.data[k]! = bs[k]!) →
            (ConIxArena.strLitBytesLoop a2 true byteStart bs.size rem i acc).data = bs := by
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
            have hbi : a2.strByteAt true (byteStart + i) = bs[i]! := by
              unfold ConIxArena.strByteAt
              simp only [↓reduceIte]
              have hltB : byteStart + i < a1.scratchExprs.strByteCount.toNat := by
                show byteStart + i < (se.strByteCount + UInt32.ofNat bs.size).toNat; omega
              rw [hext2.strByte_agree (byteStart + i) hltB, u8_or_zero]
              show (ConIxArena.writeScratchBytesLoop bs byteStart bs.size 0 se.strBytes).getD (byteStart + i) 0 = bs[i]!
              rw [array_getD_eq_getElem! _ _ _ (by rw [writeScratchBytesLoop_size]; omega),
                  writeScratchBytesLoop_getElem! bs byteStart bs.size 0 se.strBytes (byteStart + i)
                    (by omega) (by omega) (by omega)]
              have hin : byteStart + 0 ≤ byteStart + i ∧ byteStart + i < byteStart + bs.size := ⟨by omega, by omega⟩
              simp only [hin.1, hin.2, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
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
                  (acc.data.push bs[i]!)[acc.data.size]'(by simp) := by
                congr 1; exact hszA.symm
              rw [hlast, Array.getElem_push_eq]
        have hd := hgo bs.size 0 ByteArray.empty (by omega) rfl (fun _ hk => by omega)
        cases hres : ConIxArena.strLitBytesLoop a2 true byteStart bs.size bs.size 0 ByteArray.empty with
        | mk arr => simp only [hres] at hd; subst hd; rfl
      rw [hBytesEq, hbs]
      have hUtf : String.fromUTF8? (ByteArray.mk s.toUTF8.data) = some s := by
        have hba : ByteArray.mk s.toUTF8.data = s.toByteArray := rfl
        rw [hba]; unfold String.fromUTF8? String.fromUTF8
        simp [s.isValidUTF8]
      rw [hUtf]
    · have hle : u32Le se1.exprCap se1.exprCount = true := (u32Le_eq_true _ _).mpr (by omega)
      have halloc : se1.allocNode infoS offHandle (UInt32.ofNat bs.size) hS (0 : UInt32) (0 : UInt32) =
          (se1, fallbackSentinel32) := by
        unfold ScratchExprSoA.allocNode; simp [hle]
      rw [halloc]
      exact ⟨hextA1, hi1, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩

/-! ## Section 5: `toLevel?_spec`, `toHExpr?_spec`, `arenaToHExpr?_wf`, `rules_infer_full_constsResolve`, & `isPermBijection_surjective` -/

theorem toLevel?_spec {a : ConIxArena} (hi : ArenaLvlInv a) :
    ∀ {fuel : Nat} {u : LevelId} {L : Level},
      LiveLvlHandle a u →
      a.toLevel? fuel u = some L →
      LvlDenotes a u L
  | 0, _, _, _, h => by cases h
  | fuel + 1, u, L, hu, h => by
    unfold ConIxArena.toLevel? at h
    cases h0 : (a.lvlTag u == ltagZero) with
    | true =>
      simp only [h0, ↓reduceIte] at h
      cases h
      exact .zero hu ((beqU32_eq_true _ _).mp h0)
    | false =>
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : (a.lvlTag u == ltagSucc) with
      | true =>
        simp only [h1, ↓reduceIte] at h
        have ht := (beqU32_eq_true _ _).mp h1
        cases hs : a.toLevel? fuel (a.lvlArg0 u) with
        | none => rw [hs] at h; cases h
        | some L0 =>
          rw [hs] at h; cases h
          exact .succ hu ht rfl (toLevel?_spec hi ((hi.closed u hu).1 ht) hs)
      | false =>
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
        cases h2 : (a.lvlTag u == ltagMax) with
        | true =>
          simp only [h2, ↓reduceIte] at h
          have ht := (beqU32_eq_true _ _).mp h2
          have ⟨hc0, hc1⟩ := (hi.closed u hu).2 (Or.inl ht)
          cases hs0 : a.toLevel? fuel (a.lvlArg0 u) with
          | none => rw [hs0] at h; cases h
          | some L0 =>
            rw [hs0] at h
            cases hs1 : a.toLevel? fuel (a.lvlArg1 u) with
            | none => rw [hs1] at h; cases h
            | some L1 =>
              rw [hs1] at h; cases h
              exact .max hu ht rfl rfl (toLevel?_spec hi hc0 hs0) (toLevel?_spec hi hc1 hs1)
        | false =>
          simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
          cases h3 : (a.lvlTag u == ltagIMax) with
          | true =>
            simp only [h3, ↓reduceIte] at h
            have ht := (beqU32_eq_true _ _).mp h3
            have ⟨hc0, hc1⟩ := (hi.closed u hu).2 (Or.inr ht)
            cases hs0 : a.toLevel? fuel (a.lvlArg0 u) with
            | none => rw [hs0] at h; cases h
            | some L0 =>
              rw [hs0] at h
              cases hs1 : a.toLevel? fuel (a.lvlArg1 u) with
              | none => rw [hs1] at h; cases h
              | some L1 =>
                rw [hs1] at h; cases h
                exact .imax hu ht rfl rfl (toLevel?_spec hi hc0 hs0) (toLevel?_spec hi hc1 hs1)
          | false =>
            simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
            cases h4 : (a.lvlTag u == ltagParam) with
            | true =>
              simp only [h4, ↓reduceIte] at h
              cases h
              exact .param hu ((beqU32_eq_true _ _).mp h4) rfl
            | false =>
              simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
              cases h

private theorem toLevelListLoop?_spec {a : ConIxArena} (hi : ArenaLvlInv a)
    (lvlFuel : Nat) (e : ExprId) (len : Nat) :
    ∀ (rem i : Nat) (acc res : List Level),
      i + rem = len →
      (hlen : acc.length = i) →
      (∀ j (hj : j < i), LvlDenotes a (a.exprConstLvlAt e j) (acc.reverse[j]'(by rw [List.length_reverse, hlen]; exact hj))) →
      (∀ j, i ≤ j → j < len → LiveLvlHandle a (a.exprConstLvlAt e j)) →
      ConIxArena.toLevelListLoop? lvlFuel a e len rem i acc = some res →
      res.length = len ∧
      ∀ j (hj : j < res.length), LvlDenotes a (a.exprConstLvlAt e j) res[j]
  | 0, i, acc, res, hir, hlen, hprev, _, h => by
    unfold ConIxArena.toLevelListLoop? at h
    cases h
    have hlenR : acc.reverse.length = len := by rw [List.length_reverse, hlen]; omega
    exact ⟨hlenR, fun j hj => hprev j (by omega)⟩
  | rem + 1, i, acc, res, hir, hlen, hprev, hlive, h => by
    unfold ConIxArena.toLevelListLoop? at h
    have hnb : Nat.ble len i = false := by
      cases hb : Nat.ble len i with
      | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega
    simp only [hnb, Bool.false_eq_true, ↓reduceIte] at h
    cases hl : a.toLevel? lvlFuel (a.exprConstLvlAt e i) with
    | none => rw [hl] at h; cases h
    | some l =>
      rw [hl] at h
      have hdl := toLevel?_spec hi (hlive i (Nat.le_refl _) (by omega)) hl
      refine toLevelListLoop?_spec hi lvlFuel e len rem (i + 1) (l :: acc) res
        (by omega) (by simp [hlen]) ?_ (fun j hj1 hj2 => hlive j (by omega) hj2) h
      intro j hj
      have hrev : (l :: acc).reverse = acc.reverse ++ [l] := List.reverse_cons
      by_cases hlt : j < i
      · have hidx : ((l :: acc).reverse)[j]'(by simp [hlen]; omega) =
            (acc.reverse)[j]'(by simp [hlen]; omega) := by
          simp only [hrev]
          exact List.getElem_append_left (by rw [List.length_reverse, hlen]; exact hlt)
        rw [hidx]; exact hprev j hlt
      · have heq : j = i := by omega
        subst heq
        have hidx : ((l :: acc).reverse)[j]'(by simp [hlen]) = l := by
          simp only [hrev]
          rw [List.getElem_append_right (by rw [List.length_reverse, hlen]; exact Nat.le_refl _)]
          simp [List.length_reverse, hlen]
        rw [hidx]; exact hdl

theorem toHExpr?_spec {a : ConIxArena} (hi : ArenaInv a) (lvlFuel : Nat) :
    ∀ {fuel : Nat} {e : ExprId} {h : HExpr .anon},
      RealExprHandle a e →
      a.toHExpr? lvlFuel fuel e = some h →
      h.Wf ∧ ExprDenotes a e h.toExpr
  | 0, _, _, _, heq => by cases heq
  | fuel + 1, e, h, hr, heq => by
    unfold ConIxArena.toHExpr? at heq
    have hcl := hi.exprClosed e hr
    cases h0 : (a.exprTag e == etagBVar) with
    | true =>
      simp only [h0, ↓reduceIte] at heq; cases heq
      exact ⟨.bvar _, .bvar hr ((beqU32_eq_true _ _).mp h0) rfl⟩
    | false =>
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at heq
      cases h1 : (a.exprTag e == etagFVar) with
      | true =>
        simp only [h1, ↓reduceIte] at heq
        have ht := (beqU32_eq_true _ _).mp h1
        cases hs : a.toHExpr? lvlFuel fuel (a.exprArg1 e) with
        | none => rw [hs] at heq; cases heq
        | some tyH =>
          rw [hs] at heq; cases heq
          have ⟨hw, hd⟩ := toHExpr?_spec hi lvlFuel (hcl.1 ht) hs
          exact ⟨.fvar _ hw, .fvar hr ht rfl rfl hd⟩
      | false =>
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at heq
        cases h2 : (a.exprTag e == etagSort) with
        | true =>
          simp only [h2, ↓reduceIte] at heq
          have ht := (beqU32_eq_true _ _).mp h2
          cases hs : a.toLevel? lvlFuel (a.exprArg0 e) with
          | none => rw [hs] at heq; cases heq
          | some l =>
            rw [hs] at heq; cases heq
            exact ⟨.sort l, .sort hr ht rfl (toLevel?_spec hi.lvlInv (hcl.2.1 ht) hs)⟩
        | false =>
          simp only [h2, Bool.false_eq_true, ↓reduceIte] at heq
          cases h3 : isConstTag (a.exprTag e) with
          | true =>
            simp only [h3, ↓reduceIte] at heq
            cases hs : a.toConstLevels? lvlFuel e with
            | none => rw [hs] at heq; cases heq
            | some ls =>
              rw [hs] at heq; cases heq
              refine ⟨.const _ _, ?_⟩
              unfold isConstTag at h3
              simp only [Bool.or_eq_true] at h3
              rcases h3 with (hc | hc0) | hc1
              · have ht := (beqU32_eq_true _ _).mp hc
                have ⟨hsl, helems⟩ := hcl.2.2.2.1 ht
                have hcnt : a.exprConstLvlCount e = lvlSliceLen (a.exprArg1 e) := by
                  unfold ConIxArena.exprConstLvlCount; rw [ht]
                  have hn0 : (etagConst == etagConst0) = false := by decide
                  have hn1 : (etagConst == etagConst1) = false := by decide
                  have he : (etagConst == etagConst) = true := by decide
                  simp [hn0, hn1, he]
                unfold ConIxArena.toConstLevels? at hs
                rw [hcnt] at hs
                have hAt : ∀ j, j < lvlSliceLen (a.exprArg1 e) →
                    a.exprConstLvlAt e j = a.lvlSliceElemAt (a.exprArg1 e) j := by
                  intro j _; unfold ConIxArena.exprConstLvlAt; rw [ht]
                  have hn1 : (etagConst == etagConst1) = false := by decide
                  have he : (etagConst == etagConst) = true := by decide
                  simp [hn1, he]
                have ⟨hlen, hds⟩ := toLevelListLoop?_spec hi.lvlInv lvlFuel e (lvlSliceLen (a.exprArg1 e))
                  (lvlSliceLen (a.exprArg1 e)) 0 [] ls (Nat.zero_add _) rfl (fun _ hj => by omega)
                  (fun j _ hj => by rw [hAt j hj]; exact helems j hj) hs
                exact .const hr ht rfl rfl hsl hlen (fun i hi' => by
                  rw [← hAt i (by omega)]; exact hds i hi')
              · have ht := (beqU32_eq_true _ _).mp hc0
                have hcnt : a.exprConstLvlCount e = 0 := by
                  unfold ConIxArena.exprConstLvlCount; rw [ht]
                  simp only [show (etagConst0 == etagConst0) = true by decide, ↓reduceIte]
                unfold ConIxArena.toConstLevels? at hs
                rw [hcnt] at hs; unfold ConIxArena.toLevelListLoop? at hs; cases hs
                exact .const0 hr ht rfl
              · have ht := (beqU32_eq_true _ _).mp hc1
                have hcnt : a.exprConstLvlCount e = 1 := by
                  unfold ConIxArena.exprConstLvlCount; rw [ht]
                  simp only [show (etagConst1 == etagConst0) = false by decide,
                    show (etagConst1 == etagConst1) = true by decide, Bool.false_eq_true, ↓reduceIte]
                have hAt0 : a.exprConstLvlAt e 0 = a.exprArg1 e := by
                  unfold ConIxArena.exprConstLvlAt; rw [ht]
                  simp only [show (etagConst1 == etagConst1) = true by decide, ↓reduceIte]
                unfold ConIxArena.toConstLevels? at hs
                rw [hcnt] at hs; unfold ConIxArena.toLevelListLoop? at hs
                simp only [show Nat.ble 1 0 = false by decide, Bool.false_eq_true, ↓reduceIte, hAt0] at hs
                cases hl : a.toLevel? lvlFuel (a.exprArg1 e) with
                | none => rw [hl] at hs; cases hs
                | some l =>
                  rw [hl] at hs; unfold ConIxArena.toLevelListLoop? at hs; cases hs
                  exact .const1 hr ht rfl rfl (toLevel?_spec hi.lvlInv (hcl.2.2.1 ht) hl)
          | false =>
            simp only [h3, Bool.false_eq_true, ↓reduceIte] at heq
            cases h4 : (a.exprTag e == etagApp) with
            | true =>
              simp only [h4, ↓reduceIte] at heq
              have ht := (beqU32_eq_true _ _).mp h4
              have ⟨hc0, hc1⟩ := hcl.2.2.2.2.1 (Or.inl ht)
              cases hs0 : a.toHExpr? lvlFuel fuel (a.exprArg0 e) with
              | none => rw [hs0] at heq; cases heq
              | some fH =>
                rw [hs0] at heq
                cases hs1 : a.toHExpr? lvlFuel fuel (a.exprArg1 e) with
                | none => rw [hs1] at heq; cases heq
                | some xH =>
                  rw [hs1] at heq; cases heq
                  have ⟨hw0, hd0⟩ := toHExpr?_spec hi lvlFuel hc0 hs0
                  have ⟨hw1, hd1⟩ := toHExpr?_spec hi lvlFuel hc1 hs1
                  exact ⟨.app hw0 hw1, .app hr ht rfl rfl hd0 hd1⟩
            | false =>
              simp only [h4, Bool.false_eq_true, ↓reduceIte] at heq
              cases h5 : (a.exprTag e == etagLam) with
              | true =>
                simp only [h5, ↓reduceIte] at heq
                have ht := (beqU32_eq_true _ _).mp h5
                have ⟨hc0, hc1⟩ := hcl.2.2.2.2.1 (Or.inr (Or.inl ht))
                cases hs0 : a.toHExpr? lvlFuel fuel (a.exprArg0 e) with
                | none => rw [hs0] at heq; cases heq
                | some tyH =>
                  rw [hs0] at heq
                  cases hs1 : a.toHExpr? lvlFuel fuel (a.exprArg1 e) with
                  | none => rw [hs1] at heq; cases heq
                  | some bH =>
                    rw [hs1] at heq; cases heq
                    have ⟨hw0, hd0⟩ := toHExpr?_spec hi lvlFuel hc0 hs0
                    have ⟨hw1, hd1⟩ := toHExpr?_spec hi lvlFuel hc1 hs1
                    exact ⟨.lam _ hw0 hw1, .lam hr ht rfl rfl hd0 hd1⟩
              | false =>
                simp only [h5, Bool.false_eq_true, ↓reduceIte] at heq
                cases h6 : (a.exprTag e == etagForallE) with
                | true =>
                  simp only [h6, ↓reduceIte] at heq
                  have ht := (beqU32_eq_true _ _).mp h6
                  have ⟨hc0, hc1⟩ := hcl.2.2.2.2.1 (Or.inr (Or.inr ht))
                  cases hs0 : a.toHExpr? lvlFuel fuel (a.exprArg0 e) with
                  | none => rw [hs0] at heq; cases heq
                  | some tyH =>
                    rw [hs0] at heq
                    cases hs1 : a.toHExpr? lvlFuel fuel (a.exprArg1 e) with
                    | none => rw [hs1] at heq; cases heq
                    | some bH =>
                      rw [hs1] at heq; cases heq
                      have ⟨hw0, hd0⟩ := toHExpr?_spec hi lvlFuel hc0 hs0
                      have ⟨hw1, hd1⟩ := toHExpr?_spec hi lvlFuel hc1 hs1
                      exact ⟨.forallE _ hw0 hw1, .forallE hr ht rfl rfl hd0 hd1⟩
                | false =>
                  simp only [h6, Bool.false_eq_true, ↓reduceIte] at heq
                  cases h7 : (a.exprTag e == etagLetE) with
                  | true =>
                    simp only [h7, ↓reduceIte] at heq
                    have ht := (beqU32_eq_true _ _).mp h7
                    have ⟨hc0, hcx, hcx0, hcx1⟩ := hcl.2.2.2.2.2.1 ht
                    cases hs0 : a.toHExpr? lvlFuel fuel (a.exprArg0 e) with
                    | none => rw [hs0] at heq; cases heq
                    | some tyH =>
                      rw [hs0] at heq
                      cases hs1 : a.toHExpr? lvlFuel fuel (a.extra0At (a.exprArg1 e)) with
                      | none => rw [hs1] at heq; cases heq
                      | some vH =>
                        rw [hs1] at heq
                        cases hs2 : a.toHExpr? lvlFuel fuel (a.extra1At (a.exprArg1 e)) with
                        | none => rw [hs2] at heq; cases heq
                        | some bH =>
                          rw [hs2] at heq; cases heq
                          have ⟨hw0, hd0⟩ := toHExpr?_spec hi lvlFuel hc0 hs0
                          have ⟨hw1, hd1⟩ := toHExpr?_spec hi lvlFuel hcx0 hs1
                          have ⟨hw2, hd2⟩ := toHExpr?_spec hi lvlFuel hcx1 hs2
                          exact ⟨.letE _ hw0 hw1 hw2, .letE hr ht rfl rfl hcx rfl rfl hd0 hd1 hd2⟩
                  | false =>
                    simp only [h7, Bool.false_eq_true, ↓reduceIte] at heq
                    cases h8 : isNatTag (a.exprTag e) with
                    | true =>
                      simp only [h8, ↓reduceIte] at heq; cases heq
                      refine ⟨.lit _, ?_⟩
                      change ExprDenotes a e (.lit (.natVal (a.exprNatVal e)))
                      unfold isNatTag at h8
                      simp only [Bool.or_eq_true] at h8
                      rcases h8 with hi' | hb'
                      · have ht := (beqU32_eq_true _ _).mp hi'
                        have hnv : a.exprNatVal e = (a.exprArg0 e).toNat + ((a.exprArg1 e).toNat <<< 32) := by
                          unfold ConIxArena.exprNatVal; rw [ht]
                          simp only [show (etagNatImm == etagNatImm) = true by decide, ↓reduceIte]
                        rw [hnv]; exact .natImm hr ht rfl rfl
                      · have ht := (beqU32_eq_true _ _).mp hb'
                        have hnv : a.exprNatVal e = a.natPoolAt (a.exprArg0 e) := by
                          unfold ConIxArena.exprNatVal; rw [ht]
                          simp only [show (etagNatBig == etagNatImm) = false by decide,
                            show (etagNatBig == etagNatBig) = true by decide, Bool.false_eq_true, ↓reduceIte]
                        rw [hnv]; exact .natBig hr ht rfl (hcl.2.2.2.2.2.2.1 ht)
                    | false =>
                      simp only [h8, Bool.false_eq_true, ↓reduceIte] at heq
                      cases h9 : (a.exprTag e == etagStrLit) with
                      | true =>
                        simp only [h9, ↓reduceIte] at heq; cases heq
                        have ht := (beqU32_eq_true _ _).mp h9
                        exact ⟨.lit _, .strLit hr ht rfl rfl (hcl.2.2.2.2.2.2.2.1 ht)⟩
                      | false =>
                        simp only [h9, Bool.false_eq_true, ↓reduceIte] at heq
                        cases h10 : (a.exprTag e == etagProj) with
                        | true =>
                          simp only [h10, ↓reduceIte] at heq
                          have ht := (beqU32_eq_true _ _).mp h10
                          have ⟨hcx, hcx1⟩ := hcl.2.2.2.2.2.2.2.2 ht
                          cases hs : a.toHExpr? lvlFuel fuel (a.extra1At (a.exprArg1 e)) with
                          | none => rw [hs] at heq; cases heq
                          | some sH =>
                            rw [hs] at heq; cases heq
                            have ⟨hw, hd⟩ := toHExpr?_spec hi lvlFuel hcx1 hs
                            exact ⟨.proj _ _ hw, .proj hr ht rfl rfl hcx rfl rfl hd⟩
                        | false =>
                          simp only [h10, Bool.false_eq_true, ↓reduceIte] at heq
                          cases heq

/-- Every `some h` returned by fail-closed `arenaToHExpr?` is canonically well-formed (`h.Wf`). -/
theorem arenaToHExpr?_wf (lvlFuel : Nat) : ∀ (fuel : Nat) (a : ConIxArena) (e : ExprId) (h : HExpr .anon),
    arenaToHExpr? lvlFuel fuel a e = some h → h.Wf
  | 0, _, _, _, heq => by cases heq
  | fuel + 1, a, e, h, heq => by
    unfold arenaToHExpr? at heq
    cases h0 : (a.exprTag e == etagBVar) with
    | true => simp only [h0, ↓reduceIte] at heq; cases heq; exact .bvar _
    | false =>
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at heq
      cases h1 : (a.exprTag e == etagFVar) with
      | true =>
        simp only [h1, ↓reduceIte] at heq
        cases hs : arenaToHExpr? lvlFuel fuel a (a.exprArg1 e) with
        | none => rw [hs] at heq; cases heq
        | some tyH => rw [hs] at heq; cases heq; exact .fvar _ (arenaToHExpr?_wf lvlFuel fuel a _ _ hs)
      | false =>
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at heq
        cases h2 : (a.exprTag e == etagSort) with
        | true =>
          simp only [h2, ↓reduceIte] at heq
          cases hs : a.toLevel? lvlFuel (a.exprArg0 e) with
          | none => rw [hs] at heq; cases heq
          | some l => rw [hs] at heq; cases heq; exact .sort l
        | false =>
          simp only [h2, Bool.false_eq_true, ↓reduceIte] at heq
          cases h3 : isConstTag (a.exprTag e) with
          | true =>
            simp only [h3, ↓reduceIte] at heq
            cases hs : a.toConstLevels? lvlFuel e with
            | none => rw [hs] at heq; cases heq
            | some ls => rw [hs] at heq; cases heq; exact .const _ _
          | false =>
            simp only [h3, Bool.false_eq_true, ↓reduceIte] at heq
            cases h4 : (a.exprTag e == etagApp) with
            | true =>
              simp only [h4, ↓reduceIte] at heq
              cases hs0 : arenaToHExpr? lvlFuel fuel a (a.exprArg0 e) with
              | none => rw [hs0] at heq; cases heq
              | some fH =>
                rw [hs0] at heq
                cases hs1 : arenaToHExpr? lvlFuel fuel a (a.exprArg1 e) with
                | none => rw [hs1] at heq; cases heq
                | some xH =>
                  rw [hs1] at heq; cases heq
                  exact .app (arenaToHExpr?_wf lvlFuel fuel a _ _ hs0) (arenaToHExpr?_wf lvlFuel fuel a _ _ hs1)
            | false =>
              simp only [h4, Bool.false_eq_true, ↓reduceIte] at heq
              cases h5 : (a.exprTag e == etagLam) with
              | true =>
                simp only [h5, ↓reduceIte] at heq
                cases hs0 : arenaToHExpr? lvlFuel fuel a (a.exprArg0 e) with
                | none => rw [hs0] at heq; cases heq
                | some tyH =>
                  rw [hs0] at heq
                  cases hs1 : arenaToHExpr? lvlFuel fuel a (a.exprArg1 e) with
                  | none => rw [hs1] at heq; cases heq
                  | some bH =>
                    rw [hs1] at heq; cases heq
                    exact .lam _ (arenaToHExpr?_wf lvlFuel fuel a _ _ hs0) (arenaToHExpr?_wf lvlFuel fuel a _ _ hs1)
              | false =>
                simp only [h5, Bool.false_eq_true, ↓reduceIte] at heq
                cases h6 : (a.exprTag e == etagForallE) with
                | true =>
                  simp only [h6, ↓reduceIte] at heq
                  cases hs0 : arenaToHExpr? lvlFuel fuel a (a.exprArg0 e) with
                  | none => rw [hs0] at heq; cases heq
                  | some tyH =>
                    rw [hs0] at heq
                    cases hs1 : arenaToHExpr? lvlFuel fuel a (a.exprArg1 e) with
                    | none => rw [hs1] at heq; cases heq
                    | some bH =>
                      rw [hs1] at heq; cases heq
                      exact .forallE _ (arenaToHExpr?_wf lvlFuel fuel a _ _ hs0) (arenaToHExpr?_wf lvlFuel fuel a _ _ hs1)
                | false =>
                  simp only [h6, Bool.false_eq_true, ↓reduceIte] at heq
                  cases h7 : (a.exprTag e == etagLetE) with
                  | true =>
                    simp only [h7, ↓reduceIte] at heq
                    cases hs0 : arenaToHExpr? lvlFuel fuel a (a.exprArg0 e) with
                    | none => rw [hs0] at heq; cases heq
                    | some tyH =>
                      rw [hs0] at heq
                      cases hs1 : arenaToHExpr? lvlFuel fuel a (a.extra0At (a.exprArg1 e)) with
                      | none => rw [hs1] at heq; cases heq
                      | some vH =>
                        rw [hs1] at heq
                        cases hs2 : arenaToHExpr? lvlFuel fuel a (a.extra1At (a.exprArg1 e)) with
                        | none => rw [hs2] at heq; cases heq
                        | some bH =>
                          rw [hs2] at heq; cases heq
                          exact .letE _ (arenaToHExpr?_wf lvlFuel fuel a _ _ hs0)
                            (arenaToHExpr?_wf lvlFuel fuel a _ _ hs1) (arenaToHExpr?_wf lvlFuel fuel a _ _ hs2)
                  | false =>
                    simp only [h7, Bool.false_eq_true, ↓reduceIte] at heq
                    cases h8 : isNatTag (a.exprTag e) with
                    | true => simp only [h8, ↓reduceIte] at heq; cases heq; exact .lit _
                    | false =>
                      simp only [h8, Bool.false_eq_true, ↓reduceIte] at heq
                      cases h9 : (a.exprTag e == etagStrLit) with
                      | true => simp only [h9, ↓reduceIte] at heq; cases heq; exact .lit _
                      | false =>
                        simp only [h9, Bool.false_eq_true, ↓reduceIte] at heq
                        cases h10 : (a.exprTag e == etagProj) with
                        | true =>
                          simp only [h10, ↓reduceIte] at heq
                          cases hs : arenaToHExpr? lvlFuel fuel a (a.extra1At (a.exprArg1 e)) with
                          | none => rw [hs] at heq; cases heq
                          | some sH => rw [hs] at heq; cases heq; exact .proj _ _ (arenaToHExpr?_wf lvlFuel fuel a _ _ hs)
                        | false => simp only [h10, Bool.false_eq_true, ↓reduceIte] at heq; cases heq

private theorem constsResolve_of_instantiate1_eb {env : Env .anon} :
    ∀ (e v : Expr .anon) (k : Nat),
      (e.instantiate1 v k).constsResolve env = true →
      e.constsResolve env = true
  | .bvar _, _, _, _ => rfl
  | .fvar _ _, _, _, h => h
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, h => h
  | .lit _, _, _, h => h
  | .app f a, v, k, h => by
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨constsResolve_of_instantiate1_eb f v k h.1, constsResolve_of_instantiate1_eb a v k h.2⟩
  | .lam t b _, v, k, h => by
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨constsResolve_of_instantiate1_eb t v k h.1, constsResolve_of_instantiate1_eb b v (k + 1) h.2⟩
  | .forallE t b _, v, k, h => by
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨constsResolve_of_instantiate1_eb t v k h.1, constsResolve_of_instantiate1_eb b v (k + 1) h.2⟩
  | .letE t x b _, v, k, h => by
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨⟨constsResolve_of_instantiate1_eb t v k h.1.1, constsResolve_of_instantiate1_eb x v k h.1.2⟩,
           constsResolve_of_instantiate1_eb b v (k + 1) h.2⟩
  | .proj _ _ s, v, k, h => by
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, constsResolve_of_instantiate1_eb s v k h.2⟩

private def fvarsConstsResolve (env : Env .anon) : Expr .anon → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar _ ty => ty.constsResolve env = true
  | .app f a | .lam f a _ | .forallE f a _ => fvarsConstsResolve env f ∧ fvarsConstsResolve env a
  | .letE t v b _ => fvarsConstsResolve env t ∧ fvarsConstsResolve env v ∧ fvarsConstsResolve env b
  | .proj _ _ s => fvarsConstsResolve env s

private theorem fvarsConstsResolve_of_hasFvar_false {env : Env .anon} :
    ∀ (e : Expr .anon), e.hasFvar = false → fvarsConstsResolve env e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar _ _, h => by simp [Expr.hasFvar] at h
  | .app f a, h | .lam f a _, h | .forallE f a _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨fvarsConstsResolve_of_hasFvar_false f h.1, fvarsConstsResolve_of_hasFvar_false a h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨fvarsConstsResolve_of_hasFvar_false t h.1.1,
           fvarsConstsResolve_of_hasFvar_false v h.1.2,
           fvarsConstsResolve_of_hasFvar_false b h.2⟩
  | .proj _ _ s, h => fvarsConstsResolve_of_hasFvar_false s h

private theorem fvarsConstsResolve_instantiate1 {env : Env .anon} {v : Expr .anon}
    (hv : fvarsConstsResolve env v) :
    ∀ (e : Expr .anon) (k : Nat), fvarsConstsResolve env e →
      fvarsConstsResolve env (e.instantiate1 v k)
  | .bvar i, k, _ => by unfold Expr.instantiate1; split; exact hv; split <;> trivial
  | .fvar _ _, _, h => h
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => trivial
  | .app f a, k, ⟨h1, h2⟩ => ⟨fvarsConstsResolve_instantiate1 hv f k h1, fvarsConstsResolve_instantiate1 hv a k h2⟩
  | .lam t b _, k, ⟨h1, h2⟩ => ⟨fvarsConstsResolve_instantiate1 hv t k h1, fvarsConstsResolve_instantiate1 hv b (k + 1) h2⟩
  | .forallE t b _, k, ⟨h1, h2⟩ => ⟨fvarsConstsResolve_instantiate1 hv t k h1, fvarsConstsResolve_instantiate1 hv b (k + 1) h2⟩
  | .letE t x b _, k, ⟨h1, h2, h3⟩ =>
    ⟨fvarsConstsResolve_instantiate1 hv t k h1, fvarsConstsResolve_instantiate1 hv x k h2,
     fvarsConstsResolve_instantiate1 hv b (k + 1) h3⟩
  | .proj _ _ s, k, h => fvarsConstsResolve_instantiate1 hv s k h

private theorem natLitSupported_isSome {env : Env .anon} (h : Ix.Kernel.natLitSupported env = true) :
    ((env.find? Ix.Kernel.natName).isSome && (env.find? Ix.Kernel.natZeroName).isSome &&
      (env.find? Ix.Kernel.natSuccName).isSome) = true := by
  unfold Ix.Kernel.natLitSupported at h
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases h0 : env.find? Ix.Kernel.natName <;> simp [h0, Ix.Kernel.natIndOk] at h ⊢
  · cases h0 : env.find? Ix.Kernel.natZeroName <;> simp [h0, Ix.Kernel.natZeroOk] at h ⊢
  · cases h0 : env.find? Ix.Kernel.natSuccName <;> simp [h0, Ix.Kernel.natSuccOk] at h ⊢

private theorem strLitSupported_isSome {env : Env .anon} (h : Ix.Kernel.strLitSupported env = true) :
    ((env.find? Ix.Kernel.natName).isSome && (env.find? Ix.Kernel.natZeroName).isSome &&
      (env.find? Ix.Kernel.natSuccName).isSome && (env.find? Ix.Kernel.stringName).isSome &&
      (env.find? Ix.Kernel.stringOfListName).isSome && (env.find? Ix.Kernel.listName).isSome &&
      (env.find? Ix.Kernel.listNilName).isSome && (env.find? Ix.Kernel.listConsName).isSome &&
      (env.find? Ix.Kernel.charName).isSome && (env.find? Ix.Kernel.charOfNatName).isSome) = true := by
  unfold Ix.Kernel.strLitSupported at h
  simp only [Bool.and_eq_true] at h ⊢
  have hnat := natLitSupported_isSome h.1.1.1.1.1.1.1
  simp only [Bool.and_eq_true] at hnat
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnat.1.1, hnat.1.2⟩, hnat.2⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases h0 : env.find? Ix.Kernel.stringName <;> simp [h0, Ix.Kernel.stringTyOk] at h ⊢
  · cases h0 : env.find? Ix.Kernel.stringOfListName <;> simp [h0, Ix.Kernel.stringOfListTyOk] at h ⊢
  · cases h0 : env.find? Ix.Kernel.listName <;> simp [h0, Ix.Kernel.listTyOk] at h ⊢
  · cases h0 : env.find? Ix.Kernel.listNilName <;> simp [h0, Ix.Kernel.listNilTyOk] at h ⊢
  · cases h0 : env.find? Ix.Kernel.listConsName <;> simp [h0, Ix.Kernel.listConsTyOk] at h ⊢
  · cases h0 : env.find? Ix.Kernel.charName <;> simp [h0, Ix.Kernel.charTyOk] at h ⊢
  · cases h0 : env.find? Ix.Kernel.charOfNatName <;> simp [h0, Ix.Kernel.charOfNatTyOk] at h ⊢

private theorem rules_infer_full_constsResolve_aux {env : Env .anon}
    (hProjHas : ∀ sn i entry, env.findProj? sn i = some entry → (env.find? sn).isSome = true) :
    ∀ {g : Grade} {d : Nat} {E T : Expr .anon},
      Infer env g d E T → g = .full → fvarsConstsResolve env E → E.constsResolve env = true
  | _, _, _, _, .fvar _, _, hfv => hfv
  | _, _, _, _, .sort, _, _ => rfl
  | _, _, _, _, .const hfind _ _, _, _ => by simp [Expr.constsResolve, hfind]
  | _, _, _, _, .natLit hnat, _, _ => natLitSupported_isSome hnat
  | _, _, _, _, .strLit hstr, _, _ => strLitSupported_isSome hstr
  | _, _, _, _, .app hF _ hA _, hg, ⟨hfF, hfA⟩ => by
    simp [Expr.constsResolve, rules_infer_full_constsResolve_aux hProjHas hF hg hfF,
          rules_infer_full_constsResolve_aux hProjHas hA hg hfA]
  | _, _, _, _, .appSkip _ _ _, hg, _ => by cases hg
  | _, _, _, _, .lam hD _ hB _ _ _ _, hg, ⟨hfD, hfB⟩ => by
    have hDres := rules_infer_full_constsResolve_aux hProjHas (hD hg) rfl hfD
    have hBres := rules_infer_full_constsResolve_aux hProjHas hB hg
      (fvarsConstsResolve_instantiate1 (v := .fvar _ _) hDres _ 0 hfB)
    simp [Expr.constsResolve, hDres, constsResolve_of_instantiate1_eb _ _ 0 hBres]
  | _, _, _, _, .lamPW hD _ hB _ _, hg, ⟨hfD, hfB⟩ => by
    have hDres := rules_infer_full_constsResolve_aux hProjHas (hD hg) rfl hfD
    have hBres := rules_infer_full_constsResolve_aux hProjHas hB hg
      (fvarsConstsResolve_instantiate1 (v := .fvar _ _) hDres _ 0 hfB)
    simp [Expr.constsResolve, hDres, constsResolve_of_instantiate1_eb _ _ 0 hBres]
  | _, _, _, _, .forallE hD _ hB _ _, hg, ⟨hfD, hfB⟩ => by
    have hDres := rules_infer_full_constsResolve_aux hProjHas hD hg hfD
    have hBres := rules_infer_full_constsResolve_aux hProjHas hB hg
      (fvarsConstsResolve_instantiate1 (v := .fvar _ _) hDres _ 0 hfB)
    simp [Expr.constsResolve, hDres, constsResolve_of_instantiate1_eb _ _ 0 hBres]
  | _, _, _, _, .proj hS _ _ hfind _ _ _, hg, hfS => by
    simp only [Expr.constsResolve, Bool.and_eq_true]
    exact ⟨hProjHas _ _ _ hfind, rules_infer_full_constsResolve_aux hProjHas hS hg hfS⟩

/-- Every fvar-free expression typed under `Rules.Infer env .full d E T` has `E.constsResolve env = true`
(provided every projection table in `env` belongs to a declared structure in `env`). -/
theorem rules_infer_full_constsResolve {env : Env .anon} {d : Nat} {E T : Expr .anon}
    (hProjHas : ∀ sn i entry, env.findProj? sn i = some entry → (env.find? sn).isSome = true)
    (h : Infer env .full d E T) (hnfv : E.hasFvar = false) : E.constsResolve env = true :=
  rules_infer_full_constsResolve_aux hProjHas h rfl (fvarsConstsResolve_of_hasFvar_false E hnfv)

/-! ### Zero-Mathlib Pigeonhole (`isPermBijection_surjective` & `scheduleEnvTasks_surjective`) -/

private theorem fin_inj_surj : ∀ (n : Nat) (f : Nat → Nat),
    (∀ i, i < n → f i < n) →
    (∀ i j, i < n → j < n → f i = f j → i = j) →
    ∀ y, y < n → ∃ x, x < n ∧ f x = y
  | 0, _, _, _, _, hy => by omega
  | k + 1, f, hbd, hinj, y, hy => by
    by_cases hyfn : y = f k
    · exact ⟨k, Nat.lt_succ_self k, hyfn.symm⟩
    · let g : Nat → Nat := fun i => if f i = k then f k else f i
      have hfnNe : ∀ i, i < k → f i ≠ f k := fun i hi heq => by
        have := hinj i k (by omega) (Nat.lt_succ_self k) heq; omega
      have hgBd : ∀ i, i < k → g i < k := by
        intro i hi
        dsimp only [g]
        split
        · next h =>
          have hfnLt : f k < k + 1 := hbd k (Nat.lt_succ_self k)
          have hfnNeN : f k ≠ k := fun heq => hfnNe i hi (h.trans heq.symm)
          omega
        · next h =>
          have hfiLt : f i < k + 1 := hbd i (by omega)
          omega
      have hgInj : ∀ i j, i < k → j < k → g i = g j → i = j := by
        intro i j hi hj heq
        dsimp only [g] at heq
        split at heq <;> split at heq
        · next h1 h2 => exact hinj i j (by omega) (by omega) (h1.trans h2.symm)
        · next _ _ => exfalso; exact hfnNe j hj heq.symm
        · next _ _ => exfalso; exact hfnNe i hi heq
        · next _ _ => exact hinj i j (by omega) (by omega) heq
      by_cases hyn : y = k
      · subst y
        have hfnLt : f k < k := by
          have h1 := hbd k (Nat.lt_succ_self k)
          have h2 : f k ≠ k := fun heq => hyfn heq.symm
          omega
        obtain ⟨x, hx, hgx⟩ := fin_inj_surj k g hgBd hgInj (f k) hfnLt
        dsimp only [g] at hgx
        split at hgx
        · next h => exact ⟨x, by omega, h⟩
        · next _ => exfalso; exact hfnNe x hx hgx
      · obtain ⟨x, hx, hgx⟩ := fin_inj_surj k g hgBd hgInj y (by omega)
        dsimp only [g] at hgx
        split at hgx
        · exfalso; exact hyfn hgx.symm
        · exact ⟨x, by omega, hgx⟩

private theorem checkPermBijectionLoop_spec (perm : Array UInt32) (n : Nat) :
    ∀ (rem i : Nat) (seen : Array UInt8),
      i + rem = n → seen.size = n →
      (∀ k, k < i → (perm.getD k notFound32).toNat < n ∧
        seen.getD (perm.getD k notFound32).toNat (0 : UInt8) ≠ (0 : UInt8)) →
      (∀ a b, a < i → b < i →
        (perm.getD a notFound32).toNat = (perm.getD b notFound32).toNat → a = b) →
      checkPermBijectionLoop perm n rem i seen = true →
      (∀ k, k < n → (perm.getD k notFound32).toNat < n) ∧
      (∀ a b, a < n → b < n →
        (perm.getD a notFound32).toNat = (perm.getD b notFound32).toNat → a = b)
  | 0, i, _, hir, _, hbd, hinj, _ =>
    ⟨fun k hk => (hbd k (by omega)).1, fun a b ha hb => hinj a b (by omega) (by omega)⟩
  | rem + 1, i, seen, hir, hsz, hbd, hinj, h => by
    unfold checkPermBijectionLoop at h
    have hnb : Nat.ble n i = false := by
      cases hb : Nat.ble n i with
      | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega
    simp only [hnb, Bool.false_eq_true, ↓reduceIte, u32_or_zero] at h
    let v := (perm.getD i notFound32).toNat
    cases hlt : Nat.blt v n with
    | false =>
      change (if (!Nat.blt v n) = true then false else _) = true at h
      rw [hlt] at h; exact Bool.noConfusion h
    | true =>
      change (if (!Nat.blt v n) = true then false else _) = true at h
      rw [hlt] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hvLt : v < n := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hlt)
      cases hsn : (seen.getD v (0 : UInt8) != (0 : UInt8)) with
      | true => rw [hsn] at h; exact Bool.noConfusion h
      | false =>
        rw [hsn] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hvZero : seen.getD v (0 : UInt8) = (0 : UInt8) := by
          cases hbe : beqU8 (seen.getD v (0 : UInt8)) (0 : UInt8) with
          | true => exact (beqU8_eq_true _ _).mp hbe
          | false =>
            have : (seen.getD v (0 : UInt8) != (0 : UInt8)) = true := by
              change (!beqU8 (seen.getD v (0 : UInt8)) (0 : UInt8)) = true; rw [hbe]; rfl
            rw [this] at hsn; exact Bool.noConfusion hsn
        refine checkPermBijectionLoop_spec perm n rem (i + 1) (seen.setIfInBounds v (1 : UInt8))
          (by omega) (by simp [hsz]) ?_ ?_ h
        · intro k hk
          by_cases hki : k < i
          · have ⟨h1, h2⟩ := hbd k hki
            refine ⟨h1, ?_⟩
            rw [array_getD_eq_getElem! _ _ _ (by simp only [Array.size_setIfInBounds, hsz]; exact h1),
                array_setIfInBounds_getElem! seen v _ (1 : UInt8) (by omega)]
            split
            · decide
            · rw [← array_getD_eq_getElem! seen _ _ (by omega)]; exact h2
          · have heq : k = i := by omega
            subst k
            refine ⟨hvLt, ?_⟩
            change (seen.setIfInBounds v (1 : UInt8)).getD v (0 : UInt8) ≠ (0 : UInt8)
            rw [array_getD_eq_getElem! _ v _ (by simp only [Array.size_setIfInBounds, hsz]; exact hvLt),
                array_setIfInBounds_getElem! seen v v (1 : UInt8) (by omega)]
            simp
        · intro a b ha hb heq
          by_cases hai : a < i
          · by_cases hbi : b < i
            · exact hinj a b hai hbi heq
            · have hbEq : b = i := by omega
              subst b
              exfalso; have h2 := (hbd a hai).2; rw [heq] at h2; exact h2 hvZero
          · have haEq : a = i := by omega
            subst a
            by_cases hbi : b < i
            · exfalso; have h2 := (hbd b hbi).2; rw [← heq] at h2; exact h2 hvZero
            · omega

/-- If `isPermBijection perm n = true`, then `perm` is a bijection on `[0, n)` (in particular
surjective: every original index `origIdx < n` appears at some scheduled position `j < n`). -/
theorem isPermBijection_surjective {perm : Array UInt32} {n : Nat}
    (h : isPermBijection perm n = true) :
    perm.size = n ∧
    (∀ j, j < n → (perm.getD j (0 : UInt32)).toNat < n) ∧
    (∀ origIdx, origIdx < n → ∃ j, j < n ∧ (perm.getD j (0 : UInt32)).toNat = origIdx) := by
  unfold isPermBijection at h
  obtain ⟨hszB, hloop⟩ := Bool.and_eq_true_iff.mp h
  have hsz : perm.size = n := Nat.eq_of_beq_eq_true hszB
  have ⟨hbd, hinj⟩ := checkPermBijectionLoop_spec perm n n 0 (mkFillU8 n (0 : UInt8))
    (Nat.zero_add n) (mkFillU8_size n _) (fun _ hk => by omega) (fun _ _ ha => by omega) hloop
  have hgetEq : ∀ k, k < n → (perm.getD k notFound32).toNat = (perm.getD k (0 : UInt32)).toNat := by
    intro k hk
    rw [array_getD_eq_getElem! perm k notFound32 (by omega),
        array_getD_eq_getElem! perm k (0 : UInt32) (by omega)]
  have hbd' : ∀ j, j < n → (perm.getD j (0 : UInt32)).toNat < n := fun j hj => by
    rw [← hgetEq j hj]; exact hbd j hj
  have hinj' : ∀ a b, a < n → b < n →
      (perm.getD a (0 : UInt32)).toNat = (perm.getD b (0 : UInt32)).toNat → a = b := by
    intro a b ha hb heq
    exact hinj a b ha hb (by rw [hgetEq a ha, hgetEq b hb]; exact heq)
  exact ⟨hsz, hbd', fin_inj_surj n (fun j => (perm.getD j (0 : UInt32)).toNat) hbd' hinj'⟩

private theorem gatherU32Loop_spec (src perm : Array UInt32) :
    ∀ (rem i : Nat) (dst : Array UInt32),
      i + rem = perm.size → dst.size = i →
      (∀ k, k < i → dst.getD k 0 = src.getD (perm.getD k 0).toNat 0) →
      let out := gatherU32Loop src perm rem i dst
      out.size = perm.size ∧
      ∀ k, k < perm.size → out.getD k 0 = src.getD (perm.getD k 0).toNat 0
  | 0, i, dst, hir, hsz, hprev => by
    unfold gatherU32Loop; exact ⟨by omega, fun k hk => hprev k (by omega)⟩
  | rem + 1, i, dst, hir, hsz, hprev => by
    unfold gatherU32Loop
    have hnb : Nat.ble perm.size i = false := by
      cases hb : Nat.ble perm.size i with
      | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega
    simp only [hnb, Bool.false_eq_true, ↓reduceIte, u32_or_zero]
    refine gatherU32Loop_spec src perm rem (i + 1) _ (by omega) (by simp [hsz]) (fun k hk => ?_)
    by_cases hki : k < i
    · rw [array_getD_eq_getElem! _ k _ (by simp [hsz]; omega),
          getElem!_pos _ k (by simp [hsz]; omega), Array.getElem_push_lt (by omega),
          ← getElem!_pos dst k (by omega), ← array_getD_eq_getElem! dst k _ (by omega)]
      exact hprev k hki
    · have heq : k = i := by omega
      subst k
      rw [array_getD_eq_getElem! _ i _ (by simp [hsz]),
          getElem!_pos _ i (by simp [hsz])]
      have hieq : i = dst.size := hsz.symm
      have hlast : (dst.push (src.getD (perm.getD i 0).toNat 0))[i]'(by simp [hsz]) =
          (dst.push (src.getD (perm.getD i 0).toNat 0))[dst.size]'(by simp) := by
        congr 1
      rw [hlast, Array.getElem_push_eq]

private theorem initIdentityPermLoop_spec : ∀ (n i : Nat) (acc : Array UInt32),
    acc.size = i → (∀ k, k < i → acc.getD k 0 = UInt32.ofNat k) →
    let out := initIdentityPermLoop n i acc
    out.size = i + n ∧ ∀ k, k < i + n → out.getD k 0 = UInt32.ofNat k
  | 0, i, acc, hsz, hprev => by unfold initIdentityPermLoop; exact ⟨hsz, hprev⟩
  | n + 1, i, acc, hsz, hprev => by
    unfold initIdentityPermLoop
    have hih := initIdentityPermLoop_spec n (i + 1) (acc.push (UInt32.ofNat i)) (by simp [hsz]) (fun k hk => by
      by_cases hki : k < i
      · rw [array_getD_eq_getElem! _ k _ (by simp [hsz]; omega),
            getElem!_pos _ k (by simp [hsz]; omega), Array.getElem_push_lt (by omega),
            ← getElem!_pos acc k (by omega), ← array_getD_eq_getElem! acc k _ (by omega)]
        exact hprev k hki
      · have heq : k = i := by omega
        subst k
        rw [array_getD_eq_getElem! _ i _ (by simp [hsz]),
            getElem!_pos _ i (by simp [hsz])]
        have hlast : (acc.push (UInt32.ofNat i))[i]'(by simp [hsz]) =
            (acc.push (UInt32.ofNat i))[acc.size]'(by simp) := by
          congr 1; exact hsz.symm
        rw [hlast, Array.getElem_push_eq])
    exact ⟨by rw [hih.1]; omega, fun k hk => hih.2 k (by omega)⟩

/-- Whenever `scheduleEnvTasks env ns chunkSz = (env2, perm)` and `isPermBijection perm env.tasks.size = true`,
`env2` keeps every field of `env` EXCEPT `tasks`, `env2.tasks.size = env.tasks.size`, AND every
original task `origIdx < env.tasks.size` appears with ALL 6 columns verbatim at some `j < env2.tasks.size`! -/
theorem scheduleEnvTasks_surjective {env env2 : ConIxEnv} {ns perm : Array UInt32} {chunkSz : Nat}
    (hsched : scheduleEnvTasks env ns chunkSz = (env2, perm))
    (hbij : isPermBijection perm env.tasks.size = true) :
    env2.levels = env.levels ∧ env2.exprs = env.exprs ∧ env2.consts = env.consts ∧
    env2.recRules = env.recRules ∧ env2.projTbls = env.projTbls ∧
    env2.constKeys = env.constKeys ∧ env2.failed = env.failed ∧
    env2.tasks.size = env.tasks.size ∧
    ∀ origIdx, origIdx < env.tasks.size →
      ∃ j, j < env2.tasks.size ∧
        (perm.getD j 0).toNat = origIdx ∧
        env2.tasks.taskCid.getD j 0 = env.tasks.taskCid.getD origIdx 0 ∧
        env2.tasks.taskDeclLimit.getD j 0 = env.tasks.taskDeclLimit.getD origIdx 0 ∧
        env2.tasks.taskCapsSnap.getD j 0 = env.tasks.taskCapsSnap.getD origIdx 0 ∧
        env2.tasks.taskFlags.getD j 0 = env.tasks.taskFlags.getD origIdx 0 ∧
        env2.tasks.proofByteOff.getD j 0 = env.tasks.proofByteOff.getD origIdx 0 ∧
        env2.tasks.proofByteLen.getD j 0 = env.tasks.proofByteLen.getD origIdx 0 := by
  unfold scheduleEnvTasks at hsched
  cases hle1 : Nat.ble env.tasks.size 1 with
  | true =>
    simp only [hle1, ↓reduceIte, Prod.mk.injEq] at hsched
    obtain ⟨rfl, rfl⟩ := hsched
    have hid := initIdentityPermLoop_spec env.tasks.size 0 (emptyU32 env.tasks.size)
      (by unfold emptyU32; exact Array.size_empty) (fun _ hk => by omega)
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun origIdx ho => ?_⟩
    have hlt1 : env.tasks.size ≤ 1 := Nat.le_of_ble_eq_true hle1
    have ho0 : origIdx = 0 := by omega
    subst ho0
    refine ⟨0, ho, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hid.2 0 (by omega)]; rfl
  | false =>
    simp only [hle1, Bool.false_eq_true, ↓reduceIte, scheduleTasks, permuteTaskSoA, Prod.mk.injEq] at hsched
    obtain ⟨rfl, hperm⟩ := hsched
    rw [hperm]
    obtain ⟨hszP, _, hsurj⟩ := isPermBijection_surjective hbij
    have hg1 := gatherU32Loop_spec env.tasks.taskCid perm perm.size 0 (envEmptyU32 perm.size) (Nat.zero_add _) (envEmptyU32_size _) (fun _ hk => by omega)
    have hg2 := gatherU32Loop_spec env.tasks.taskDeclLimit perm perm.size 0 (envEmptyU32 perm.size) (Nat.zero_add _) (envEmptyU32_size _) (fun _ hk => by omega)
    have hg3 := gatherU32Loop_spec env.tasks.taskCapsSnap perm perm.size 0 (envEmptyU32 perm.size) (Nat.zero_add _) (envEmptyU32_size _) (fun _ hk => by omega)
    have hg4 := gatherU32Loop_spec env.tasks.taskFlags perm perm.size 0 (envEmptyU32 perm.size) (Nat.zero_add _) (envEmptyU32_size _) (fun _ hk => by omega)
    have hg5 := gatherU32Loop_spec env.tasks.proofByteOff perm perm.size 0 (envEmptyU32 perm.size) (Nat.zero_add _) (envEmptyU32_size _) (fun _ hk => by omega)
    have hg6 := gatherU32Loop_spec env.tasks.proofByteLen perm perm.size 0 (envEmptyU32 perm.size) (Nat.zero_add _) (envEmptyU32_size _) (fun _ hk => by omega)
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by dsimp only [TaskPermSoA.size] at hszP ⊢; rw [hg1.1, hszP], fun origIdx ho => ?_⟩
    obtain ⟨j, hj, hjEq⟩ := hsurj origIdx ho
    have hjP : j < perm.size := hszP.symm ▸ hj
    refine ⟨j, by dsimp only [TaskPermSoA.size]; rw [hg1.1]; exact hjP, hjEq, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hg1.2 j hjP).trans (by rw [hjEq])
    · exact (hg2.2 j hjP).trans (by rw [hjEq])
    · exact (hg3.2 j hjP).trans (by rw [hjEq])
    · exact (hg4.2 j hjP).trans (by rw [hjEq])
    · exact (hg5.2 j hjP).trans (by rw [hjEq])
    · exact (hg6.2 j hjP).trans (by rw [hjEq])

end Ix.ConIx.Verify

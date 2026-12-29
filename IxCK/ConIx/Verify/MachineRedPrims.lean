module

public import IxCK.ConIx.Verify.MachineRedBase
import all IxCK.Kernel.Verify.Level
import all IxCK.Kernel.PropWhen

public section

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

theorem u32Max_le_left (a b : UInt32) : a.toNat ≤ (u32Max a b).toNat := by
  unfold u32Max; cases hb : u32Le a b with
  | true => simp only [↓reduceIte]; exact (u32Le_eq_true _ _).mp hb
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _

theorem u32Max_le_right (a b : UInt32) : b.toNat ≤ (u32Max a b).toNat := by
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

theorem fVarsOrdered_mkAppN_iff_mr {S : Nat → Prop} :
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

-- (`ite_elim` and `ite_not_elim` defined above next to `ite_elim_dc`.)

theorem prop_ite_true {P : Prop} [Decidable P] {α : Sort _} {t e : α} (h : P) :
    (if P then t else e) = t := by split <;> first | rfl | contradiction

theorem prop_ite_false {P : Prop} [Decidable P] {α : Sort _} {t e : α} (h : ¬ P) :
    (if P then t else e) = e := by split <;> first | rfl | contradiction

private theorem zeta_wmInst1_eq (a : ConIxArena) (wm : WmArea) (body arg epoch : UInt32)
    (fuel : Nat) {Body Arg : Expr .anon} (hi : ArenaInv a)
    (hbody : ExprDenotes a body Body) (harg : ExprDenotes a arg Arg)
    (hns : isSentinel32 (wmInst1 fuel a wm body arg epoch).2.2 = false) :
    zeta (Body.instantiate1 Arg 0) = (zeta Body).instantiate1 (zeta Arg) 0 ∧
    zeta (Body.instantiate1 Arg 0) = (zeta Body).instantiate1Lift (zeta Arg) 0 := by
  unfold wmInst1 at hns
  cases hclB : a.isClosedExact body with
  | true =>
    have hb0 : Body.bvarBound = 0 := bvarBound_zero_of_isClosedExact hi hbody hclB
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
      cases hclA : a.isClosedExact arg with
      | false =>
        simp only [hclA, Bool.not_false, ↓reduceIte, isSentinel32_fallback] at hns
        exact Bool.noConfusion hns
      | true =>
        have ha0 : Arg.bvarBound = 0 := bvarBound_zero_of_isClosedExact hi harg hclA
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

/-! ### Fused Multi-Arg `wmBetaSpine` Soundness (`Red.betaGate` × k) -/

private theorem instantiate1_of_closed_bvar0 {e v : Expr .anon} (d : Nat)
    (he : e.bvarBound = 0) : e.instantiate1 v d = e :=
  Expr.instantiate1_of_bvarBound_le e v d (by omega)

private theorem instantiateList_cons_closed :
    ∀ (e : Expr .anon) (a : Expr .anon) (vs : List (Expr .anon)) (d : Nat),
      a.bvarBound = 0 → (∀ v ∈ vs, v.bvarBound = 0) →
      (e.instantiateList vs (d + 1)).instantiate1 a d = e.instantiateList (a :: vs) d
  | .bvar i, a, vs, d, ha, hvs => by
    simp only [Expr.instantiateList]
    by_cases h1 : i < d
    · have h2 : i < d + 1 := by omega
      have hne : i ≠ d := by omega
      have hng : ¬ (i > d) := by omega
      simp only [h1, h2, hne, hng, ↓reduceIte, Expr.instantiate1]
    · by_cases h2 : i = d
      · subst h2
        have hlt : i < i + 1 := by omega
        have hsub : i - i = 0 := Nat.sub_self i
        have hlt0 : 0 < (a :: vs).length := by simp
        simp only [hlt, Nat.lt_irrefl, ↓reduceIte, Expr.instantiate1, hsub, hlt0, ↓reduceDIte, List.getElem_cons_zero, List.take_zero]
        rw [Expr.instantiateList_of_bvarBound_le a [] i (by omega)]
      · have hgt : ¬ (i < d + 1) := by omega
        simp only [h1, hgt, ↓reduceIte]
        by_cases hlt : i - (d + 1) < vs.length
        · have hsub2 : i - d = (i - (d + 1)) + 1 := by omega
          have hlt' : i - d < (a :: vs).length := by simp; omega
          simp only [hlt, hlt', ↓reduceDIte]
          have hvcl : vs[i - (d + 1)].bvarBound = 0 := hvs _ (List.getElem_mem hlt)
          rw [Expr.instantiateList_of_bvarBound_le _ _ _ (by omega),
              instantiate1_of_closed_bvar0 d hvcl]
          have hget : (a :: vs)[i - d] = vs[i - (d + 1)] := by simp [hsub2]
          rw [hget, Expr.instantiateList_of_bvarBound_le _ _ _ (by omega)]
        · have hlt' : ¬ (i - d < (a :: vs).length) := by simp; omega
          simp only [hlt, hlt', ↓reduceDIte, Expr.instantiate1]
          have hne : ¬ (i - vs.length = d) := by omega
          have hgt2 : i - vs.length > d := by omega
          simp only [hne, hgt2, ↓reduceIte, List.length_cons]
          congr 1
  | .fvar _ _, _, _, _, _, _ | .sort _, _, _, _, _, _ | .const _ _, _, _, _, _, _ | .lit _, _, _, _, _, _ => by
    simp only [Expr.instantiateList, Expr.instantiate1]
  | .app f x, a, vs, d, ha, hvs => by
    simp only [Expr.instantiateList, Expr.instantiate1,
      instantiateList_cons_closed f a vs d ha hvs, instantiateList_cons_closed x a vs d ha hvs]
  | .lam t b m, a, vs, d, ha, hvs => by
    simp only [Expr.instantiateList, Expr.instantiate1,
      instantiateList_cons_closed t a vs d ha hvs, instantiateList_cons_closed b a vs (d + 1) ha hvs]
  | .forallE t b m, a, vs, d, ha, hvs => by
    simp only [Expr.instantiateList, Expr.instantiate1,
      instantiateList_cons_closed t a vs d ha hvs, instantiateList_cons_closed b a vs (d + 1) ha hvs]
  | .letE t v b m, a, vs, d, ha, hvs => by
    simp only [Expr.instantiateList, Expr.instantiate1,
      instantiateList_cons_closed t a vs d ha hvs, instantiateList_cons_closed v a vs d ha hvs,
      instantiateList_cons_closed b a vs (d + 1) ha hvs]
  | .proj s i x, a, vs, d, ha, hvs => by
    simp only [Expr.instantiateList, Expr.instantiate1,
      instantiateList_cons_closed x a vs d ha hvs]

private theorem zeta_instantiateList_closed (e : Expr .anon) :
    ∀ (vs : List (Expr .anon)) (d : Nat),
      (∀ v ∈ vs, v.bvarBound = 0) →
      zeta (e.instantiateList vs d) = (zeta e).instantiateList (vs.map zeta) d
  | [], d, _ => by rw [instantiateList_nil, List.map_nil, instantiateList_nil]
  | a :: vs, d, hvs => by
    have ha : a.bvarBound = 0 := hvs a (List.Mem.head _)
    have hvs' : ∀ v ∈ vs, v.bvarBound = 0 := fun v hv => hvs v (List.Mem.tail _ hv)
    have haz : (zeta a).bvarBound = 0 := Nat.eq_zero_of_le_zero (ha ▸ bvarBound_zeta a)
    have hvsz : ∀ w ∈ vs.map zeta, w.bvarBound = 0 := fun w hw => by
      rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
      exact Nat.eq_zero_of_le_zero ((hvs' u hu) ▸ bvarBound_zeta u)
    rw [← instantiateList_cons_closed e a vs d ha hvs',
        zeta_instantiate1 ha _ d,
        zeta_instantiateList_closed e vs (d + 1) hvs',
        List.map_cons,
        instantiateList_cons_closed (zeta e) (zeta a) (vs.map zeta) d haz hvsz]

private theorem fVarsOrdered_instantiateList_closed_mr {S : Nat → Prop} (e : Expr .anon) :
    ∀ (vs : List (Expr .anon)) (d : Nat),
      (∀ v ∈ vs, v.bvarBound = 0) →
      FVarsOrdered S e → (∀ v ∈ vs, FVarsOrdered S v) →
      FVarsOrdered S (e.instantiateList vs d)
  | [], d, _, he, _ => by rw [instantiateList_nil]; exact he
  | a :: vs, d, hcl, he, hvs => by
    have ha : a.bvarBound = 0 := hcl a (List.Mem.head _)
    have hvs' : ∀ v ∈ vs, v.bvarBound = 0 := fun v hv => hcl v (List.Mem.tail _ hv)
    rw [← instantiateList_cons_closed e a vs d ha hvs']
    exact fVarsOrdered_instantiate1
      (hvs a (List.Mem.head _)) d
      (fVarsOrdered_instantiateList_closed_mr e vs (d + 1) hvs' he (fun v hv => hvs v (List.Mem.tail _ hv)))

private def WmBetaPeelPost (envAt : UInt32 → Env .anon)
    (a : ConIxArena) (argBase envBase : UInt32) (wm : WmArea) (cnt : UInt32)
    (Cur : Expr .anon) (args prevVs : List (Expr .anon))
    (res : WmArea × ExprId × UInt32) : Prop :=
  let (wm', body, cnt') := res
  cnt.toNat ≤ cnt'.toNat ∧
  wm'.WellFormed ∧
  wm'.argStack = wm.argStack ∧ wm'.argCap = wm.argCap ∧
  wm'.projStruct = wm.projStruct ∧ wm'.projField = wm.projField ∧
  wm'.projArgMark = wm.projArgMark ∧ wm'.projSp = wm.projSp ∧ wm'.projCap = wm.projCap ∧
  wm'.envCap = wm.envCap ∧
  envBase.toNat + cnt'.toNat = wm'.envSp.toNat ∧
  (∀ idx : UInt32, idx.toNat < envBase.toNat → wm'.envAt idx = wm.envAt idx) ∧
  ∃ (Body : Expr .anon) (peeled remArgs : List (Expr .anon)),
    peeled.length = cnt'.toNat - cnt.toNat ∧
    args = peeled ++ remArgs ∧
    ExprDenotes a body Body ∧
    ArgStackDenotes a wm' argBase wm'.argSp remArgs ∧
    WmEnvSliceDenotes a wm' envBase cnt' (peeled.reverse ++ prevVs) ∧
    (∀ S : Nat → Prop, FVarsOrdered S Cur → FVarsOrdered S Body) ∧
    (∀ (lim : UInt32) (d : Nat),
      KhmRed (envAt lim) d
        (zeta (Expr.mkAppN (Cur.instantiateList prevVs 0) args))
        (zeta (Expr.mkAppN (Body.instantiateList (peeled.reverse ++ prevVs) 0) remArgs)))

private theorem wmBetaPeelLoop_spec {envAt : UInt32 → Env .anon}
    (a : ConIxArena) (argBase envBase : UInt32) (hi : ArenaInv a) :
    ∀ (rem : Nat) (wm : WmArea) (cur : ExprId) (cnt : UInt32)
      (Cur : Expr .anon) (args prevVs : List (Expr .anon)),
      wm.WellFormed →
      ExprDenotes a cur Cur →
      ArgStackDenotes a wm argBase wm.argSp args →
      envBase.toNat + cnt.toNat = wm.envSp.toNat →
      WmEnvSliceDenotes a wm envBase cnt prevVs →
      WmBetaPeelPost envAt a argBase envBase wm cnt Cur args prevVs
        (wmBetaPeelLoop a argBase rem wm cur cnt)
  | 0, wm, cur, cnt, Cur, args, prevVs, hwm, hcur, hargs, hspEq, hslice => by
    unfold wmBetaPeelLoop
    exact ⟨Nat.le_refl _, hwm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hspEq, fun _ _ => rfl,
           Cur, [], args, by simp, rfl, hcur, hargs, by simpa using hslice,
           fun _ h => h, fun _ _ => by simp; exact .refl⟩
  | rem + 1, wm, cur, cnt, Cur, args, prevVs, hwm, hcur, hargs, hspEq, hslice => by
    have hstop : WmBetaPeelPost envAt a argBase envBase wm cnt Cur args prevVs (wm, cur, cnt) :=
      ⟨Nat.le_refl _, hwm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hspEq, fun _ _ => rfl,
       Cur, [], args, by simp, rfl, hcur, hargs, by simpa using hslice,
       fun _ h => h, fun _ _ => by simp; exact .refl⟩
    unfold wmBetaPeelLoop
    refine ite_elim (fun hcond => ?_) (fun _ => hstop)
    have ⟨h123, henvLt⟩ := (Bool.and_eq_true _ _).mp hcond
    have ⟨h12, hargLt⟩ := (Bool.and_eq_true _ _).mp h123
    have ⟨htLam, hpwNev⟩ := (Bool.and_eq_true _ _).mp h12
    have htEq := (beqU32_eq_true _ _).mp htLam
    have hpwEq := (beqU32_eq_true _ _).mp hpwNev
    have hargLtN : argBase.toNat < wm.argSp.toNat := (u32Lt_eq_true _ _).mp hargLt
    have henvLtN : wm.envSp.toNat < wm.envCap.toNat := (u32Lt_eq_true _ _).mp henvLt
    cases hcur with
    | @lam _ dom body Dom Body _ _ ha0 ha1 hdom hbody =>
      cases args with
      | nil => have := hargs.2.2.1; simp at this; omega
      | cons Arg restArgs =>
        have hargD : ExprDenotes a (wm.argAt (wm.argSp - (1 : UInt32))) Arg := by
          have h0 := hargs.2.2.2 0 (by simp)
          have hsub0 : wm.argSp - (1 : UInt32) - UInt32.ofNat 0 = wm.argSp - (1 : UInt32) := by
            apply u32_eq_of_toNat_eq; rw [u32_sub_toNat (by show (0 : UInt32).toNat ≤ _; exact Nat.zero_le _)]; simp
          rwa [hsub0] at h0
        refine ite_not_elim (fun _ => hstop) (fun hclA => ?_)
        have hArgCl : Arg.bvarBound = 0 := bvarBound_zero_of_isClosedExact hi hargD hclA
        have htopLe : (wm.argSp - (1 : UInt32)).toNat ≤ wm.argCap.toNat := by
          have h1n : (1 : UInt32).toNat = 1 := rfl
          rw [u32_sub_toNat (by rw [h1n]; omega)]; have := hwm.1; omega
        have hwmSet := WmArea.setArgSp_wf hwm htopLe
        have hpE := WmArea.pushEnv_spec hwmSet (wm.argAt (wm.argSp - (1 : UInt32)))
        have hpeEq : wmAreaPopArgPushEnv wm (wm.argSp - (1 : UInt32)) (wm.argAt (wm.argSp - (1 : UInt32))) =
            (wm.setArgSp (wm.argSp - (1 : UInt32))).pushEnv (wm.argAt (wm.argSp - (1 : UInt32))) := by
          cases wm; rfl
        rw [hpeEq]
        rcases hrpe : (wm.setArgSp (wm.argSp - (1 : UInt32))).pushEnv (wm.argAt (wm.argSp - (1 : UInt32))) with ⟨wm1, ok⟩
        rw [hrpe] at hpE; dsimp only [WmArea.setArgSp] at hpE
        obtain ⟨hwm1, haS1, haSp1, haC1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, _, hok1⟩ := hpE
        have hokT : ok = true := by
          have hrpe' := hrpe
          unfold WmArea.pushEnv WmArea.setArgSp at hrpe'
          have hnf : u32Le wm.envCap wm.envSp = false := by
            cases hb : u32Le wm.envCap wm.envSp with
            | false => rfl
            | true => have := (u32Le_eq_true _ _).mp hb; omega
          simp only [hnf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hrpe'
          exact hrpe'.2.symm
        simp only [hokT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨heSp1, htopE1, hkeepE1⟩ := hok1 hokT
        have hcntAdd : (cnt + (1 : UInt32)).toNat = cnt.toNat + 1 := by
          have hlt32 := UInt32.toNat_lt wm1.envSp
          rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        have hspEq1 : envBase.toNat + (cnt + (1 : UInt32)).toNat = wm1.envSp.toNat := by omega
        have hrestArgs : ArgStackDenotes a wm1 argBase wm1.argSp restArgs := by
          have hsplit := argStack_split_top (n := 1) hargs (by simp)
          have h1u : UInt32.ofNat 1 = (1 : UInt32) := rfl
          rw [h1u] at hsplit
          have h0 := hsplit.2.2.2.agree (by rw [haSp1]; exact Nat.le_refl _)
            (fun idx _ => by unfold WmArea.argAt; rw [haS1])
          rw [haSp1]; exact h0
        have hslice1 : WmEnvSliceDenotes a wm1 envBase (cnt + (1 : UInt32)) (Arg :: prevVs) := by
          refine ⟨by simp [hslice.1, hcntAdd], by omega, fun k hk => ?_⟩
          cases k with
          | zero =>
            have hidx : envBase + (cnt + (1 : UInt32)) - (1 : UInt32) - UInt32.ofNat 0 = wm.envSp := by
              apply u32_eq_of_toNat_eq
              have hlt32 := UInt32.toNat_lt wm1.envSp
              have hadd : (envBase + (cnt + (1 : UInt32))).toNat = wm.envSp.toNat + 1 := by
                rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
              have hsub1 : (envBase + (cnt + (1 : UInt32)) - (1 : UInt32)).toNat = wm.envSp.toNat := by
                rw [u32_sub_toNat (by rw [hadd]; show 1 ≤ _; omega), hadd]; rfl
              rw [u32_sub_toNat (by show (0 : UInt32).toNat ≤ _; exact Nat.zero_le _), hsub1]
              exact Nat.sub_zero _
            rw [hidx, htopE1]
            exact ⟨hargD, hArgCl⟩
          | succ k' =>
            have hk' : k' < prevVs.length := by simp at hk; omega
            have hidx : envBase + (cnt + (1 : UInt32)) - (1 : UInt32) - UInt32.ofNat (k' + 1) =
                envBase + cnt - (1 : UInt32) - UInt32.ofNat k' := by
              apply u32_eq_of_toNat_eq
              have hlt32 := UInt32.toNat_lt wm1.envSp
              have hlenP := hslice.1
              have hadd1 : (envBase + (cnt + (1 : UInt32))).toNat = wm.envSp.toNat + 1 := by
                rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
              have hs1 : (envBase + (cnt + (1 : UInt32)) - (1 : UInt32)).toNat = wm.envSp.toNat := by
                rw [u32_sub_toNat (by rw [hadd1]; show 1 ≤ _; omega), hadd1]; rfl
              have hadd0 : (envBase + cnt).toNat = wm.envSp.toNat := by
                rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; exact hspEq
              have hs0 : (envBase + cnt - (1 : UInt32)).toNat = wm.envSp.toNat - 1 := by
                rw [u32_sub_toNat (by rw [hadd0]; show 1 ≤ _; omega), hadd0]; rfl
              rw [u32_sub_toNat (by rw [hs1, u32_ofNat_toNat (by omega)]; omega), hs1, u32_ofNat_toNat (by omega),
                  u32_sub_toNat (by rw [hs0, u32_ofNat_toNat (by omega)]; omega), hs0, u32_ofNat_toNat (by omega)]
              omega
            have hltSp : (envBase + cnt - (1 : UInt32) - UInt32.ofNat k').toNat < wm.envSp.toNat := by
              have hlt32 := UInt32.toNat_lt wm1.envSp
              have hlenP := hslice.1
              have hadd0 : (envBase + cnt).toNat = wm.envSp.toNat := by
                rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; exact hspEq
              have hs0 : (envBase + cnt - (1 : UInt32)).toNat = wm.envSp.toNat - 1 := by
                rw [u32_sub_toNat (by rw [hadd0]; show 1 ≤ _; omega), hadd0]; rfl
              rw [u32_sub_toNat (by rw [hs0, u32_ofNat_toNat (by omega)]; omega), hs0, u32_ofNat_toNat (by omega)]
              omega
            rw [hidx, hkeepE1 _ hltSp]
            exact hslice.2.2 k' hk'
        rw [ha1]
        have hih := wmBetaPeelLoop_spec (envAt := envAt) a argBase envBase hi rem wm1 body (cnt + (1 : UInt32))
          Body restArgs (Arg :: prevVs) hwm1 hbody hrestArgs hspEq1 hslice1
        rcases hrec : wmBetaPeelLoop a argBase rem wm1 body (cnt + (1 : UInt32)) with ⟨wm', bOut, cnt'⟩
        rw [hrec] at hih
        obtain ⟨hcntLe, hwm', haS', haC', hpSt', hpFd', hpMk', hpSp', hpC', heC', hspEq', hkeepE',
                BOut, peeled', remArgs', hpLen', hargsEq', hBOutD, hremD', hslice', hfvB', hRed'⟩ := hih
        have hprevCl : ∀ v ∈ prevVs, v.bvarBound = 0 := fun v hv => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
          exact (hslice.2.2 k hk).2
        have hrevApp : (Arg :: peeled').reverse ++ prevVs = peeled'.reverse ++ (Arg :: prevVs) := by
          simp [List.reverse_cons, List.append_assoc]
        refine ⟨by omega, hwm', haS'.trans haS1, haC'.trans haC1,
                hpSt'.trans hpSt1, hpFd'.trans hpFd1, hpMk'.trans hpMk1, hpSp'.trans hpSp1, hpC'.trans hpC1,
                heC'.trans heC1, hspEq',
                fun idx hidx => (hkeepE' idx hidx).trans (hkeepE1 idx (by omega)),
                BOut, Arg :: peeled', remArgs', by simp only [List.length_cons, hpLen', hcntAdd]; omega,
                by simp [hargsEq'], hBOutD, hremD', by rwa [hrevApp],
                fun S hLamO => hfvB' S hLamO.2,
                fun lim d => ?_⟩
        rw [hrevApp]
        have hpwN : decodePwCode8 (a.exprPwCode cur) = .never := by rw [hpwEq]; rfl
        have hStep1 : KhmRed (envAt lim) d
            (zeta (.app ((Expr.lam Dom Body { pw := decodePwCode8 (a.exprPwCode cur) }).instantiateList prevVs 0) Arg))
            (zeta (Body.instantiateList (Arg :: prevVs) 0)) := by
          rw [← instantiateList_cons_closed Body Arg prevVs 0 hArgCl hprevCl,
              zeta_instantiate1 hArgCl _ 0]
          simp only [Expr.instantiateList, zeta, hpwN]
          exact .betaGate rfl
        have hRed1 : KhmRed (envAt lim) d
            (zeta (Expr.mkAppN ((Expr.lam Dom Body { pw := decodePwCode8 (a.exprPwCode cur) }).instantiateList prevVs 0) (Arg :: restArgs)))
            (zeta (Expr.mkAppN (Body.instantiateList (Arg :: prevVs) 0) restArgs)) := by
          rw [Expr.mkAppN, zeta_mkAppN, zeta_mkAppN]
          exact khmRed_mkAppN_fn hStep1 (restArgs.map zeta)
        exact .trans hRed1 (hRed' lim d)
    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _
    | natImm _ ht _ _ | natBig _ ht _ _ | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
      rw [htEq] at ht; exact absurd ht (by decide)

@[expose] def WmBetaSpinePost (envAt : UInt32 → Env .anon) (st : WmState)
    (lamId argBase projBase : UInt32) (Dom Body : Expr .anon) (args : List (Expr .anon))
    (res : WmState × WmStepRes) : Prop :=
  let (st', sr) := res
  ArenaExt st.arena st'.arena ∧
  WmFullStateInv envAt st' ∧
  st'.curEpoch = st.curEpoch ∧ st'.taskLimit = st.taskLimit ∧
  st'.taskCaps = st.taskCaps ∧ st'.maxReadLim = st.maxReadLim ∧
  st'.wm.argStack = st.wm.argStack ∧ st'.wm.argCap = st.wm.argCap ∧
  st'.wm.projStruct = st.wm.projStruct ∧ st'.wm.projField = st.wm.projField ∧
  st'.wm.projArgMark = st.wm.projArgMark ∧ st'.wm.projSp = st.wm.projSp ∧ st'.wm.projCap = st.wm.projCap ∧
  match sr with
  | .done red =>
    ∃ (RedE : Expr .anon) (remArgs : List (Expr .anon)),
      ExprDenotes st'.arena red RedE ∧
      ArgStackDenotes st'.arena st'.wm argBase st'.wm.argSp remArgs ∧
      (∀ S : Nat → Prop,
        FVarsOrdered S (Expr.mkAppN (.lam Dom Body { pw := decodePwCode8 (st.arena.exprPwCode lamId) }) args) →
        FVarsOrdered S (Expr.mkAppN RedE remArgs)) ∧
      ∀ (lim : UInt32) (d : Nat),
        KhmRedLE (envAt lim) d
          (Expr.mkAppN (.lam Dom Body { pw := decodePwCode8 (st.arena.exprPwCode lamId) }) args)
          (Expr.mkAppN RedE remArgs)
  | .needBeta ty body a ab pb =>
    ∃ (Arg : Expr .anon) (remArgs : List (Expr .anon)),
      args = Arg :: remArgs ∧
      ExprDenotes st'.arena ty Dom ∧ ExprDenotes st'.arena body Body ∧
      ExprDenotes st'.arena a Arg ∧
      ArgStackDenotes st'.arena st'.wm argBase st'.wm.argSp remArgs ∧
      ab = argBase ∧ pb = projBase
  | .fallback => True
  | _ => False

theorem wmBetaSpine_sound {envAt : UInt32 → Env .anon} {st : WmState}
    {lamId argBase projBase : UInt32} {instFuel : Nat}
    {Dom Body : Expr .anon} {args : List (Expr .anon)}
    (hst : WmFullStateInv envAt st)
    (hlam : ExprDenotes st.arena lamId (.lam Dom Body { pw := decodePwCode8 (st.arena.exprPwCode lamId) }))
    (hargs : ArgStackDenotes st.arena st.wm argBase st.wm.argSp args)
    (hltArg : argBase.toNat < st.wm.argSp.toNat) (hfuel : instFuel < 2 ^ 32) :
    WmBetaSpinePost envAt st lamId argBase projBase Dom Body args
      (wmBetaSpine st lamId argBase projBase instFuel) := by
  have hne0 : st.wm.argSp ≠ (0 : UInt32) := fun h0 => by
    have := congrArg UInt32.toNat h0; change st.wm.argSp.toNat = 0 at this; omega
  unfold wmBetaSpine
  refine ite_elim (fun hnePw => ?_) (fun heqPw => ?_)
  · cases hlam with
    | @lam _ dom body _ _ _ _ ha0 ha1 hdom hbody =>
      cases args with
      | nil => have := hargs.2.2.1; simp at this; omega
      | cons Arg remArgs =>
        have hpop := WmArea.popArg_spec hst.wmWF hne0
        rcases hrp : st.wm.popArg with ⟨wm1, arg⟩
        rw [hrp] at hpop; dsimp only at hpop ⊢
        obtain ⟨hwm1, haSp1, _, hargEq, haS1, haC1, _, _, _, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _⟩ := hpop
        have hargD : ExprDenotes st.arena arg Arg := by
          have h0 := hargs.2.2.2 0 (by simp)
          have hsub0 : st.wm.argSp - (1 : UInt32) - UInt32.ofNat 0 = st.wm.argSp - (1 : UInt32) := by
            apply u32_eq_of_toNat_eq; rw [u32_sub_toNat (by show (0 : UInt32).toNat ≤ _; exact Nat.zero_le _)]; simp
          rw [hsub0, ← hargEq] at h0; exact h0
        have hremArgs : ArgStackDenotes st.arena wm1 argBase wm1.argSp remArgs := by
          have hsplit := argStack_split_top (n := 1) hargs (by simp)
          have h1u : UInt32.ofNat 1 = (1 : UInt32) := rfl
          rw [h1u] at hsplit
          have h0 := hsplit.2.2.2.agree (by rw [haSp1]; exact Nat.le_refl _)
            (fun idx _ => by unfold WmArea.argAt; rw [haS1])
          rwa [← haSp1] at h0
        rw [ha0, ha1]
        exact ⟨ArenaExt.refl _, hst.withWm hwm1, rfl, rfl, rfl, rfl,
               haS1, haC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1,
               Arg, remArgs, rfl, hdom, hbody, hargD, hremArgs, rfl, rfl⟩
  · rcases st with ⟨ar0, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩
    dsimp only at hst hlam hargs hltArg ⊢
    have hslice0 : WmEnvSliceDenotes ar0 wm0 wm0.envSp (0 : UInt32) [] :=
      ⟨rfl, by simp, fun _ hk => absurd hk (by simp)⟩
    have hpeel := wmBetaPeelLoop_spec (envAt := envAt) ar0 argBase wm0.envSp hst.arenaInv
      64 wm0 lamId (0 : UInt32) (.lam Dom Body { pw := decodePwCode8 (ar0.exprPwCode lamId) }) args []
      hst.wmWF hlam hargs (by simp) hslice0
    rcases hrp : wmBetaPeelLoop ar0 argBase 64 wm0 lamId (0 : UInt32) with ⟨wm1, body, cnt⟩
    rw [hrp] at hpeel; dsimp only at hpeel ⊢
    obtain ⟨_, hwm1, haS1, haC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, heC1, hspEq1, _,
            BOut, peeled, remArgs, hpLen, hargsEq, hBOutD, hremD, hslice1, hfvB, hRedPeel⟩ := hpeel
    have hwmReset : (wm1.setEnvSp wm0.envSp).WellFormed :=
      WmArea.setEnvSp_wf hwm1 (by rw [heC1]; exact hst.wmWF.2.2.1)
    have hremReset : ArgStackDenotes ar0 (wm1.setEnvSp wm0.envSp) argBase (wm1.setEnvSp wm0.envSp).argSp remArgs :=
      hremD.agree (Nat.le_refl _) (fun _ _ => rfl)
    have hvsCl : ∀ v ∈ peeled.reverse, v.bvarBound = 0 := fun v hv => by
      have h1 : v ∈ peeled.reverse ++ [] := by simpa using hv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h1
      exact (hslice1.2.2 k hk).2
    have hfvOut : ∀ S : Nat → Prop,
        FVarsOrdered S (Expr.mkAppN (.lam Dom Body { pw := decodePwCode8 (ar0.exprPwCode lamId) }) args) →
        FVarsOrdered S (Expr.mkAppN (BOut.instantiateList peeled.reverse 0) remArgs) := by
      intro S hO
      rw [fVarsOrdered_mkAppN_iff_mr] at hO ⊢
      refine ⟨fVarsOrdered_instantiateList_closed_mr BOut peeled.reverse 0 hvsCl (hfvB S hO.1)
                (fun v hv => hO.2 v (by rw [hargsEq]; exact List.mem_append_left _ (List.mem_reverse.mp hv))),
              fun a ha => hO.2 a (by rw [hargsEq]; exact List.mem_append_right _ ha)⟩
    have hRedDone : ∀ (lim : UInt32) (d : Nat),
        KhmRedLE (envAt lim) d
          (Expr.mkAppN (.lam Dom Body { pw := decodePwCode8 (ar0.exprPwCode lamId) }) args)
          (Expr.mkAppN (BOut.instantiateList peeled.reverse 0) remArgs) := by
      intro lim d
      have h0 := hRedPeel lim d
      rw [instantiateList_nil, List.append_nil] at h0
      exact KhmRedLE.of_red h0
    refine ite_elim (fun _ => ?_) (fun _ => ?_)
    · exact ⟨ArenaExt.refl _, hst.withWm hwmReset, rfl, rfl, rfl, rfl,
             haS1, haC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, trivial⟩
    refine ite_elim (fun hclB => ?_) (fun _ => ?_)
    · have hb0 : BOut.bvarBound = 0 := bvarBound_zero_of_isClosedExact hst.arenaInv hBOutD hclB
      have hinstEq : BOut.instantiateList peeled.reverse 0 = BOut :=
        Expr.instantiateList_of_bvarBound_le BOut peeled.reverse 0 (by omega)
      rw [hinstEq] at hfvOut hRedDone
      exact ⟨ArenaExt.refl _, hst.withWm hwmReset, rfl, rfl, rfl, rfl,
             haS1, haC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1,
             BOut, remArgs, hBOutD, hremReset, hfvOut, hRedDone⟩
    refine ite_elim (fun hbvCond => ?_) (fun _ => ?_)
    · have ⟨htBv, hltCnt⟩ := (Bool.and_eq_true _ _).mp hbvCond
      have htEq := (beqU32_eq_true _ _).mp htBv
      have hltNat : (ar0.exprArg0 body).toNat < cnt.toNat := (u32Lt_eq_true _ _).mp hltCnt
      cases hBOutD with
      | @bvar _ idx _ _ ha0 =>
        rw [ha0] at hltNat ⊢
        have hlenRev : peeled.reverse.length = cnt.toNat := by
          have := hslice1.1; simpa [List.length_reverse] using this
        have hidxLt : idx.toNat < peeled.reverse.length := by omega
        have hinstEq : (Expr.bvar idx.toNat).instantiateList peeled.reverse 0 = peeled.reverse[idx.toNat] := by
          simp only [Expr.instantiateList, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hidxLt]
          have hclI : peeled.reverse[idx.toNat].bvarBound = 0 := hvsCl _ (List.getElem_mem hidxLt)
          exact Expr.instantiateList_of_bvarBound_le _ _ 0 (by omega)
        have hrepD : ExprDenotes ar0 (wm1.envAt (wm0.envSp + cnt - (1 : UInt32) - idx)) peeled.reverse[idx.toNat] := by
          have h0 := (hslice1.2.2 idx.toNat (by simpa using hidxLt)).1
          have hidxEq : UInt32.ofNat idx.toNat = idx :=
            u32_eq_of_toNat_eq (u32_ofNat_toNat idx.toNat_lt)
          rw [hidxEq] at h0; simpa using h0
        rw [hinstEq] at hfvOut hRedDone
        exact ⟨ArenaExt.refl _, hst.withWm hwmReset, rfl, rfl, rfl, rfl,
               haS1, haC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1,
               peeled.reverse[idx.toNat], remArgs, hrepD, hremReset, hfvOut, hRedDone⟩
      | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
      | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
      | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
      | strLit _ ht' _ _ _ | proj _ ht' _ _ _ _ _ _ =>
        rw [htEq] at ht'; exact absurd ht' (by decide)
    · have hsliceRev : WmEnvSliceDenotes ar0 wm1 wm0.envSp cnt peeled.reverse := by
        simpa using hslice1
      have hinst := wmInstEnv_sound wm1 wm0.envSp cnt ep0 instFuel ar0 (0 : UInt32) body
        hst.arenaInv hsliceRev hBOutD (by show 0 + instFuel < 2 ^ 32; omega)
      rcases hri : wmInstEnv wm1 wm0.envSp cnt ep0 instFuel ar0 (0 : UInt32) body with ⟨a1, red⟩
      rw [hri] at hinst; dsimp only at hinst ⊢
      obtain ⟨hext1, hi1, hok1⟩ := hinst
      refine ite_elim (fun _ => ?_) (fun hns => ?_)
      · exact ⟨hext1, hst.withArenaWm hext1 hi1 hwmReset, rfl, rfl, rfl, rfl,
               haS1, haC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, trivial⟩
      · exact ⟨hext1, hst.withArenaWm hext1 hi1 hwmReset, rfl, rfl, rfl, rfl,
               haS1, haC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1,
               BOut.instantiateList peeled.reverse 0, remArgs, hok1 hns,
               hremReset.mono hext1, hfvOut, hRedDone⟩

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

private theorem wmDeltaAfterNote_sound {envAt : UInt32 → Env .anon} {st st1 : WmState}
    {constExpr valId declReq : ExprId} {nLvls instFuel : Nat}
    {us : List Level} {ValRaw : Expr .anon}
    (_hst : WmFullStateInv envAt st) (hst1 : WmFullStateInv envAt st1)
    (ha1 : st1.arena = st.arena) (hwm1 : st1.wm = st.wm)
    (hep1 : st1.curEpoch = st.curEpoch) (htl1 : st1.taskLimit = st.taskLimit)
    (htc1 : st1.taskCaps = st.taskCaps) (hmrLe1 : st.maxReadLim.toNat ≤ st1.maxReadLim.toNat)
    (hlimLe1 : declReq.toNat ≤ st1.maxReadLim.toNat)
    (hnLvls : nLvls = st.arena.exprConstLvlCount constExpr)
    (hlen : us.length = nLvls)
    (hc : ExprDenotes st.arena constExpr (.const (st.arena.env.keyOfCid (st.arena.exprArg0 constExpr)) us))
    (husD : ∀ (i : Nat) (hi : i < us.length), LvlDenotes st.arena (st.arena.exprConstLvlAt constExpr i) us[i])
    (hValNL : NoLetE ValRaw)
    (hValD : ExprDenotes st1.arena valId ValRaw)
    (hOutOrd : ∀ (Out : Expr .anon),
      LevelEquivExpr (ValRaw.instantiateLevelParams (List.range us.length) us) Out →
      ∀ S : Nat → Prop, FVarsOrdered S Out)
    (hstepReq : ∀ (lim : UInt32) (d : Nat) (Out : Expr .anon),
      declReq.toNat ≤ lim.toNat →
      LevelEquivExpr (ValRaw.instantiateLevelParams (List.range us.length) us) Out →
      KhmRedLE (envAt lim) d (.const (st.arena.env.keyOfCid (st.arena.exprArg0 constExpr)) us) Out) :
    WmDeltaPost envAt st (st.arena.env.keyOfCid (st.arena.exprArg0 constExpr)) us
      (wmDeltaAfterNote st1 constExpr valId declReq nLvls instFuel) := by
  have hstep : ∀ (lim : UInt32) (d : Nat) (Out : Expr .anon),
      st1.maxReadLim.toNat ≤ lim.toNat →
      LevelEquivExpr (ValRaw.instantiateLevelParams (List.range us.length) us) Out →
      KhmRedLE (envAt lim) d (.const (st.arena.env.keyOfCid (st.arena.exprArg0 constExpr)) us) Out :=
    fun lim d Out hlim2 hOutLE => hstepReq lim d Out (Nat.le_trans hlimLe1 hlim2) hOutLE
  unfold wmDeltaAfterNote
  dsimp (config := { zeta := true, iota := false }) only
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
      · have hlpF : st1.arena.exprHasLP valId = false := by
          cases hb : st1.arena.exprHasLP valId with
          | false => rfl | true => rw [hb] at hnlp; exact Bool.noConfusion hnlp
        exact exprNoLP_inst_levelEquiv hValNL ((hst1.arenaInv.metaOk hValD).noLP hlpF) us
    exact ⟨ha1 ▸ ArenaExt.refl _, hst1, hep1, htl1, htc1, hmrLe1,
           by rw [hwm1], by rw [hwm1], by rw [hwm1], by rw [hwm1], by rw [hwm1],
           by rw [hwm1], by rw [hwm1], by rw [hwm1],
           fun _ => ⟨ValRaw, hValD, hOutOrd ValRaw hValSelfLE, fun lim d hlim2 => hstep lim d ValRaw hlim2 hValSelfLE⟩⟩
  · have hpush := pushConstLvlsLoop_spec st1.arena constExpr nLvls nLvls 0 st1.wm (Nat.zero_add _) hst1.wmWF
    rcases hrp : pushConstLvlsLoop st1.arena constExpr nLvls nLvls 0 st1.wm with ⟨wm2, okL⟩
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
      have hcntLt : nLvls < 2 ^ 32 := by omega
      have hslice : WmLvlSliceDenotes st1.arena wm2 st1.wm.lvlSp (UInt32.ofNat nLvls) us := by
        refine ⟨by rw [hlen, u32_ofNat_toNat hcntLt], by rw [u32_ofNat_toNat hcntLt]; omega, fun k hk => ?_⟩
        rw [hget2 k (by omega), Nat.zero_add, ha1]
        exact husD k hk
      have hinst := exprInstLevels_sound wm2 st1.wm.lvlSp (UInt32.ofNat nLvls) st1.curEpoch instFuel
        st1.arena valId hst1.arenaInv hslice hValD hValNL
      rcases hri : exprInstLevels wm2 st1.wm.lvlSp (UInt32.ofNat nLvls) st1.curEpoch instFuel st1.arena valId with ⟨a2, unf⟩
      rw [hri] at hinst; dsimp only at hinst
      obtain ⟨hext2, hi2, hok2⟩ := hinst
      refine ite_elim (fun hsent => ?_) (fun hns => ?_)
      · exact ⟨ha1 ▸ hext2, hst1.withArenaWm hext2 hi2 hwmR, hep1, htl1, htc1, hmrLe1,
               haS2.trans (by rw [hwm1]), haSp2.trans (by rw [hwm1]), haC2.trans (by rw [hwm1]),
               hpSt2.trans (by rw [hwm1]), hpFd2.trans (by rw [hwm1]), hpMk2.trans (by rw [hwm1]),
               hpSp2.trans (by rw [hwm1]), hpC2.trans (by rw [hwm1]),
               fun h => by rw [hsent] at h; exact Bool.noConfusion h⟩
      · obtain ⟨Out, hOutD, hOutLE⟩ := hok2 hns
        have hdc1 : (st1.deltaC.insert constExpr unf declReq (0 : UInt32) st1.curEpoch).Inv (DeltaCacheEntry envAt a2) st1.curEpoch := by
          refine EpochMap32.insert_inv (deltaCacheInv_mono hext2 hst1.deltaCache) ?_
          have hc1 : ExprDenotes st1.arena constExpr (.const (st.arena.env.keyOfCid (st.arena.exprArg0 constExpr)) us) := by
            rw [ha1]; exact hc
          exact ⟨hns, .const (st.arena.env.keyOfCid (st.arena.exprArg0 constExpr)) us, Out,
                 hc1.mono hext2, hOutD, hOutOrd Out hOutLE,
                 fun lim d hlim => hstepReq lim d Out hlim hOutLE⟩
        exact ⟨ha1 ▸ hext2, hst1.withArenaWmDelta hext2 hi2 hwmR hdc1, hep1, htl1, htc1, hmrLe1,
               haS2.trans (by rw [hwm1]), haSp2.trans (by rw [hwm1]), haC2.trans (by rw [hwm1]),
               hpSt2.trans (by rw [hwm1]), hpFd2.trans (by rw [hwm1]), hpMk2.trans (by rw [hwm1]),
               hpSp2.trans (by rw [hwm1]), hpC2.trans (by rw [hwm1]),
               fun _ => ⟨Out, hOutD, hOutOrd Out hOutLE, fun lim d hlim2 => hstep lim d Out hlim2 hOutLE⟩⟩

theorem wmDeltaMiss_sound {envAt : UInt32 → Env .anon} {st : WmState}
    {constExpr : ExprId} {instFuel : Nat} {k : Key .anon} {us : List Level}
    (hst : WmFullStateInv envAt st)
    (hc : ExprDenotes st.arena constExpr (.const k us))
    (hct : isConstTag (st.arena.exprTag constExpr) = true) :
    WmDeltaPost envAt st k us (wmDeltaMiss st constExpr instFuel) := by
  obtain ⟨us', hEq, hlen, husD⟩ := hc.const_inv hct
  cases hEq
  have hmiss : WmDeltaPost envAt st (st.arena.env.keyOfCid (st.arena.exprArg0 constExpr)) us (st, notFound32) :=
    ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, Nat.le_refl _,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     fun h => by rw [show isSentinel32 notFound32 = true by decide] at h; exact Bool.noConfusion h⟩
  unfold wmDeltaMiss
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
  have hstepReq : ∀ (lim : UInt32) (d : Nat) (Out : Expr .anon),
      (st.arena.env.consts.declLimitAt (st.arena.exprArg0 constExpr) + (1 : UInt32)).toNat ≤ lim.toNat →
      LevelEquivExpr (ValRaw.instantiateLevelParams (List.range us.length) us) Out →
      KhmRedLE (envAt lim) d (.const (st.arena.env.keyOfCid (st.arena.exprArg0 constExpr)) us) Out := by
    intro lim d Out hlim2 hOutLE
    have hvisLim := isVisibleAt_of_declLimit_succ_le hvis hlim2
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
  exact wmDeltaAfterNote_sound hst hnr.2.2.2.2.2.2.2.2
    hnr.1 hnr.2.1 hnr.2.2.2.1 hnr.2.2.2.2.1 hnr.2.2.2.2.2.1 hnr.2.2.2.2.2.2.1 hnr.2.2.2.2.2.2.2.1
    rfl hlen hc husD hValNL (by rw [hnr.1]; exact hValDen st.arena rfl hst.arenaInv) hOutOrd hstepReq

theorem wmDelta_sound {envAt : UInt32 → Env .anon} {st : WmState}
    {constExpr : ExprId} {instFuel : Nat} {k : Key .anon} {us : List Level}
    (hst : WmFullStateInv envAt st)
    (hc : ExprDenotes st.arena constExpr (.const k us))
    (hct : isConstTag (st.arena.exprTag constExpr) = true) :
    WmDeltaPost envAt st k us (wmDelta st constExpr instFuel) := by
  unfold wmDelta
  refine ite_elim (fun _ => ?_) (fun _ => wmDeltaMiss_sound hst hc hct)
  refine ite_elim (fun hhit => ?_) (fun _ => wmDeltaMiss_sound hst hc hct)
  obtain ⟨hreqLe, _, _, hns, Head, Body, hHeadD, hBodyD, hOrd, hRed⟩ :=
    EpochMap32.getHit_sound hst.deltaCache constExpr st.taskLimit (0 : UInt32) hhit
  obtain rfl := hHeadD.det hc
  have hnr := noteReadLim_spec hst hreqLe
  obtain ⟨ha1, hwm1, _, hep1, htl1, htc1, hmrLe1, hlimLe1, hst1⟩ := hnr
  exact ⟨ha1 ▸ ArenaExt.refl _, hst1, hep1, htl1, htc1, hmrLe1,
         by rw [hwm1], by rw [hwm1], by rw [hwm1], by rw [hwm1], by rw [hwm1],
         by rw [hwm1], by rw [hwm1], by rw [hwm1],
         fun _ => ⟨Body, ha1 ▸ hBodyD, hOrd, fun lim d hlim => hRed lim d (Nat.le_trans hlimLe1 hlim)⟩⟩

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

private theorem u32_eq_of_bne_false_mr {x y : UInt32} (h : (x != y) = false) : x = y := by
  cases hb : (x == y) with
  | true => exact (beqU32_eq_true _ _).mp hb
  | false =>
    have hne : (x != y) = true := by show (!beqU32 x y) = true; exact congrArg (!·) hb
    rw [hne] at h; exact Bool.noConfusion h

theorem isNatAddTyOkWm_sound {envAt : UInt32 → Env .anon} {st : WmState}
    (hst : WmFullStateInv envAt st) (hok : isNatAddTyOkWm st = true) :
    st.arena.env.consts.isVisibleAt cidNatAdd st.taskLimit = true ∧
    ∀ lim : UInt32, (st.arena.env.consts.declLimitAt cidNatAdd + (1 : UInt32)).toNat ≤ lim.toNat →
      Ix.Kernel.Rules.natAddTyOk ((envAt lim).find? natAddName) = true := by
  unfold isNatAddTyOkWm at hok; dsimp only at hok
  cases hvis : st.arena.env.consts.isVisibleAt cidNatAdd st.taskLimit with
  | false => rw [hvis] at hok; exact Bool.noConfusion hok
  | true =>
    rw [hvis] at hok; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    refine ⟨rfl, fun lim hlim => ?_⟩
    cases hc1 : (cmetaKind (st.arena.env.consts.meta0At cidNatAdd) != ckindDefn ||
        !cmetaCanUnfold (st.arena.env.consts.meta0At cidNatAdd) ||
        st.arena.env.consts.valAt cidNatAdd == nullHandle ||
        cmetaNumLvls (st.arena.env.consts.meta0At cidNatAdd) != (0 : UInt32)) with
    | true => rw [hc1] at hok; exact Bool.noConfusion hok
    | false =>
      rw [hc1] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
      have ⟨hc123, hnl0B⟩ := Bool.or_eq_false_iff.mp hc1
      have ⟨hc12, hvalNeB⟩ := Bool.or_eq_false_iff.mp hc123
      have ⟨hkindB, hunfB⟩ := Bool.or_eq_false_iff.mp hc12
      have hkind : cmetaKind (st.arena.env.consts.meta0At cidNatAdd) = ckindDefn :=
        u32_eq_of_bne_false_mr hkindB
      have hunf : cmetaCanUnfold (st.arena.env.consts.meta0At cidNatAdd) = true := by
        cases h : cmetaCanUnfold (st.arena.env.consts.meta0At cidNatAdd) <;> simp [h] at hunfB ⊢
      have hvalNe : st.arena.env.consts.valAt cidNatAdd ≠ nullHandle := fun h => by
        rw [h] at hvalNeB; exact absurd hvalNeB (by decide)
      have hnl0 : cmetaNumLvls (st.arena.env.consts.meta0At cidNatAdd) = (0 : UInt32) :=
        u32_eq_of_bne_false_mr hnl0B
      let ty := st.arena.env.consts.typeIdAt cidNatAdd
      cases hc2 : (ty == nullHandle || st.arena.exprTag ty != etagForallE || st.arena.exprPwCode ty != pwCodeNever) with
      | true => rw [hc2] at hok; exact Bool.noConfusion hok
      | false =>
        rw [hc2] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
        have ⟨hc21, hpwB⟩ := Bool.or_eq_false_iff.mp hc2
        have ⟨htyNeB, htyTagB⟩ := Bool.or_eq_false_iff.mp hc21
        have htyNe : ty ≠ nullHandle := fun h => by
          rw [h] at htyNeB; exact absurd htyNeB (by decide)
        have htyTag : st.arena.exprTag ty = etagForallE := u32_eq_of_bne_false_mr htyTagB
        have htyPw : st.arena.exprPwCode ty = pwCodeNever := u32_eq_of_bne_false_mr hpwB
        let d1 := st.arena.exprArg0 ty
        let b1 := st.arena.exprArg1 ty
        cases hc3 : (st.arena.exprTag d1 != etagConst0 || st.arena.exprArg0 d1 != cidNat || st.arena.exprTag b1 != etagForallE) with
        | true => rw [hc3] at hok; exact Bool.noConfusion hok
        | false =>
          rw [hc3] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
          have ⟨hc31, hb1TagB⟩ := Bool.or_eq_false_iff.mp hc3
          have ⟨hd1TagB, hd1CidB⟩ := Bool.or_eq_false_iff.mp hc31
          have hd1Tag : st.arena.exprTag d1 = etagConst0 := u32_eq_of_bne_false_mr hd1TagB
          have hd1Cid : st.arena.exprArg0 d1 = cidNat := u32_eq_of_bne_false_mr hd1CidB
          have hb1Tag : st.arena.exprTag b1 = etagForallE := u32_eq_of_bne_false_mr hb1TagB
          have ⟨hc41, hc42⟩ := (Bool.and_eq_true _ _).mp hok
          have ⟨hc411, hc412⟩ := (Bool.and_eq_true _ _).mp hc41
          have ⟨hd2TagB, hd2CidB⟩ := (Bool.and_eq_true _ _).mp hc411
          have hd2Tag : st.arena.exprTag (st.arena.exprArg0 b1) = etagConst0 := (beqU32_eq_true _ _).mp hd2TagB
          have hd2Cid : st.arena.exprArg0 (st.arena.exprArg0 b1) = cidNat := (beqU32_eq_true _ _).mp hd2CidB
          have hcTag : st.arena.exprTag (st.arena.exprArg1 b1) = etagConst0 := (beqU32_eq_true _ _).mp hc412
          have hcCid : st.arena.exprArg0 (st.arena.exprArg1 b1) = cidNat := (beqU32_eq_true _ _).mp hc42
          have hvisL := isVisibleAt_of_declLimit_succ_le hvis hlim
          obtain ⟨cv, val, hint, _, hfindD, hlenD, _, _, _⟩ := hst.envSim.defnUnfold hvisL hkind hunf hvalNe
          obtain ⟨ci, TyRaw, hfindC, _, _, hTyNL, hTyDen, hTyInst⟩ := hst.envSim.constInfo hvisL htyNe
          rw [hfindD] at hfindC; injection hfindC with hciEq; subst hciEq
          have hlpNil : cv.levelParams = [] := List.eq_nil_of_length_eq_zero (by rw [hlenD, hnl0]; rfl)
          have hAddKey : st.arena.env.keyOfCid cidNatAdd = natAddName := hst.envSim.pinnedRoles cidNatAdd .natAdd rfl
          have hNatKey : st.arena.env.keyOfCid cidNat = natName := hst.envSim.pinnedRoles cidNat .nat rfl
          rw [hAddKey] at hfindD
          have hTyD := hTyDen st.arena rfl hst.arenaInv
          have hTyEq : ∃ mb2, TyRaw = .forallE (.const natName []) (.forallE (.const natName []) (.const natName []) mb2) { pw := .never } := by
            cases hTyD with
            | @forallE _ _ _ D1 B1 _ _ ha0 ha1 hD1 hB1 =>
              have hpwN : decodePwCode8 (st.arena.exprPwCode ty) = .never := by rw [htyPw]; rfl
              cases hD1 with
              | const0 _ _ hc0 =>
                cases hB1 with
                | @forallE _ _ _ D2 C _ _ hb0 hb1 hD2 hC =>
                  cases hD2 with
                  | const0 _ _ hd20 =>
                    cases hC with
                    | const0 _ _ hc0' =>
                      rw [← ha0] at hc0; rw [hd1Cid] at hc0
                      rw [← ha1] at hb0 hb1
                      rw [← hb0, hd2Cid] at hd20
                      rw [← hb1, hcCid] at hc0'
                      rw [hpwN, ← hc0, ← hd20, ← hc0', hNatKey]
                      exact ⟨_, rfl⟩
                    | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
                    | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
                    | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
                    | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [← hb1, ← ha1, hcTag] at ht; exact absurd ht (by decide)
                  | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
                  | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
                  | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
                  | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [← hb0, ← ha1, hd2Tag] at ht; exact absurd ht (by decide)
                | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
                | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
                | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
                | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [← ha1, hb1Tag] at ht; exact absurd ht (by decide)
              | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const1 _ ht _ _ _
              | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
              | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
              | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [← ha0, hd1Tag] at ht; exact absurd ht (by decide)
            | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
            | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
            | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
            | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ => rw [htyTag] at ht; exact absurd ht (by decide)
          dsimp only [ConstantInfo.toConstantVal] at hTyInst
          have hInst0 := hTyInst [] (by rw [hlpNil]; rfl)
          rw [hlpNil] at hInst0
          have hInstNil : ∀ e : Expr .anon, NoLetE e → e.instantiateLevelParams [] [] = e := by
            have hs0 : ∀ u : Level, Level.subst [] [] u = u := by
              intro u; induction u with
              | zero => rfl | succ _ ih => simp [Level.subst, ih]
              | max _ _ i1 i2 | imax _ _ i1 i2 => simp [Level.subst, i1, i2] | param _ => rfl
            have hm0 : ∀ ls : List Level, ls.map (Level.subst [] []) = ls := by
              intro ls; induction ls with | nil => rfl | cons a as ih => simp [hs0 a, ih]
            intro x; induction x with
            | bvar _ | lit _ => intro _; rfl
            | fvar _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
            | sort u => intro _; simp [Expr.instantiateLevelParams, hs0 u]
            | const _ ls => intro _; simp [Expr.instantiateLevelParams, hm0 ls]
            | app _ _ i1 i2 => intro ⟨h1, h2⟩; simp [Expr.instantiateLevelParams, i1 h1, i2 h2]
            | lam _ _ mb i1 i2 | forallE _ _ mb i1 i2 =>
              intro ⟨h1, h2⟩
              have hp : Level.substPW [] [] mb.pw = mb.pw := by
                rw [PropWhen.eq_iff_holds]; intro φ; rw [Level.holds_substPW]; rfl
              simp [Expr.instantiateLevelParams, i1 h1, i2 h2, hp]
            | letE _ _ _ _ => intro h; exact False.elim h
            | proj _ _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
          have hCvNL : NoLetE cv.type := (hst.envSim.storeNoLetE lim).type hfindD
          rw [List.length_nil, List.range_zero, hInstNil TyRaw hTyNL, hInstNil cv.type hCvNL] at hInst0
          obtain ⟨mb2, hTyEq⟩ := hTyEq
          rw [hfindD]; unfold Ix.Kernel.Rules.natAddTyOk
          rw [hlpNil, ← hInst0, hTyEq]
          rfl

theorem wmNatLitToCtor_sound {envAt : UInt32 → Env .anon} {st : WmState}
    {e : ExprId} {E : Expr .anon}
    (hst : WmFullStateInv envAt st) (he : ExprDenotes st.arena e E) :
    WmNatLitToCtorPost envAt st E (wmNatLitToCtor st e) := by
  have hnoop : WmNatLitToCtorPost envAt st E (st, e) :=
    ⟨ArenaExt.refl _, hst, rfl, rfl, rfl, rfl, Nat.le_refl _,
     fun _ => ⟨E, he, fun _ h => h, fun _ _ _ _ _ _ => KhmRedLE.refl E⟩⟩
  unfold wmNatLitToCtor
  dsimp only [WmState.withMkConst0]
  cases hcap : capsHasNat st.taskCaps with
  | false =>
    rw [Bool.not_false, if_bool_true rfl]; exact hnoop
  | true =>
    rw [Bool.not_true, if_bool_false rfl]
    cases hnatTag : isNatTag (st.arena.exprTag e) with
    | true =>
      rw [if_bool_true rfl]
      have hEeq := he.nat_inv hnatTag
      have hvisSucc := (hst.capsSound.natLit hcap).2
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
        exact .natLit (hcs.natLit (capsCompatible_hasNat hcomp hcap)).1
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
            exact .natLit (hcs.natLit (capsCompatible_hasNat hcomp hcap)).1
    | false =>
      rw [if_bool_false rfl]
      cases haddCond : (st.arena.exprTag e == etagApp && isNatAddTyOkWm st) with
      | false => rw [if_bool_false rfl]; exact hnoop
      | true =>
        rw [if_bool_true rfl]
        have ⟨htApp, haddOk⟩ := (Bool.and_eq_true _ _).mp haddCond
        have htAppEq : st.arena.exprTag e = etagApp := (beqU32_eq_true _ _).mp htApp
        obtain ⟨hvisAdd, haddTyOk⟩ := isNatAddTyOkWm_sound hst haddOk
        cases he with
        | @app _ fn rhs Fn Rhs _ _ ha0 ha1 hfn hrhs =>
          rw [ha0, ha1]
          cases hfnCond : (st.arena.exprTag fn == etagApp &&
              isConstTag (st.arena.exprTag (st.arena.exprArg0 fn)) &&
              st.arena.exprArg0 (st.arena.exprArg0 fn) == cidNatAdd) with
          | false => rw [if_bool_false rfl]; exact hnoop
          | true =>
            rw [if_bool_true rfl]
            have ⟨h12, hcidAddB⟩ := (Bool.and_eq_true _ _).mp hfnCond
            have ⟨htFnAppB, hctAddB⟩ := (Bool.and_eq_true _ _).mp h12
            have htFnApp : st.arena.exprTag fn = etagApp := (beqU32_eq_true _ _).mp htFnAppB
            have hcidAdd : st.arena.exprArg0 (st.arena.exprArg0 fn) = cidNatAdd := (beqU32_eq_true _ _).mp hcidAddB
            cases hfn with
            | @app _ addH lhs AddH Lhs _ _ hfa0 hfa1 haddH hlhs =>
              rw [hfa0] at hctAddB hcidAdd
              rw [hfa1]
              obtain ⟨usAdd, hAddHEq, _, _⟩ := haddH.const_inv hctAddB
              rw [hcidAdd, hst.envSim.pinnedRoles cidNatAdd .natAdd rfl] at hAddHEq
              subst hAddHEq
              have hvisSucc := (hst.capsSound.natLit hcap).2
              have hlimSucc := (declLimit_succ_le_of_visible hvisSucc).2
              have hlimAdd := (declLimit_succ_le_of_visible hvisAdd).2
              have hmaxLimLe : (u32Max (st.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32))
                  (st.arena.env.consts.declLimitAt cidNatAdd + (1 : UInt32))).toNat ≤ st.taskLimit.toNat := by
                unfold u32Max; split <;> assumption
              have hnr := noteReadLim_spec hst hmaxLimLe
              generalize hst1Eq : st.noteReadLim (u32Max (st.arena.env.consts.declLimitAt cidNatSucc + (1 : UInt32))
                  (st.arena.env.consts.declLimitAt cidNatAdd + (1 : UInt32))) = st1
              rw [hst1Eq] at hnr
              obtain ⟨ha1s, hwm1, _, hep1, htl1, htc1, hmrLe1, hread1, hst1⟩ := hnr
              have haddRead : (st.arena.env.consts.declLimitAt cidNatAdd + (1 : UInt32)).toNat ≤ st1.maxReadLim.toNat :=
                Nat.le_trans (u32Max_le_right _ _) hread1
              cases hraw : wmRawNatLit? st1.arena rhs with
              | none => dsimp only; exact hnoop
              | some n =>
                cases n with
                | zero =>
                  dsimp only
                  refine ⟨by rw [ha1s]; exact ArenaExt.refl _, hst1, hwm1, hep1, htl1, htc1, hmrLe1, fun _ => ?_⟩
                  refine ⟨Lhs, ha1s ▸ hlhs, fun _ hO => hO.1.2, fun lim caps d hlim hcomp hcs => ?_⟩
                  apply KhmRedLE.of_red
                  have hns := (hcs.natLit (capsCompatible_hasNat hcomp hcap)).1
                  have hty := haddTyOk lim (Nat.le_trans haddRead hlim)
                  have hrawZ : rawNatLit? (zeta Rhs) = some 0 :=
                    wmRawNatLit?_sound (ha1s ▸ hst.envSim) (ha1s ▸ hrhs) hraw
                  exact .natAddZero hns hty .refl hrawZ
                | succ k =>
                  dsimp only
                  cases hrt : isNatTag (st1.arena.exprTag rhs) with
                  | false => rw [if_bool_false rfl]; exact hnoop
                  | true =>
                    rw [if_bool_true rfl]
                    have hRhsVal : Rhs = .lit (.natVal (k + 1)) := by
                      have hnv := (ha1s ▸ hrhs).nat_inv hrt
                      unfold wmRawNatLit? at hraw; dsimp only at hraw
                      rw [hrt, if_bool_true rfl] at hraw
                      injection hraw with hkEq
                      rw [hnv, hkEq]
                    have hmcS := mkConst0_spec st1.arena cidNatSucc st1.curEpoch hst1.arenaInv
                    rcases hrmS : st1.arena.mkConst0 cidNatSucc st1.curEpoch with ⟨a1, sHead⟩
                    rw [hrmS] at hmcS; dsimp only at hmcS ⊢
                    obtain ⟨hext1, hi1, hok1⟩ := hmcS
                    cases hs1 : isSentinel32 sHead with
                    | true =>
                      rw [if_bool_true rfl]
                      exact ⟨by rw [← ha1s]; exact hext1, hst1.withArena hext1 hi1, hwm1, hep1, htl1, htc1, hmrLe1,
                             fun h => Bool.noConfusion (hs1.symm.trans h)⟩
                    | false =>
                      rw [if_bool_false rfl]
                      cases hk0 : k with
                      | zero =>
                        have hbeq0 : Nat.beq 0 0 = true := rfl
                        rw [hbeq0, if_bool_true rfl]
                        have hma := mkApp_spec a1 sHead lhs st1.curEpoch hi1 (hok1 hs1) ((ha1s ▸ hlhs).mono hext1)
                        rcases hra : a1.mkApp sHead lhs st1.curEpoch with ⟨a2, res⟩
                        rw [hra] at hma; dsimp only at hma ⊢
                        obtain ⟨hext2, hi2, hok2⟩ := hma
                        refine ⟨by rw [← ha1s]; exact hext1.trans hext2, hst1.withArena (hext1.trans hext2) hi2,
                                hwm1, hep1, htl1, htc1, hmrLe1, fun hns => ?_⟩
                        refine ⟨.app (.const (st1.arena.env.keyOfCid cidNatSucc) []) Lhs,
                                hok2 hns, fun _ hO => ⟨trivial, hO.1.2⟩, fun lim caps d hlim hcomp hcs => ?_⟩
                        apply KhmRedLE.of_red
                        have hns' := (hcs.natLit (capsCompatible_hasNat hcomp hcap)).1
                        have hty := haddTyOk lim (Nat.le_trans haddRead hlim)
                        rw [hRhsVal, hk0, ha1s, hst.envSim.pinnedRoles cidNatSucc .natSucc rfl]
                        exact .natAddSucc (k := 0) hns' hty
                      | succ k' =>
                        have hbeqS : Nat.beq (k' + 1) 0 = false := rfl
                        rw [hbeqS, if_bool_false rfl]
                        have hmcA := mkConst0_spec a1 cidNatAdd st1.curEpoch hi1
                        rcases hrmA : a1.mkConst0 cidNatAdd st1.curEpoch with ⟨a2, addHead⟩
                        rw [hrmA] at hmcA; dsimp only at hmcA ⊢
                        obtain ⟨hext2, hi2, hok2⟩ := hmcA
                        cases hs2 : isSentinel32 addHead with
                        | true =>
                          rw [if_bool_true rfl]
                          exact ⟨by rw [← ha1s]; exact hext1.trans hext2, hst1.withArena (hext1.trans hext2) hi2,
                                 hwm1, hep1, htl1, htc1, hmrLe1, fun h => Bool.noConfusion (hs2.symm.trans h)⟩
                        | false =>
                          rw [if_bool_false rfl]
                          have hmaL := mkApp_spec a2 addHead lhs st1.curEpoch hi2 (hok2 hs2)
                            ((ha1s ▸ hlhs).mono (hext1.trans hext2))
                          rcases hraL : a2.mkApp addHead lhs st1.curEpoch with ⟨a3, addLhs⟩
                          rw [hraL] at hmaL; dsimp only at hmaL ⊢
                          obtain ⟨hext3, hi3, hok3⟩ := hmaL
                          cases hs3 : isSentinel32 addLhs with
                          | true =>
                            rw [if_bool_true rfl]
                            exact ⟨by rw [← ha1s]; exact (hext1.trans hext2).trans hext3,
                                   hst1.withArena ((hext1.trans hext2).trans hext3) hi3,
                                   hwm1, hep1, htl1, htc1, hmrLe1, fun h => Bool.noConfusion (hs3.symm.trans h)⟩
                          | false =>
                            rw [if_bool_false rfl]
                            have hmlK := mkNatLit_spec a3 (k' + 1) st1.curEpoch hi3
                            rcases hrlK : a3.mkNatLit (k' + 1) st1.curEpoch with ⟨a4, litK⟩
                            rw [hrlK] at hmlK; dsimp only at hmlK ⊢
                            obtain ⟨hext4, hi4, hok4⟩ := hmlK
                            cases hs4 : isSentinel32 litK with
                            | true =>
                              rw [if_bool_true rfl]
                              exact ⟨by rw [← ha1s]; exact ((hext1.trans hext2).trans hext3).trans hext4,
                                     hst1.withArena (((hext1.trans hext2).trans hext3).trans hext4) hi4,
                                     hwm1, hep1, htl1, htc1, hmrLe1, fun h => Bool.noConfusion (hs4.symm.trans h)⟩
                            | false =>
                              rw [if_bool_false rfl]
                              have hmaIn := mkApp_spec a4 addLhs litK st1.curEpoch hi4 ((hok3 hs3).mono hext4) (hok4 hs4)
                              rcases hraIn : a4.mkApp addLhs litK st1.curEpoch with ⟨a5, inner⟩
                              rw [hraIn] at hmaIn; dsimp only at hmaIn ⊢
                              obtain ⟨hext5, hi5, hok5⟩ := hmaIn
                              cases hs5 : isSentinel32 inner with
                              | true =>
                                rw [if_bool_true rfl]
                                exact ⟨by rw [← ha1s]; exact (((hext1.trans hext2).trans hext3).trans hext4).trans hext5,
                                       hst1.withArena ((((hext1.trans hext2).trans hext3).trans hext4).trans hext5) hi5,
                                       hwm1, hep1, htl1, htc1, hmrLe1, fun h => Bool.noConfusion (hs5.symm.trans h)⟩
                              | false =>
                                rw [if_bool_false rfl]
                                have hext15 : ArenaExt a1 a5 := ((hext2.trans hext3).trans hext4).trans hext5
                                have hmaOut := mkApp_spec a5 sHead inner st1.curEpoch hi5 ((hok1 hs1).mono hext15) (hok5 hs5)
                                rcases hraOut : a5.mkApp sHead inner st1.curEpoch with ⟨a6, res⟩
                                rw [hraOut] at hmaOut; dsimp only at hmaOut ⊢
                                obtain ⟨hext6, hi6, hok6⟩ := hmaOut
                                refine ⟨by rw [← ha1s]; exact (hext1.trans hext15).trans hext6,
                                        hst1.withArena ((hext1.trans hext15).trans hext6) hi6,
                                        hwm1, hep1, htl1, htc1, hmrLe1, fun hns => ?_⟩
                                refine ⟨.app (.const (st1.arena.env.keyOfCid cidNatSucc) [])
                                          (.app (.app (.const (st1.arena.env.keyOfCid cidNatAdd) []) Lhs) (.lit (.natVal (k' + 1)))),
                                        by rw [hext1.env_eq_get] at hok6; exact hok6 hns,
                                        fun _ hO => ⟨trivial, ⟨⟨trivial, hO.1.2⟩, trivial⟩⟩,
                                        fun lim caps d hlim hcomp hcs => ?_⟩
                                apply KhmRedLE.of_red
                                have hns' := (hcs.natLit (capsCompatible_hasNat hcomp hcap)).1
                                have hty := haddTyOk lim (Nat.le_trans haddRead hlim)
                                rw [hRhsVal, hk0, ha1s,
                                    hst.envSim.pinnedRoles cidNatSucc .natSucc rfl,
                                    hst.envSim.pinnedRoles cidNatAdd .natAdd rfl]
                                exact .natAddSucc (k := k' + 1) hns' hty
            | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
            | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
            | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
            | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
              rw [htFnApp] at ht; exact absurd ht (by decide)
        | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
        | const _ ht _ _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
        | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
        | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
          rw [htAppEq] at ht; exact absurd ht (by decide)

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
  unfold wmNatOpEval
  dsimp only [WmState.withMkNatLit, WmState.withMkConst0]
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
    (hcHeadD : ExprDenotes st.arena cHead (.const (st.arena.env.keyOfCid ctorCid) us))
    (husLen : us.length = numLvls.toNat)
    (husD : ∀ (i : Nat) (hi : i < us.length), LvlDenotes st.arena (st.arena.exprConstLvlAt cHead i) us[i])
    (harEq : cArity = numParams + numFields)
    (hcArgsD : ArgStackDenotes st.arena st1.wm st.wm.argSp st1.wm.argSp Sub.getAppArgs) :
    WmProjPost envAt st structCid fieldIdx outerArgBase outerProjBase Sub
      (wmProjAfterNote fLvl fInst st1 cs pt ti fieldIdx ctorCid numParams numLvls
        ctorArgBase cHead cArity outerArgBase outerProjBase) := by
  rcases st1 with ⟨ar0, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩
  dsimp only at ha1 hep1 htl1 htc1 hmrLe1 haLe1 haC1 haKeep1 hpSt1 hpFd1 hpMk1 hpSp1 hpC1 hcAr hcArgsD hSRead hCRead
  have hst1' : WmFullStateInv envAt ⟨ar0, wm0, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩ := hst1
  have hpush := pushConstLvlsLoop_spec ar0 cHead numLvls.toNat numLvls.toNat 0 wm0
    (Nat.zero_add _) hst1'.wmWF
  rw [wmProjAfterNote]
  rcases hrp : pushConstLvlsLoop ar0 cHead numLvls.toNat numLvls.toNat 0 wm0 with ⟨wm2, okLvls⟩
  rw [hrp] at hpush; dsimp only at hpush
  obtain ⟨hwm2, haS2, haSp2, haC2, _, _, _, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, hlC2, _, _, hokL⟩ := hpush
  have hwm3WF : (wm2.setLvlSp wm0.lvlSp).WellFormed :=
    WmArea.setLvlSp_wf hwm2 (by rw [hlC2]; exact hst1'.wmWF.2.2.2.2.2.2.2.2.1)
  have hwmR3WF : ((wm2.setLvlSp wm0.lvlSp).setArgSp ctorArgBase).WellFormed :=
    WmArea.setArgSp_wf hwm3WF (by dsimp only [WmArea.setLvlSp]; rw [hcAB, haC2, haC1]; exact hst.wmWF.1)
  refine ite_not_elim (P := WmProjPost envAt st structCid fieldIdx outerArgBase outerProjBase Sub)
    (fun _ => ?_) (fun hokLT => ?_)
  · exact ⟨ha1 ▸ ArenaExt.refl _, hst1'.withWm hwmR3WF, hep1, htl1, htc1, hmrLe1,
           by change st.wm.argSp.toNat ≤ ctorArgBase.toNat; rw [hcAB]; exact Nat.le_refl _,
           haC2.trans haC1,
           fun idx hidx => by unfold WmArea.argAt; dsimp only [WmArea.setArgSp, WmArea.setLvlSp]; rw [haS2]; exact haKeep1 idx hidx,
           hpSt2.trans hpSt1, hpFd2.trans hpFd1, hpMk2.trans hpMk1, hpSp2.trans hpSp1, hpC2.trans hpC1, hcAB⟩
  · obtain ⟨hlSp2, hget2⟩ := hokL hokLT
    have hspLt : wm2.lvlSp.toNat < 2 ^ 32 := UInt32.toNat_lt wm2.lvlSp
    have ha1Env : ar0.env = st.arena.env := congrArg ConIxArena.env ha1
    have hslice : WmLvlSliceDenotes ar0 wm2 wm0.lvlSp numLvls us := by
      refine ⟨husLen, by omega, fun k hk => ?_⟩
      rw [hget2 k (by omega), Nat.zero_add, ha1]
      exact husD k hk
    have hflLt' : fieldIdx.toNat < ((st.arena.env.projTbls.numFields.getD (st.arena.env.consts.aux1At structCid).toNat 0) ||| 0).toNat := by
      rw [← hti, ← hpt, ← hnf]; exact hflLt
    have htblLt' : (st.arena.env.consts.aux1At structCid).toNat < st.arena.env.projTbls.structCid.size := by
      rw [← hti]; exact htblLt
    let Pfire : ConIxArena × Bool → Prop := fun p =>
      ArenaExt ar0 p.1 ∧ ArenaInv p.1 ∧
      (p.2 = true → ∀ (lim : UInt32), mrl0.toNat ≤ lim.toNat →
        ∀ entry : ProjEntry .anon,
          (envAt lim).findProj? (st.arena.env.keyOfCid structCid) fieldIdx.toNat = some entry →
          FireSem entry us)
    have hfireSpec :
        Pfire (if !ar0.lvlIsAlwaysZero ((pt.structSort.getD ti 0) ||| 0) then (ar0, true)
          else
            let gIdx := ((pt.guardStart.getD ti 0) ||| 0).toNat + fieldIdx.toNat
            let guardLvl := (pt.guards.getD gIdx 0) ||| 0
            let (aG, instG) := lvlInstFromBufGo wm2 wm0.lvlSp numLvls ep0 fLvl ar0 guardLvl
            if isSentinel32 instG then (aG, false)
            else (aG, aG.lvlIsAlwaysZero instG)) := by
      refine ite_not_elim (fun hazS => ?_) (fun hazS => ?_)
      · refine ⟨ArenaExt.refl _, hst1'.arenaInv, fun _ lim hlim2 entry hent Hzero => ?_⟩
        have hvisSL := isVisibleAt_of_declLimit_succ_le hvis (Nat.le_trans hSRead hlim2)
        obtain ⟨entry', _, hent', _, _, _, _, _, hguard, _⟩ :=
          hst.envSim.projTable hvisSL htblNe htblLt' hflLt'
        rw [hent] at hent'; cases hent'
        obtain ⟨_, _, hguardZ⟩ := hguard ar0 ha1Env hst1'.arenaInv
        have hazT := (hguardZ Hzero).1
        rw [← hti, ← hpt] at hazT
        rw [hazT] at hazS; exact Bool.noConfusion hazS
      · obtain ⟨entry0, _, hent0, _, _, _, _, _, hguard0, _⟩ :=
          hst.envSim.projTable hvis htblNe htblLt' hflLt'
        obtain ⟨gL0, hgD0, _⟩ := hguard0 ar0 ha1Env hst1'.arenaInv
        rw [← hti, ← hpt] at hgD0
        have hexG := lvlInstFromBufGo_ext wm2 wm0.lvlSp numLvls ep0 fLvl
          ar0 ((pt.guards.getD (((pt.guardStart.getD ti 0) ||| 0).toNat + fieldIdx.toNat) 0) ||| 0)
          hst1'.arenaInv.lvlInv hslice hgD0
        have hspG := lvlInstFromBufGo_sound wm2 wm0.lvlSp numLvls ep0 fLvl
          ar0 ((pt.guards.getD (((pt.guardStart.getD ti 0) ||| 0).toNat + fieldIdx.toNat) 0) ||| 0)
          hst1'.arenaInv.lvlInv hslice hgD0
        rcases hrg : lvlInstFromBufGo wm2 wm0.lvlSp numLvls ep0 fLvl ar0
            ((pt.guards.getD (((pt.guardStart.getD ti 0) ||| 0).toNat + fieldIdx.toNat) 0) ||| 0) with ⟨aG, instG⟩
        rw [hrg] at hexG hspG; dsimp only at hexG hspG
        have hgoalEq :
            (let gIdx := ((pt.guardStart.getD ti 0) ||| 0).toNat + fieldIdx.toNat
             let guardLvl := (pt.guards.getD gIdx 0) ||| 0
             let (aG, instG) := lvlInstFromBufGo wm2 wm0.lvlSp numLvls ep0 fLvl ar0 guardLvl
             if isSentinel32 instG then (aG, false) else (aG, aG.lvlIsAlwaysZero instG)) =
            (if isSentinel32 instG then (aG, false) else (aG, aG.lvlIsAlwaysZero instG)) := by
          dsimp only; rw [hrg]
        rw [hgoalEq]
        obtain ⟨hextG, hexprG, hlvlG⟩ := hexG
        have hiG := arenaInv_of_same_exprCount hst1'.arenaInv hextG hlvlG
          (by rw [hexprG]; exact hst1'.arenaInv.sizesOk) (by rw [hexprG])
        refine ite_elim (fun _ => ⟨hextG, hiG, fun h => Bool.noConfusion h⟩) (fun hsG => ?_)
        obtain ⟨_, _, _, Linst, hLinstD, hLinstEq⟩ := hspG hsG
        refine ⟨hextG, hiG, fun hazG lim hlim2 entry hent Hzero φ => ?_⟩
        have hvisSL := isVisibleAt_of_declLimit_succ_le hvis (Nat.le_trans hSRead hlim2)
        obtain ⟨entry', _, hent', _, _, _, _, _, hguard, _⟩ :=
          hst.envSim.projTable hvisSL htblNe htblLt' hflLt'
        rw [hent] at hent'; cases hent'
        obtain ⟨gL, hgD, hguardZ⟩ := hguard ar0 ha1Env hst1'.arenaInv
        rw [← hti, ← hpt] at hgD
        obtain rfl := hgD0.det hgD
        have h0 := (hlvlG.flagsSound hLinstD).1 hazG φ
        have h1 := hLinstEq φ
        have husLen' : us.length = ((st.arena.env.projTbls.numLvls.getD (st.arena.env.consts.aux1At structCid).toNat 0) ||| 0).toNat := by
          rw [← hti, ← hpt, ← hnl]; exact husLen
        have h2 := (hguardZ Hzero).2 us husLen' φ
        omega
    suffices hRest : ∀ (fireRes : ConIxArena × Bool), Pfire fireRes →
        WmProjPost envAt st structCid fieldIdx outerArgBase outerProjBase Sub
          (let (a1, fireOk) := fireRes
           if !fireOk then
             (⟨a1, (wm2.setLvlSp wm0.lvlSp).setArgSp ctorArgBase, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .done nullHandle)
           else
             let fieldPos := numParams + fieldIdx
             let fieldVal := wm2.argAt (wm2.argSp - (1 : UInt32) - fieldPos)
             let rawCtorTy := cs.typeIdAt ctorCid
             if telescopeSlotsAllNever a1 cArity.toNat rawCtorTy then
               (⟨a1, (wm2.setLvlSp wm0.lvlSp).setArgSp ctorArgBase, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩, .done fieldVal)
             else
               let st2a : WmState := ⟨a1, wm2.setLvlSp wm0.lvlSp, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩
               let (st2, ctorTyInst) := wmInstLevelsCached st2a cHead rawCtorTy numLvls.toNat fInst
               if isSentinel32 ctorTyInst then
                 ({ st2 with wm := st2.wm.setArgSp ctorArgBase }, .fallback)
               else if telescopeSlotsAllNever st2.arena cArity.toNat ctorTyInst then
                 ({ st2 with wm := st2.wm.setArgSp ctorArgBase }, .done fieldVal)
               else
                 (st2, .needProjCert ctorTyInst ctorArgBase cArity fieldVal outerArgBase outerProjBase)) by
      exact hRest _ hfireSpec
    rintro ⟨a1, fireOk⟩ hfireSpec
    dsimp only [Pfire] at hfireSpec
    obtain ⟨hext1, hi1, hfireOk⟩ := hfireSpec
    dsimp only
    refine ite_not_elim (P := WmProjPost envAt st structCid fieldIdx outerArgBase outerProjBase Sub)
      (fun _ => ?_) (fun hfireT => ?_)
    · exact ⟨ha1 ▸ hext1, hst1'.withArenaWm hext1 hi1 hwmR3WF, hep1, htl1, htc1, hmrLe1,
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
      have hNPF32' : numParams.toNat + numFields.toNat < 2 ^ 32 := by
        rw [hnp, hnf, hpt, hti]; exact hNPF32
      have hArityNat : cArity.toNat = numParams.toNat + numFields.toNat := by
        rw [harEq, UInt32.toNat_add, Nat.mod_eq_of_lt hNPF32']
      have hcArgsLen : Sub.getAppArgs.length = numParams.toNat + numFields.toNat := by
        have h1 := hcArgsD.2.2.1
        have h2 : cArity.toNat = wm0.argSp.toNat - st.wm.argSp.toNat := by rw [hcAr]; exact u32_sub_toNat haLe1
        omega
      have hfPosNat : (numParams + fieldIdx).toNat = numParams.toNat + fieldIdx.toNat := by
        rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
      have hfLtArgs : numParams.toNat + fieldIdx.toNat < Sub.getAppArgs.length := by omega
      have hfPosU32 : numParams + fieldIdx = UInt32.ofNat (numParams.toNat + fieldIdx.toNat) :=
        u32_eq_of_toNat_eq (by rw [hfPosNat, u32_ofNat_toNat (by omega)])
      have hwm2Args : ArgStackDenotes a1 wm2 st.wm.argSp wm2.argSp Sub.getAppArgs := by
        have h1 : ArgStackDenotes a1 wm0 st.wm.argSp wm0.argSp Sub.getAppArgs := hcArgsD.mono (ha1 ▸ hext1)
        rw [haSp2]
        exact h1.agree (by rw [haSp2]; exact Nat.le_refl _) (fun idx _ => by unfold WmArea.argAt; rw [haS2])
      have hFValD1 : ExprDenotes a1 (wm2.argAt (wm2.argSp - (1 : UInt32) - (numParams + fieldIdx)))
          Sub.getAppArgs[numParams.toNat + fieldIdx.toNat] := by
        rw [hfPosU32]; exact hwm2Args.2.2.2 (numParams.toNat + fieldIdx.toNat) hfLtArgs
      refine ite_elim (P := WmProjPost envAt st structCid fieldIdx outerArgBase outerProjBase Sub)
        (fun hrawNev => ?_) (fun _ => ?_)
      · refine ⟨ha1 ▸ hext1, hst1'.withArenaWm hext1 hi1 hwmR3WF, hep1, htl1, htc1, hmrLe1,
                by change st.wm.argSp.toNat ≤ ctorArgBase.toNat; rw [hcAB]; exact Nat.le_refl _,
                haC2.trans haC1,
                fun idx hidx => by unfold WmArea.argAt; dsimp only [WmArea.setArgSp, WmArea.setLvlSp]; rw [haS2]; exact haKeep1 idx hidx,
                hpSt2.trans hpSt1, hpFd2.trans hpFd1, hpMk2.trans hpMk1, hpSp2.trans hpSp1, hpC2.trans hpC1,
                hcAB, fun _ => ?_⟩
        refine ⟨Sub.getAppArgs[numParams.toNat + fieldIdx.toNat], hFValD1, fun S hSubO => ?_, fun lim d hlim2 => ?_⟩
        · have hSubEq : Sub = Expr.mkAppN (.const (st.arena.env.keyOfCid ctorCid) us) Sub.getAppArgs := by
            rw [← hHeadEq]; exact (mkAppN_getAppFn_getAppArgs Sub).symm
          rw [hSubEq, fVarsOrdered_mkAppN_iff_mr] at hSubO
          exact hSubO.2 _ (List.getElem_mem hfLtArgs)
        · have hvisSL := isVisibleAt_of_declLimit_succ_le hvis (Nat.le_trans hSRead hlim2)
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
          have hCerts' : KhmCerts (envAt lim) d true
              (cvC.type.instantiateLevelParams cvC.levelParams us) (zeta Sub).getAppArgs := by
            rw [← hCtorInst' us husLen]
            exact telescopeSlotsAllNever_inst_sound a1 cArity.toNat (cs.typeIdAt ctorCid)
              (List.range us.length) us (zeta Sub).getAppArgs
              (by rw [hZArgs, List.length_map, hcArgsLen, hArityNat]) hCtorD1 hCtorNL hrawNev
          have hR := KhmRed.proj hent hZHead (hEnF ▸ hflLt) hZLen husLenE hFire
            (hEctor.symm ▸ hCfind) hCerts'
          have hGetD : (zeta Sub).getAppArgs.getD (entry.numParams + fieldIdx.toNat) (.bvar 0) =
              zeta Sub.getAppArgs[numParams.toNat + fieldIdx.toNat] := by
            rw [hZArgs, hEnP, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map]; exact hfLtArgs),
                Option.getD_some, List.getElem_map]
          rw [hGetD] at hR
          exact KhmRedLE.of_red hR
      · have hst2a : WmFullStateInv envAt
            ⟨a1, wm2.setLvlSp wm0.lvlSp, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩ :=
          hst1'.withArenaWm hext1 hi1 hwm3WF
        have hcHeadD1 : ExprDenotes
            (⟨a1, wm2.setLvlSp wm0.lvlSp, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩ : WmState).arena
            cHead (.const (st.arena.env.keyOfCid ctorCid) us) :=
          hcHeadD.mono (ha1 ▸ hext1)
        have hinstC := wmInstLevelsCached_sound (envAt := envAt) (instFuel := fInst)
          hst2a hcHeadD1 husLen hCtorD1 hCtorNL
        rcases hric : wmInstLevelsCached
            ⟨a1, wm2.setLvlSp wm0.lvlSp, rwc0, dc0, ic0, ll0, ep0, tl0, tc0, mrl0⟩
            cHead (cs.typeIdAt ctorCid) numLvls.toNat fInst with ⟨st2, ctorTyInst⟩
        rw [hric] at hinstC; dsimp only at hinstC ⊢
        obtain ⟨hext2, hst2, hep2, htl2, htc2, hmr2, haS2', haSp2', haC2',
                hpSt2', hpFd2', hpMk2', hpSp2', hpC2', _, _, hokC⟩ := hinstC
        have hext12 : ArenaExt ar0 st2.arena := hext1.trans hext2
        have hext02 : ArenaExt st.arena st2.arena := ha1 ▸ hext12
        have hwmR2WF : (st2.wm.setArgSp ctorArgBase).WellFormed :=
          WmArea.setArgSp_wf hst2.wmWF (by rw [hcAB, haC2']; change st.wm.argSp.toNat ≤ wm2.argCap.toNat; rw [haC2, haC1]; exact hst.wmWF.1)
        have haKeep2' : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st2.wm.argAt idx = st.wm.argAt idx := by
          intro idx hidx; unfold WmArea.argAt; rw [haS2']; change wm2.argStack.getD _ _ ||| _ = _; rw [haS2]; exact haKeep1 idx hidx
        refine ite_elim (P := WmProjPost envAt st structCid fieldIdx outerArgBase outerProjBase Sub)
          (fun _ => ?_) (fun hsC => ?_)
        · exact ⟨hext02, hst2.withWm hwmR2WF, hep2.trans hep1, htl2.trans htl1, htc2.trans htc1, hmr2 ▸ hmrLe1,
                 by change st.wm.argSp.toNat ≤ ctorArgBase.toNat; rw [hcAB]; exact Nat.le_refl _,
                 haC2'.trans (haC2.trans haC1), haKeep2',
                 hpSt2'.trans (hpSt2.trans hpSt1), hpFd2'.trans (hpFd2.trans hpFd1),
                 hpMk2'.trans (hpMk2.trans hpMk1), hpSp2'.trans (hpSp2.trans hpSp1),
                 hpC2'.trans (hpC2.trans hpC1), hcAB⟩
        · obtain ⟨CtorTyInst, hCtorInstD, hCtorLE⟩ := hokC hsC
          let fieldVal := wm2.argAt (wm2.argSp - (1 : UInt32) - (numParams + fieldIdx))
          have hFValD : ExprDenotes st2.arena fieldVal Sub.getAppArgs[numParams.toNat + fieldIdx.toNat] :=
            hFValD1.mono hext2
          have hprojRule : ∀ (lim : UInt32) (d : Nat), st2.maxReadLim.toNat ≤ lim.toNat →
              KhmCerts (envAt lim) d true (zeta CtorTyInst) (Sub.getAppArgs.map zeta) →
              KhmRedLE (envAt lim) d (.proj (st.arena.env.keyOfCid structCid) fieldIdx.toNat Sub)
                Sub.getAppArgs[numParams.toNat + fieldIdx.toNat] := by
            intro lim d hlim2 hCerts
            have hlim1 : mrl0.toNat ≤ lim.toNat := hmr2 ▸ hlim2
            have hvisSL := isVisibleAt_of_declLimit_succ_le hvis (Nat.le_trans hSRead hlim1)
            have hvisCL := isVisibleAt_of_declLimit_succ_le hvisC (Nat.le_trans hCRead hlim1)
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
            have hFire : FireSem entry us := hfireOk hfireT lim hlim1 entry hent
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
          refine ite_elim (P := WmProjPost envAt st structCid fieldIdx outerArgBase outerProjBase Sub)
            (fun hnev => ?_) (fun _ => ?_)
          · refine ⟨hext02, hst2.withWm hwmR2WF, hep2.trans hep1, htl2.trans htl1, htc2.trans htc1, hmr2 ▸ hmrLe1,
                    by change st.wm.argSp.toNat ≤ ctorArgBase.toNat; rw [hcAB]; exact Nat.le_refl _,
                    haC2'.trans (haC2.trans haC1), haKeep2',
                    hpSt2'.trans (hpSt2.trans hpSt1), hpFd2'.trans (hpFd2.trans hpFd1),
                    hpMk2'.trans (hpMk2.trans hpMk1), hpSp2'.trans (hpSp2.trans hpSp1),
                    hpC2'.trans (hpC2.trans hpC1), hcAB, fun _ => ?_⟩
            refine ⟨Sub.getAppArgs[numParams.toNat + fieldIdx.toNat], hFValD, fun S hSubO => ?_, fun lim d hlim2 => ?_⟩
            · have hSubEq : Sub = Expr.mkAppN (.const (st.arena.env.keyOfCid ctorCid) us) Sub.getAppArgs := by
                rw [← hHeadEq]; exact (mkAppN_getAppFn_getAppArgs Sub).symm
              rw [hSubEq, fVarsOrdered_mkAppN_iff_mr] at hSubO
              exact hSubO.2 _ (List.getElem_mem hfLtArgs)
            · exact hprojRule lim d hlim2
                (telescopeSlotsAllNever_sound st2.arena cArity.toNat ctorTyInst Sub.getAppArgs
                  (by rw [hcArgsLen, hArityNat]) hCtorInstD hnev)
          · have hwm3Args : ArgStackDenotes st2.arena st2.wm st.wm.argSp st2.wm.argSp Sub.getAppArgs := by
              have h0 := (hwm2Args.mono hext2).agree (wm' := st2.wm)
                (by rw [haSp2']; exact Nat.le_refl _)
                (fun idx _ => by unfold WmArea.argAt; rw [haS2']; rfl)
              exact haSp2' ▸ h0
            have hsp3Eq : st2.wm.argSp.toNat = st.wm.argSp.toNat + cArity.toNat := by
              rw [haSp2']; change wm2.argSp.toNat = _; rw [haSp2, hcAr, u32_sub_toNat haLe1]; omega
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
            refine ⟨hext02, hst2, hep2.trans hep1, htl2.trans htl1, htc2.trans htc1, hmr2 ▸ hmrLe1,
                    by rw [haSp2']; change st.wm.argSp.toNat ≤ wm2.argSp.toNat; rw [haSp2]; exact haLe1,
                    haC2'.trans (haC2.trans haC1), haKeep2',
                    hpSt2'.trans (hpSt2.trans hpSt1), hpFd2'.trans (hpFd2.trans hpFd1),
                    hpMk2'.trans (hpMk2.trans hpMk1), hpSp2'.trans (hpSp2.trans hpSp1),
                    hpC2'.trans (hpC2.trans hpC1), hcAB, rfl, rfl, hsp3Eq,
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
  dsimp (config := { zeta := true, iota := false }) only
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
        hvis htblNe htblLt hflLt hvisC hSRead hCRead hHeadEq (hHeadEq ▸ hcHeadD) (husLen.trans hlvEq) husD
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

theorem hi16_lt (w : UInt32) : (hi16 w).toNat < 2 ^ 16 := by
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

theorem u32_or_msb_and_low31 (x : UInt32) (b : Bool) (hx : x.toNat < 2 ^ 31) :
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

private theorem piResidual_levelEquiv :
    ∀ {T₁ T₂ : Expr .anon} {as bs : List (Expr .anon)} {r₁ : Expr .anon},
      LevelEquivExpr T₁ T₂ → LevelEquivExpr.LevelEquivExprList as bs →
      piResidual T₁ as = some r₁ →
      ∃ r₂, piResidual T₂ bs = some r₂ ∧ LevelEquivExpr r₁ r₂
  | _, _, _, _, _, hT, .nil, hr => by
    simp only [piResidual, Option.some.injEq] at hr; subst hr; exact ⟨_, rfl, hT⟩
  | _, _, _, _, _, .forallE _ hb, .cons ha hr, hres => by
    simp only [piResidual] at hres ⊢
    exact piResidual_levelEquiv (LevelEquivExpr.instantiate1 hb ha 0) hr hres
  | _, _, _, _, _, .bvar, .cons _ _, hres | _, _, _, _, _, .fvar _, .cons _ _, hres
  | _, _, _, _, _, .sort _, .cons _ _, hres | _, _, _, _, _, .const _, .cons _ _, hres
  | _, _, _, _, _, .app _ _, .cons _ _, hres | _, _, _, _, _, .lam _ _, .cons _ _, hres
  | _, _, _, _, _, .lit, .cons _ _, hres | _, _, _, _, _, .proj _, .cons _ _, hres =>
    by simp [piResidual] at hres

private theorem levelEquivList_length_mr {us₁ us₂ : List Level} (h : LevelEquivList us₁ us₂) :
    us₁.length = us₂.length := by
  have h0 := h (fun _ => 0)
  induction us₁ generalizing us₂ with
  | nil => cases us₂ with | nil => rfl | cons _ _ => exact False.elim h0
  | cons _ _ ih =>
    cases us₂ with
    | nil => exact False.elim h0
    | cons _ _ => simp [ih (fun φ => (h φ).2) h0.2]

/-- Postcondition of `wmIota` (`Red.iota`, covering fast `.done rhsApp`, stuck `.done nullHandle`,
certified `.needIotaCert`, and `.fallback`). -/
@[expose] def WmIotaPostD (envAt : UInt32 → Env .anon) (dOk : Nat → Prop) (st : WmState)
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
          dOk d →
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
      ∀ (lim caps : UInt32) (d : Nat),
        dOk d →
        st'.maxReadLim.toNat ≤ lim.toNat →
        capsCompatible st.taskCaps caps = true →
        CapsSound st.arena.env envAt lim caps →
        KhmCerts (envAt lim) d true (zeta CtorTy) (majArgs.map zeta) →
        (needParamsEq = true →
          KhmDefEqList (envAt lim) d
            ((recArgs.take ctorParams.toNat).map zeta)
            ((majArgs.take ctorParams.toNat).map zeta)) →
        (needIdxEq = true →
          ∃ Residual,
            piResidual (zeta CtorTy) (majArgs.map zeta) = some Residual ∧
            KhmDefEqList (envAt lim) d
              (Residual.getAppArgs.drop ctorParams.toNat)
              (((recArgs.take majorIdx.toNat).drop rulePrefix.toNat).map zeta)) →
        KhmCerts (envAt lim) d true (zeta RecTy)
          ((recArgs.take majorIdx.toNat ++ [MajPrep]).map zeta) →
        KhmRedLE (envAt lim) d
          (Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) us) recArgs)
          (Expr.mkAppN RhsApp (recArgs.drop (majorIdx.toNat + 1)))
  | .needIotaMajorWhnf recHead majorRaw recCid' majorIdx rulePrefix needArgs numLvls recTop oAB oPB =>
    recCid' = recCid ∧
    oAB = outerArgBase ∧ oPB = outerProjBase ∧
    st'.wm.argSp = st.wm.argSp ∧
    (∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st'.wm.argAt idx = st.wm.argAt idx) ∧
    recTop = st'.wm.argSp - (1 : UInt32) ∧
    majorIdx = hi16 (st.arena.env.consts.aux0At recCid) ∧
    rulePrefix = lo16 (st.arena.env.consts.aux0At recCid) ∧
    needArgs = majorIdx + (1 : UInt32) ∧
    numLvls = cmetaNumLvls (st.arena.env.consts.meta0At recCid) ∧
    st.arena.env.consts.isVisibleAt recCid st.taskLimit = true ∧
    cmetaKind (st.arena.env.consts.meta0At recCid) = ckindRec ∧
    (st.arena.env.consts.declLimitAt recCid + (1 : UInt32)).toNat ≤ st'.maxReadLim.toNat ∧
    ExprDenotes st'.arena recHead (.const (st.arena.env.keyOfCid recCid) us) ∧
    us.length = numLvls.toNat ∧
    ∃ hle : majorIdx.toNat + 1 ≤ recArgs.length,
      ExprDenotes st'.arena majorRaw (recArgs[majorIdx.toNat]'(by omega))
  | .fallback => st'.wm.argSp = st.wm.argSp
  | _ => False

abbrev WmIotaPost (envAt : UInt32 → Env .anon) :=
  WmIotaPostD envAt (fun _ => True)

private theorem peelNeverLamsLoop_spec {envAt : UInt32 → Env .anon} (a : ConIxArena) :
    ∀ (rem : Nat) (cur : ExprId) {Cur : Expr .anon},
      ExprDenotes a cur Cur →
      let (inner, ok) := peelNeverLamsLoop a rem cur
      ok = true →
      ∃ Inner : Expr .anon,
        ExprDenotes a inner Inner ∧
        (∀ S : Nat → Prop, FVarsOrdered S Cur → FVarsOrdered S Inner) ∧
        ∀ (prevVs args : List (Expr .anon)),
          args.length = rem →
          (∀ v ∈ prevVs, v.bvarBound = 0) →
          (∀ v ∈ args, v.bvarBound = 0) →
          ∀ (lim : UInt32) (d : Nat),
            KhmRed (envAt lim) d
              (zeta (Expr.mkAppN (Cur.instantiateList prevVs 0) args))
              (zeta (Inner.instantiateList (args.reverse ++ prevVs) 0))
  | 0, cur, Cur, hcur => by
    unfold peelNeverLamsLoop; dsimp only
    intro _
    refine ⟨Cur, hcur, fun _ h => h, fun prevVs args hlen _ _ _ _ => ?_⟩
    cases args with
    | nil => simp [Expr.mkAppN]; exact .refl
    | cons _ _ => simp at hlen
  | rem + 1, cur, Cur, hcur => by
    unfold peelNeverLamsLoop
    cases hcond : (a.exprTag cur == etagLam && a.exprPwCode cur == pwCodeNever) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact False.elim
    | true =>
      simp only [↓reduceIte]
      have ⟨htLam, hpwNev⟩ := (Bool.and_eq_true _ _).mp hcond
      have htEq := (beqU32_eq_true _ _).mp htLam
      have hpwEq := (beqU32_eq_true _ _).mp hpwNev
      cases hcur with
      | @lam _ dom body Dom Body _ _ _ ha1 _ hbody =>
        rw [ha1]
        have hih := peelNeverLamsLoop_spec (envAt := envAt) a rem body hbody
        rcases hr : peelNeverLamsLoop a rem body with ⟨inner, ok⟩
        rw [hr] at hih; dsimp only at hih ⊢
        intro hok
        obtain ⟨Inner, hInD, hfvIn, hRedIn⟩ := hih hok
        refine ⟨Inner, hInD, fun S hLamO => hfvIn S hLamO.2, fun prevVs args hlen hprevCl hargsCl lim d => ?_⟩
        cases args with
        | nil => simp at hlen
        | cons Arg rest =>
          have hArgCl : Arg.bvarBound = 0 := hargsCl Arg (List.Mem.head _)
          have hrestCl : ∀ v ∈ rest, v.bvarBound = 0 := fun v hv => hargsCl v (List.Mem.tail _ hv)
          have hpwN : decodePwCode8 (a.exprPwCode cur) = .never := by rw [hpwEq]; rfl
          have hStep1 : KhmRed (envAt lim) d
              (zeta (.app ((Expr.lam Dom Body { pw := decodePwCode8 (a.exprPwCode cur) }).instantiateList prevVs 0) Arg))
              (zeta (Body.instantiateList (Arg :: prevVs) 0)) := by
            rw [← instantiateList_cons_closed Body Arg prevVs 0 hArgCl hprevCl,
                zeta_instantiate1 hArgCl _ 0]
            simp only [Expr.instantiateList, zeta, hpwN]
            exact .betaGate rfl
          have hRed1 : KhmRed (envAt lim) d
              (zeta (Expr.mkAppN ((Expr.lam Dom Body { pw := decodePwCode8 (a.exprPwCode cur) }).instantiateList prevVs 0) (Arg :: rest)))
              (zeta (Expr.mkAppN (Body.instantiateList (Arg :: prevVs) 0) rest)) := by
            rw [Expr.mkAppN, zeta_mkAppN, zeta_mkAppN]
            exact khmRed_mkAppN_fn hStep1 (rest.map zeta)
          have hRed2 := hRedIn (Arg :: prevVs) rest (by simp at hlen; omega)
            (fun v hv => by rcases List.mem_cons.mp hv with rfl | h; exact hArgCl; exact hprevCl v h)
            hrestCl lim d
          have hrev : (Arg :: rest).reverse ++ prevVs = rest.reverse ++ (Arg :: prevVs) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [hrev]
          exact .trans hRed1 hRed2
      | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
      | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _
      | natImm _ ht _ _ | natBig _ ht _ _ | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
        rw [htEq] at ht; exact absurd ht (by decide)

private theorem pushClosedStackSliceLoop_spec (a : ConIxArena) (hi : ArenaInv a)
    (topIdx envBase : UInt32) :
    ∀ (rem k : Nat) (wm : WmArea) (slice prevVs : List (Expr .anon)),
      wm.WellFormed →
      (hlen : slice.length = rem) →
      envBase.toNat + prevVs.length = wm.envSp.toNat →
      WmEnvSliceDenotes a wm envBase (UInt32.ofNat prevVs.length) prevVs →
      (∀ j (hj : j < rem), ExprDenotes a (wm.argAt (topIdx - UInt32.ofNat (k + j))) (slice[j]'(by omega))) →
      let (wm', ok) := pushClosedStackSliceLoop a topIdx rem k wm
      wm'.WellFormed ∧
      wm'.argStack = wm.argStack ∧ wm'.argSp = wm.argSp ∧ wm'.argCap = wm.argCap ∧
      wm'.projStruct = wm.projStruct ∧ wm'.projField = wm.projField ∧
      wm'.projArgMark = wm.projArgMark ∧ wm'.projSp = wm.projSp ∧ wm'.projCap = wm.projCap ∧
      wm'.envCap = wm.envCap ∧
      wm.envSp.toNat ≤ wm'.envSp.toNat ∧
      (∀ idx : UInt32, idx.toNat < wm.envSp.toNat → wm'.envAt idx = wm.envAt idx) ∧
      (ok = true →
        envBase.toNat + (slice.reverse ++ prevVs).length = wm'.envSp.toNat ∧
        WmEnvSliceDenotes a wm' envBase (UInt32.ofNat (slice.reverse ++ prevVs).length) (slice.reverse ++ prevVs))
  | 0, k, wm, slice, prevVs, hwm, hlen, hspEq, hslice, _ => by
    unfold pushClosedStackSliceLoop; dsimp only
    cases slice with
    | nil =>
      exact ⟨hwm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl,
             fun _ => ⟨by simpa using hspEq, by simpa using hslice⟩⟩
    | cons _ _ => simp at hlen
  | rem + 1, k, wm, slice, prevVs, hwm, hlen, hspEq, hslice, hargD => by
    unfold pushClosedStackSliceLoop; dsimp only
    cases slice with
    | nil => simp at hlen
    | cons Arg rest =>
      have hArgD : ExprDenotes a (wm.argAt (topIdx - UInt32.ofNat k)) Arg := by
        simpa [Nat.add_zero] using hargD 0 (Nat.zero_lt_succ rem)
      cases hclA : a.isClosedExact (wm.argAt (topIdx - UInt32.ofNat k)) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact ⟨hwm, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
               Nat.le_refl _, fun _ _ => trivial, fun h => Bool.noConfusion h⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hArgCl : Arg.bvarBound = 0 := bvarBound_zero_of_isClosedExact hi hArgD hclA
        have hpE := WmArea.pushEnv_spec hwm (wm.argAt (topIdx - UInt32.ofNat k))
        rcases hrp : wm.pushEnv (wm.argAt (topIdx - UInt32.ofNat k)) with ⟨wm1, ok1⟩
        rw [hrp] at hpE; dsimp only at hpE ⊢
        obtain ⟨hwm1, haS1, haSp1, haC1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, _, _, _, hfail1, hok1⟩ := hpE
        cases hok1b : ok1 with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          rw [hfail1 hok1b]
          exact ⟨hwm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl,
                 fun h => Bool.noConfusion h⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨heSp1, htop1, hkeep1⟩ := hok1 hok1b
          have hlt32 : wm1.envSp.toNat < 2 ^ 32 := UInt32.toNat_lt wm1.envSp
          have hspEq1 : envBase.toNat + (Arg :: prevVs).length = wm1.envSp.toNat := by simp; omega
          have hslice1 : WmEnvSliceDenotes a wm1 envBase (UInt32.ofNat (Arg :: prevVs).length) (Arg :: prevVs) := by
            have hn1 : (UInt32.ofNat (Arg :: prevVs).length).toNat = prevVs.length + 1 :=
              u32_ofNat_toNat (by simp; omega)
            have hn0 : (UInt32.ofNat prevVs.length).toNat = prevVs.length :=
              u32_ofNat_toNat (by omega)
            refine ⟨by rw [hn1]; rfl, by omega, fun j hj => ?_⟩
            cases j with
            | zero =>
              have hidx : envBase + UInt32.ofNat (Arg :: prevVs).length - (1 : UInt32) - UInt32.ofNat 0 = wm.envSp := by
                apply u32_eq_of_toNat_eq
                have hadd : (envBase + UInt32.ofNat (Arg :: prevVs).length).toNat = wm.envSp.toNat + 1 := by
                  rw [UInt32.toNat_add, hn1, Nat.mod_eq_of_lt (by omega)]; omega
                have hsub1 : (envBase + UInt32.ofNat (Arg :: prevVs).length - (1 : UInt32)).toNat = wm.envSp.toNat := by
                  rw [u32_sub_toNat (by rw [hadd]; show 1 ≤ _; omega), hadd]; rfl
                rw [u32_sub_toNat (by show (0 : UInt32).toNat ≤ _; exact Nat.zero_le _), hsub1]
                exact Nat.sub_zero _
              rw [hidx, htop1]; exact ⟨hArgD, hArgCl⟩
            | succ j' =>
              have hj' : j' < prevVs.length := by simp at hj; omega
              have hidx : envBase + UInt32.ofNat (Arg :: prevVs).length - (1 : UInt32) - UInt32.ofNat (j' + 1) =
                  envBase + UInt32.ofNat prevVs.length - (1 : UInt32) - UInt32.ofNat j' := by
                apply u32_eq_of_toNat_eq
                have hadd1 : (envBase + UInt32.ofNat (Arg :: prevVs).length).toNat = wm.envSp.toNat + 1 := by
                  rw [UInt32.toNat_add, hn1, Nat.mod_eq_of_lt (by omega)]; omega
                have hs1 : (envBase + UInt32.ofNat (Arg :: prevVs).length - (1 : UInt32)).toNat = wm.envSp.toNat := by
                  rw [u32_sub_toNat (by rw [hadd1]; show 1 ≤ _; omega), hadd1]; rfl
                have hadd0 : (envBase + UInt32.ofNat prevVs.length).toNat = wm.envSp.toNat := by
                  rw [UInt32.toNat_add, hn0, Nat.mod_eq_of_lt (by omega)]; exact hspEq
                have hs0 : (envBase + UInt32.ofNat prevVs.length - (1 : UInt32)).toNat = wm.envSp.toNat - 1 := by
                  rw [u32_sub_toNat (by rw [hadd0]; show 1 ≤ _; omega), hadd0]; rfl
                rw [u32_sub_toNat (by rw [hs1, u32_ofNat_toNat (by omega)]; omega), hs1, u32_ofNat_toNat (by omega),
                    u32_sub_toNat (by rw [hs0, u32_ofNat_toNat (by omega)]; omega), hs0, u32_ofNat_toNat (by omega)]
                omega
              have hltSp : (envBase + UInt32.ofNat prevVs.length - (1 : UInt32) - UInt32.ofNat j').toNat < wm.envSp.toNat := by
                have hadd0 : (envBase + UInt32.ofNat prevVs.length).toNat = wm.envSp.toNat := by
                  rw [UInt32.toNat_add, hn0, Nat.mod_eq_of_lt (by omega)]; exact hspEq
                have hs0 : (envBase + UInt32.ofNat prevVs.length - (1 : UInt32)).toNat = wm.envSp.toNat - 1 := by
                  rw [u32_sub_toNat (by rw [hadd0]; show 1 ≤ _; omega), hadd0]; rfl
                rw [u32_sub_toNat (by rw [hs0, u32_ofNat_toNat (by omega)]; omega), hs0, u32_ofNat_toNat (by omega)]
                omega
              rw [hidx, hkeep1 _ hltSp]
              exact hslice.2.2 j' hj'
          have hih := pushClosedStackSliceLoop_spec a hi topIdx envBase rem (k + 1) wm1 rest (Arg :: prevVs)
            hwm1 (by simp at hlen; omega) hspEq1 hslice1
            (fun j hj => by
              have h0 := hargD (j + 1) (by omega)
              have hadd : k + (j + 1) = (k + 1) + j := by omega
              rw [hadd] at h0
              unfold WmArea.argAt; rw [haS1]; exact h0)
          rcases hrec : pushClosedStackSliceLoop a topIdx rem (k + 1) wm1 with ⟨wm', ok'⟩
          rw [hrec] at hih; dsimp only at hih ⊢
          obtain ⟨hwm', haS', haSp', haC', hpSt', hpFd', hpMk', hpSp', hpC', heC', hleSp', hkeep', hok'⟩ := hih
          have hrev : (Arg :: rest).reverse ++ prevVs = rest.reverse ++ (Arg :: prevVs) := by
            simp [List.reverse_cons, List.append_assoc]
          refine ⟨hwm', haS'.trans haS1, haSp'.trans haSp1, haC'.trans haC1,
                  hpSt'.trans hpSt1, hpFd'.trans hpFd1, hpMk'.trans hpMk1,
                  hpSp'.trans hpSp1, hpC'.trans hpC1, heC'.trans heC1, by omega,
                  fun idx hidx => (hkeep' idx (by omega)).trans (hkeep1 idx hidx),
                  fun h => by rw [hrev]; exact hok' h⟩

private theorem wmIotaAfterCtor_sound {envAt : UInt32 → Env .anon} {dOk : Nat → Prop} {st st3 : WmState}
    {fInst : Nat} {cs : ConstSoA}
    {recHead cHead majPrep recCid ctorCid majorIdx rulePrefix needArgs numLvls ctorNumLvls
     recTop majArgBase majArity ctorParams nfields rFlags rhsRaw outerArgBase outerProjBase : UInt32}
    {lvlOff ri : Nat}
    {usR usC : List Level} {recArgs : List (Expr .anon)} {MajPrep : Expr .anon}
    (hcs : cs = st.arena.env.consts)
    (hfInst : fInst < 2 ^ 32 := by decide)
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
      dOk d →
      st3.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible st.taskCaps caps = true →
      CapsSound st.arena.env envAt lim caps →
      KhmRedLE (envAt lim) d recArgs[majorIdx.toNat] MajPrep) :
    WmIotaPostD envAt dOk st recCid usR recArgs outerArgBase outerProjBase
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
  have hdc34 := wmIotaCheckLvls_caches cHead recHead ctorNumLvls.toNat lvlOff ctorNumLvls.toNat 0 st3
  unfold wmIotaAfterCtor
  dsimp (config := { zeta := true, iota := false }) only
  rcases hcl : wmIotaCheckLvls cHead recHead ctorNumLvls.toNat lvlOff ctorNumLvls.toNat 0 st3 with ⟨st4, lvlsOk⟩
  rw [hcl] at hclSpec hdc34; dsimp only at hclSpec hdc34
  obtain ⟨hext34, hexpr34, hwm34, hep34, htl34, htc34, hmr34, hlvl4, hlvlsOk⟩ := hclSpec
  have hst4 : WmFullStateInv envAt st4 :=
    hst3.ofLvlState hext34 hexpr34 hwm34 hdc34 hep34 htl34 htc34 hmr34 hlvl4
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
    have hRhsD4 : ExprDenotes st4.arena rhsRaw RhsRaw := by
      rw [hrhsRaw]; exact hRhsDen st4.arena hext04.env_eq_get hst4.arenaInv
    have hrecHeadD4 : ExprDenotes st4.arena recHead (.const (st.arena.env.keyOfCid recCid) usR) :=
      hrecHeadD.mono hext34
    have hinstR := wmInstLevelsCached_sound (envAt := envAt) (instFuel := fInst)
      hst4 hrecHeadD4 husRLen hRhsD4 hRhsNL
    rcases hrr : wmInstLevelsCached st4 recHead rhsRaw numLvls.toNat fInst with ⟨st5, rhsInst⟩
    rw [hrr] at hinstR; dsimp only at hinstR
    obtain ⟨hext45, hst5, hep45, htl45, htc45, hmr45, haS45, haSp45, haC45,
            hpSt45, hpFd45, hpMk45, hpSp45, hpC45, _, _, hokRhs⟩ := hinstR
    have hext05 : ArenaExt st.arena st5.arena := hext04.trans hext45
    have hep5 : st5.curEpoch = st.curEpoch := hep45.trans hep4
    have htl5 : st5.taskLimit = st.taskLimit := htl45.trans htl4
    have htc5 : st5.taskCaps = st.taskCaps := htc45.trans htc4
    have hmrLe5 : st.maxReadLim.toNat ≤ st5.maxReadLim.toNat := hmr45 ▸ hmrLe4
    have haC5 : st5.wm.argCap = st.wm.argCap := haC45.trans haC4
    have hpC5 : st5.wm.projCap = st.wm.projCap := hpC45.trans hpC4
    have hpSp5 : st5.wm.projSp = st.wm.projSp := hpSp45.trans hpSp4
    have haSp5 : st5.wm.argSp = st3.wm.argSp := haSp45.trans haSp4
    have haKeep5 : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st5.wm.argAt idx = st.wm.argAt idx := by
      intro idx hidx; unfold WmArea.argAt; rw [haS45]; exact haKeep4 idx hidx
    have hpKeep5 : ∀ idx : Nat, idx < st.wm.projSp.toNat →
        st5.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
        st5.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
        st5.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
      intro idx hidx; rw [hpSt45, hpFd45, hpMk45]; exact hpKeep4 idx hidx
    have hwmR5WF : (st5.wm.setArgSp majArgBase).WellFormed :=
      WmArea.setArgSp_wf hst5.wmWF (by rw [hmajAB, haC5]; exact hst.wmWF.1)
    refine ite_elim (fun _ => ?_) (fun hsR => ?_)
    · exact ⟨hext05, hst5.withWm hwmR5WF, hep5, htl5, htc5, hmrLe5, haC5, hpC5,
             fun idx hidx => haKeep5 idx (by omega), hpKeep5, hpSp5, hmajAB⟩
    · obtain ⟨RhsInst, hRhsInstD, hRhsInstLE⟩ := hokRhs hsR
      have hRecD5 : ExprDenotes st5.arena (cs.typeIdAt recCid) RecTyRaw := by
        rw [hcs]; exact hRecDen st5.arena hext05.env_eq_get hst5.arenaInv
      have hCtorD5 : ExprDenotes st5.arena (cs.typeIdAt ctorCid) CtorTyRaw := by
        rw [hcs, hctorCid]; exact hCtorDen st5.arena hext05.env_eq_get hst5.arenaInv
      refine ite_elim (fun hrawAll => ?_) (fun _ => ?_)
      · have ⟨h123, hCtorAllN⟩ := (Bool.and_eq_true _ _).mp hrawAll
        have ⟨h12, hRecAllN⟩ := (Bool.and_eq_true _ _).mp h123
        have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
        have hnpF : ((rFlags &&& rflagParamsBlind) == (0 : UInt32) && ctorParams != (0 : UInt32)) = false := by
          cases hb : ((rFlags &&& rflagParamsBlind) == (0 : UInt32) && ctorParams != (0 : UInt32)) with
          | false => rfl | true => rw [hb] at h1; exact Bool.noConfusion h1
        have hniF : (majorIdx != rulePrefix) = false := by
          cases hb : (majorIdx != rulePrefix) with
          | false => rfl | true => rw [hb] at h2; exact Bool.noConfusion h2
        have hmIrP : majorIdx = rulePrefix := by
          cases hb : (majorIdx == rulePrefix) with
          | true => exact (beqU32_eq_true _ _).mp hb
          | false =>
            have : (majorIdx != rulePrefix) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
            rw [this] at hniF; exact Bool.noConfusion hniF
        have hst5ArgAt : ∀ idx : UInt32, st5.wm.argAt idx = st3.wm.argAt idx := by
          intro idx; unfold WmArea.argAt; rw [haS45, hwm34]
        have hrecArgs5 : ArgStackDenotes st5.arena st5.wm outerArgBase st.wm.argSp recArgs :=
          (hrecArgsD.mono (hext34.trans hext45)).agree (by rw [haSp5]; exact haLe3)
            (fun idx _ => hst5ArgAt idx)
        have hmajArgs5 : ArgStackDenotes st5.arena st5.wm st.wm.argSp st5.wm.argSp MajPrep.getAppArgs := by
          have h0 := (hmajArgsD.mono (hext34.trans hext45)).agree (by rw [haSp5]; exact Nat.le_refl _)
            (fun idx _ => hst5ArgAt idx)
          rwa [← haSp5] at h0
        have hmajTopEq : ∀ j < nfields.toNat,
            (st5.wm.argSp - (1 : UInt32) - ctorParams) - UInt32.ofNat j =
            st5.wm.argSp - (1 : UInt32) - UInt32.ofNat (ctorParams.toNat + j) := by
          intro j hj
          apply u32_eq_of_toNat_eq
          have hlt32 := UInt32.toNat_lt st5.wm.argSp
          have hge : ctorParams.toNat + nfields.toNat ≤ st5.wm.argSp.toNat := by
            have := hmajArgs5.1; have := hmajArgs5.2.2.1; omega
          have h1n : (1 : UInt32).toNat = 1 := rfl
          have hs1 : (st5.wm.argSp - (1 : UInt32)).toNat = st5.wm.argSp.toNat - 1 := u32_sub_toNat (by omega)
          have hs2 : (st5.wm.argSp - (1 : UInt32) - ctorParams).toNat = st5.wm.argSp.toNat - 1 - ctorParams.toNat := by
            rw [u32_sub_toNat (by omega), hs1]
          rw [u32_sub_toNat (by rw [hs2, u32_ofNat_toNat (by omega)]; omega),
              hs2, u32_ofNat_toNat (by omega),
              u32_sub_toNat (by rw [hs1, u32_ofNat_toNat (by omega)]; omega),
              hs1, u32_ofNat_toNat (by omega)]
          omega
        let argList := recArgs.take rulePrefix.toNat ++ MajPrep.getAppArgs.drop ctorParams.toNat
        let RhsApp := Expr.mkAppN RhsInst argList
        have hfvRhsApp : ∀ S : Nat → Prop,
            FVarsOrdered S (Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) usR) recArgs) →
            FVarsOrdered S RhsInst ∧ (∀ a ∈ argList, FVarsOrdered S a) ∧
            FVarsOrdered S (Expr.mkAppN RhsApp (recArgs.drop (majorIdx.toNat + 1))) := by
          intro S hAppO
          rw [fVarsOrdered_mkAppN_iff_mr] at hAppO
          have hRecArgsO : ∀ a ∈ recArgs, FVarsOrdered S a := hAppO.2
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
          have hArgListO : ∀ a ∈ argList, FVarsOrdered S a := by
            intro a ha
            rcases List.mem_append.mp ha with h1 | h2
            · exact hRecArgsO a (List.mem_of_mem_take h1)
            · exact hMajArgsO a (List.mem_of_mem_drop h2)
          refine ⟨hRhsInstO, hArgListO, ?_⟩
          dsimp only [RhsApp]
          rw [fVarsOrdered_mkAppN_iff_mr, fVarsOrdered_mkAppN_iff_mr]
          exact ⟨⟨hRhsInstO, hArgListO⟩, fun a ha => hRecArgsO a (List.mem_of_mem_drop ha)⟩
        have hIotaRedAll : ∀ (lim caps : UInt32) (d : Nat),
            dOk d →
            st5.maxReadLim.toNat ≤ lim.toNat →
            capsCompatible st.taskCaps caps = true →
            CapsSound st.arena.env envAt lim caps →
            KhmRedLE (envAt lim) d
              (Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) usR) (recArgs.take (majorIdx.toNat + 1)))
              RhsApp := by
          intro lim caps d hdOk hlim2 hcomp hcsLim
          have hlim3 : st3.maxReadLim.toNat ≤ lim.toNat := hmr34 ▸ hmr45 ▸ hlim2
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
          obtain ⟨Maj', hMajRed', hMajLE⟩ := hMajRed lim caps d hdOk hlim3 hcomp hcsLim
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
              · exfalso
                have hpb0 : (rFlags &&& rflagParamsBlind) = (0 : UInt32) := by
                  by_cases h0 : (rFlags &&& rflagParamsBlind) = (0 : UInt32)
                  · exact h0
                  · have hpb := hrlPB (by rw [← hrFlags]; exact h0)
                    unfold RecRule.compareParams at hcp; rw [hrlFire, hpb] at hcp
                    exact Bool.noConfusion hcp
                have htrue : ((rFlags &&& rflagParamsBlind) == (0 : UInt32) && ctorParams != (0 : UInt32)) = true :=
                  (Bool.and_eq_true _ _).mpr ⟨(beqU32_eq_true _ _).mpr hpb0, (bneU32_eq_true _ _).mpr hcp0⟩
                rw [htrue] at hnpF; exact Bool.noConfusion hnpF
            have hCertR' : KhmCerts (envAt lim) d true
                (cv.type.instantiateLevelParams cv.levelParams usR)
                ((zeta eHead).getAppArgs.take majorIdx.toNat ++ [Maj']) := by
              rw [← hRecInst' usR hcvLen']
              exact telescopeSlotsAllNever_inst_sound st5.arena needArgs.toNat (cs.typeIdAt recCid)
                (List.range usR.length) usR
                ((zeta eHead).getAppArgs.take majorIdx.toNat ++ [Maj'])
                (by rw [List.length_append, List.length_take, List.length_singleton, heArgsLen,
                        Nat.min_eq_left (by omega), hneedNat])
                hRecD5 hRecNL hRecAllN
            have husj'Len : usj'.length = cvj.levelParams.length :=
              (levelEquivList_length_mr husjLE).trans hcvjLen'
            have hCertC' : KhmCerts (envAt lim) d true
                (cvj.type.instantiateLevelParams cvj.levelParams usj') Maj'.getAppArgs := by
              rw [← hCtorInst' usj' husj'Len]
              exact telescopeSlotsAllNever_inst_sound st5.arena majArity.toNat (cs.typeIdAt ctorCid)
                (List.range usj'.length) usj'
                Maj'.getAppArgs (by rw [hMaj'ArgsLen, hrlP', hrlF', hmajArNat]) hCtorD5 hCtorNL hCtorAllN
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
              dsimp only [RhsApp, argList]
              rw [zeta_mkAppN RhsInst, List.map_append, heArgs, ← List.map_take,
                  List.take_take, Nat.min_eq_left (by omega), hrlP']
              have hRhsHeadLE : LevelEquivExpr (rl.rhs.instantiateLevelParams cv.levelParams usR) (zeta RhsInst) := by
                rw [zeta_of_noLetE (levelEquivExpr_noLetE_right hRhsInstLE), ← hRhsInst' usR hcvLen']
                exact hRhsInstLE
              exact LevelEquivExpr.mkAppN hRhsHeadLE
                (LevelEquivExpr.levelEquivExprList_append
                  (levelEquivExprList_refl_zeta (recArgs.take rulePrefix.toNat))
                  (by rw [List.map_drop]; exact levelEquivExprList_drop ctorParams.toNat hArgsLE))
            exact ⟨_, hIota, hRhsLE⟩
        have hsplit5 := argStack_split_top hrecArgs5 hneedLe
        have hneedU32 : UInt32.ofNat (majorIdx.toNat + 1) = needArgs :=
          u32_eq_of_toNat_eq (by rw [hneedNat, u32_ofNat_toNat (by have := hi16_lt (cs.aux0At recCid); rw [hmI]; omega)])
        have hrecABEq : st.wm.argSp - UInt32.ofNat (majorIdx.toNat + 1) = majArgBase - needArgs := by
          rw [hmajAB, hneedU32]
        have hrecABNat : (majArgBase - needArgs).toNat = st.wm.argSp.toNat - (majorIdx.toNat + 1) := by
          rw [← hrecABEq]; exact hsplit5.2.1
        have hoABleRec : outerArgBase.toNat ≤ (majArgBase - needArgs).toNat := by
          rw [← hrecABEq]; exact hsplit5.1
        have hFullEq : Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) usR) recArgs =
            Expr.mkAppN (Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) usR) (recArgs.take (majorIdx.toNat + 1)))
              (recArgs.drop (majorIdx.toNat + 1)) := by
          rw [← mkAppN_append, List.take_append_drop]
        -- Helper for the non-fused `applyStackSliceLoop` rebuild given any `wmX` agreeing with `st5.wm` on args/projs!
        have hRebuild : ∀ (wmX : WmArea),
            wmX.WellFormed →
            wmX.argStack = st5.wm.argStack → wmX.argSp = st5.wm.argSp → wmX.argCap = st5.wm.argCap →
            wmX.projStruct = st5.wm.projStruct → wmX.projField = st5.wm.projField →
            wmX.projArgMark = st5.wm.projArgMark → wmX.projSp = st5.wm.projSp → wmX.projCap = st5.wm.projCap →
            WmIotaPostD envAt dOk st recCid usR recArgs outerArgBase outerProjBase
              (let (a4, rhsWithPrefix) := applyStackSliceLoop wmX recTop st5.curEpoch rulePrefix.toNat 0 st5.arena rhsInst
               if isSentinel32 rhsWithPrefix then ({ st5 with arena := a4, wm := wmX.setArgSp majArgBase }, .fallback)
               else
                 let (a5, rhsApp) := applyStackSliceLoop wmX (wmX.argSp - (1 : UInt32) - ctorParams) st5.curEpoch nfields.toNat 0 a4 rhsWithPrefix
                 if isSentinel32 rhsApp then ({ st5 with arena := a5, wm := wmX.setArgSp majArgBase }, .fallback)
                 else ({ st5 with arena := a5, wm := wmX.setArgSp (majArgBase - needArgs) }, .done rhsApp)) := by
          intro wmX hwmX haSX haSpX haCX hpStX hpFdX hpMkX hpSpX hpCX
          have haKeepX : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → wmX.argAt idx = st.wm.argAt idx := by
            intro idx hidx; unfold WmArea.argAt; rw [haSX]; exact haKeep5 idx hidx
          have hpKeepX : ∀ idx : Nat, idx < st.wm.projSp.toNat →
              wmX.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
              wmX.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
              wmX.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
            intro idx hidx; rw [hpStX, hpFdX, hpMkX]; exact hpKeep5 idx hidx
          have hwmRXWF : (wmX.setArgSp majArgBase).WellFormed :=
            WmArea.setArgSp_wf hwmX (by rw [hmajAB, haCX, haC5]; exact hst.wmWF.1)
          have hrecArgsX : ArgStackDenotes st5.arena wmX outerArgBase st.wm.argSp recArgs :=
            hrecArgs5.agree (by rw [haSpX, haSp5]; exact haLe3) (fun idx _ => by unfold WmArea.argAt; rw [haSX])
          have hmajArgsX : ArgStackDenotes st5.arena wmX st.wm.argSp wmX.argSp MajPrep.getAppArgs := by
            have h0 := hmajArgs5.agree (by rw [haSpX]; exact Nat.le_refl _) (fun idx _ => by unfold WmArea.argAt; rw [haSX])
            rwa [← haSpX] at h0
          have hprefSpec := applyStackSliceLoop_spec wmX recTop st5.curEpoch
            (slice := recArgs.take rulePrefix.toNat) rulePrefix.toNat 0 st5.arena rhsInst
            (by rw [Nat.zero_add, List.length_take, Nat.min_eq_left (by omega)])
            hst5.arenaInv hRhsInstD
            (fun j hj => by
              rw [List.length_take, Nat.min_eq_left (by omega)] at hj
              rw [List.getElem_take, hrecTop]
              exact hrecArgsX.2.2.2 j (by omega))
          rcases hap1 : applyStackSliceLoop wmX recTop st5.curEpoch rulePrefix.toNat 0 st5.arena rhsInst with ⟨a4, rhsWithPrefix⟩
          rw [hap1] at hprefSpec; dsimp only at hprefSpec ⊢
          obtain ⟨hext54, hi4, hokPref⟩ := hprefSpec
          have hext04' : ArenaExt st.arena a4 := hext05.trans hext54
          refine ite_elim (fun _ => ?_) (fun hsPref => ?_)
          · exact ⟨hext04', hst5.withArenaWm hext54 hi4 hwmRXWF, hep5, htl5, htc5, hmrLe5,
                   haCX.trans haC5, hpCX.trans hpC5, fun idx hidx => haKeepX idx (by omega),
                   hpKeepX, hpSpX.trans hpSp5, hmajAB⟩
          · have hPrefD := hokPref hsPref
            rw [List.drop_zero] at hPrefD
            have hfldsSpec := applyStackSliceLoop_spec wmX (wmX.argSp - (1 : UInt32) - ctorParams) st5.curEpoch
              (slice := MajPrep.getAppArgs.drop ctorParams.toNat) nfields.toNat 0 a4 rhsWithPrefix
              (by rw [Nat.zero_add, List.length_drop]; omega)
              hi4 hPrefD
              (fun j hj => by
                rw [List.length_drop] at hj
                rw [haSpX, hmajTopEq j (by omega), List.getElem_drop]
                have h0 := (hmajArgs5.2.2.2 (ctorParams.toNat + j) (by omega)).mono hext54
                unfold WmArea.argAt at h0 ⊢; rwa [haSX])
            rcases hap2 : applyStackSliceLoop wmX (wmX.argSp - (1 : UInt32) - ctorParams) st5.curEpoch
                nfields.toNat 0 a4 rhsWithPrefix with ⟨a5, rhsApp⟩
            rw [hap2] at hfldsSpec; dsimp only at hfldsSpec ⊢
            obtain ⟨hext45', hi5, hokApp⟩ := hfldsSpec
            have hext55 : ArenaExt st5.arena a5 := hext54.trans hext45'
            have hext05' : ArenaExt st.arena a5 := hext05.trans hext55
            refine ite_elim (fun _ => ?_) (fun hsApp => ?_)
            · exact ⟨hext05', hst5.withArenaWm hext55 hi5 hwmRXWF, hep5, htl5, htc5, hmrLe5,
                     haCX.trans haC5, hpCX.trans hpC5, fun idx hidx => haKeepX idx (by omega),
                     hpKeepX, hpSpX.trans hpSp5, hmajAB⟩
            · have hAppD := hokApp hsApp
              rw [List.drop_zero, ← mkAppN_append] at hAppD
              have hRemArgsX : ArgStackDenotes a5 (wmX.setArgSp (majArgBase - needArgs)) outerArgBase (majArgBase - needArgs)
                  (recArgs.drop (majorIdx.toNat + 1)) := by
                have h0 := (hsplit5.2.2.2.mono hext55).agree (wm' := wmX.setArgSp (majArgBase - needArgs))
                  (by rw [← hrecABEq]; exact Nat.le_refl _)
                  (fun idx _ => by unfold WmArea.argAt; dsimp only [WmArea.setArgSp]; rw [haSX])
                rwa [hrecABEq] at h0
              have hwmDoneWF : (wmX.setArgSp (majArgBase - needArgs)).WellFormed :=
                WmArea.setArgSp_wf hwmX (by rw [haCX, haC5]; have := hst.wmWF.1; omega)
              refine ⟨hext05', hst5.withArenaWm hext55 hi5 hwmDoneWF, hep5, htl5, htc5, hmrLe5,
                      haCX.trans haC5, hpCX.trans hpC5, fun idx hidx => haKeepX idx (by omega),
                      hpKeepX, hpSpX.trans hpSp5, ?_⟩
              dsimp only; rw [prop_ite_false hAppD.ne_null]
              refine ⟨majorIdx.toNat + 1, RhsApp, hneedLe, hrecABNat, hoABleRec,
                      fun idx hidx => haKeepX idx (by change idx.toNat < (majArgBase - needArgs).toNat at hidx; omega),
                      hAppD, hRemArgsX, fun S hAppO => (hfvRhsApp S hAppO).2.2,
                      fun lim caps d hdOk hlim2 hcomp hcsLim => ?_⟩
              rw [hFullEq]
              exact (hIotaRedAll lim caps d hdOk hlim2 hcomp hcsLim).mkAppN_fn (recArgs.drop (majorIdx.toNat + 1))
        -- Now handle the fused ι→β fast path vs the non-fused `hRebuild` fallback!
        dsimp only
        have hpeel := peelNeverLamsLoop_spec (envAt := envAt) st5.arena (rulePrefix + nfields).toNat rhsInst hRhsInstD
        rcases hpl : peelNeverLamsLoop st5.arena (rulePrefix + nfields).toNat rhsInst with ⟨innerBody, canFuse⟩
        rw [hpl] at hpeel; dsimp only at hpeel ⊢
        refine ite_elim (fun hfuse => ?_) (fun _ => hRebuild st5.wm hst5.wmWF rfl rfl rfl rfl rfl rfl rfl rfl)
        · have ⟨hcanT, htotNe0⟩ := (Bool.and_eq_true _ _).mp hfuse
          obtain ⟨InnerBody, hInD, hfvIn, hRedIn⟩ := hpeel hcanT
          have hslice0 : WmEnvSliceDenotes st5.arena st5.wm st5.wm.envSp (UInt32.ofNat ([] : List (Expr .anon)).length) [] :=
            ⟨rfl, by simp, fun _ hk => absurd hk (by simp)⟩
          have hp1 := pushClosedStackSliceLoop_spec st5.arena hst5.arenaInv recTop st5.wm.envSp
            rulePrefix.toNat 0 st5.wm (recArgs.take rulePrefix.toNat) []
            hst5.wmWF (by rw [List.length_take, Nat.min_eq_left (by omega)]) (by simp) hslice0
            (fun j hj => by rw [Nat.zero_add, List.getElem_take, hrecTop]; exact hrecArgs5.2.2.2 j (by omega))
          rcases hrp1 : pushClosedStackSliceLoop st5.arena recTop rulePrefix.toNat 0 st5.wm with ⟨wmP1, ok1⟩
          rw [hrp1] at hp1; dsimp only at hp1 ⊢
          obtain ⟨hwmP1, haSP1, haSpP1, haCP1, hpStP1, hpFdP1, hpMkP1, hpSpP1, hpCP1, heCP1, _, _, hokP1⟩ := hp1
          have hp2 :
              let (wmP2, ok2) :=
                if ok1 = true then
                  pushClosedStackSliceLoop st5.arena (st5.wm.argSp - (1 : UInt32) - ctorParams) nfields.toNat 0 wmP1
                else (wmP1, false)
              wmP2.WellFormed ∧
              wmP2.argStack = st5.wm.argStack ∧ wmP2.argSp = st5.wm.argSp ∧ wmP2.argCap = st5.wm.argCap ∧
              wmP2.projStruct = st5.wm.projStruct ∧ wmP2.projField = st5.wm.projField ∧
              wmP2.projArgMark = st5.wm.projArgMark ∧ wmP2.projSp = st5.wm.projSp ∧ wmP2.projCap = st5.wm.projCap ∧
              wmP2.envCap = st5.wm.envCap ∧
              (ok2 = true →
                st5.wm.envSp.toNat + argList.reverse.length = wmP2.envSp.toNat ∧
                WmEnvSliceDenotes st5.arena wmP2 st5.wm.envSp (UInt32.ofNat argList.reverse.length) argList.reverse) := by
            cases hok1b : ok1 with
            | true =>
              simp only [↓reduceIte]
              obtain ⟨hsp1, hslice1⟩ := hokP1 hok1b
              rw [List.append_nil] at hsp1 hslice1
              have h2 := pushClosedStackSliceLoop_spec st5.arena hst5.arenaInv
                (st5.wm.argSp - (1 : UInt32) - ctorParams) st5.wm.envSp
                nfields.toNat 0 wmP1 (MajPrep.getAppArgs.drop ctorParams.toNat) (recArgs.take rulePrefix.toNat).reverse
                hwmP1 (by rw [List.length_drop]; omega) hsp1 hslice1
                (fun j hj => by
                  rw [Nat.zero_add, hmajTopEq j hj, List.getElem_drop]
                  have h0 := hmajArgs5.2.2.2 (ctorParams.toNat + j) (by omega)
                  unfold WmArea.argAt at h0 ⊢; rwa [haSP1])
              rcases hrp2 : pushClosedStackSliceLoop st5.arena (st5.wm.argSp - (1 : UInt32) - ctorParams) nfields.toNat 0 wmP1 with ⟨wmP2, ok2⟩
              rw [hrp2] at h2; dsimp only at h2 ⊢
              obtain ⟨hwmP2, haSP2, haSpP2, haCP2, hpStP2, hpFdP2, hpMkP2, hpSpP2, hpCP2, heCP2, _, _, hokP2⟩ := h2
              have hrevEq : (MajPrep.getAppArgs.drop ctorParams.toNat).reverse ++ (recArgs.take rulePrefix.toNat).reverse = argList.reverse := by
                dsimp only [argList]; rw [List.reverse_append]
              exact ⟨hwmP2, haSP2.trans haSP1, haSpP2.trans haSpP1, haCP2.trans haCP1,
                     hpStP2.trans hpStP1, hpFdP2.trans hpFdP1, hpMkP2.trans hpMkP1,
                     hpSpP2.trans hpSpP1, hpCP2.trans hpCP1, heCP2.trans heCP1,
                     fun h => by rw [← hrevEq]; exact hokP2 h⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨hwmP1, haSP1, haSpP1, haCP1, hpStP1, hpFdP1, hpMkP1, hpSpP1, hpCP1, heCP1,
                     False.elim⟩
          rcases hrp2 : (if ok1 = true then pushClosedStackSliceLoop st5.arena (st5.wm.argSp - (1 : UInt32) - ctorParams) nfields.toNat 0 wmP1 else (wmP1, false)) with ⟨wmP2, ok2⟩
          rw [hrp2] at hp2; dsimp only at hp2 ⊢
          obtain ⟨hwmP2, haSP2, haSpP2, haCP2, hpStP2, hpFdP2, hpMkP2, hpSpP2, hpCP2, heCP2, hokP2⟩ := hp2
          have hwm3WF : (wmP2.setEnvSp st5.wm.envSp).WellFormed :=
            WmArea.setEnvSp_wf hwmP2 (by rw [heCP2]; exact hst5.wmWF.2.2.1)
          refine ite_elim (fun hok2T => ?_)
            (fun _ => hRebuild (wmP2.setEnvSp st5.wm.envSp) hwm3WF haSP2 haSpP2 haCP2 hpStP2 hpFdP2 hpMkP2 hpSpP2 hpCP2)
          · obtain ⟨hsp2, hslice2⟩ := hokP2 hok2T
            have hlt32 : wmP2.envSp.toNat < 2 ^ 32 := UInt32.toNat_lt wmP2.envSp
            have hargListLen : argList.length = rulePrefix.toNat + nfields.toNat := by
              dsimp only [argList]; rw [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]; omega
            have htotAdd : (rulePrefix + nfields).toNat = rulePrefix.toNat + nfields.toNat := by
              rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by rw [List.length_reverse, hargListLen] at hsp2; omega)]
            have htotEq : UInt32.ofNat argList.reverse.length = rulePrefix + nfields :=
              u32_eq_of_toNat_eq (by rw [u32_ofNat_toNat (by omega), List.length_reverse, hargListLen, htotAdd])
            rw [htotEq] at hslice2
            have hargsCl : ∀ v ∈ argList, v.bvarBound = 0 := fun v hv => by
              have hv' : v ∈ argList.reverse := List.mem_reverse.mpr hv
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv'
              exact (hslice2.2.2 k hk).2
            have hwmDoneWF : ((wmP2.setEnvSp st5.wm.envSp).setArgSp (majArgBase - needArgs)).WellFormed :=
              WmArea.setArgSp_wf hwm3WF (by change (majArgBase - needArgs).toNat ≤ wmP2.argCap.toNat; rw [haCP2, haC5]; have := hst.wmWF.1; omega)
            have hwmBackWF : ((wmP2.setEnvSp st5.wm.envSp).setArgSp majArgBase).WellFormed :=
              WmArea.setArgSp_wf hwm3WF (by rw [hmajAB]; change st.wm.argSp.toNat ≤ wmP2.argCap.toNat; rw [haCP2, haC5]; exact hst.wmWF.1)
            have haKeepP2 : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → wmP2.argAt idx = st.wm.argAt idx := by
              intro idx hidx; unfold WmArea.argAt; rw [haSP2]; exact haKeep5 idx hidx
            have hpKeepP2 : ∀ idx : Nat, idx < st.wm.projSp.toNat →
                wmP2.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
                wmP2.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
                wmP2.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
              intro idx hidx; rw [hpStP2, hpFdP2, hpMkP2]; exact hpKeep5 idx hidx
            have hRemP2 : ∀ (aX : ConIxArena), ArenaExt st5.arena aX →
                ArgStackDenotes aX ((wmP2.setEnvSp st5.wm.envSp).setArgSp (majArgBase - needArgs))
                  outerArgBase (majArgBase - needArgs) (recArgs.drop (majorIdx.toNat + 1)) := by
              intro aX hextX
              have h0 := (hsplit5.2.2.2.mono hextX).agree (wm' := (wmP2.setEnvSp st5.wm.envSp).setArgSp (majArgBase - needArgs))
                (by rw [← hrecABEq]; exact Nat.le_refl _)
                (fun idx _ => by unfold WmArea.argAt; dsimp only [WmArea.setArgSp, WmArea.setEnvSp]; rw [haSP2])
              rwa [hrecABEq] at h0
            have hFusedOut : ∀ (Red : Expr .anon),
                Red = InnerBody.instantiateList argList.reverse 0 →
                (∀ S : Nat → Prop,
                  FVarsOrdered S (Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) usR) recArgs) →
                  FVarsOrdered S (Expr.mkAppN Red (recArgs.drop (majorIdx.toNat + 1)))) ∧
                (∀ (lim caps : UInt32) (d : Nat),
                  dOk d →
                  st5.maxReadLim.toNat ≤ lim.toNat →
                  capsCompatible st.taskCaps caps = true →
                  CapsSound st.arena.env envAt lim caps →
                  KhmRedLE (envAt lim) d
                    (Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) usR) recArgs)
                    (Expr.mkAppN Red (recArgs.drop (majorIdx.toNat + 1)))) := by
              intro Red hRedEq
              subst hRedEq
              refine ⟨fun S hAppO => ?_, fun lim caps d hdOk hlim2 hcomp hcsLim => ?_⟩
              · have ⟨hRhsO, hArgLO, hDropO⟩ := hfvRhsApp S hAppO
                rw [fVarsOrdered_mkAppN_iff_mr] at hDropO ⊢
                refine ⟨fVarsOrdered_instantiateList_closed_mr InnerBody argList.reverse 0
                          (fun v hv => hargsCl v (List.mem_reverse.mp hv))
                          (hfvIn S hRhsO)
                          (fun v hv => hArgLO v (List.mem_reverse.mp hv)), hDropO.2⟩
              · have hstep1 := hIotaRedAll lim caps d hdOk hlim2 hcomp hcsLim
                have hstep2 : KhmRedLE (envAt lim) d RhsApp (InnerBody.instantiateList argList.reverse 0) := by
                  have h0 := hRedIn [] argList (by rw [hargListLen, htotAdd]) (fun _ h => nomatch h) hargsCl lim d
                  rw [instantiateList_nil, List.append_nil] at h0
                  exact KhmRedLE.of_red h0
                rw [hFullEq]
                exact (hstep1.trans (hst.envSim.storeNoLetE lim) hstep2).mkAppN_fn (recArgs.drop (majorIdx.toNat + 1))
            refine ite_elim (fun hclIn => ?_) (fun _ => ?_)
            · have hb0 : InnerBody.bvarBound = 0 := bvarBound_zero_of_isClosedExact hst5.arenaInv hInD hclIn
              have hinstEq : InnerBody = InnerBody.instantiateList argList.reverse 0 :=
                (Expr.instantiateList_of_bvarBound_le InnerBody argList.reverse 0 (by omega)).symm
              have ⟨hfvF, hRedF⟩ := hFusedOut InnerBody hinstEq
              refine ⟨hext05, hst5.withWm hwmDoneWF, hep5, htl5, htc5, hmrLe5,
                      haCP2.trans haC5, hpCP2.trans hpC5, fun idx hidx => haKeepP2 idx (by omega),
                      hpKeepP2, hpSpP2.trans hpSp5, ?_⟩
              dsimp only; rw [prop_ite_false hInD.ne_null]
              exact ⟨majorIdx.toNat + 1, InnerBody, hneedLe, hrecABNat, hoABleRec,
                     fun idx hidx => haKeepP2 idx (by change idx.toNat < (majArgBase - needArgs).toNat at hidx; omega),
                     hInD, hRemP2 st5.arena (ArenaExt.refl _), hfvF, hRedF⟩
            refine ite_elim (fun hbvCond => ?_) (fun _ => ?_)
            · have ⟨htBv, hltTot⟩ := (Bool.and_eq_true _ _).mp hbvCond
              have htEq := (beqU32_eq_true _ _).mp htBv
              have hltNat : (st5.arena.exprArg0 innerBody).toNat < (rulePrefix + nfields).toNat :=
                (u32Lt_eq_true _ _).mp hltTot
              cases hInD with
              | @bvar _ idx _ _ ha0 =>
                rw [ha0] at hltNat ⊢
                have hidxLt : idx.toNat < argList.reverse.length := by rw [List.length_reverse, hargListLen, ← htotAdd]; exact hltNat
                have hinstEq : argList.reverse[idx.toNat] = (Expr.bvar idx.toNat).instantiateList argList.reverse 0 := by
                  simp only [Expr.instantiateList, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hidxLt]
                  have hclI : argList.reverse[idx.toNat].bvarBound = 0 :=
                    hargsCl _ (List.mem_reverse.mp (List.getElem_mem hidxLt))
                  exact (Expr.instantiateList_of_bvarBound_le _ _ 0 (by omega)).symm
                have hrepD : ExprDenotes st5.arena (wmP2.envAt (st5.wm.envSp + (rulePrefix + nfields) - (1 : UInt32) - idx))
                    argList.reverse[idx.toNat] := by
                  have h0 := (hslice2.2.2 idx.toNat hidxLt).1
                  have hidxEq : UInt32.ofNat idx.toNat = idx :=
                    u32_eq_of_toNat_eq (u32_ofNat_toNat idx.toNat_lt)
                  rwa [hidxEq] at h0
                have ⟨hfvF, hRedF⟩ := hFusedOut argList.reverse[idx.toNat] hinstEq
                refine ⟨hext05, hst5.withWm hwmDoneWF, hep5, htl5, htc5, hmrLe5,
                        haCP2.trans haC5, hpCP2.trans hpC5, fun idx hidx => haKeepP2 idx (by omega),
                        hpKeepP2, hpSpP2.trans hpSp5, ?_⟩
                dsimp only; rw [prop_ite_false hrepD.ne_null]
                exact ⟨majorIdx.toNat + 1, argList.reverse[idx.toNat], hneedLe, hrecABNat, hoABleRec,
                       fun idx hidx => haKeepP2 idx (by change idx.toNat < (majArgBase - needArgs).toNat at hidx; omega),
                       hrepD, hRemP2 st5.arena (ArenaExt.refl _), hfvF, hRedF⟩
              | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
              | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
              | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _ | strLit _ ht _ _ _
              | proj _ ht _ _ _ _ _ _ =>
                rw [htEq] at ht; exact absurd ht (by decide)
            · have hinst := wmInstEnv_sound wmP2 st5.wm.envSp (rulePrefix + nfields) st5.curEpoch fInst
                st5.arena (0 : UInt32) innerBody hst5.arenaInv hslice2 hInD (by show 0 + fInst < 2 ^ 32; omega)
              rcases hri : wmInstEnv wmP2 st5.wm.envSp (rulePrefix + nfields) st5.curEpoch fInst
                  st5.arena (0 : UInt32) innerBody with ⟨aRed, red⟩
              rw [hri] at hinst; dsimp only at hinst ⊢
              obtain ⟨hextRed, hiRed, hokRed⟩ := hinst
              have hext0Red : ArenaExt st.arena aRed := hext05.trans hextRed
              refine ite_elim (fun _ => ?_) (fun hsRed => ?_)
              · exact ⟨hext0Red, hst5.withArenaWm hextRed hiRed hwmBackWF, hep5, htl5, htc5, hmrLe5,
                       haCP2.trans haC5, hpCP2.trans hpC5, fun idx hidx => haKeepP2 idx (by omega),
                       hpKeepP2, hpSpP2.trans hpSp5, hmajAB⟩
              · have hRedD := hokRed hsRed
                have ⟨hfvF, hRedF⟩ := hFusedOut (InnerBody.instantiateList argList.reverse 0) rfl
                refine ⟨hext0Red, hst5.withArenaWm hextRed hiRed hwmDoneWF, hep5, htl5, htc5, hmrLe5,
                        haCP2.trans haC5, hpCP2.trans hpC5, fun idx hidx => haKeepP2 idx (by omega),
                        hpKeepP2, hpSpP2.trans hpSp5, ?_⟩
                dsimp only; rw [prop_ite_false hRedD.ne_null]
                exact ⟨majorIdx.toNat + 1, InnerBody.instantiateList argList.reverse 0, hneedLe, hrecABNat, hoABleRec,
                       fun idx hidx => haKeepP2 idx (by change idx.toNat < (majArgBase - needArgs).toNat at hidx; omega),
                       hRedD, hRemP2 aRed hextRed, hfvF, hRedF⟩
      · have hinstRec := wmInstLevelsCached_sound (envAt := envAt) (instFuel := fInst)
          hst5 (hrecHeadD4.mono hext45) husRLen hRecD5 hRecNL
        rcases hrt : wmInstLevelsCached st5 recHead (cs.typeIdAt recCid) numLvls.toNat fInst with ⟨st6, recTyInst⟩
        rw [hrt] at hinstRec; dsimp only at hinstRec
        obtain ⟨hext56, hst6, hep56, htl56, htc56, hmr56, haS56, haSp56, haC56,
                hpSt56, hpFd56, hpMk56, hpSp56, hpC56, _, _, hokRec⟩ := hinstRec
        have hext06 : ArenaExt st.arena st6.arena := hext05.trans hext56
        have hep6 : st6.curEpoch = st.curEpoch := hep56.trans hep5
        have htl6 : st6.taskLimit = st.taskLimit := htl56.trans htl5
        have htc6 : st6.taskCaps = st.taskCaps := htc56.trans htc5
        have hmrLe6 : st.maxReadLim.toNat ≤ st6.maxReadLim.toNat := hmr56 ▸ hmrLe5
        have haC6 : st6.wm.argCap = st.wm.argCap := haC56.trans haC5
        have hpC6 : st6.wm.projCap = st.wm.projCap := hpC56.trans hpC5
        have hpSp6 : st6.wm.projSp = st.wm.projSp := hpSp56.trans hpSp5
        have haSp6 : st6.wm.argSp = st3.wm.argSp := haSp56.trans haSp5
        have haKeep6 : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st6.wm.argAt idx = st.wm.argAt idx := by
          intro idx hidx; unfold WmArea.argAt; rw [haS56]; exact haKeep5 idx hidx
        have hpKeep6 : ∀ idx : Nat, idx < st.wm.projSp.toNat →
            st6.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
            st6.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
            st6.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
          intro idx hidx; rw [hpSt56, hpFd56, hpMk56]; exact hpKeep5 idx hidx
        have hwmR6WF : (st6.wm.setArgSp majArgBase).WellFormed :=
          WmArea.setArgSp_wf hst6.wmWF (by rw [hmajAB, haC6]; exact hst.wmWF.1)
        refine ite_elim (fun _ => ?_) (fun hsRec => ?_)
        · exact ⟨hext06, hst6.withWm hwmR6WF, hep6, htl6, htc6, hmrLe6, haC6, hpC6,
                 fun idx hidx => haKeep6 idx (by omega), hpKeep6, hpSp6, hmajAB⟩
        obtain ⟨RecTyInst, hRecInstD, hRecInstLE⟩ := hokRec hsRec
        unfold wmIotaAfterRec
        have hcHeadD6 : ExprDenotes st6.arena cHead (.const (st.arena.env.keyOfCid ctorCid) usC) :=
          hcHeadD.mono (hext34.trans (hext45.trans hext56))
        have hCtorD6 : ExprDenotes st6.arena (cs.typeIdAt ctorCid) CtorTyRaw := by
          rw [hcs, hctorCid]; exact hCtorDen st6.arena hext06.env_eq_get hst6.arenaInv
        have hinstC := wmInstLevelsCached_sound (envAt := envAt) (instFuel := fInst)
          hst6 hcHeadD6 husCLen hCtorD6 hCtorNL
        rcases hct : wmInstLevelsCached st6 cHead (cs.typeIdAt ctorCid) ctorNumLvls.toNat fInst with ⟨st7, ctorTyInst⟩
        rw [hct] at hinstC; dsimp only at hinstC
        obtain ⟨hext67, hst7, hep67, htl67, htc67, hmr67, haS67, haSp67, haC67,
                hpSt67, hpFd67, hpMk67, hpSp67, hpC67, _, _, hokCtor⟩ := hinstC
        have hext07 : ArenaExt st.arena st7.arena := hext06.trans hext67
        have hep7 : st7.curEpoch = st.curEpoch := hep67.trans hep6
        have htl7 : st7.taskLimit = st.taskLimit := htl67.trans htl6
        have htc7 : st7.taskCaps = st.taskCaps := htc67.trans htc6
        have hmrLe7 : st.maxReadLim.toNat ≤ st7.maxReadLim.toNat := hmr67 ▸ hmrLe6
        have haC7 : st7.wm.argCap = st.wm.argCap := haC67.trans haC6
        have hpC7 : st7.wm.projCap = st.wm.projCap := hpC67.trans hpC6
        have hpSp7 : st7.wm.projSp = st.wm.projSp := hpSp67.trans hpSp6
        have haSp7 : st7.wm.argSp = st3.wm.argSp := haSp67.trans haSp6
        have haKeep7 : ∀ idx : UInt32, idx.toNat < st.wm.argSp.toNat → st7.wm.argAt idx = st.wm.argAt idx := by
          intro idx hidx; unfold WmArea.argAt; rw [haS67]; exact haKeep6 idx hidx
        have hpKeep7 : ∀ idx : Nat, idx < st.wm.projSp.toNat →
            st7.wm.projStruct.getD idx 0 = st.wm.projStruct.getD idx 0 ∧
            st7.wm.projField.getD idx 0 = st.wm.projField.getD idx 0 ∧
            st7.wm.projArgMark.getD idx 0 = st.wm.projArgMark.getD idx 0 := by
          intro idx hidx; rw [hpSt67, hpFd67, hpMk67]; exact hpKeep6 idx hidx
        have hwmR7WF : (st7.wm.setArgSp majArgBase).WellFormed :=
          WmArea.setArgSp_wf hst7.wmWF (by rw [hmajAB, haC7]; exact hst.wmWF.1)
        refine ite_elim (fun _ => ?_) (fun hsCtor => ?_)
        · exact ⟨hext07, hst7.withWm hwmR7WF, hep7, htl7, htc7, hmrLe7, haC7, hpC7,
                 fun idx hidx => haKeep7 idx (by omega), hpKeep7, hpSp7, hmajAB⟩
        · obtain ⟨CtorTyInst, hCtorInstD, hCtorInstLE⟩ := hokCtor hsCtor
          unfold wmIotaAfterCtorTy
          dsimp (config := { zeta := true, iota := false }) only
          have hwm7ArgAt : ∀ idx : UInt32, st7.wm.argAt idx = st3.wm.argAt idx := by
            intro idx; unfold WmArea.argAt; rw [haS67, haS56, haS45, hwm34]
          have hrecArgs3 : ArgStackDenotes st7.arena st7.wm outerArgBase st.wm.argSp recArgs :=
            (hrecArgsD.mono (hext34.trans (hext45.trans (hext56.trans hext67)))).agree
              (by rw [haSp7]; exact haLe3) (fun idx _ => hwm7ArgAt idx)
          have hmajArgs3 : ArgStackDenotes st7.arena st7.wm st.wm.argSp st7.wm.argSp MajPrep.getAppArgs := by
            have h0 := (hmajArgsD.mono (hext34.trans (hext45.trans (hext56.trans hext67)))).agree
              (by rw [haSp7]; exact Nat.le_refl _) (fun idx _ => hwm7ArgAt idx)
            rwa [← haSp7] at h0
          have hprefSpec := applyStackSliceLoop_spec st7.wm recTop st7.curEpoch
            (slice := recArgs.take rulePrefix.toNat) rulePrefix.toNat 0 st7.arena rhsInst
            (by rw [Nat.zero_add, List.length_take, Nat.min_eq_left (by omega)])
            hst7.arenaInv (hRhsInstD.mono (hext56.trans hext67))
            (fun j hj => by
              rw [List.length_take, Nat.min_eq_left (by omega)] at hj
              rw [List.getElem_take, hrecTop]
              exact hrecArgs3.2.2.2 j (by omega))
          rcases hap1 : applyStackSliceLoop st7.wm recTop st7.curEpoch rulePrefix.toNat 0 st7.arena rhsInst with ⟨a4, rhsWithPrefix⟩
          rw [hap1] at hprefSpec; dsimp only at hprefSpec
          obtain ⟨hext74, hi4, hokPref⟩ := hprefSpec
          have hext04' : ArenaExt st.arena a4 := hext07.trans hext74
          refine ite_elim (fun _ => ?_) (fun hsPref => ?_)
          · exact ⟨hext04', hst7.withArenaWm hext74 hi4 hwmR7WF, hep7, htl7, htc7, hmrLe7,
                   haC7, hpC7, fun idx hidx => haKeep7 idx (by omega), hpKeep7, hpSp7, hmajAB⟩
          · have hPrefD := hokPref hsPref
            rw [List.drop_zero] at hPrefD
            have hmajTopEq : ∀ j < nfields.toNat,
                (st7.wm.argSp - (1 : UInt32) - ctorParams) - UInt32.ofNat j =
                st7.wm.argSp - (1 : UInt32) - UInt32.ofNat (ctorParams.toNat + j) := by
              intro j hj
              apply u32_eq_of_toNat_eq
              have hlt32 := UInt32.toNat_lt st7.wm.argSp
              have hge : ctorParams.toNat + nfields.toNat ≤ st7.wm.argSp.toNat := by
                have := hmajArgs3.1; have := hmajArgs3.2.2.1; omega
              have h1n : (1 : UInt32).toNat = 1 := rfl
              have hs1 : (st7.wm.argSp - (1 : UInt32)).toNat = st7.wm.argSp.toNat - 1 := u32_sub_toNat (by omega)
              have hs2 : (st7.wm.argSp - (1 : UInt32) - ctorParams).toNat = st7.wm.argSp.toNat - 1 - ctorParams.toNat := by
                rw [u32_sub_toNat (by omega), hs1]
              rw [u32_sub_toNat (by rw [hs2, u32_ofNat_toNat (by omega)]; omega),
                  hs2, u32_ofNat_toNat (by omega),
                  u32_sub_toNat (by rw [hs1, u32_ofNat_toNat (by omega)]; omega),
                  hs1, u32_ofNat_toNat (by omega)]
              omega
            have hfldsSpec := applyStackSliceLoop_spec st7.wm (st7.wm.argSp - (1 : UInt32) - ctorParams) st7.curEpoch
              (slice := MajPrep.getAppArgs.drop ctorParams.toNat) nfields.toNat 0 a4 rhsWithPrefix
              (by rw [Nat.zero_add, List.length_drop]; omega)
              hi4 hPrefD
              (fun j hj => by
                rw [List.length_drop] at hj
                rw [hmajTopEq j (by omega), List.getElem_drop]
                exact (hmajArgs3.2.2.2 (ctorParams.toNat + j) (by omega)).mono hext74)
            rcases hap2 : applyStackSliceLoop st7.wm (st7.wm.argSp - (1 : UInt32) - ctorParams) st7.curEpoch
                nfields.toNat 0 a4 rhsWithPrefix with ⟨a5, rhsApp⟩
            rw [hap2] at hfldsSpec; dsimp only at hfldsSpec
            obtain ⟨hext45', hi5, hokApp⟩ := hfldsSpec
            have hext75 : ArenaExt st7.arena a5 := hext74.trans hext45'
            have hext05' : ArenaExt st.arena a5 := hext07.trans hext75
            refine ite_elim (fun _ => ?_) (fun hsApp => ?_)
            · exact ⟨hext05', hst7.withArenaWm hext75 hi5 hwmR7WF, hep7, htl7, htc7, hmrLe7,
                     haC7, hpC7, fun idx hidx => haKeep7 idx (by omega), hpKeep7, hpSp7, hmajAB⟩
            · have hAppD := hokApp hsApp
              rw [List.drop_zero, ← mkAppN_append] at hAppD
              let RhsApp := Expr.mkAppN RhsInst (recArgs.take rulePrefix.toNat ++ MajPrep.getAppArgs.drop ctorParams.toNat)
              have hsplit := argStack_split_top (hrecArgs3.mono hext75) hneedLe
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
              have hRemArgsD : ArgStackDenotes a5 st7.wm outerArgBase (majArgBase - needArgs)
                  (recArgs.drop (majorIdx.toNat + 1)) := by
                rw [← hrecABEq]; exact hsplit.2.2.2
              have hHeadArgsD : ArgStackDenotes a5 st7.wm (majArgBase - needArgs) majArgBase
                  (recArgs.take (majorIdx.toNat + 1)) := by
                rw [← hrecABEq, hmajAB]; exact hsplit.2.2.1
              have hMajArgsD5 : ArgStackDenotes a5 st7.wm majArgBase st7.wm.argSp MajPrep.getAppArgs := by
                rw [hmajAB]; exact hmajArgs3.mono hext75
              have hRecInstD5 : ExprDenotes a5 recTyInst RecTyInst := hRecInstD.mono (hext67.trans hext75)
              have hCtorInstD5 : ExprDenotes a5 ctorTyInst CtorTyInst := hCtorInstD.mono hext75
              have hMajPrepD5 : ExprDenotes a5 majPrep MajPrep :=
                hmajPrepD.mono (hext34.trans (hext45.trans (hext56.trans (hext67.trans hext75))))
              have hiotaRule :
                  ∀ (lim caps : UInt32) (d : Nat),
                    dOk d →
                    st7.maxReadLim.toNat ≤ lim.toNat →
                    capsCompatible st.taskCaps caps = true →
                    CapsSound st.arena.env envAt lim caps →
                    KhmCerts (envAt lim) d true (zeta CtorTyInst) (MajPrep.getAppArgs.map zeta) →
                    (((rFlags &&& rflagParamsBlind) == (0 : UInt32) && ctorParams != (0 : UInt32)) = true →
                      KhmDefEqList (envAt lim) d
                        ((recArgs.take ctorParams.toNat).map zeta)
                        ((MajPrep.getAppArgs.take ctorParams.toNat).map zeta)) →
                    ((majorIdx != rulePrefix) = true →
                      ∃ Residual,
                        piResidual (zeta CtorTyInst) (MajPrep.getAppArgs.map zeta) = some Residual ∧
                        KhmDefEqList (envAt lim) d
                          (Residual.getAppArgs.drop ctorParams.toNat)
                          (((recArgs.take majorIdx.toNat).drop rulePrefix.toNat).map zeta)) →
                    KhmCerts (envAt lim) d true (zeta RecTyInst)
                      ((recArgs.take majorIdx.toNat ++ [MajPrep]).map zeta) →
                    KhmRedLE (envAt lim) d
                      (Expr.mkAppN (.const (st.arena.env.keyOfCid recCid) usR) recArgs)
                      (Expr.mkAppN RhsApp (recArgs.drop (majorIdx.toNat + 1))) := by
                intro lim caps d hdOk hlim2 hcomp hcsLim hCertC hParEq hIdxEq hCertR
                have hlim3 : st3.maxReadLim.toNat ≤ lim.toNat := hmr34 ▸ hmr45 ▸ hmr56 ▸ hmr67 ▸ hlim2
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
                obtain ⟨Maj', hMajRed', hMajLE⟩ := hMajRed lim caps d hdOk hlim3 hcomp hcsLim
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
                  have hIota : KhmRed (envAt lim) d (zeta eHead)
                      (Expr.mkAppN (rl.rhs.instantiateLevelParams cv.levelParams usR)
                        ((zeta eHead).getAppArgs.take rulePrefix.toNat ++ Maj'.getAppArgs.drop rl.ctorParams)) := by
                    by_cases hneIdx : majorIdx.toNat = rulePrefix.toNat
                    · exact KhmRed.iota (e := zeta eHead) (major := Maj') (residual := .bvar 0)
                        heFn hRfind' heArgsLen hcvLen' (heMajGet.symm ▸ hMajRed')
                        hMfn hCfind' hrlFind' hMaj'ArgsLen
                        (by rw [hrlFire]; decide)
                        hFireLvls hFireParams hCertR' hCertC'
                        (fun h => absurd hneIdx h)
                        (fun h => absurd hneIdx h)
                    · have hniT : (majorIdx != rulePrefix) = true :=
                        (bneU32_eq_true _ _).mpr (fun heq => hneIdx (congrArg UInt32.toNat heq))
                      obtain ⟨Residual, hPiRes, hIdxDE⟩ := hIdxEq hniT
                      obtain ⟨residual', hPiRes', hResLE⟩ :=
                        piResidual_levelEquiv hCtorTyEq (levelEquivExprList_symm hArgsLE) hPiRes
                      have hIdxDE' : KhmDefEqList (envAt lim) d (residual'.getAppArgs.drop rl.ctorParams)
                          (((zeta eHead).getAppArgs.take majorIdx.toNat).drop rulePrefix.toNat) := by
                        rw [hrlP', heArgs, ← List.map_take, List.take_take, Nat.min_eq_left (by omega), ← List.map_drop]
                        exact khmDefEqList_levelEquiv (hst.envSim.storeNoLetE lim) hIdxDE
                          (levelEquivExprList_drop ctorParams.toNat hResLE.getAppArgs)
                          (levelEquivExprList_refl_zeta ((recArgs.take majorIdx.toNat).drop rulePrefix.toNat))
                      exact KhmRed.iota (e := zeta eHead) (major := Maj') (residual := residual')
                        heFn hRfind' heArgsLen hcvLen' (heMajGet.symm ▸ hMajRed')
                        hMfn hCfind' hrlFind' hMaj'ArgsLen
                        (by rw [hrlFire]; decide)
                        hFireLvls hFireParams hCertR' hCertC'
                        (fun _ => hPiRes')
                        (fun _ => hIdxDE')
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
                have hwmDoneWF : (st7.wm.setArgSp (majArgBase - needArgs)).WellFormed :=
                  WmArea.setArgSp_wf hst7.wmWF (by rw [haC7]; have := hst.wmWF.1; omega)
                refine ⟨hext05', hst7.withArenaWm hext75 hi5 hwmDoneWF, hep7, htl7, htc7, hmrLe7,
                        haC7, hpC7, fun idx hidx => haKeep7 idx (by omega), hpKeep7, hpSp7, ?_⟩
                dsimp only; rw [prop_ite_false hAppD.ne_null]
                refine ⟨majorIdx.toNat + 1, RhsApp, hneedLe, hrecABNat, hoABleRec,
                        fun idx hidx => haKeep7 idx (by change idx.toNat < (majArgBase - needArgs).toNat at hidx; omega),
                        hAppD,
                        hRemArgsD.agree (Nat.le_refl _) (fun _ _ => rfl),
                        fun S hAppO => (hfvIota S hAppO).2.2.2.2.2,
                        fun lim caps d hdOk hlim2 hcomp hcsLim => ?_⟩
                exact hiotaRule lim caps d hdOk hlim2 hcomp hcsLim
                  (telescopeSlotsAllNever_sound a5 majArity.toNat ctorTyInst MajPrep.getAppArgs
                    (by rw [hmajArgsLen, hmajArNat]) hCtorInstD5 h4)
                  (fun h => by rw [hnpF] at h; exact Bool.noConfusion h)
                  (fun h => by rw [hniF] at h; exact Bool.noConfusion h)
                  (telescopeSlotsAllNever_sound a5 needArgs.toNat recTyInst
                    (recArgs.take majorIdx.toNat ++ [MajPrep])
                    (by rw [List.length_append, List.length_take, List.length_singleton,
                            Nat.min_eq_left (by omega), hneedNat])
                    hRecInstD5 h3)
              · refine ⟨hext05', hst7.withArena hext75 hi5, hep7, htl7, htc7, hmrLe7,
                        haC7, hpC7, fun idx hidx => haKeep7 idx (by omega), hpKeep7, hpSp7,
                        rfl, rfl, hmajAB, haKeep7, hneedLe, hrecABNat, hoABleRec, hrecAdd,
                        hCPleRP', hRPleMI', hCPNF32',
                        by rw [haSp7, hmajAB]; have := hmajArgsD.2.2.1; omega,
                        fun hidxF => by
                          cases hb : (majorIdx == rulePrefix) with
                          | true => exact (beqU32_eq_true _ _).mp hb
                          | false =>
                            have : (majorIdx != rulePrefix) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) hb
                            rw [this] at hidxF; exact Bool.noConfusion hidxF,
                        RecTyInst, CtorTyInst, MajPrep, RhsApp, MajPrep.getAppArgs,
                        hRecInstD5, hCtorInstD5, hMajPrepD5, hAppD,
                        hRemArgsD, hHeadArgsD, hMajArgsD5, hfvIota, hiotaRule⟩

theorem wmIotaAfterMajor_sound {envAt : UInt32 → Env .anon} {dOk : Nat → Prop} {st st1 : WmState}
    {fUnw fInst : Nat} {cs : ConstSoA}
    {recHead majW recCid majorIdx rulePrefix needArgs numLvls recTop outerArgBase outerProjBase : UInt32}
    {usR : List Level} {recArgs : List (Expr .anon)} {MajW : Expr .anon}
    (hcs : cs = st.arena.env.consts)
    (hfInst : fInst < 2 ^ 32 := by decide)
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
      dOk d →
      st1.maxReadLim.toNat ≤ lim.toNat →
      capsCompatible st.taskCaps caps = true →
      CapsSound st.arena.env envAt lim caps →
      KhmRedLE (envAt lim) d recArgs[majorIdx.toNat] MajW) :
    WmIotaPostD envAt dOk st recCid usR recArgs outerArgBase outerProjBase
      (wmIotaAfterMajor fUnw fInst st1 cs recHead majW recCid majorIdx rulePrefix needArgs numLvls recTop
        outerArgBase outerProjBase) := by
  have hoABle : outerArgBase.toNat ≤ st.wm.argSp.toNat := hrecArgsD.1
  have hnlc := wmNatLitToCtor_sound hst1 hmajWD
  unfold wmIotaAfterMajor
  dsimp (config := { zeta := true, iota := false }) only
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
    have hstuck : WmIotaPostD envAt dOk st recCid usR recArgs outerArgBase outerProjBase
        ({ st2 with wm := wm1.setArgSp st2.wm.argSp }, .done nullHandle) :=
      ⟨hext02, hst2.withWm hwmReset, hep2, htl2, htc2, hmrLe2,
       haC1'.trans haC2, hpC1'.trans hpC2, fun idx hidx => haKeep1'' idx (by omega),
       hpKeep1'', hpSp1'.trans hpSp2,
       by dsimp only; rw [prop_ite_true rfl]; exact ⟨haSp2, haKeep1''⟩⟩
    have hfall : WmIotaPostD envAt dOk st recCid usR recArgs outerArgBase outerProjBase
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
    exact wmIotaAfterCtor_sound (ri := ri) hcs (hfInst := hfInst) haSp2 hrecTop hmI hrP hneed hnl rfl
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
      (fun lim caps d hdOk hlim3 hcomp hcsLim =>
        (hMajWRed lim caps d hdOk (Nat.le_trans (Nat.le_trans hmrLe12 hmrLe3) hlim3) hcomp hcsLim).trans
          (hst.envSim.storeNoLetE lim)
          (hPrepRed lim caps d (Nat.le_trans hmrLe3 hlim3) (htc1 ▸ hcomp) (hext01.env_eq_get ▸ hcsLim)))


end Ix.ConIx.Verify

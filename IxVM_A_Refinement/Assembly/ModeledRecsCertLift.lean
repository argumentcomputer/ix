import IxVM_A_Refinement.Assembly.ModeledBlockHelpers
import IxVM_A_Refinement.Decl.ModeledRecsObs
import IxVM_A_Refinement.Decl.ModeledRecsSpec

/-! # Certificate lifting, level shifting, and `ClassGen` congruence for modeled recursors

Provides the pure structural and certificate-lifting bridges connecting a modeled block's
installation certificate (`ModeledBlockCertData`, at offset `0`) and a modeled recursor family's
observation payload (`ModeledRecsObsData`, at offset `off ∈ {0, 1}`) to `UniformRecsProof`:

1. **Section 1**: Exact level shifting (`shiftLevel`, `shiftPW`, `shiftExpr`, `shiftFlatEntry`),
   strict commutation with `levelMax`, `levelIMax`, `substLevel`, `exprInstLevels`, and
   `derivedFlatAt` (`derivedFlatAt_shift`), plus exact inversion `invPosOf (recLevelParams bnl off)
   (shiftExpr off e) = e`.
2. **Section 2**: `Tm`/`TmOExact` to `ExprEqPW` (`tmC_tmOExact_exprEqPW`), `WrapRel` left-transport
   along `ExprEqPW` (`wrapRel_of_exprEqPW_left`), `exprInstLevels` ↔ `instantiateLevelParams`
   (`exprEqPW_exprInstLevels_instantiateLevelParams`), and two-`ClassGen` congruence (`ClassGenEqPW`)
   transporting `major`, `motiveTy`, `minorTy`, `prefixBinders`, `classGenRecTy`, and `classGenRule`.
3. **Section 3**: `Level.isNeverZero` completeness, `hnfSpine` / `whnfTele` congruence modulo
   `ExprEqPW`, commutation with `shiftExpr`, and `constsResolve` preservation.
4. **Section 4**: Mutual lifting of `CertPosFieldD` / `CertPosContMem` / `CertPosContCtor` /
   `CertPosTeleD` to `RecPosFieldD` / `RecPosContMem` / `RecPosContCtor` / `RecPosTeleD`,
   the recursive-field parameter-lifting theorem (`specPrefix_aux_implies_tl_zero_or_closed`),
   and `RecRootCtorWalkJ` assembly. -/

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace IxVM.Refinement.Assembly

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)
open IxVM.Refinement.Core
open IxVM.Refinement.KernelLevels
open IxVM.Refinement.Binding.FamilyFlat
open IxVM.Refinement.Binding.FamilyRecon
open IxVM.Refinement.Decl hiding uReplaceFVars uInstPisWith uNestCrest
open IxVM.Refinement.Typing (certBvarsDesc certSubstHoles certRootHoleTargets certContHoleTargets
  CertWsGoal CertPosFieldD CertPosContMem CertPosContCtor CertPosTeleD ModeledBlockCertData)
open Ix.Kernel (Mode Env Expr Key Level LevelParam BinderMeta PropWhen
  ConstantInfo ConstantVal IndCaps RecRule RecRuleFire ProjTable EnvExt
  openPisAtFvars closeTelescope instPisWith ClassKey ClassSlot ClassRead
  targetAbs targetHoles TargetMajor targetCtorAt targetPiDomsWith
  ClassField ClassCtor closeLams ClassGen classBinder classGenRecTy classGenRule)
open Ix.Kernel.Semantics (Judgements WrapRel WrapDom Forall₂ letFree consumeWrapper)
open Ix.Kernel.Model (rulesJ pwBit)
open Ix.Kernel.Model.Uniform (JudgementsW rulesJW PosCtx exprMemberFree exprNoFvarIn
  ExprEqPW FvarLeavesMatch RecClassMatchJ RecFieldK53J RecCtorCheckedJ RecRootCtorWalkJ
  RecPosFieldD RecPosContMem RecPosContCtor RecPosTeleD rootHoleCls pushHoleCls
  rootMemberTargets recNfBackMap recContTargets uInstPisWith uReplaceFVars uNestCrest
  UniformBlockSpec)

/-! ## Section 1: Exact level shifting and `derivedFlatAt` shift -/

section LevelShift

/-- Shift every positional level parameter `.param i` by `off` to `.param (off + i)`. -/
def shiftLevel (off : Nat) : Level → Level
  | .zero => .zero
  | .succ l => .succ (shiftLevel off l)
  | .max a b => .max (shiftLevel off a) (shiftLevel off b)
  | .imax a b => .imax (shiftLevel off a) (shiftLevel off b)
  | .param i => .param (off + i)

theorem shiftLevel_zero : ∀ l : Level, shiftLevel 0 l = l
  | .zero => rfl
  | .succ l => congrArg Level.succ (shiftLevel_zero l)
  | .max a b => by simp [shiftLevel, shiftLevel_zero a, shiftLevel_zero b]
  | .imax a b => by simp [shiftLevel, shiftLevel_zero a, shiftLevel_zero b]
  | .param i => by simp [shiftLevel]

theorem shiftLevel_inj (off : Nat) : ∀ {a b : Level}, shiftLevel off a = shiftLevel off b → a = b
  | .zero, .zero, _ => rfl
  | .succ a, .succ b, h => by injection h with h'; exact congrArg Level.succ (shiftLevel_inj off h')
  | .max a₁ b₁, .max a₂ b₂, h => by
    injection h with ha hb; exact congrArg₂ Level.max (shiftLevel_inj off ha) (shiftLevel_inj off hb)
  | .imax a₁ b₁, .imax a₂ b₂, h => by
    injection h with ha hb; exact congrArg₂ Level.imax (shiftLevel_inj off ha) (shiftLevel_inj off hb)
  | .param i, .param j, h => by
    injection h with hij
    exact congrArg Level.param (Nat.add_left_cancel hij)
  | .zero, .succ _, h | .zero, .max _ _, h | .zero, .imax _ _, h | .zero, .param _, h
  | .succ _, .zero, h | .succ _, .max _ _, h | .succ _, .imax _ _, h | .succ _, .param _, h
  | .max _ _, .zero, h | .max _ _, .succ _, h | .max _ _, .imax _ _, h | .max _ _, .param _, h
  | .imax _ _, .zero, h | .imax _ _, .succ _, h | .imax _ _, .max _ _, h | .imax _ _, .param _, h
  | .param _, .zero, h | .param _, .succ _, h | .param _, .max _ _, h | .param _, .imax _ _, h =>
    nomatch h

theorem eval_shiftLevel (φ : LevelParam → Nat) (off : Nat) :
    ∀ l : Level, Level.eval φ (shiftLevel off l) = Level.eval (fun i => φ (off + i)) l
  | .zero => rfl
  | .succ l => by simp [shiftLevel, Level.eval, eval_shiftLevel φ off l]
  | .max a b => by simp [shiftLevel, Level.eval, eval_shiftLevel φ off a, eval_shiftLevel φ off b]
  | .imax a b => by simp [shiftLevel, Level.eval, eval_shiftLevel φ off a, eval_shiftLevel φ off b]
  | .param _ => rfl

theorem shiftLevel_isNeverZero (off : Nat) :
    ∀ l : Level, (shiftLevel off l).isNeverZero = l.isNeverZero
  | .zero => rfl
  | .param _ => rfl
  | .succ _ => rfl
  | .max a b => by simp [shiftLevel, Level.isNeverZero, shiftLevel_isNeverZero off a, shiftLevel_isNeverZero off b]
  | .imax _ b => by simp [shiftLevel, Level.isNeverZero, shiftLevel_isNeverZero off b]

theorem shiftLevel_allParamsDefined {bnl off : Nat} {l : Level}
    (h : l.allParamsDefined (List.range bnl) = true) :
    (shiftLevel off l).allParamsDefined (List.range (bnl + off)) = true := by
  induction l with
  | zero => rfl
  | succ l ih => exact ih h
  | max a b iha ihb =>
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [shiftLevel, Level.allParamsDefined, Bool.and_eq_true]
    exact ⟨iha h.1, ihb h.2⟩
  | imax a b iha ihb =>
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [shiftLevel, Level.allParamsDefined, Bool.and_eq_true]
    exact ⟨iha h.1, ihb h.2⟩
  | param i =>
    simp only [Level.allParamsDefined, List.contains_iff_mem, List.mem_range] at h
    simp only [shiftLevel, Level.allParamsDefined, List.contains_iff_mem, List.mem_range]
    omega

theorem shiftLevel_allParamsDefined_nil (off : Nat) :
    ∀ {l : Level}, l.allParamsDefined [] = true → shiftLevel off l = l
  | .zero, _ => rfl
  | .succ l, h => congrArg Level.succ (shiftLevel_allParamsDefined_nil off h)
  | .max a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact congrArg₂ Level.max (shiftLevel_allParamsDefined_nil off h.1)
      (shiftLevel_allParamsDefined_nil off h.2)
  | .imax a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact congrArg₂ Level.imax (shiftLevel_allParamsDefined_nil off h.1)
      (shiftLevel_allParamsDefined_nil off h.2)
  | .param _, h => by simp [Level.allParamsDefined] at h

theorem levelOffsetOf_shiftLevel (off : Nat) :
    ∀ l : Level, levelOffsetOf (shiftLevel off l) =
      (shiftLevel off (levelOffsetOf l).1, (levelOffsetOf l).2)
  | .succ l => by
    simp only [shiftLevel, levelOffsetOf, levelOffsetOf_shiftLevel off l]
  | .zero | .max _ _ | .imax _ _ | .param _ => rfl

theorem levelExplicitVal_shiftLevel (off : Nat) :
    ∀ l : Level, levelExplicitVal (shiftLevel off l) = levelExplicitVal l
  | .zero => rfl
  | .succ l => by simp [shiftLevel, levelExplicitVal, levelExplicitVal_shiftLevel off l]
  | .max _ _ | .imax _ _ | .param _ => rfl

theorem levelMaxSubsumes_shiftLevel (off : Nat) (m x : Level) :
    levelMaxSubsumes (shiftLevel off m) (shiftLevel off x) = levelMaxSubsumes m x := by
  cases m with
  | max l r =>
    simp only [shiftLevel, levelMaxSubsumes]
    by_cases hl : l = x
    · subst hl; simp
    · have hl' : shiftLevel off l ≠ shiftLevel off x := fun h => hl (shiftLevel_inj off h)
      simp only [hl, hl', ↓reduceIte]
      by_cases hr : r = x
      · subst hr; simp
      · have hr' : shiftLevel off r ≠ shiftLevel off x := fun h => hr (shiftLevel_inj off h)
        simp [hr, hr']
  | zero | succ _ | imax _ _ | param _ => rfl

theorem levelMaxOffsets_shiftLevel (off : Nat) (a b : Level) :
    levelMaxOffsets (shiftLevel off a) (shiftLevel off b) = shiftLevel off (levelMaxOffsets a b) := by
  unfold levelMaxOffsets
  rw [levelOffsetOf_shiftLevel, levelOffsetOf_shiftLevel]
  dsimp only
  by_cases h : (levelOffsetOf a).1 = (levelOffsetOf b).1
  · have h' : shiftLevel off (levelOffsetOf a).1 = shiftLevel off (levelOffsetOf b).1 :=
      congrArg (shiftLevel off) h
    simp only [h, h', ↓reduceIte]
    split <;> rfl
  · have h' : shiftLevel off (levelOffsetOf a).1 ≠ shiftLevel off (levelOffsetOf b).1 :=
      fun heq => h (shiftLevel_inj off heq)
    simp only [h, h', ↓reduceIte, shiftLevel]

theorem levelMaxGo_shiftLevel (off : Nat) (a b : Level) :
    levelMaxGo (shiftLevel off a) (shiftLevel off b) = shiftLevel off (levelMaxGo a b) := by
  unfold levelMaxGo
  by_cases hab : a = b
  · subst hab; simp
  · have hab' : shiftLevel off a ≠ shiftLevel off b := fun h => hab (shiftLevel_inj off h)
    simp only [hab, hab', ↓reduceIte]
    have hRest :
        (if levelMaxSubsumes (shiftLevel off b) (shiftLevel off a) then shiftLevel off b
         else if levelMaxSubsumes (shiftLevel off a) (shiftLevel off b) then shiftLevel off a
         else levelMaxOffsets (shiftLevel off a) (shiftLevel off b)) =
        shiftLevel off
          (if levelMaxSubsumes b a then b
           else if levelMaxSubsumes a b then a
           else levelMaxOffsets a b) := by
      rw [levelMaxSubsumes_shiftLevel, levelMaxSubsumes_shiftLevel, levelMaxOffsets_shiftLevel]
      split
      · rfl
      · split <;> rfl
    cases a <;> cases b <;> first | rfl | exact hRest

theorem levelMax_shiftLevel (off : Nat) (a b : Level) :
    levelMax (shiftLevel off a) (shiftLevel off b) = shiftLevel off (levelMax a b) := by
  unfold levelMax
  rw [levelExplicitVal_shiftLevel, levelExplicitVal_shiftLevel]
  cases levelExplicitVal a <;> cases levelExplicitVal b
  · exact levelMaxGo_shiftLevel off a b
  · exact levelMaxGo_shiftLevel off a b
  · exact levelMaxGo_shiftLevel off a b
  · dsimp only; split <;> rfl

theorem levelIMax_shiftLevel (off : Nat) (a b : Level) :
    levelIMax (shiftLevel off a) (shiftLevel off b) = shiftLevel off (levelIMax a b) := by
  have hElse : ∀ x y : Level,
      (match shiftLevel off x with
        | .zero => shiftLevel off y
        | _ => if shiftLevel off x = shiftLevel off y then shiftLevel off x
               else .imax (shiftLevel off x) (shiftLevel off y)) =
      shiftLevel off
        (match x with
          | .zero => y
          | _ => if x = y then x else .imax x y) := by
    intro x y
    have hIf :
        (if shiftLevel off x = shiftLevel off y then shiftLevel off x
         else .imax (shiftLevel off x) (shiftLevel off y)) =
        shiftLevel off (if x = y then x else .imax x y) := by
      by_cases hxy : x = y
      · subst hxy; simp
      · have hxy' : shiftLevel off x ≠ shiftLevel off y := fun h => hxy (shiftLevel_inj off h)
        simp [hxy, hxy', shiftLevel]
    cases x with
    | zero => rfl
    | succ _ | max _ _ | imax _ _ | param _ => exact hIf
  unfold levelIMax
  cases b with
  | zero => rfl
  | succ u => exact levelMax_shiftLevel off a (.succ u)
  | max u v =>
    dsimp only [shiftLevel]
    have hnzEq : (Level.max (shiftLevel off u) (shiftLevel off v)).isNeverZero =
        (Level.max u v).isNeverZero := shiftLevel_isNeverZero off (.max u v)
    by_cases hnz : (Level.max u v).isNeverZero = true
    · simp only [hnzEq, hnz, ↓reduceIte]; exact levelMax_shiftLevel off a (.max u v)
    · simp only [Bool.not_eq_true] at hnz
      simp only [hnzEq, hnz, Bool.false_eq_true, ↓reduceIte]
      exact hElse a (.max u v)
  | imax u v =>
    dsimp only [shiftLevel]
    have hnzEq : (Level.imax (shiftLevel off u) (shiftLevel off v)).isNeverZero =
        (Level.imax u v).isNeverZero := shiftLevel_isNeverZero off (.imax u v)
    by_cases hnz : (Level.imax u v).isNeverZero = true
    · simp only [hnzEq, hnz, ↓reduceIte]; exact levelMax_shiftLevel off a (.imax u v)
    · simp only [Bool.not_eq_true] at hnz
      simp only [hnzEq, hnz, Bool.false_eq_true, ↓reduceIte]
      exact hElse a (.imax u v)
  | param n =>
    dsimp only [shiftLevel]
    have h1 : (Level.param (off + n)).isNeverZero = false := rfl
    have h2 : (Level.param n).isNeverZero = false := rfl
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    exact hElse a (.param n)

theorem substLevel_map_shiftLevel (off : Nat) (us : List Level) :
    ∀ {l : Level}, l.allParamsDefined (List.range us.length) = true →
      substLevel l (us.map (shiftLevel off)) = shiftLevel off (substLevel l us)
  | .zero, _ => rfl
  | .succ l, h => congrArg Level.succ (substLevel_map_shiftLevel off us h)
  | .max a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [substLevel, substLevel_map_shiftLevel off us h.1,
      substLevel_map_shiftLevel off us h.2, levelMax_shiftLevel]
  | .imax a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [substLevel, substLevel_map_shiftLevel off us h.1,
      substLevel_map_shiftLevel off us h.2, levelIMax_shiftLevel]
  | .param i, h => by
    simp only [Level.allParamsDefined, List.contains_iff_mem, List.mem_range] at h
    simp only [substLevel, List.getElem?_map, List.getElem?_eq_getElem h,
      Option.map_some, Option.getD_some]

theorem substLevelList_map_shiftLevel (off : Nat) (us : List Level) :
    ∀ {ls : List Level}, ls.all (Level.allParamsDefined (List.range us.length)) = true →
      substLevelList ls (us.map (shiftLevel off)) = (substLevelList ls us).map (shiftLevel off)
  | [], _ => rfl
  | l :: ls, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [substLevelList, List.map_cons, substLevel_map_shiftLevel off us h.1]
    exact congrArg (shiftLevel off (substLevel l us) :: ·)
      (substLevelList_map_shiftLevel off us h.2)

theorem invPosLevel_shiftLevel {bnl off : Nat} (hoff : off ≤ 1) :
    ∀ {l : Level}, l.allParamsDefined (List.range bnl) = true →
      invPosLevel (recLevelParams bnl off) (shiftLevel off l) = l
  | .zero, _ => rfl
  | .succ l, h => congrArg Level.succ (invPosLevel_shiftLevel hoff h)
  | .max a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact congrArg₂ Level.max (invPosLevel_shiftLevel hoff h.1) (invPosLevel_shiftLevel hoff h.2)
  | .imax a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact congrArg₂ Level.imax (invPosLevel_shiftLevel hoff h.1) (invPosLevel_shiftLevel hoff h.2)
  | .param i, h => by
    simp only [Level.allParamsDefined, List.contains_iff_mem, List.mem_range] at h
    exact invPosLevel_blockParam hoff h

/-- Shift every level parameter in a `PropWhen` datum by `off`. -/
def shiftPW (off : Nat) (pw : PropWhen) : PropWhen :=
  pw.bindZ (fun i => .ifAllZero [off + i])

theorem holds_shiftPW (φ : LevelParam → Nat) (off : Nat) (pw : PropWhen) :
    (shiftPW off pw).holds φ = pw.holds (fun i => φ (off + i)) := by
  unfold shiftPW
  cases pw with
  | never => simp
  | ifAllZero ps =>
    rw [PropWhen.bindZ_ifAllZero, PropWhen.holds_bindZ_go, PropWhen.holds_ifAllZero]
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.all_cons, PropWhen.holds_ifAllZero, List.all_nil, Bool.and_true, ih]

theorem shiftPW_zero (pw : PropWhen) : shiftPW 0 pw = pw :=
  PropWhen.eq_of_holds fun φ => by simp [holds_shiftPW]

theorem shiftPW_inj (off : Nat) {p q : PropWhen} (h : shiftPW off p = shiftPW off q) : p = q := by
  apply PropWhen.eq_of_holds
  intro φ
  let φ' : LevelParam → Nat := fun j => if j < off then 0 else φ (j - off)
  have h1 := congrArg (fun x => x.holds φ') h
  rw [holds_shiftPW, holds_shiftPW] at h1
  have hfun : (fun i => φ' (off + i)) = φ := by
    funext i; simp only [φ', Nat.not_lt.mpr (Nat.le_add_right off i), ↓reduceIte, Nat.add_sub_cancel_left]
  rwa [hfun] at h1

theorem shiftPW_paramsDefined {bnl off : Nat} {pw : PropWhen}
    (h : pw.paramsDefined (List.range bnl) = true) :
    (shiftPW off pw).paramsDefined (List.range (bnl + off)) = true := by
  unfold shiftPW
  cases pw with
  | never => simp
  | ifAllZero ps =>
    rw [PropWhen.bindZ_ifAllZero]
    simp only [PropWhen.paramsDefined_ifAllZero, List.all_eq_true, List.contains_iff_mem,
      List.mem_range] at h
    induction ps with
    | nil => simp
    | cons p rest ih =>
      show ((PropWhen.ifAllZero [off + p]).inter (PropWhen.bindZ.go _ rest)).paramsDefined _ = true
      apply PropWhen.paramsDefined_inter_of
      · simp only [PropWhen.paramsDefined_ifAllZero, List.all_cons, List.all_nil, Bool.and_true,
          List.contains_iff_mem, List.mem_range]
        have hp := h p (by simp); omega
      · exact ih (fun q hq => h q (by simp [hq]))

theorem shiftPW_paramsDefined_nil (off : Nat) {pw : PropWhen}
    (h : pw.paramsDefined [] = true) : shiftPW off pw = pw := by
  apply PropWhen.eq_of_holds
  intro φ
  rw [holds_shiftPW]
  exact PropWhen.holds_ext h (fun _ hp => nomatch hp)

private theorem substFn_range (φ : LevelParam → Nat) (us : List Level) {i : Nat}
    (hi : i < us.length) :
    Level.substFn φ (List.range us.length) us i = (us[i]'hi).eval φ := by
  have h1 := InferAux.getElem?_eq_subst_go_range (us := us) hi
  rw [List.getElem?_eq_getElem hi] at h1
  have h2 : Level.subst (List.range us.length) us (.param i) = us[i]'hi :=
    (Option.some.inj h1).symm
  have h3 := congrArg (Level.eval φ) h2
  rw [Level.eval_subst] at h3
  exact h3

theorem shiftPW_substPW (off : Nat) (us : List Level) {pw : PropWhen}
    (h : pw.paramsDefined (List.range us.length) = true) :
    Level.substPW (List.range us.length) (us.map (shiftLevel off)) pw =
      shiftPW off (Level.substPW (List.range us.length) us pw) := by
  apply PropWhen.eq_of_holds
  intro φ
  rw [Level.holds_substPW, holds_shiftPW, Level.holds_substPW]
  apply PropWhen.holds_ext h
  intro i hi
  simp only [List.mem_range] at hi
  have hl : (us.map (shiftLevel off)).length = us.length := by simp
  have h1 := substFn_range φ (us.map (shiftLevel off)) (i := i) (hl.symm ▸ hi)
  have h1' : Level.substFn φ (List.range us.length) (us.map (shiftLevel off)) i =
      ((us.map (shiftLevel off))[i]'(hl.symm ▸ hi)).eval φ := by
    simpa only [hl] using h1
  rw [h1', substFn_range (fun j => φ (off + j)) us hi, List.getElem_map]
  exact eval_shiftLevel φ off (us[i]'hi)

theorem invPosPW_shiftPW {bnl off : Nat} (hoff : off ≤ 1) {pw : PropWhen}
    (h : pw.paramsDefined (List.range bnl) = true) :
    Level.substPW (List.range (recLevelParams bnl off).length)
      ((recLevelParams bnl off).map .param) (shiftPW off pw) = pw := by
  apply PropWhen.eq_of_holds
  intro φ
  rw [Level.holds_substPW, holds_shiftPW]
  apply PropWhen.holds_ext h
  intro i hi
  simp only [List.mem_range] at hi
  have hinv := invPosLevel_blockParam hoff hi
  have h2 := congrArg (Level.eval φ) hinv
  unfold invPosLevel at h2
  rw [Level.eval_subst] at h2
  exact h2

/-- Shift every level parameter in a kernel expression (including binder `PropWhen` data) by `off`. -/
def shiftExpr (off : Nat) : KExpr → KExpr
  | .bvar i => .bvar i
  | .fvar i t => .fvar i (shiftExpr off t)
  | .sort l => .sort (shiftLevel off l)
  | .const k ls => .const k (ls.map (shiftLevel off))
  | .app f a => .app (shiftExpr off f) (shiftExpr off a)
  | .lam t b m => .lam (shiftExpr off t) (shiftExpr off b) { m with pw := shiftPW off m.pw }
  | .forallE t b m => .forallE (shiftExpr off t) (shiftExpr off b) { m with pw := shiftPW off m.pw }
  | .letE t v b l => .letE (shiftExpr off t) (shiftExpr off v) (shiftExpr off b) l
  | .lit l => .lit l
  | .proj s i e => .proj s i (shiftExpr off e)

theorem shiftExpr_zero : ∀ e : KExpr, shiftExpr 0 e = e
  | .bvar _ => rfl
  | .fvar i t => congrArg (Expr.fvar i) (shiftExpr_zero t)
  | .sort l => congrArg Expr.sort (shiftLevel_zero l)
  | .const k ls => by
    simp only [shiftExpr]
    exact congrArg (Expr.const k) (List.map_id'' shiftLevel_zero ls)
  | .app f a => congrArg₂ Expr.app (shiftExpr_zero f) (shiftExpr_zero a)
  | .lam t b m => by
    simp only [shiftExpr, shiftExpr_zero t, shiftExpr_zero b, shiftPW_zero]
  | .forallE t b m => by
    simp only [shiftExpr, shiftExpr_zero t, shiftExpr_zero b, shiftPW_zero]
  | .letE t v b l => by
    simp only [shiftExpr, shiftExpr_zero t, shiftExpr_zero v, shiftExpr_zero b]
  | .lit _ => rfl
  | .proj s i e => congrArg (Expr.proj s i) (shiftExpr_zero e)

theorem shiftExpr_inj (off : Nat) : ∀ {a b : KExpr}, shiftExpr off a = shiftExpr off b → a = b
  | .bvar i, .bvar j, h => h
  | .fvar i₁ t₁, .fvar i₂ t₂, h => by
    injection h with hi ht; subst hi; exact congrArg (Expr.fvar i₁) (shiftExpr_inj off ht)
  | .sort u, .sort v, h => by injection h with hl; exact congrArg Expr.sort (shiftLevel_inj off hl)
  | .const k₁ ls₁, .const k₂ ls₂, h => by
    injection h with hk hls; subst hk
    exact congrArg (Expr.const k₁) (List.map_injective_iff.mpr (fun _ _ => shiftLevel_inj off) hls)
  | .app f₁ a₁, .app f₂ a₂, h => by
    injection h with hf ha; exact congrArg₂ Expr.app (shiftExpr_inj off hf) (shiftExpr_inj off ha)
  | .lam t₁ b₁ m₁, .lam t₂ b₂ m₂, h => by
    cases m₁ with
    | mk pw₁ d₁ =>
      cases m₂ with
      | mk pw₂ d₂ =>
        injection h with ht hb hm
        injection hm with hpw hdisp
        dsimp only at hpw hdisp
        subst hdisp
        rw [shiftPW_inj off hpw, shiftExpr_inj off ht, shiftExpr_inj off hb]
  | .forallE t₁ b₁ m₁, .forallE t₂ b₂ m₂, h => by
    cases m₁ with
    | mk pw₁ d₁ =>
      cases m₂ with
      | mk pw₂ d₂ =>
        injection h with ht hb hm
        injection hm with hpw hdisp
        dsimp only at hpw hdisp
        subst hdisp
        rw [shiftPW_inj off hpw, shiftExpr_inj off ht, shiftExpr_inj off hb]
  | .letE t₁ v₁ b₁ l₁, .letE t₂ v₂ b₂ l₂, h => by
    injection h with ht hv hb hl; subst hl
    rw [shiftExpr_inj off ht, shiftExpr_inj off hv, shiftExpr_inj off hb]
  | .lit l₁, .lit l₂, h => h
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂, h => by
    injection h with hs hi he; subst hs; subst hi
    exact congrArg (Expr.proj s₁ i₁) (shiftExpr_inj off he)
  | .bvar _, .fvar _ _, h | .bvar _, .sort _, h | .bvar _, .const _ _, h | .bvar _, .app _ _, h
  | .bvar _, .lam _ _ _, h | .bvar _, .forallE _ _ _, h | .bvar _, .letE _ _ _ _, h
  | .bvar _, .lit _, h | .bvar _, .proj _ _ _, h
  | .fvar _ _, .bvar _, h | .fvar _ _, .sort _, h | .fvar _ _, .const _ _, h | .fvar _ _, .app _ _, h
  | .fvar _ _, .lam _ _ _, h | .fvar _ _, .forallE _ _ _, h | .fvar _ _, .letE _ _ _ _, h
  | .fvar _ _, .lit _, h | .fvar _ _, .proj _ _ _, h
  | .sort _, .bvar _, h | .sort _, .fvar _ _, h | .sort _, .const _ _, h | .sort _, .app _ _, h
  | .sort _, .lam _ _ _, h | .sort _, .forallE _ _ _, h | .sort _, .letE _ _ _ _, h
  | .sort _, .lit _, h | .sort _, .proj _ _ _, h
  | .const _ _, .bvar _, h | .const _ _, .fvar _ _, h | .const _ _, .sort _, h | .const _ _, .app _ _, h
  | .const _ _, .lam _ _ _, h | .const _ _, .forallE _ _ _, h | .const _ _, .letE _ _ _ _, h
  | .const _ _, .lit _, h | .const _ _, .proj _ _ _, h
  | .app _ _, .bvar _, h | .app _ _, .fvar _ _, h | .app _ _, .sort _, h | .app _ _, .const _ _, h
  | .app _ _, .lam _ _ _, h | .app _ _, .forallE _ _ _, h | .app _ _, .letE _ _ _ _, h
  | .app _ _, .lit _, h | .app _ _, .proj _ _ _, h
  | .lam _ _ _, .bvar _, h | .lam _ _ _, .fvar _ _, h | .lam _ _ _, .sort _, h | .lam _ _ _, .const _ _, h
  | .lam _ _ _, .app _ _, h | .lam _ _ _, .forallE _ _ _, h | .lam _ _ _, .letE _ _ _ _, h
  | .lam _ _ _, .lit _, h | .lam _ _ _, .proj _ _ _, h
  | .forallE _ _ _, .bvar _, h | .forallE _ _ _, .fvar _ _, h | .forallE _ _ _, .sort _, h
  | .forallE _ _ _, .const _ _, h | .forallE _ _ _, .app _ _, h | .forallE _ _ _, .lam _ _ _, h
  | .forallE _ _ _, .letE _ _ _ _, h | .forallE _ _ _, .lit _, h | .forallE _ _ _, .proj _ _ _, h
  | .letE _ _ _ _, .bvar _, h | .letE _ _ _ _, .fvar _ _, h | .letE _ _ _ _, .sort _, h
  | .letE _ _ _ _, .const _ _, h | .letE _ _ _ _, .app _ _, h | .letE _ _ _ _, .lam _ _ _, h
  | .letE _ _ _ _, .forallE _ _ _, h | .letE _ _ _ _, .lit _, h | .letE _ _ _ _, .proj _ _ _, h
  | .lit _, .bvar _, h | .lit _, .fvar _ _, h | .lit _, .sort _, h | .lit _, .const _ _, h
  | .lit _, .app _ _, h | .lit _, .lam _ _ _, h | .lit _, .forallE _ _ _, h
  | .lit _, .letE _ _ _ _, h | .lit _, .proj _ _ _, h
  | .proj _ _ _, .bvar _, h | .proj _ _ _, .fvar _ _, h | .proj _ _ _, .sort _, h
  | .proj _ _ _, .const _ _, h | .proj _ _ _, .app _ _, h | .proj _ _ _, .lam _ _ _, h
  | .proj _ _ _, .forallE _ _ _, h | .proj _ _ _, .letE _ _ _ _, h | .proj _ _ _, .lit _, h =>
    nomatch h

theorem shiftExpr_allLevelParamsDefined_nil (off : Nat) :
    ∀ {e : KExpr}, e.allLevelParamsDefined [] = true → shiftExpr off e = e
  | .bvar _, _ | .lit _, _ => rfl
  | .fvar i t, h => congrArg (Expr.fvar i) (shiftExpr_allLevelParamsDefined_nil off h)
  | .sort l, h => congrArg Expr.sort (shiftLevel_allParamsDefined_nil off h)
  | .const k ls, h => by
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
    simp only [shiftExpr]
    congr 1
    calc
      ls.map (shiftLevel off) = ls.map id :=
        List.map_congr_left fun l hl => shiftLevel_allParamsDefined_nil off (h l hl)
      _ = ls := List.map_id ls
  | .app f a, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    exact congrArg₂ Expr.app (shiftExpr_allLevelParamsDefined_nil off h.1)
      (shiftExpr_allLevelParamsDefined_nil off h.2)
  | .lam t b m, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [shiftExpr, shiftExpr_allLevelParamsDefined_nil off h.1.1,
      shiftExpr_allLevelParamsDefined_nil off h.1.2, shiftPW_paramsDefined_nil off h.2]
  | .forallE t b m, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [shiftExpr, shiftExpr_allLevelParamsDefined_nil off h.1.1,
      shiftExpr_allLevelParamsDefined_nil off h.1.2, shiftPW_paramsDefined_nil off h.2]
  | .letE t v b l, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [shiftExpr, shiftExpr_allLevelParamsDefined_nil off h.1.1,
      shiftExpr_allLevelParamsDefined_nil off h.1.2, shiftExpr_allLevelParamsDefined_nil off h.2]
  | .proj s i e, h => congrArg (Expr.proj s i) (shiftExpr_allLevelParamsDefined_nil off h)

theorem shiftExpr_allLevelParamsDefined {bnl off : Nat} {e : KExpr}
    (h : e.allLevelParamsDefined (List.range bnl) = true) :
    (shiftExpr off e).allLevelParamsDefined (List.range (bnl + off)) = true := by
  induction e with
  | bvar _ | lit _ => rfl
  | fvar _ _ iht => exact iht h
  | sort _ => exact shiftLevel_allParamsDefined h
  | const _ ls =>
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
    simp only [shiftExpr, Expr.allLevelParamsDefined, List.all_eq_true, List.mem_map]
    rintro _ ⟨l, hl, rfl⟩
    exact shiftLevel_allParamsDefined (h l hl)
  | app _ _ ihf iha =>
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [shiftExpr, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ _ iht ihb =>
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [shiftExpr, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨iht h.1.1, ihb h.1.2⟩, shiftPW_paramsDefined h.2⟩
  | forallE _ _ _ iht ihb =>
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [shiftExpr, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨iht h.1.1, ihb h.1.2⟩, shiftPW_paramsDefined h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [shiftExpr, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj _ _ _ ihe => exact ihe h

theorem shiftExpr_exprInstLevelsWalk (off : Nat) (us : List Level) :
    ∀ {e : KExpr}, e.allLevelParamsDefined (List.range us.length) = true →
      exprInstLevelsWalk (us.map (shiftLevel off)) e = shiftExpr off (exprInstLevelsWalk us e)
  | .bvar _, _ | .lit _, _ => rfl
  | .fvar i t, h => congrArg (Expr.fvar i) (shiftExpr_exprInstLevelsWalk off us h)
  | .sort l, h => congrArg Expr.sort (substLevel_map_shiftLevel off us h)
  | .const k ls, h => congrArg (Expr.const k) (substLevelList_map_shiftLevel off us h)
  | .app f a, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    exact congrArg₂ Expr.app (shiftExpr_exprInstLevelsWalk off us h.1)
      (shiftExpr_exprInstLevelsWalk off us h.2)
  | .lam t b m, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [exprInstLevelsWalk, shiftExpr, List.length_map,
      shiftExpr_exprInstLevelsWalk off us h.1.1,
      shiftExpr_exprInstLevelsWalk off us h.1.2,
      shiftPW_substPW off us h.2]
  | .forallE t b m, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [exprInstLevelsWalk, shiftExpr, List.length_map,
      shiftExpr_exprInstLevelsWalk off us h.1.1,
      shiftExpr_exprInstLevelsWalk off us h.1.2,
      shiftPW_substPW off us h.2]
  | .letE t v b l, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [exprInstLevelsWalk, shiftExpr,
      shiftExpr_exprInstLevelsWalk off us h.1.1,
      shiftExpr_exprInstLevelsWalk off us h.1.2,
      shiftExpr_exprInstLevelsWalk off us h.2]
  | .proj s i e, h => congrArg (Expr.proj s i) (shiftExpr_exprInstLevelsWalk off us h)

theorem shiftExpr_exprInstLevels (off : Nat) (us : List Level) {e : KExpr}
    (h : e.allLevelParamsDefined (List.range us.length) = true) :
    exprInstLevels (us.map (shiftLevel off)) e = shiftExpr off (exprInstLevels us e) := by
  cases us with
  | nil =>
    simp only [List.map_nil, exprInstLevels, List.isEmpty_nil, ↓reduceIte]
    exact (shiftExpr_allLevelParamsDefined_nil off h).symm
  | cons u us' =>
    simp only [List.map_cons, exprInstLevels, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact shiftExpr_exprInstLevelsWalk off (u :: us') h

theorem invPosOf_shiftExpr {bnl off : Nat} (hoff : off ≤ 1) :
    ∀ {e : KExpr}, e.allLevelParamsDefined (List.range bnl) = true →
      invPosOf (recLevelParams bnl off) (shiftExpr off e) = e
  | .bvar _, _ | .lit _, _ => rfl
  | .fvar i t, h => by
    simp only [invPosOf, shiftExpr, Expr.instantiateLevelParams]
    exact congrArg (Expr.fvar i) (invPosOf_shiftExpr hoff h)
  | .sort l, h => by
    simp only [invPosOf, shiftExpr, Expr.instantiateLevelParams]
    exact congrArg Expr.sort (invPosLevel_shiftLevel hoff h)
  | .const k ls, h => by
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
    simp only [invPosOf, shiftExpr, Expr.instantiateLevelParams, List.map_map]
    congr 1
    calc
      ls.map (Level.subst (List.range (recLevelParams bnl off).length)
          ((recLevelParams bnl off).map .param) ∘ shiftLevel off)
        = ls.map id := List.map_congr_left fun l hl => by
          simpa only [invPosLevel, Function.comp_apply, id_eq] using invPosLevel_shiftLevel hoff (h l hl)
      _ = ls := List.map_id ls
  | .app f a, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [invPosOf, shiftExpr, Expr.instantiateLevelParams]
    exact congrArg₂ Expr.app (invPosOf_shiftExpr hoff h.1) (invPosOf_shiftExpr hoff h.2)
  | .lam t b m, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    have ht : (shiftExpr off t).instantiateLevelParams (List.range (recLevelParams bnl off).length)
        ((recLevelParams bnl off).map .param) = t := invPosOf_shiftExpr hoff h.1.1
    have hb : (shiftExpr off b).instantiateLevelParams (List.range (recLevelParams bnl off).length)
        ((recLevelParams bnl off).map .param) = b := invPosOf_shiftExpr hoff h.1.2
    simp only [invPosOf, shiftExpr, Expr.instantiateLevelParams, ht, hb, invPosPW_shiftPW hoff h.2]
  | .forallE t b m, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    have ht : (shiftExpr off t).instantiateLevelParams (List.range (recLevelParams bnl off).length)
        ((recLevelParams bnl off).map .param) = t := invPosOf_shiftExpr hoff h.1.1
    have hb : (shiftExpr off b).instantiateLevelParams (List.range (recLevelParams bnl off).length)
        ((recLevelParams bnl off).map .param) = b := invPosOf_shiftExpr hoff h.1.2
    simp only [invPosOf, shiftExpr, Expr.instantiateLevelParams, ht, hb, invPosPW_shiftPW hoff h.2]
  | .letE t v b l, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    have ht : (shiftExpr off t).instantiateLevelParams (List.range (recLevelParams bnl off).length)
        ((recLevelParams bnl off).map .param) = t := invPosOf_shiftExpr hoff h.1.1
    have hv : (shiftExpr off v).instantiateLevelParams (List.range (recLevelParams bnl off).length)
        ((recLevelParams bnl off).map .param) = v := invPosOf_shiftExpr hoff h.1.2
    have hb : (shiftExpr off b).instantiateLevelParams (List.range (recLevelParams bnl off).length)
        ((recLevelParams bnl off).map .param) = b := invPosOf_shiftExpr hoff h.2
    simp only [invPosOf, shiftExpr, Expr.instantiateLevelParams, ht, hv, hb]
  | .proj s i e, h => by
    simp only [invPosOf, shiftExpr, Expr.instantiateLevelParams]
    exact congrArg (Expr.proj s i) (invPosOf_shiftExpr hoff h)

theorem shiftExpr_hasFvar (off : Nat) : ∀ e : KExpr, (shiftExpr off e).hasFvar = e.hasFvar
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ _ => rfl
  | .app f a => by simp [shiftExpr, Expr.hasFvar, shiftExpr_hasFvar off f, shiftExpr_hasFvar off a]
  | .lam t b _ => by simp [shiftExpr, Expr.hasFvar, shiftExpr_hasFvar off t, shiftExpr_hasFvar off b]
  | .forallE t b _ => by simp [shiftExpr, Expr.hasFvar, shiftExpr_hasFvar off t, shiftExpr_hasFvar off b]
  | .letE t v b _ => by
    simp [shiftExpr, Expr.hasFvar, shiftExpr_hasFvar off t, shiftExpr_hasFvar off v, shiftExpr_hasFvar off b]
  | .proj _ _ e => shiftExpr_hasFvar off e

theorem shiftExpr_looseBVarsBounded (off : Nat) :
    ∀ (e : KExpr) (k : Nat), (shiftExpr off e).looseBVarsBounded k = e.looseBVarsBounded k
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ | .fvar _ _, _ => rfl
  | .app f a, k => by
    simp [shiftExpr, Expr.looseBVarsBounded, shiftExpr_looseBVarsBounded off f k,
      shiftExpr_looseBVarsBounded off a k]
  | .lam t b _, k => by
    simp [shiftExpr, Expr.looseBVarsBounded, shiftExpr_looseBVarsBounded off t k,
      shiftExpr_looseBVarsBounded off b (k + 1)]
  | .forallE t b _, k => by
    simp [shiftExpr, Expr.looseBVarsBounded, shiftExpr_looseBVarsBounded off t k,
      shiftExpr_looseBVarsBounded off b (k + 1)]
  | .letE t v b _, k => by
    simp [shiftExpr, Expr.looseBVarsBounded, shiftExpr_looseBVarsBounded off t k,
      shiftExpr_looseBVarsBounded off v k, shiftExpr_looseBVarsBounded off b (k + 1)]
  | .proj _ _ e, k => shiftExpr_looseBVarsBounded off e k

theorem shiftExpr_liftLooseBVars (off n : Nat) :
    ∀ (e : KExpr) (c : Nat),
      (shiftExpr off e).liftLooseBVars n c = shiftExpr off (e.liftLooseBVars n c)
  | .bvar i, c => by simp only [shiftExpr, Expr.liftLooseBVars]; split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp [shiftExpr, Expr.liftLooseBVars, shiftExpr_liftLooseBVars off n f c,
      shiftExpr_liftLooseBVars off n a c]
  | .lam t b _, c => by
    simp [shiftExpr, Expr.liftLooseBVars, shiftExpr_liftLooseBVars off n t c,
      shiftExpr_liftLooseBVars off n b (c + 1)]
  | .forallE t b _, c => by
    simp [shiftExpr, Expr.liftLooseBVars, shiftExpr_liftLooseBVars off n t c,
      shiftExpr_liftLooseBVars off n b (c + 1)]
  | .letE t v b _, c => by
    simp [shiftExpr, Expr.liftLooseBVars, shiftExpr_liftLooseBVars off n t c,
      shiftExpr_liftLooseBVars off n v c, shiftExpr_liftLooseBVars off n b (c + 1)]
  | .proj _ _ e, c => by simp [shiftExpr, Expr.liftLooseBVars, shiftExpr_liftLooseBVars off n e c]

theorem shiftExpr_lowerBVars (off n : Nat) :
    ∀ (e : KExpr) (c : Nat),
      (shiftExpr off e).lowerBVars n c = shiftExpr off (e.lowerBVars n c)
  | .bvar i, c => by simp only [shiftExpr, Expr.lowerBVars]; split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp [shiftExpr, Expr.lowerBVars, shiftExpr_lowerBVars off n f c, shiftExpr_lowerBVars off n a c]
  | .lam t b _, c => by
    simp [shiftExpr, Expr.lowerBVars, shiftExpr_lowerBVars off n t c,
      shiftExpr_lowerBVars off n b (c + 1)]
  | .forallE t b _, c => by
    simp [shiftExpr, Expr.lowerBVars, shiftExpr_lowerBVars off n t c,
      shiftExpr_lowerBVars off n b (c + 1)]
  | .letE t v b _, c => by
    simp [shiftExpr, Expr.lowerBVars, shiftExpr_lowerBVars off n t c,
      shiftExpr_lowerBVars off n v c, shiftExpr_lowerBVars off n b (c + 1)]
  | .proj _ _ e, c => by simp [shiftExpr, Expr.lowerBVars, shiftExpr_lowerBVars off n e c]

theorem shiftExpr_instantiate1Lift (off : Nat) (v : KExpr) :
    ∀ (e : KExpr) (j : Nat),
      (shiftExpr off e).instantiate1Lift (shiftExpr off v) j =
        shiftExpr off (e.instantiate1Lift v j)
  | .bvar i, j => by
    simp only [shiftExpr, Expr.instantiate1Lift]
    split
    · exact shiftExpr_liftLooseBVars off j v 0
    · split <;> rfl
  | .fvar i t, j => by
    simp only [shiftExpr, Expr.instantiate1Lift, shiftExpr_instantiate1Lift off v t j]
  | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, j => by
    simp [shiftExpr, Expr.instantiate1Lift, shiftExpr_instantiate1Lift off v f j,
      shiftExpr_instantiate1Lift off v a j]
  | .lam t b _, j => by
    simp [shiftExpr, Expr.instantiate1Lift, shiftExpr_instantiate1Lift off v t j,
      shiftExpr_instantiate1Lift off v b (j + 1)]
  | .forallE t b _, j => by
    simp [shiftExpr, Expr.instantiate1Lift, shiftExpr_instantiate1Lift off v t j,
      shiftExpr_instantiate1Lift off v b (j + 1)]
  | .letE t w b _, j => by
    simp [shiftExpr, Expr.instantiate1Lift, shiftExpr_instantiate1Lift off v t j,
      shiftExpr_instantiate1Lift off v w j, shiftExpr_instantiate1Lift off v b (j + 1)]
  | .proj _ _ e, j => by
    simp [shiftExpr, Expr.instantiate1Lift, shiftExpr_instantiate1Lift off v e j]

theorem shiftExpr_hasBVarIn (off : Nat) :
    ∀ (lo hi : Nat) (e : KExpr), hasBVarIn lo hi (shiftExpr off e) = hasBVarIn lo hi e
  | _, _, .bvar _ | _, _, .fvar _ _ | _, _, .sort _ | _, _, .const _ _ | _, _, .lit _ => rfl
  | lo, hi, .app f a => by
    simp [shiftExpr, hasBVarIn, shiftExpr_hasBVarIn off lo hi f, shiftExpr_hasBVarIn off lo hi a]
  | lo, hi, .lam t b _ => by
    simp [shiftExpr, hasBVarIn, shiftExpr_hasBVarIn off lo hi t,
      shiftExpr_hasBVarIn off (lo + 1) (hi + 1) b]
  | lo, hi, .forallE t b _ => by
    simp [shiftExpr, hasBVarIn, shiftExpr_hasBVarIn off lo hi t,
      shiftExpr_hasBVarIn off (lo + 1) (hi + 1) b]
  | lo, hi, .letE t v b _ => by
    simp [shiftExpr, hasBVarIn, shiftExpr_hasBVarIn off lo hi t,
      shiftExpr_hasBVarIn off lo hi v, shiftExpr_hasBVarIn off (lo + 1) (hi + 1) b]
  | lo, hi, .proj _ _ e => shiftExpr_hasBVarIn off lo hi e

theorem shiftExpr_exprSize (off : Nat) : ∀ e : KExpr, exprSize (shiftExpr off e) = exprSize e
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by simp [shiftExpr, exprSize, shiftExpr_exprSize off f, shiftExpr_exprSize off a]
  | .lam t b _ => by simp [shiftExpr, exprSize, shiftExpr_exprSize off t, shiftExpr_exprSize off b]
  | .forallE t b _ => by simp [shiftExpr, exprSize, shiftExpr_exprSize off t, shiftExpr_exprSize off b]
  | .letE t v b _ => by
    simp [shiftExpr, exprSize, shiftExpr_exprSize off t, shiftExpr_exprSize off v, shiftExpr_exprSize off b]
  | .proj _ _ e => by simp [shiftExpr, exprSize, shiftExpr_exprSize off e]

theorem shiftExpr_getAppFn (off : Nat) :
    ∀ e : KExpr, (shiftExpr off e).getAppFn = shiftExpr off e.getAppFn
  | .app f _ => shiftExpr_getAppFn off f
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

theorem shiftExpr_getAppArgs (off : Nat) :
    ∀ e : KExpr, (shiftExpr off e).getAppArgs = e.getAppArgs.map (shiftExpr off)
  | .app f a => by
    simp [shiftExpr, Expr.getAppArgs, shiftExpr_getAppArgs off f]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

theorem shiftExpr_mkAppN (off : Nat) :
    ∀ (f : KExpr) (as : List KExpr),
      shiftExpr off (Expr.mkAppN f as) = Expr.mkAppN (shiftExpr off f) (as.map (shiftExpr off))
  | _, [] => rfl
  | f, a :: as => shiftExpr_mkAppN off (.app f a) as

theorem shiftExpr_mentions (V : FlatView) (B : _root_.Address) (off : Nat) :
    ∀ e : KExpr, mentions V B (shiftExpr off e) = mentions V B e
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by
    simp [shiftExpr, mentions, shiftExpr_mentions V B off f, shiftExpr_mentions V B off a]
  | .lam t b _ => by
    simp [shiftExpr, mentions, shiftExpr_mentions V B off t, shiftExpr_mentions V B off b]
  | .forallE t b _ => by
    simp [shiftExpr, mentions, shiftExpr_mentions V B off t, shiftExpr_mentions V B off b]
  | .letE t v b _ => by
    simp [shiftExpr, mentions, shiftExpr_mentions V B off t, shiftExpr_mentions V B off v,
      shiftExpr_mentions V B off b]
  | .proj _ _ e => shiftExpr_mentions V B off e

theorem shiftExpr_mentionsList (V : FlatView) (B : _root_.Address) (off : Nat) :
    ∀ es : List KExpr, mentionsList V B (es.map (shiftExpr off)) = mentionsList V B es
  | [] => rfl
  | e :: es => by
    simp [mentionsList, shiftExpr_mentions V B off e, shiftExpr_mentionsList V B off es]

theorem shiftExpr_occParamsLower (off : Nat) :
    ∀ (xs : List KExpr) (d : Nat),
      occParamsLower (xs.map (shiftExpr off)) d = (occParamsLower xs d).map (List.map (shiftExpr off))
  | [], _ => rfl
  | x :: xs, d => by
    simp only [List.map_cons, occParamsLower, shiftExpr_hasBVarIn]
    split
    · rfl
    · rw [shiftExpr_occParamsLower off xs d]
      cases occParamsLower xs d with
      | none => rfl
      | some ys => simp [shiftExpr_lowerBVars]

/-- Shift every parameter expression and universe level in a `FlatEntry` by `off`. -/
def shiftFlatEntry (off : Nat) (e : FlatEntry) : FlatEntry :=
  ⟨e.addr, e.aux, e.params.map (shiftExpr off), e.levels.map (shiftLevel off)⟩

theorem shiftFlatEntry_auxEntryIn (off : Nat) (acc : List FlatEntry) (a : _root_.Address)
    (sp : List KExpr) (us : List Level) :
    auxEntryIn (acc.map (shiftFlatEntry off)) a (sp.map (shiftExpr off)) (us.map (shiftLevel off)) =
      auxEntryIn acc a sp us := by
  induction acc with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, auxEntryIn, List.any_cons, shiftFlatEntry]
    have hsp : (e.params.map (shiftExpr off) == sp.map (shiftExpr off)) = (e.params == sp) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
      exact ⟨fun h => List.map_injective_iff.mpr (fun _ _ => shiftExpr_inj off) h, congrArg _⟩
    have hus : (e.levels.map (shiftLevel off) == us.map (shiftLevel off)) = (e.levels == us) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
      exact ⟨fun h => List.map_injective_iff.mpr (fun _ _ => shiftLevel_inj off) h, congrArg _⟩
    rw [hsp, hus]
    exact congrArg (_ || ·) ih

theorem shiftFlatEntry_addBlockMembers (off : Nat) (ms : List _root_.Address)
    (sp : List KExpr) (us : List Level) (acc : List FlatEntry) :
    addBlockMembers ms (sp.map (shiftExpr off)) (us.map (shiftLevel off)) (acc.map (shiftFlatEntry off)) =
      (addBlockMembers ms sp us acc).map (shiftFlatEntry off) := by
  induction ms generalizing acc with
  | nil => rfl
  | cons m rest ih =>
    simp only [addBlockMembers, shiftFlatEntry_auxEntryIn]
    split
    · exact ih acc
    · have hcat : acc.map (shiftFlatEntry off) ++
          ([⟨m, true, sp.map (shiftExpr off), us.map (shiftLevel off)⟩] : List FlatEntry) =
          (acc ++ ([⟨m, true, sp, us⟩] : List FlatEntry)).map (shiftFlatEntry off) := by
        simp [shiftFlatEntry]
      rw [hcat]
      exact ih (acc ++ [⟨m, true, sp, us⟩])

theorem shiftExpr_peelForalls (off : Nat) :
    ∀ (n : Nat) (e : KExpr),
      peelForalls n (shiftExpr off e) = (peelForalls n e).map (shiftExpr off)
  | 0, _ => rfl
  | n + 1, .forallE _ b _ => shiftExpr_peelForalls off n b
  | _ + 1, .bvar _ | _ + 1, .fvar _ _ | _ + 1, .sort _ | _ + 1, .const _ _
  | _ + 1, .app _ _ | _ + 1, .lam _ _ _ | _ + 1, .letE _ _ _ _ | _ + 1, .lit _
  | _ + 1, .proj _ _ _ => rfl

theorem shiftExpr_instCtorParams (off : Nat) :
    ∀ (t : KExpr) (sp : List KExpr),
      instCtorParams (shiftExpr off t) (sp.map (shiftExpr off)) =
        (instCtorParams t sp).map (shiftExpr off)
  | _, [] => rfl
  | .forallE _ b _, v :: vs => by
    simp only [List.map_cons, shiftExpr, instCtorParams, shiftExpr_instantiate1Lift]
    exact shiftExpr_instCtorParams off (b.instantiate1Lift v 0) vs
  | .bvar _, _ :: _ | .fvar _ _, _ :: _ | .sort _, _ :: _ | .const _ _, _ :: _
  | .app _ _, _ :: _ | .lam _ _ _, _ :: _ | .letE _ _ _ _, _ :: _ | .lit _, _ :: _
  | .proj _ _ _, _ :: _ => rfl

theorem shiftExpr_ctorBody (off : Nat) (aux : Bool) (np : Nat) (sp : List KExpr) (ty : KExpr) :
    ctorBody aux np (sp.map (shiftExpr off)) (shiftExpr off ty) =
      (ctorBody aux np sp ty).map (shiftExpr off) := by
  cases aux
  · exact shiftExpr_peelForalls off np ty
  · exact shiftExpr_instCtorParams off ty sp

private theorem occScanF_shift (V : FlatView) (B : _root_.Address) (off : Nat) :
    ∀ (n : Nat) (e : KExpr) (d : Nat) (acc : List FlatEntry),
      occScanF V B n (shiftExpr off e) d (acc.map (shiftFlatEntry off)) =
        (occScanF V B n e d acc).map (List.map (shiftFlatEntry off))
  | 0, _, _, _ => rfl
  | n + 1, e, d, acc => by
    have hscanList : ∀ (xs : List KExpr) (a : List FlatEntry),
        scanList (fun x a => occScanF V B n x d a) (xs.map (shiftExpr off)) (a.map (shiftFlatEntry off)) =
          (scanList (fun x a => occScanF V B n x d a) xs a).map (List.map (shiftFlatEntry off)) := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro a
        simp only [List.map_cons, scanList, occScanF_shift V B off n x d a]
        cases occScanF V B n x d a with
        | none => rfl
        | some a' => exact ih a'
    simp only [occScanF, shiftExpr_mentions]
    cases mentions V B e with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true =>
        cases e with
        | app f a =>
          have hfnS : (Expr.app (shiftExpr off f) (shiftExpr off a)).getAppFn =
              shiftExpr off (Expr.app f a).getAppFn := shiftExpr_getAppFn off (.app f a)
          have hargsS : (Expr.app (shiftExpr off f) (shiftExpr off a)).getAppArgs =
              (Expr.app f a).getAppArgs.map (shiftExpr off) := shiftExpr_getAppArgs off (.app f a)
          simp only [shiftExpr, appCase, hfnS, hargsS]
          cases hfn : (Expr.app f a).getAppFn with
          | const k us =>
            simp only [shiftExpr, constOf]
            cases V.addr k with
            | none => rfl
            | some ca =>
              dsimp only
              cases V.ci ca with
              | none => rfl
              | some optI =>
                cases optI with
                | none => exact hscanList _ acc
                | some info =>
                  dsimp only
                  have hnest : nestedAt V B info ((Expr.app f a).getAppArgs.map (shiftExpr off)) =
                      nestedAt V B info (Expr.app f a).getAppArgs := by
                    simp only [nestedAt, List.length_map, ← List.map_take, shiftExpr_mentionsList]
                  rw [hnest]
                  cases nestedAt V B info (Expr.app f a).getAppArgs with
                  | none => rfl
                  | some nb =>
                    cases nb with
                    | false => exact hscanList _ acc
                    | true =>
                      dsimp only
                      cases V.members info.blk with
                      | none => rfl
                      | some ms =>
                        dsimp only
                        rw [← List.map_take, shiftExpr_occParamsLower]
                        cases occParamsLower ((Expr.app f a).getAppArgs.take info.np) d with
                        | none => rfl
                        | some sp =>
                          simp only [Option.map_some, shiftFlatEntry_addBlockMembers]
          | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
          | lit _ | proj _ _ _ =>
            simp only [constOf]
            have hstep := occScanF_shift V B off n (Expr.app f a).getAppFn d acc
            rw [hfn] at hstep
            dsimp only [shiftExpr] at hstep ⊢
            rw [hstep]
            cases occScanF V B n _ d acc with
            | none => rfl
            | some a' => exact hscanList _ a'
        | lam t b m =>
          simp only [shiftExpr, occScanF_shift V B off n t d acc]
          cases occScanF V B n t d acc with
          | none => rfl
          | some a1 => exact occScanF_shift V B off n b (d + 1) a1
        | forallE t b m =>
          simp only [shiftExpr, occScanF_shift V B off n t d acc]
          cases occScanF V B n t d acc with
          | none => rfl
          | some a1 => exact occScanF_shift V B off n b (d + 1) a1
        | letE t v b l =>
          simp only [shiftExpr, occScanF_shift V B off n t d acc]
          cases occScanF V B n t d acc with
          | none => rfl
          | some a1 =>
            simp only [Option.map_some]
            rw [occScanF_shift V B off n v d a1]
            cases occScanF V B n v d a1 with
            | none => rfl
            | some a2 => exact occScanF_shift V B off n b (d + 1) a2
        | proj s i x =>
          exact occScanF_shift V B off n x d acc
        | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => rfl

private theorem addBlockMembers_prefix (ms : List _root_.Address) (sp : List KExpr)
    (us : List Level) (acc : List FlatEntry) :
    ∃ suf, addBlockMembers ms sp us acc = acc ++ suf := by
  induction ms generalizing acc with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons m rest ih =>
    simp only [addBlockMembers]
    split
    · exact ih acc
    · obtain ⟨suf, hsuf⟩ := ih (acc ++ [⟨m, true, sp, us⟩])
      exact ⟨⟨m, true, sp, us⟩ :: suf, by rw [hsuf, List.append_assoc]; rfl⟩

private theorem occScanF_prefix (V : FlatView) (B : _root_.Address) :
    ∀ (n : Nat) (e : KExpr) (d : Nat) (acc res : List FlatEntry),
      occScanF V B n e d acc = some res → ∃ suf, res = acc ++ suf
  | 0, _, _, _, _, h => nomatch h
  | n + 1, e, d, acc, res, h => by
    have hscan : ∀ (xs : List KExpr) (a r : List FlatEntry),
        scanList (fun x a => occScanF V B n x d a) xs a = some r → ∃ suf, r = a ++ suf := by
      intro xs
      induction xs with
      | nil => intro a r hr; injection hr with hr; exact ⟨[], by simp [hr]⟩
      | cons x xs ih =>
        intro a r hr
        simp only [scanList] at hr
        cases hx : occScanF V B n x d a with
        | none => rw [hx] at hr; cases hr
        | some a1 =>
          rw [hx] at hr
          obtain ⟨s1, hs1⟩ := occScanF_prefix V B n x d a a1 hx
          obtain ⟨s2, hs2⟩ := ih a1 r hr
          exact ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩
    simp only [occScanF] at h
    cases hm : mentions V B e with
    | none => rw [hm] at h; cases h
    | some b =>
      rw [hm] at h
      cases b with
      | false => injection h with h; exact ⟨[], by simp [h]⟩
      | true =>
        cases e with
        | app f a =>
          simp only [appCase] at h
          cases hfn : constOf (Expr.app f a).getAppFn with
          | none =>
            rw [hfn] at h
            cases h1 : occScanF V B n (Expr.app f a).getAppFn d acc with
            | none => rw [h1] at h; cases h
            | some a1 =>
              rw [h1] at h
              obtain ⟨s1, hs1⟩ := occScanF_prefix V B n _ d acc a1 h1
              obtain ⟨s2, hs2⟩ := hscan _ a1 res h
              exact ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩
          | some p =>
            rcases p with ⟨c, us⟩
            rw [hfn] at h
            dsimp only at h
            cases ha : V.addr c with
            | none => rw [ha] at h; cases h
            | some ca =>
              rw [ha] at h; dsimp only at h
              cases hci : V.ci ca with
              | none => rw [hci] at h; cases h
              | some optI =>
                rw [hci] at h
                cases optI with
                | none => exact hscan _ acc res h
                | some info =>
                  dsimp only at h
                  cases hne : nestedAt V B info (Expr.app f a).getAppArgs with
                  | none => rw [hne] at h; cases h
                  | some nb =>
                    rw [hne] at h
                    cases nb with
                    | false => exact hscan _ acc res h
                    | true =>
                      cases hms : V.members info.blk with
                      | none => rw [hms] at h; cases h
                      | some ms =>
                        rw [hms] at h; dsimp only at h
                        cases hlo : occParamsLower ((Expr.app f a).getAppArgs.take info.np) d with
                        | none => rw [hlo] at h; cases h
                        | some sp =>
                          rw [hlo] at h; injection h with h; subst h
                          exact addBlockMembers_prefix ms sp us acc
        | lam t b _ | forallE t b _ =>
          dsimp only at h
          cases h1 : occScanF V B n t d acc with
          | none => rw [h1] at h; cases h
          | some a1 =>
            rw [h1] at h; dsimp only at h
            obtain ⟨s1, hs1⟩ := occScanF_prefix V B n t d acc a1 h1
            obtain ⟨s2, hs2⟩ := occScanF_prefix V B n b (d + 1) a1 res h
            exact ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩
        | letE t v b _ =>
          dsimp only at h
          cases h1 : occScanF V B n t d acc with
          | none => rw [h1] at h; cases h
          | some a1 =>
            rw [h1] at h; dsimp only at h
            cases h2 : occScanF V B n v d a1 with
            | none => rw [h2] at h; cases h
            | some a2 =>
              rw [h2] at h; dsimp only at h
              obtain ⟨s1, hs1⟩ := occScanF_prefix V B n t d acc a1 h1
              obtain ⟨s2, hs2⟩ := occScanF_prefix V B n v d a1 a2 h2
              obtain ⟨s3, hs3⟩ := occScanF_prefix V B n b (d + 1) a2 res h
              exact ⟨s1 ++ s2 ++ s3, by simp [hs3, hs2, hs1, List.append_assoc]⟩
        | proj _ _ x => exact occScanF_prefix V B n x d acc res h
        | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ =>
          injection h with h; exact ⟨[], by simp [h]⟩

private theorem ctorsLoop_prefix (V : FlatView) (B : _root_.Address) (info : IndInfo)
    (aux : Bool) (sp : List KExpr) (us : List Level) :
    ∀ (cs : List Nat) (acc res : List FlatEntry),
      ctorsLoop V B info aux sp us cs acc = some res → ∃ suf, res = acc ++ suf
  | [], acc, res, h => by injection h with h; exact ⟨[], by simp [h]⟩
  | c :: cs, acc, res, h => by
    simp only [ctorsLoop] at h
    cases h1 : ctorScan V B info aux sp us acc c with
    | none => rw [h1] at h; cases h
    | some a1 =>
      rw [h1] at h
      simp only [ctorScan] at h1
      cases hc : V.ctorType info.blk info.idx c with
      | none => rw [hc] at h1; cases h1
      | some cty =>
        rw [hc] at h1
        dsimp only at h1
        cases hb : ctorBody aux info.np sp (exprInstLevels us cty) with
        | none => rw [hb] at h1; cases h1
        | some body =>
          rw [hb] at h1
          obtain ⟨s1, hs1⟩ := occScanF_prefix V B _ body 0 acc a1 h1
          obtain ⟨s2, hs2⟩ := ctorsLoop_prefix V B info aux sp us cs a1 res h
          exact ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩

private theorem nestedWalk_prefix (V : FlatView) (B : _root_.Address) :
    ∀ (n i : Nat) (acc res : List FlatEntry),
      nestedWalk V B n i acc = some res → ∃ suf, res = acc ++ suf
  | 0, _, _, _, h => nomatch h
  | n + 1, i, acc, res, h => by
    simp only [nestedWalk] at h
    cases he : acc[i]? with
    | none => rw [he] at h; injection h with h; exact ⟨[], by simp [h]⟩
    | some e =>
      rw [he] at h
      dsimp only at h
      cases hci : V.ci e.addr with
      | none => rw [hci] at h; cases h
      | some optI =>
        rw [hci] at h
        cases optI with
        | none => cases h
        | some info =>
          dsimp only at h
          cases hcs : ctorsScan V B info e.aux e.params e.levels acc with
          | none => rw [hcs] at h; cases h
          | some a1 =>
            rw [hcs] at h
            obtain ⟨s1, hs1⟩ := ctorsLoop_prefix V B info e.aux e.params e.levels _ acc a1 hcs
            obtain ⟨s2, hs2⟩ := nestedWalk_prefix V B n (i + 1) a1 res h
            exact ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩

private theorem originals_shift (V : FlatView) (off : Nat) :
    ∀ (addrs : List _root_.Address),
      originals V off addrs = (originals V 0 addrs).map (List.map (shiftFlatEntry off))
  | [] => rfl
  | a :: as => by
    simp only [originals]
    cases V.ci a with
    | none => rfl
    | some optI =>
      cases optI with
      | none => rfl
      | some info =>
        rw [originals_shift V off as]
        cases originals V 0 as with
        | none => rfl
        | some rest =>
          simp only [Option.map_some, List.map_cons, shiftFlatEntry, List.map_nil, List.map_map]
          have hlv : (List.range info.nl).map (fun j => Level.param (off + j)) =
              (List.range info.nl).map (shiftLevel off ∘ fun j => Level.param (0 + j)) := by
            apply List.map_congr_left; intro j _; simp [shiftLevel]
          rw [hlv]

/-- Shifting a `derivedFlatAt` derivation from offset `0` to any offset `off` maps every
`FlatEntry` strictly by `shiftFlatEntry off`, whenever every visited constructor type has its
level parameters within `List.range info.nl` and every output entry carries `info.nl` levels. -/
theorem derivedFlatAt_shift {V : FlatView} {B : _root_.Address} {off n : Nat}
    {es : List FlatEntry}
    (hder : derivedFlatAt V B 0 n = some es)
    (hcty_lpd : ∀ e ∈ es, ∀ info c cty, V.ci e.addr = some (some info) →
      V.ctorType info.blk info.idx c = some cty →
      cty.allLevelParamsDefined (List.range info.nl) = true)
    (hlev_len : ∀ e ∈ es, ∀ info, V.ci e.addr = some (some info) → e.levels.length = info.nl) :
    derivedFlatAt V B off n = some (es.map (shiftFlatEntry off)) := by
  have hwalk : ∀ (m i : Nat) (acc : List FlatEntry),
      nestedWalk V B m i acc = some es →
      nestedWalk V B m i (acc.map (shiftFlatEntry off)) = some (es.map (shiftFlatEntry off)) := by
    intro m
    induction m with
    | zero => intro _ _ h; nomatch h
    | succ m ih =>
      intro i acc h
      simp only [nestedWalk] at h ⊢
      rw [List.getElem?_map]
      cases he : acc[i]? with
      | none =>
        rw [he] at h; injection h with h; subst h; rfl
      | some e =>
        rw [he] at h
        dsimp only at h
        have he_mem : e ∈ es := by
          obtain ⟨suf, hsuf⟩ := nestedWalk_prefix V B (m + 1) i acc es (by simp [nestedWalk, he, h])
          rw [hsuf]; exact List.mem_append_left _ (List.mem_of_getElem? he)
        cases hci : V.ci e.addr with
        | none => rw [hci] at h; cases h
        | some optI =>
          rw [hci] at h
          cases optI with
          | none => cases h
          | some info =>
            have hlen : e.levels.length = info.nl := hlev_len e he_mem info hci
            have hloop : ∀ (cs : List Nat) (a : List FlatEntry),
                ctorsLoop V B info e.aux (e.params.map (shiftExpr off))
                  (e.levels.map (shiftLevel off)) cs (a.map (shiftFlatEntry off)) =
                  (ctorsLoop V B info e.aux e.params e.levels cs a).map
                    (List.map (shiftFlatEntry off)) := by
              intro cs
              induction cs with
              | nil => intro _; rfl
              | cons c cs ihc =>
                intro a
                simp only [ctorsLoop, ctorScan]
                cases hct : V.ctorType info.blk info.idx c with
                | none => rfl
                | some cty =>
                  dsimp only
                  have hlpd : cty.allLevelParamsDefined (List.range e.levels.length) = true := by
                    rw [hlen]; exact hcty_lpd e he_mem info c cty hci hct
                  rw [shiftExpr_exprInstLevels off e.levels hlpd, shiftExpr_ctorBody]
                  cases hcb : ctorBody e.aux info.np e.params (exprInstLevels e.levels cty) with
                  | none => rfl
                  | some body =>
                    simp only [Option.map_some, shiftExpr_exprSize, occScanF_shift]
                    cases occScanF V B (exprSize body + 1) body 0 a with
                    | none => rfl
                    | some a' => exact ihc a'
            dsimp only at h
            unfold ctorsScan at h
            simp only [Option.map_some, shiftFlatEntry, hci, ctorsScan, hloop]
            cases hcs : ctorsLoop V B info e.aux e.params e.levels (List.range info.nctors) acc with
            | none => rw [hcs] at h; cases h
            | some a' =>
              rw [hcs] at h
              exact ih (i + 1) a' h
  unfold derivedFlatAt at hder ⊢
  cases hm : V.members B with
  | none => rw [hm] at hder; cases hder
  | some addrs =>
    rw [hm] at hder
    dsimp only at hder ⊢
    rw [originals_shift V off addrs]
    cases ho : originals V 0 addrs with
    | none => rw [ho] at hder; cases hder
    | some orig =>
      rw [ho] at hder
      exact hwalk n 0 orig hder

/-- Monotone shift-uniqueness: if `V₀.Le V`, `derivedFlatAt V B 0 n₀ = some es₀`,
`derivedFlatAt V₀ B off n₁ = some es₁`, and every visited entry of `es₁` at `V₀` has
level-scoped constructor types and matching level-list length, then
`es₁ = es₀.map (shiftFlatEntry off)`. -/
theorem shiftFlatEntry_inj (off : Nat) {e₁ e₂ : FlatEntry}
    (h : shiftFlatEntry off e₁ = shiftFlatEntry off e₂) : e₁ = e₂ := by
  cases e₁; cases e₂
  simp only [shiftFlatEntry, FlatEntry.mk.injEq] at h
  rcases h with ⟨rfl, rfl, h1, h2⟩
  rw [List.map_injective_iff.mpr (fun _ _ he => shiftExpr_inj off he) h1,
      List.map_injective_iff.mpr (fun _ _ hl => shiftLevel_inj off hl) h2]

private def FlatAccGroupInv (V : FlatView) (S : _root_.Address → Prop) (acc : List FlatEntry) : Prop :=
  (∀ e ∈ acc, S e.addr ∧
    ∀ s ∈ e.params, ∀ k, Binding.KeyIn k s → ∀ a, V.addr k = some a → S a) ∧
  (∀ e ∈ acc, e.aux = true →
    ∃ blk ms, S blk ∧ V.members blk = some ms ∧ e.addr ∈ ms ∧
      ∀ m ∈ ms, (⟨m, true, e.params, e.levels⟩ : FlatEntry) ∈ acc)

private theorem keyIn_liftLooseBVars_cl {k : KKey} :
    ∀ {s c : Nat} {e : KExpr}, Binding.KeyIn k (e.liftLooseBVars s c) → Binding.KeyIn k e
  | _, _, .bvar _, h => by simp only [Expr.liftLooseBVars] at h; split at h <;> cases h
  | _, _, .fvar _ _, h => by cases h with | fvarTy h' => exact .fvarTy h'
  | _, _, .sort _, h | _, _, .lit _, h => by cases h
  | _, _, .const _ _, h => h
  | _, _, .app _ _, h => by
    cases h with
    | appFn h' => exact .appFn (keyIn_liftLooseBVars_cl h')
    | appArg h' => exact .appArg (keyIn_liftLooseBVars_cl h')
  | _, _, .lam _ _ _, h => by
    cases h with
    | lamTy h' => exact .lamTy (keyIn_liftLooseBVars_cl h')
    | lamBody h' => exact .lamBody (keyIn_liftLooseBVars_cl h')
  | _, _, .forallE _ _ _, h => by
    cases h with
    | allTy h' => exact .allTy (keyIn_liftLooseBVars_cl h')
    | allBody h' => exact .allBody (keyIn_liftLooseBVars_cl h')
  | _, _, .letE _ _ _ _, h => by
    cases h with
    | letTy h' => exact .letTy (keyIn_liftLooseBVars_cl h')
    | letVal h' => exact .letVal (keyIn_liftLooseBVars_cl h')
    | letBody h' => exact .letBody (keyIn_liftLooseBVars_cl h')
  | _, _, .proj _ _ _, h => by
    cases h with
    | proj => exact .proj _ _
    | projBody h' => exact .projBody (keyIn_liftLooseBVars_cl h')

private theorem keyIn_lowerBVars_cl {k : KKey} :
    ∀ {s c : Nat} {e : KExpr}, Binding.KeyIn k (e.lowerBVars s c) → Binding.KeyIn k e
  | _, _, .bvar _, h => by simp only [Expr.lowerBVars] at h; split at h <;> cases h
  | _, _, .fvar _ _, h => by cases h with | fvarTy h' => exact .fvarTy h'
  | _, _, .sort _, h | _, _, .lit _, h => by cases h
  | _, _, .const _ _, h => h
  | _, _, .app _ _, h => by
    cases h with
    | appFn h' => exact .appFn (keyIn_lowerBVars_cl h')
    | appArg h' => exact .appArg (keyIn_lowerBVars_cl h')
  | _, _, .lam _ _ _, h => by
    cases h with
    | lamTy h' => exact .lamTy (keyIn_lowerBVars_cl h')
    | lamBody h' => exact .lamBody (keyIn_lowerBVars_cl h')
  | _, _, .forallE _ _ _, h => by
    cases h with
    | allTy h' => exact .allTy (keyIn_lowerBVars_cl h')
    | allBody h' => exact .allBody (keyIn_lowerBVars_cl h')
  | _, _, .letE _ _ _ _, h => by
    cases h with
    | letTy h' => exact .letTy (keyIn_lowerBVars_cl h')
    | letVal h' => exact .letVal (keyIn_lowerBVars_cl h')
    | letBody h' => exact .letBody (keyIn_lowerBVars_cl h')
  | _, _, .proj _ _ _, h => by
    cases h with
    | proj => exact .proj _ _
    | projBody h' => exact .projBody (keyIn_lowerBVars_cl h')

private theorem keyIn_instantiate1Lift_cl {k : KKey} {v : KExpr} :
    ∀ {c : Nat} {e : KExpr}, Binding.KeyIn k (e.instantiate1Lift v c) →
      Binding.KeyIn k e ∨ Binding.KeyIn k v
  | c, .bvar j, h => by
    simp only [Expr.instantiate1Lift] at h
    split at h
    · exact Or.inr (keyIn_liftLooseBVars_cl h)
    · split at h <;> cases h
  | _, .fvar _ _, h => by cases h with | fvarTy h' => exact Or.inl (.fvarTy h')
  | _, .sort _, h | _, .lit _, h => by cases h
  | _, .const _ _, h => Or.inl h
  | _, .app _ _, h => by
    cases h with
    | appFn h' => exact (keyIn_instantiate1Lift_cl h').elim (fun x => Or.inl (.appFn x)) Or.inr
    | appArg h' => exact (keyIn_instantiate1Lift_cl h').elim (fun x => Or.inl (.appArg x)) Or.inr
  | _, .lam _ _ _, h => by
    cases h with
    | lamTy h' => exact (keyIn_instantiate1Lift_cl h').elim (fun x => Or.inl (.lamTy x)) Or.inr
    | lamBody h' => exact (keyIn_instantiate1Lift_cl h').elim (fun x => Or.inl (.lamBody x)) Or.inr
  | _, .forallE _ _ _, h => by
    cases h with
    | allTy h' => exact (keyIn_instantiate1Lift_cl h').elim (fun x => Or.inl (.allTy x)) Or.inr
    | allBody h' => exact (keyIn_instantiate1Lift_cl h').elim (fun x => Or.inl (.allBody x)) Or.inr
  | _, .letE _ _ _ _, h => by
    cases h with
    | letTy h' => exact (keyIn_instantiate1Lift_cl h').elim (fun x => Or.inl (.letTy x)) Or.inr
    | letVal h' => exact (keyIn_instantiate1Lift_cl h').elim (fun x => Or.inl (.letVal x)) Or.inr
    | letBody h' => exact (keyIn_instantiate1Lift_cl h').elim (fun x => Or.inl (.letBody x)) Or.inr
  | _, .proj _ _ _, h => by
    cases h with
    | proj => exact Or.inl (.proj _ _)
    | projBody h' => exact (keyIn_instantiate1Lift_cl h').elim (fun x => Or.inl (.projBody x)) Or.inr

private theorem keyIn_getAppFn_cl {k : KKey} :
    ∀ {e : KExpr}, Binding.KeyIn k e.getAppFn → Binding.KeyIn k e
  | .app _ _, h => .appFn (keyIn_getAppFn_cl h)
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h
  | .lam _ _ _, h | .forallE _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => h

private theorem keyIn_getAppArgs_cl {k : KKey} :
    ∀ {e a : KExpr}, a ∈ e.getAppArgs → Binding.KeyIn k a → Binding.KeyIn k e
  | .app f arg, a, hm, hk => by
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hm
    rcases hm with hf | rfl
    · exact .appFn (keyIn_getAppArgs_cl hf hk)
    · exact .appArg hk
  | .bvar _, _, hm, _ | .fvar _ _, _, hm, _ | .sort _, _, hm, _ | .const _ _, _, hm, _
  | .lam _ _ _, _, hm, _ | .forallE _ _ _, _, hm, _ | .letE _ _ _ _, _, hm, _
  | .lit _, _, hm, _ | .proj _ _ _, _, hm, _ => by simp [Expr.getAppArgs] at hm

private theorem ctorsLoop_groupInv {V : FlatView} {S : _root_.Address → Prop} {B : _root_.Address}
    (hCl : V.ClosedOn S) {info : IndInfo} {aux : Bool} {sp : List KExpr} {us : List Level}
    (hSblk : S info.blk)
    (hsp : ∀ s ∈ sp, ∀ k, Binding.KeyIn k s → ∀ a, V.addr k = some a → S a)
    {cs : List Nat} {acc acc' : List FlatEntry}
    (hinv : FlatAccGroupInv V S acc)
    (h : ctorsLoop V B info aux sp us cs acc = some acc') :
    FlatAccGroupInv V S acc' := by
  have hadd_sub : ∀ (ms : List _root_.Address) (sp' : List KExpr) (us' : List Level)
      (a₀ : List FlatEntry), ∀ e ∈ a₀, e ∈ addBlockMembers ms sp' us' a₀ := by
    intro ms sp' us'
    induction ms with
    | nil => intro a₀ e he; exact he
    | cons m rest ih =>
      intro a₀ e he; simp only [addBlockMembers]; split
      · exact ih a₀ e he
      · exact ih _ e (List.mem_append_left _ he)
  have hadd_mem : ∀ (ms : List _root_.Address) (sp' : List KExpr) (us' : List Level)
      (a₀ : List FlatEntry), ∀ m ∈ ms, (⟨m, true, sp', us'⟩ : FlatEntry) ∈ addBlockMembers ms sp' us' a₀ := by
    intro ms sp' us'
    induction ms with
    | nil => intro _ _ hm; cases hm
    | cons m rest ih =>
      intro a₀ m' hm'
      simp only [addBlockMembers]
      rcases List.mem_cons.mp hm' with rfl | hrest
      · split
        · rename_i hin
          simp only [auxEntryIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hin
          obtain ⟨e, he, ⟨⟨⟨haux, ha⟩, hp⟩, hl⟩⟩ := hin
          have heq : e = ⟨m', true, sp', us'⟩ := by cases e; simp_all
          exact hadd_sub rest sp' us' a₀ _ (heq ▸ he)
        · exact hadd_sub rest sp' us' _ _ (List.mem_append_right _ (List.mem_singleton_self _))
      · split
        · exact ih a₀ m' hrest
        · exact ih _ m' hrest
  have hadd_inv : ∀ (blk : _root_.Address) (ms : List _root_.Address) (sp' : List KExpr)
      (us' : List Level) (a₀ : List FlatEntry),
      S blk → V.members blk = some ms →
      (∀ s ∈ sp', ∀ k, Binding.KeyIn k s → ∀ a, V.addr k = some a → S a) →
      FlatAccGroupInv V S a₀ → FlatAccGroupInv V S (addBlockMembers ms sp' us' a₀) := by
    intro blk ms sp' us' a₀ hSb hmb hsp' hi
    have hnew : ∀ (ms' : List _root_.Address) (cur : List FlatEntry),
        (∀ x ∈ ms', x ∈ ms) →
        (∀ e ∈ cur, e ∈ a₀ ∨ (e.aux = true ∧ e.addr ∈ ms ∧ e.params = sp' ∧ e.levels = us')) →
        ∀ e ∈ addBlockMembers ms' sp' us' cur,
          e ∈ a₀ ∨ (e.aux = true ∧ e.addr ∈ ms ∧ e.params = sp' ∧ e.levels = us') := by
      intro ms'
      induction ms' with
      | nil => intro cur _ h0 e he; exact h0 e he
      | cons m rest ih =>
        intro cur hsub h0 e he
        simp only [addBlockMembers] at he
        split at he
        · exact ih cur (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) h0 e he
        · refine ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) (fun e' he' => ?_) e he
          rcases List.mem_append.mp he' with h1 | h2
          · exact h0 e' h1
          · rw [List.mem_singleton.mp h2]
            exact Or.inr ⟨rfl, hsub m (List.mem_cons_self ..), rfl, rfl⟩
    refine ⟨fun e he => ?_, fun e he haux => ?_⟩
    · rcases hnew ms a₀ (fun _ hx => hx) (fun _ hx => Or.inl hx) e he with hold | ⟨_, haddr, hp, _⟩
      · exact hi.1 e hold
      · exact ⟨hCl.members blk ms hSb hmb e.addr haddr, hp ▸ hsp'⟩
    · rcases hnew ms a₀ (fun _ hx => hx) (fun _ hx => Or.inl hx) e he with hold | ⟨_, haddr, hp, hl⟩
      · obtain ⟨blk', ms', hSb', hmb', hm', hall'⟩ := hi.2 e hold haux
        exact ⟨blk', ms', hSb', hmb', hm', fun m hm => hadd_sub ms sp' us' a₀ _ (hall' m hm)⟩
      · subst hp hl
        exact ⟨blk, ms, hSb, hmb, haddr, fun m hm => hadd_mem ms e.params e.levels a₀ m hm⟩
  have hocc : ∀ (f : Nat) (e : KExpr) (d : Nat) (a₀ a₁ : List FlatEntry),
      (∀ k, Binding.KeyIn k e → ∀ a, V.addr k = some a → S a) →
      FlatAccGroupInv V S a₀ → occScanF V B f e d a₀ = some a₁ → FlatAccGroupInv V S a₁ := by
    intro f
    induction f with
    | zero => intro _ _ _ _ _ _ h; cases h
    | succ f ih =>
      have hsc : ∀ (d : Nat) (xs : List KExpr) (a₀ a₁ : List FlatEntry),
          (∀ x ∈ xs, ∀ k, Binding.KeyIn k x → ∀ a, V.addr k = some a → S a) →
          FlatAccGroupInv V S a₀ →
          scanList (fun x a => occScanF V B f x d a) xs a₀ = some a₁ → FlatAccGroupInv V S a₁ := by
        intro d xs
        induction xs with
        | nil => intro a₀ a₁ _ hi h; rw [← Option.some.inj h]; exact hi
        | cons x rest ihx =>
          intro a₀ a₁ hxs hi h
          simp only [scanList] at h
          cases h1 : occScanF V B f x d a₀ with
          | none => rw [h1] at h; cases h
          | some mid =>
            rw [h1] at h
            exact ihx mid a₁ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
              (ih x d a₀ mid (hxs x (List.mem_cons_self ..)) hi h1) h
      intro e d a₀ a₁ hSe hi h
      simp only [occScanF] at h
      cases hm : mentions V B e with
      | none => rw [hm] at h; cases h
      | some b =>
        rw [hm] at h
        cases b with
        | false => rw [← Option.some.inj h]; exact hi
        | true =>
          dsimp only at h
          cases e with
          | app ff arg =>
            have hSe_args : ∀ x ∈ (ff.app arg).getAppArgs, ∀ k, Binding.KeyIn k x → ∀ a, V.addr k = some a → S a :=
              fun x hx k hk => hSe k (keyIn_getAppArgs_cl hx hk)
            simp only [appCase] at h
            cases hco : constOf (Expr.getAppFn (ff.app arg)) with
            | none =>
              rw [hco] at h; dsimp only at h
              cases h1 : occScanF V B f (Expr.getAppFn (ff.app arg)) d a₀ with
              | none => rw [h1] at h; cases h
              | some mid =>
                rw [h1] at h; dsimp only at h
                exact hsc d _ mid a₁ hSe_args
                  (ih _ d a₀ mid (fun k hk => hSe k (keyIn_getAppFn_cl hk)) hi h1) h
            | some p =>
              rw [hco] at h; dsimp only at h
              cases ha : V.addr p.1 with
              | none => rw [ha] at h; cases h
              | some ca =>
                rw [ha] at h; dsimp only at h
                cases hci : V.ci ca with
                | none => rw [hci] at h; cases h
                | some opt =>
                  rw [hci] at h
                  cases opt with
                  | none => exact hsc d _ a₀ a₁ hSe_args hi h
                  | some info' =>
                    dsimp only at h
                    cases hn : nestedAt V B info' (Expr.getAppArgs (ff.app arg)) with
                    | none => rw [hn] at h; cases h
                    | some bn =>
                      rw [hn] at h
                      cases bn with
                      | false => exact hsc d _ a₀ a₁ hSe_args hi h
                      | true =>
                        cases hmb : V.members info'.blk with
                        | none => rw [hmb] at h; cases h
                        | some ms =>
                          rw [hmb] at h; dsimp only at h
                          cases hlo : occParamsLower ((Expr.getAppArgs (ff.app arg)).take info'.np) d with
                          | none => rw [hlo] at h; cases h
                          | some sp' =>
                            rw [hlo] at h; dsimp only at h
                            rw [← Option.some.inj h]
                            have hfn_eq : (ff.app arg).getAppFn = .const p.1 p.2 := by
                              cases hgf : (ff.app arg).getAppFn <;> simp [constOf, hgf] at hco
                              rcases hco with ⟨rfl, rfl⟩; rfl
                            have hSca : S ca := hSe p.1 (keyIn_getAppFn_cl (hfn_eq ▸ .const _)) ca ha
                            have hSblk' : S info'.blk := hCl.ciBlk ca info' hSca hci
                            have hsp'_ok : ∀ s ∈ sp', ∀ k, Binding.KeyIn k s → ∀ a, V.addr k = some a → S a := by
                              have hlo_mem : ∀ (xs res : List KExpr),
                                  occParamsLower xs d = some res →
                                  ∀ s ∈ res, ∃ x ∈ xs, s = x.lowerBVars d 0 := by
                                intro xs
                                induction xs with
                                | nil =>
                                  intro res hl s hs
                                  simp only [occParamsLower, Option.some.injEq] at hl; subst hl; cases hs
                                | cons x r ihr =>
                                  intro res hl s hs
                                  simp only [occParamsLower] at hl
                                  split at hl
                                  · cases hl
                                  · cases h2 : occParamsLower r d with
                                    | none => rw [h2] at hl; cases hl
                                    | some r' =>
                                      rw [h2] at hl; injection hl with hl; subst hl
                                      rcases List.mem_cons.mp hs with rfl | hs'
                                      · exact ⟨x, List.mem_cons_self .., rfl⟩
                                      · obtain ⟨y, hy, rfl⟩ := ihr r' h2 s hs'
                                        exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
                              intro s hs k hk
                              obtain ⟨x, hx, rfl⟩ := hlo_mem _ sp' hlo s hs
                              exact hSe_args x (List.mem_of_mem_take hx) k (keyIn_lowerBVars_cl hk)
                            exact hadd_inv info'.blk ms sp' p.2 a₀ hSblk' hmb hsp'_ok hi
          | lam t b _ | forallE t b _ =>
            dsimp only at h
            cases h1 : occScanF V B f t d a₀ with
            | none => rw [h1] at h; cases h
            | some mid =>
              rw [h1] at h; dsimp only at h
              exact ih b (d + 1) mid a₁
                (fun k hk => hSe k (by first | exact .lamBody hk | exact .allBody hk))
                (ih t d a₀ mid (fun k hk => hSe k (by first | exact .lamTy hk | exact .allTy hk)) hi h1) h
          | letE t v b _ =>
            dsimp only at h
            cases h1 : occScanF V B f t d a₀ with
            | none => rw [h1] at h; cases h
            | some mid1 =>
              rw [h1] at h; dsimp only at h
              cases h2 : occScanF V B f v d mid1 with
              | none => rw [h2] at h; cases h
              | some mid2 =>
                rw [h2] at h; dsimp only at h
                exact ih b (d + 1) mid2 a₁ (fun k hk => hSe k (.letBody hk))
                  (ih v d mid1 mid2 (fun k hk => hSe k (.letVal hk))
                    (ih t d a₀ mid1 (fun k hk => hSe k (.letTy hk)) hi h1) h2) h
          | proj _ _ x =>
            exact ih x d a₀ a₁ (fun k hk => hSe k (.projBody hk)) hi h
          | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ =>
            rw [← Option.some.inj h]; exact hi
  have hbody_keys : ∀ (cty body : KExpr),
      (∀ k, Binding.KeyIn k cty → ∀ a, V.addr k = some a → S a) →
      ctorBody aux info.np sp (exprInstLevels us cty) = some body →
      ∀ k, Binding.KeyIn k body → ∀ a, V.addr k = some a → S a := by
    intro cty body hSc hcb k hk
    cases aux with
    | false =>
      exact hSc k (keyIn_exprInstLevels cty (keyIn_of_peelForalls info.np hcb hk))
    | true =>
      have hinst : ∀ (e : KExpr) (vs : List KExpr) (res : KExpr),
          (∀ k, Binding.KeyIn k e → ∀ a, V.addr k = some a → S a) →
          (∀ v ∈ vs, ∀ k, Binding.KeyIn k v → ∀ a, V.addr k = some a → S a) →
          instCtorParams e vs = some res →
          ∀ k, Binding.KeyIn k res → ∀ a, V.addr k = some a → S a := by
        intro e vs
        induction vs generalizing e with
        | nil => intro res hSe _ hi k hk; rw [← Option.some.inj hi] at hk; exact hSe k hk
        | cons v rest ihr =>
          intro res hSe hSv hi k hk
          cases e with
          | forallE _ b _ =>
            refine ihr _ res (fun k' hk' => ?_) (fun w hw => hSv w (List.mem_cons_of_mem _ hw)) hi k hk
            rcases keyIn_instantiate1Lift_cl hk' with hb | hv
            · exact hSe k' (.allBody hb)
            · exact hSv v (List.mem_cons_self ..) k' hv
          | _ => simp [instCtorParams] at hi
      exact hinst _ sp body (fun k' hk' => hSc k' (keyIn_exprInstLevels cty hk')) hsp hcb k hk
  induction cs generalizing acc with
  | nil =>
    simp only [ctorsLoop, Option.some.injEq] at h; subst h; exact hinv
  | cons c rest ih =>
    simp only [ctorsLoop, ctorScan] at h
    cases hct : V.ctorType info.blk info.idx c with
    | none => rw [hct] at h; cases h
    | some cty =>
      rw [hct] at h; dsimp only at h
      cases hcb : ctorBody aux info.np sp (exprInstLevels us cty) with
      | none => rw [hcb] at h; cases h
      | some body =>
        rw [hcb] at h; dsimp only at h
        cases hsc : occScanF V B (exprSize body + 1) body 0 acc with
        | none => rw [hsc] at h; cases h
        | some mid =>
          rw [hsc] at h
          have hSbody := hbody_keys cty body (hCl.ctorType info.blk info.idx c cty hSblk hct) hcb
          exact ih (hocc _ body 0 acc mid hSbody hinv hsc) h

private theorem originals_groupInv {V : FlatView} {S : _root_.Address → Prop} {off : Nat} :
    ∀ {addrs : List _root_.Address} {es : List FlatEntry},
      (∀ a ∈ addrs, S a) → originals V off addrs = some es → FlatAccGroupInv V S es
  | [], _, _, h => by
    simp only [originals, Option.some.injEq] at h; subst h
    exact And.intro (fun _ hm => nomatch hm) (fun _ hm _ => nomatch hm)
  | a :: rest, _, hSa, h => by
    simp only [originals] at h
    cases hci : V.ci a with
    | none => rw [hci] at h; cases h
    | some opt =>
      rw [hci] at h
      cases opt with
      | none => cases h
      | some info =>
        cases hrest : originals V off rest with
        | none => rw [hrest] at h; cases h
        | some es' =>
          rw [hrest] at h; injection h with h; subst h
          have ih := originals_groupInv (fun x hx => hSa x (List.mem_cons_of_mem _ hx)) hrest
          refine ⟨fun e he => ?_, fun e he haux => ?_⟩
          · rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨hSa a (List.mem_cons_self ..), fun _ hs => nomatch hs⟩
            · exact ih.1 e he'
          · rcases List.mem_cons.mp he with rfl | he'
            · cases haux
            · obtain ⟨blk, ms, hSb, hmb, hm, hall⟩ := ih.2 e he' haux
              exact ⟨blk, ms, hSb, hmb, hm, fun m hm' => List.mem_cons_of_mem _ (hall m hm')⟩

/-- Closed-set auxiliary group closure for `derivedFlatAt`: every auxiliary entry `eF ∈ derivedF`
belongs to an `S`-held container block `blk` whose entire member list `ms` appears in `derivedF`
at identical `(params, levels)`. -/
theorem derivedFlatAt_aux_group_closed_on {V : FlatView} {S : _root_.Address → Prop}
    {B : _root_.Address} {off n : Nat} {derivedF : List FlatEntry}
    (hCl : V.ClosedOn S) (hSB : S B)
    (h : derivedFlatAt V B off n = some derivedF) :
    ∀ eF ∈ derivedF, eF.aux = true →
      ∃ blk ms, S blk ∧ V.members blk = some ms ∧ eF.addr ∈ ms ∧
        ∀ m ∈ ms, (⟨m, true, eF.params, eF.levels⟩ : FlatEntry) ∈ derivedF := by
  have hwalk : ∀ (m i : Nat) (acc : List FlatEntry),
      FlatAccGroupInv V S acc → nestedWalk V B m i acc = some derivedF →
      FlatAccGroupInv V S derivedF := by
    intro m
    induction m with
    | zero => intro _ _ _ h; cases h
    | succ m ih =>
      intro i acc hi h
      simp only [nestedWalk] at h
      cases he : acc[i]? with
      | none => rw [he] at h; injection h with h; subst h; exact hi
      | some e =>
        rw [he] at h; dsimp only at h
        cases hci : V.ci e.addr with
        | none => rw [hci] at h; cases h
        | some opt =>
          rw [hci] at h
          cases opt with
          | none => cases h
          | some info =>
            dsimp only at h
            cases hcs : ctorsScan V B info e.aux e.params e.levels acc with
            | none => rw [hcs] at h; cases h
            | some mid =>
              rw [hcs] at h
              have he_mem := List.mem_of_getElem? he
              have hSblk := hCl.ciBlk e.addr info (hi.1 e he_mem).1 hci
              exact ih (i + 1) mid (ctorsLoop_groupInv hCl hSblk (hi.1 e he_mem).2 hi hcs) h
  unfold derivedFlatAt at h
  cases hm : V.members B with
  | none => rw [hm] at h; cases h
  | some addrs =>
    rw [hm] at h; dsimp only at h
    cases ho : originals V off addrs with
    | none => rw [ho] at h; cases h
    | some orig =>
      rw [ho] at h
      exact (hwalk n 0 orig (originals_groupInv (hCl.members B addrs hSB hm) ho) h).2

/-- Monotone shift-uniqueness with `S`-closed auxiliary group witness: if `V₀.Le V`,
`V₀.ClosedOn S`, `S B`, `derivedFlatAt V B 0 n₀ = some es₀`, `derivedFlatAt V₀ B off n₁ = some es₁`,
and every jointly visited entry has level-scoped constructor types and matching level-list length,
then `es₁ = es₀.map (shiftFlatEntry off)`. -/
theorem derivedFlatAt_eq_map_shift_of_le {V₀ V : FlatView} {S : _root_.Address → Prop}
    {B : _root_.Address} {off n₀ n₁ : Nat} {es₀ es₁ : List FlatEntry}
    (hle : FlatView.Le V₀ V) (hCl : V₀.ClosedOn S) (hSB : S B)
    (hder0 : derivedFlatAt V B 0 n₀ = some es₀)
    (hderOff : derivedFlatAt V₀ B off n₁ = some es₁)
    (hcty_lpd : ∀ e ∈ es₀, shiftFlatEntry off e ∈ es₁ →
      (e.aux = true → ∃ blk ms, S blk ∧ V₀.members blk = some ms ∧ e.addr ∈ ms ∧
        ∀ m ∈ ms, (⟨m, true, e.params, e.levels⟩ : FlatEntry) ∈ es₀) →
      ∀ info c cty, V₀.ci e.addr = some (some info) →
        V₀.ctorType info.blk info.idx c = some cty →
        cty.allLevelParamsDefined (List.range info.nl) = true)
    (hlev_len : ∀ e ∈ es₀, shiftFlatEntry off e ∈ es₁ → ∀ info,
      V₀.ci e.addr = some (some info) → e.levels.length = info.nl) :
    es₁ = es₀.map (shiftFlatEntry off) := by
  have hwalk : ∀ (m₀ m₁ i : Nat) (acc₀ : List FlatEntry),
      FlatAccGroupInv V₀ S (acc₀.map (shiftFlatEntry off)) →
      nestedWalk V B m₀ i acc₀ = some es₀ →
      nestedWalk V₀ B m₁ i (acc₀.map (shiftFlatEntry off)) = some es₁ →
      es₁ = es₀.map (shiftFlatEntry off) := by
    intro m₀
    induction m₀ with
    | zero => intro _ _ _ _ h0 _; nomatch h0
    | succ m₀ ih =>
      intro m₁ i acc₀ hinv1 h0 h1
      cases m₁ with
      | zero => nomatch h1
      | succ m₁ =>
        simp only [nestedWalk] at h0 h1
        rw [List.getElem?_map] at h1
        cases he : acc₀[i]? with
        | none =>
          rw [he] at h0 h1
          injection h0 with h0; subst h0
          injection h1 with h1; exact h1.symm
        | some e =>
          rw [he] at h0 h1
          simp only [Option.map_some, shiftFlatEntry] at h1
          dsimp only at h0 h1
          have hacc₀_sub : ∀ x ∈ acc₀, x ∈ es₀ := by
            obtain ⟨suf, hsuf⟩ := nestedWalk_prefix V B (m₀ + 1) i acc₀ es₀ (by
              simp only [nestedWalk, he]; exact h0)
            intro x hx; rw [hsuf]; exact List.mem_append_left _ hx
          have he_mem₀ : e ∈ es₀ := hacc₀_sub e (List.mem_of_getElem? he)
          have he_mem₁ : shiftFlatEntry off e ∈ es₁ := by
            obtain ⟨suf, hsuf⟩ := nestedWalk_prefix V₀ B (m₁ + 1) i
              (acc₀.map (shiftFlatEntry off)) es₁ (by
                simp only [nestedWalk, List.getElem?_map, he, Option.map_some]; exact h1)
            rw [hsuf]
            exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? he))
          have he_grp : e.aux = true → ∃ blk ms, S blk ∧ V₀.members blk = some ms ∧ e.addr ∈ ms ∧
              ∀ m ∈ ms, (⟨m, true, e.params, e.levels⟩ : FlatEntry) ∈ es₀ := by
            intro haux
            obtain ⟨blk, ms, hSb, hmb, hm_in, hall⟩ :=
              hinv1.2 (shiftFlatEntry off e) (List.mem_map_of_mem (List.mem_of_getElem? he)) haux
            refine ⟨blk, ms, hSb, hmb, hm_in, fun m hm => ?_⟩
            have h1' := hall m hm
            obtain ⟨x, hx_acc₀, hx_sh⟩ := List.mem_map.mp h1'
            have hx_eq : x = ⟨m, true, e.params, e.levels⟩ :=
              shiftFlatEntry_inj off hx_sh
            exact hx_eq ▸ hacc₀_sub x hx_acc₀
          cases hci₀ : V₀.ci e.addr with
          | none => rw [hci₀] at h1; cases h1
          | some optI =>
            rw [hci₀] at h1
            cases optI with
            | none => cases h1
            | some info =>
              have hci : V.ci e.addr = some (some info) := hle.ci e.addr (some info) hci₀
              rw [hci] at h0; dsimp only at h0 h1
              have hlen : e.levels.length = info.nl := hlev_len e he_mem₀ he_mem₁ info hci₀
              have hloop : ∀ (cs : List Nat) (a₀ a₀' a₁' : List FlatEntry),
                  ctorsLoop V B info e.aux e.params e.levels cs a₀ = some a₀' →
                  ctorsLoop V₀ B info e.aux (e.params.map (shiftExpr off))
                    (e.levels.map (shiftLevel off)) cs (a₀.map (shiftFlatEntry off)) = some a₁' →
                  a₁' = a₀'.map (shiftFlatEntry off) := by
                intro cs
                induction cs with
                | nil =>
                  intro a₀ a₀' a₁' ha0 ha1
                  simp only [ctorsLoop, Option.some.injEq] at ha0 ha1
                  subst ha0; exact ha1.symm
                | cons c cs ihc =>
                  intro a₀ a₀' a₁' ha0 ha1
                  simp only [ctorsLoop, ctorScan] at ha0 ha1
                  cases hct₀ : V₀.ctorType info.blk info.idx c with
                  | none => rw [hct₀] at ha1; cases ha1
                  | some cty =>
                    have hct : V.ctorType info.blk info.idx c = some cty :=
                      hle.ctorType info.blk info.idx c cty hct₀
                    rw [hct] at ha0; rw [hct₀] at ha1; dsimp only at ha0 ha1
                    have hlpd : cty.allLevelParamsDefined (List.range e.levels.length) = true := by
                      rw [hlen]; exact hcty_lpd e he_mem₀ he_mem₁ he_grp info c cty hci₀ hct₀
                    rw [shiftExpr_exprInstLevels off e.levels hlpd, shiftExpr_ctorBody] at ha1
                    cases hcb : ctorBody e.aux info.np e.params (exprInstLevels e.levels cty) with
                    | none => rw [hcb] at ha0; cases ha0
                    | some body =>
                      rw [hcb] at ha0 ha1; dsimp only at ha0
                      simp only [Option.map_some, shiftExpr_exprSize] at ha1
                      cases hsc0 : occScanF V B (exprSize body + 1) body 0 a₀ with
                      | none => rw [hsc0] at ha0; cases ha0
                      | some mid0 =>
                        rw [hsc0] at ha0
                        cases hsc1 : occScanF V₀ B (exprSize body + 1) (shiftExpr off body) 0
                            (a₀.map (shiftFlatEntry off)) with
                        | none => rw [hsc1] at ha1; cases ha1
                        | some mid1 =>
                          rw [hsc1] at ha1
                          have hsc1V : occScanF V B (exprSize body + 1) (shiftExpr off body) 0
                              (a₀.map (shiftFlatEntry off)) = some mid1 :=
                            occScanF_le hle B _ _ _ _ _ hsc1
                          have hsh := occScanF_shift V B off (exprSize body + 1) body 0 a₀
                          rw [hsc0] at hsh
                          have hmid : mid1 = mid0.map (shiftFlatEntry off) :=
                            Option.some.inj (hsc1V.symm.trans hsh)
                          subst hmid
                          exact ihc mid0 a₀' a₁' ha0 ha1
              unfold ctorsScan at h0 h1
              cases hcs0 : ctorsLoop V B info e.aux e.params e.levels (List.range info.nctors) acc₀ with
              | none => rw [hcs0] at h0; cases h0
              | some a₀' =>
                rw [hcs0] at h0
                cases hcs1 : ctorsLoop V₀ B info e.aux (e.params.map (shiftExpr off))
                    (e.levels.map (shiftLevel off)) (List.range info.nctors)
                    (acc₀.map (shiftFlatEntry off)) with
                | none => rw [hcs1] at h1; cases h1
                | some a₁' =>
                  rw [hcs1] at h1
                  have ha_eq := hloop (List.range info.nctors) acc₀ a₀' a₁' hcs0 hcs1
                  have hSblk := hCl.ciBlk e.addr info
                    (hinv1.1 (shiftFlatEntry off e) (List.mem_map_of_mem (List.mem_of_getElem? he))).1 hci₀
                  have hinv1' := ctorsLoop_groupInv hCl hSblk
                    (hinv1.1 (shiftFlatEntry off e) (List.mem_map_of_mem (List.mem_of_getElem? he))).2
                    hinv1 hcs1
                  subst ha_eq
                  exact ih m₁ (i + 1) a₀' hinv1' h0 h1
  unfold derivedFlatAt at hder0 hderOff
  cases hm₀ : V₀.members B with
  | none => rw [hm₀] at hderOff; cases hderOff
  | some addrs =>
    have hm : V.members B = some addrs := hle.members B addrs hm₀
    rw [hm₀] at hderOff; rw [hm] at hder0; dsimp only at hder0 hderOff
    cases ho₀ : originals V₀ off addrs with
    | none => rw [ho₀] at hderOff; cases hderOff
    | some origOff =>
      rw [ho₀] at hderOff
      cases ho : originals V 0 addrs with
      | none => rw [ho] at hder0; cases hder0
      | some orig0 =>
        rw [ho] at hder0
        have hoV : originals V off addrs = some origOff := originals_le hle off addrs origOff ho₀
        have hoSh := originals_shift V off addrs
        rw [ho] at hoSh
        have horig : origOff = orig0.map (shiftFlatEntry off) :=
          Option.some.inj (hoV.symm.trans hoSh)
        have hinv0 := originals_groupInv (hCl.members B addrs hSB hm₀) ho₀
        rw [horig] at hinv0 hderOff
        exact hwalk n₀ n₁ 0 orig0 hinv0 hder0 hderOff

end LevelShift

/-! ## Section 2: `Tm`/`TmOExact` → `ExprEqPW`, `WrapRel` left-transport, and `ClassGenEqPW` -/

section ExprEqAndClassGen

theorem exprEqPW_trans {e₁ e₂ e₃ : KExpr} (h₁ : ExprEqPW e₁ e₂) (h₂ : ExprEqPW e₂ e₃) :
    ExprEqPW e₁ e₃ := by
  induction e₁ generalizing e₂ e₃ with
  | bvar _ =>
    cases e₂ <;> first | exact False.elim h₁ | (cases e₃ <;> first | exact False.elim h₂ | exact h₁.trans h₂)
  | fvar _ _ =>
    cases e₂ <;> first | exact False.elim h₁ | (cases e₃ <;> first | exact False.elim h₂ | exact h₁.trans h₂)
  | sort _ =>
    cases e₂ <;> first | exact False.elim h₁ |
      (cases e₃ <;> first | exact False.elim h₂ | exact fun φ => (h₁ φ).trans (h₂ φ))
  | const _ _ =>
    cases e₂ <;> first | exact False.elim h₁ |
      (cases e₃ <;> first | exact False.elim h₂ |
        exact ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, fun φ => (h₁.2.2 φ).trans (h₂.2.2 φ)⟩)
  | app _ _ ihf iha =>
    cases e₂ <;> first | exact False.elim h₁ |
      (cases e₃ <;> first | exact False.elim h₂ | exact ⟨ihf h₁.1 h₂.1, iha h₁.2 h₂.2⟩)
  | lam _ _ _ iht ihb =>
    cases e₂ <;> first | exact False.elim h₁ |
      (cases e₃ <;> first | exact False.elim h₂ |
        exact ⟨iht h₁.1 h₂.1, ihb h₁.2.1 h₂.2.1, fun φ => (h₁.2.2 φ).trans (h₂.2.2 φ)⟩)
  | forallE _ _ _ iht ihb =>
    cases e₂ <;> first | exact False.elim h₁ |
      (cases e₃ <;> first | exact False.elim h₂ |
        exact ⟨iht h₁.1 h₂.1, ihb h₁.2.1 h₂.2.1, fun φ => (h₁.2.2 φ).trans (h₂.2.2 φ)⟩)
  | letE _ _ _ _ iht ihv ihb =>
    cases e₂ <;> first | exact False.elim h₁ |
      (cases e₃ <;> first | exact False.elim h₂ |
        exact ⟨iht h₁.1 h₂.1, ihv h₁.2.1 h₂.2.1, ihb h₁.2.2 h₂.2.2⟩)
  | lit _ =>
    cases e₂ <;> first | exact False.elim h₁ | (cases e₃ <;> first | exact False.elim h₂ | exact h₁.trans h₂)
  | proj _ _ _ ihe =>
    cases e₂ <;> first | exact False.elim h₁ |
      (cases e₃ <;> first | exact False.elim h₂ |
        exact ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, ihe h₁.2.2 h₂.2.2⟩)

theorem propWhen_eq_of_pwBit_eq {p q : PropWhen}
    (h : ∀ φ : LevelParam → Nat, pwBit φ p = pwBit φ q) : p = q := by
  apply PropWhen.eq_of_holds
  intro φ
  have hφ := h φ
  unfold pwBit at hφ
  cases hp : p.holds φ <;> cases hq : q.holds φ <;> simp_all

theorem lvEqList_to_eval_eq :
    ∀ {us vs : List Level}, LvEqList us vs →
      us.length = vs.length ∧ ∀ φ : LevelParam → Nat, us.map (Level.eval φ) = vs.map (Level.eval φ)
  | [], [], _ => ⟨rfl, fun _ => rfl⟩
  | u :: ur, v :: vr, h => by
    have hhd : ∀ φ, u.eval φ = v.eval φ := fun φ => (h φ).1
    have htl : LvEqList ur vr := fun φ => (h φ).2
    obtain ⟨hlen, hev⟩ := lvEqList_to_eval_eq htl
    exact ⟨congrArg Nat.succ hlen, fun φ => by simp [hhd φ, hev φ]⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim (h (fun _ => 0))

theorem exprLvEq_to_exprEqPW {e₁ e₂ : KExpr} (h : ExprLvEq e₁ e₂) : ExprEqPW e₁ e₂ := by
  induction h with
  | bvar => rfl
  | fvar _ => rfl
  | sort hu => exact hu
  | const hus =>
    obtain ⟨hl, hev⟩ := lvEqList_to_eval_eq hus
    exact ⟨rfl, hl, hev⟩
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ iht ihb => exact ⟨iht, ihb, fun _ => rfl⟩
  | forallE _ _ iht ihb => exact ⟨iht, ihb, fun _ => rfl⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | lit => rfl
  | proj _ ih => exact ⟨rfl, rfl, ih⟩

/-- Depth-`0` `Tm` lifts monotonically in the local binder bound `k`. -/
theorem tm_weaken_k_zero {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F}
    {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {E : KExpr} {p : SourceValue F}
    (rep : Tm κ 0 Γ h k₁ E p) : Tm κ 0 Γ h k₂ E p := by
  induction rep generalizing k₂ with
  | bvarLocal cell hs hi => exact .bvarLocal cell hs (Nat.lt_of_lt_of_le hi hle)
  | bvarFree _ _ _ hd => exact absurd hd (by omega)
  | sort cell rl hu => exact .sort cell rl hu
  | const cell ra rls hus => exact .const cell ra rls hus
  | app cell _ _ ihf iha => exact .app cell (ihf hle) (iha hle)
  | lam cell _ _ rl iht ihb => exact .lam cell (iht hle) (ihb (Nat.add_le_add_right hle 1)) rl
  | forallE cell _ _ rl iht ihb =>
    exact .forallE cell (iht hle) (ihb (Nat.add_le_add_right hle 1)) rl
  | letE cell _ _ _ iht ihv ihb =>
    exact .letE cell (iht hle) (ihv hle) (ihb (Nat.add_le_add_right hle 1))
  | litNat cell rl hc => exact .litNat cell rl hc
  | litStr cell rb hs => exact .litStr cell rb hs
  | proj cell ra _ ihe => exact .proj cell ra (ihe hle)

/-- Any closed `TmC` representation and any `TmOExact` representation of the same heap pointer
under the same keying represent `ExprEqPW`-equivalent kernel expressions. -/
theorem tmC_tmOExact_exprEqPW {κ : _root_.Address → KKey} {h : Heap F} {e₁ e₂ : KExpr}
    {p : SourceValue F} (h₁ : TmC κ h e₁ p) (h₂ : TmOExact κ h e₂ p) : ExprEqPW e₁ e₂ := by
  obtain ⟨k, h₂k⟩ := h₂
  have ht1 : Tm κ 0 ghost0 h k e₁ p := tm_weaken_k_zero (Nat.zero_le k) (h₁ 0 ghost0)
  have ht2 : Tm κ 0 ghost0 h k e₂ p := h₂k.toTm
  exact exprLvEq_to_exprEqPW (Tm.det ht1 ht2)

theorem exprEqPW_getAppFn {e₁ e₂ : KExpr} (h : ExprEqPW e₁ e₂) :
    ExprEqPW e₁.getAppFn e₂.getAppFn := by
  induction e₁ generalizing e₂ with
  | app f a ihf _ =>
    cases e₂ with
    | app f' a' => exact ihf (e₂ := f') h.1
    | _ => exact False.elim h
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ =>
    cases e₂ <;> first | exact False.elim h | exact h

theorem exprEqPW_getAppArgs {e₁ e₂ : KExpr} (h : ExprEqPW e₁ e₂) :
    List.Forall₂ ExprEqPW e₁.getAppArgs e₂.getAppArgs := by
  have append_f2 : ∀ {l₁ l₂ r₁ r₂ : List KExpr},
      List.Forall₂ ExprEqPW l₁ l₂ → List.Forall₂ ExprEqPW r₁ r₂ →
      List.Forall₂ ExprEqPW (l₁ ++ r₁) (l₂ ++ r₂) := by
    intro l₁ l₂ r₁ r₂ hl hr
    induction hl with
    | nil => exact hr
    | cons hx _ ih => exact .cons hx ih
  induction e₁ generalizing e₂ with
  | app f a ihf _ =>
    cases e₂ with
    | app f' a' =>
      simp only [Expr.getAppArgs]
      exact append_f2 (ihf (e₂ := f') h.1) (.cons h.2 .nil)
    | _ => exact False.elim h
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ =>
    cases e₂ <;> first | exact False.elim h | exact .nil

theorem exprEqPW_consumeWrapper {find? : KKey → Option (ConstantInfo .anon)}
    {g₁ g₂ a₂ : KExpr} (heq : ExprEqPW g₁ g₂) (hc : consumeWrapper find? g₂ = some a₂) :
    ∃ a₁, consumeWrapper find? g₁ = some a₁ ∧ ExprEqPW a₁ a₂ := by
  unfold consumeWrapper at hc ⊢
  have hfn := exprEqPW_getAppFn heq
  have hargs := exprEqPW_getAppArgs heq
  cases hf2 : g₂.getAppFn with
  | const w ws₂ =>
    rw [hf2] at hfn hc
    cases hf1 : g₁.getAppFn with
    | const w₁ ws₁ =>
      rw [hf1] at hfn
      obtain ⟨rfl, -, -⟩ := hfn
      cases ha2 : g₂.getAppArgs with
      | nil => rw [ha2] at hc; cases hc
      | cons hd₂ tl₂ =>
        rw [ha2] at hc hargs
        cases ha1 : g₁.getAppArgs with
        | nil => rw [ha1] at hargs; cases hargs
        | cons hd₁ tl₁ =>
          rw [ha1] at hargs
          cases hargs with
          | cons hhd htl =>
            have hlen : tl₁.length = tl₂.length := htl.length_eq
            dsimp only at hc ⊢
            rw [hlen]
            by_cases hwa : (Ix.Kernel.Semantics.wrapperArity find? w₁ == some (tl₂.length + 1)) = true
            · simp only [hwa, ↓reduceIte, Option.some.injEq] at hc ⊢
              subst hc
              exact ⟨hd₁, rfl, hhd⟩
            · simp only [Bool.not_eq_true] at hwa
              simp only [hwa, Bool.false_eq_true, ↓reduceIte] at hc
              cases hc
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ =>
      rw [hf1] at hfn; exact False.elim hfn
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ =>
    rw [hf2] at hc; cases hc

theorem exprEqPW_hasFvar {e₁ e₂ : KExpr} (h : ExprEqPW e₁ e₂) : e₁.hasFvar = e₂.hasFvar := by
  induction e₁ generalizing e₂ with
  | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ =>
    cases e₂ <;> first | exact False.elim h | rfl
  | app _ _ ihf iha =>
    cases e₂ with
    | app f' a' => simp [Expr.hasFvar, ihf (e₂ := f') h.1, iha (e₂ := a') h.2]
    | _ => exact False.elim h
  | lam _ _ _ iht ihb =>
    cases e₂ with
    | lam t' b' _ => simp [Expr.hasFvar, iht (e₂ := t') h.1, ihb (e₂ := b') h.2.1]
    | _ => exact False.elim h
  | forallE _ _ _ iht ihb =>
    cases e₂ with
    | forallE t' b' _ => simp [Expr.hasFvar, iht (e₂ := t') h.1, ihb (e₂ := b') h.2.1]
    | _ => exact False.elim h
  | letE _ _ _ _ iht ihv ihb =>
    cases e₂ with
    | letE t' v' b' _ =>
      simp [Expr.hasFvar, iht (e₂ := t') h.1, ihv (e₂ := v') h.2.1, ihb (e₂ := b') h.2.2]
    | _ => exact False.elim h
  | proj _ _ _ ihe =>
    cases e₂ with
    | proj _ _ e' => exact ihe (e₂ := e') h.2.2
    | _ => exact False.elim h

theorem hasFvar_false_consumeWrapper {find? : KKey → Option (ConstantInfo .anon)}
    {t a : KExpr} (hfv : t.hasFvar = false) (hc : consumeWrapper find? t = some a) :
    a.hasFvar = false := by
  have hargs : ∀ e : KExpr, e.hasFvar = false → ∀ x ∈ e.getAppArgs, x.hasFvar = false := by
    intro e
    induction e with
    | app f x ihf ihx =>
      intro h y hy
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
      simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact ihf h.1 y hy
      · exact h.2
    | _ => intro _ _ hy; simp [Expr.getAppArgs] at hy
  unfold consumeWrapper at hc
  cases hfn : t.getAppFn with
  | const w ws =>
    rw [hfn] at hc
    cases ha : t.getAppArgs with
    | nil => rw [ha] at hc; cases hc
    | cons hd tl =>
      rw [ha] at hc
      dsimp only at hc
      by_cases hwa : (Ix.Kernel.Semantics.wrapperArity find? w == some (tl.length + 1)) = true
      · simp only [hwa, ↓reduceIte, Option.some.injEq] at hc
        subst hc
        exact hargs t hfv hd (by rw [ha]; exact List.mem_cons_self)
      · simp only [Bool.not_eq_true] at hwa
        simp only [hwa, Bool.false_eq_true, ↓reduceIte] at hc
        cases hc
  | _ => rw [hfn] at hc; cases hc

private theorem forall₂_eval_eq_of_map {us₁ us₂ vs : List Level}
    (hlen : us₁.length = us₂.length)
    (hev : ∀ φ : LevelParam → Nat, us₁.map (Level.eval φ) = us₂.map (Level.eval φ))
    (h2 : Forall₂ (fun u v => ∀ φ : LevelParam → Nat, u.eval φ = v.eval φ) us₂ vs) :
    Forall₂ (fun u v => ∀ φ : LevelParam → Nat, u.eval φ = v.eval φ) us₁ vs := by
  induction us₁ generalizing us₂ vs with
  | nil =>
    cases us₂ with
    | nil => cases h2; exact .nil
    | cons _ _ => simp at hlen
  | cons u₁ ur₁ ih =>
    cases us₂ with
    | nil => simp at hlen
    | cons u₂ ur₂ =>
      cases h2 with
      | cons hhd htl =>
        refine .cons (fun φ => ?_) (ih (Nat.succ.inj hlen) (fun φ => ?_) htl)
        · have hφ := hev φ; simp only [List.map_cons, List.cons.injEq] at hφ
          exact hφ.1.trans (hhd φ)
        · have hφ := hev φ; simp only [List.map_cons, List.cons.injEq] at hφ
          exact hφ.2

mutual

/-- Left-transport of `WrapRel find?` along `ExprEqPW` on fvar-free generated terms. -/
theorem wrapRel_of_exprEqPW_left {find? : KKey → Option (ConstantInfo .anon)} :
    ∀ {g₁ g₂ d : KExpr}, WrapRel find? g₂ d → g₁.hasFvar = false → ExprEqPW g₁ g₂ →
      WrapRel find? g₁ d
  | g₁, _, _, .bvar i, _, heq => by
    cases g₁ with
    | bvar j => simp only [ExprEqPW] at heq; subst heq; exact .bvar j
    | _ => exact False.elim heq
  | g₁, _, _, .fvar _, hfv, heq => by
    cases g₁ <;> first | exact False.elim heq | simp [Expr.hasFvar] at hfv
  | g₁, _, _, .sort huv, _, heq => by
    cases g₁ <;> first | exact False.elim heq | exact .sort (fun φ => (heq φ).trans (huv φ))
  | g₁, _, _, .const hls, _, heq => by
    cases g₁ with
    | const n₁ us₁ =>
      obtain ⟨rfl, hlen, hev⟩ := heq
      exact .const (forall₂_eval_eq_of_map hlen hev hls)
    | _ => exact False.elim heq
  | g₁, _, _, .lit l, _, heq => by
    cases g₁ with
    | lit l' => simp only [ExprEqPW] at heq; subst heq; exact .lit l'
    | _ => exact False.elim heq
  | g₁, _, _, .app hwf hwa, hfv, heq => by
    cases g₁ with
    | app f₁ a₁ =>
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
      exact .app (wrapRel_of_exprEqPW_left hwf hfv.1 heq.1)
        (wrapRel_of_exprEqPW_left hwa hfv.2 heq.2)
    | _ => exact False.elim heq
  | g₁, _, _, .lam hpw hwt hwb, hfv, heq => by
    cases g₁ with
    | lam t₁ b₁ m₁ =>
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
      exact .lam ((propWhen_eq_of_pwBit_eq heq.2.2).trans hpw)
        (wrapDom_of_exprEqPW_left hwt hfv.1 heq.1)
        (wrapRel_of_exprEqPW_left hwb hfv.2 heq.2.1)
    | _ => exact False.elim heq
  | g₁, _, _, .forallE hpw hwt hwb, hfv, heq => by
    cases g₁ with
    | forallE t₁ b₁ m₁ =>
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
      exact .forallE ((propWhen_eq_of_pwBit_eq heq.2.2).trans hpw)
        (wrapDom_of_exprEqPW_left hwt hfv.1 heq.1)
        (wrapRel_of_exprEqPW_left hwb hfv.2 heq.2.1)
    | _ => exact False.elim heq
  | g₁, _, _, .letE hwt hwv hwb, hfv, heq => by
    cases g₁ with
    | letE t₁ v₁ b₁ _ =>
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
      exact .letE (wrapRel_of_exprEqPW_left hwt hfv.1.1 heq.1)
        (wrapRel_of_exprEqPW_left hwv hfv.1.2 heq.2.1)
        (wrapRel_of_exprEqPW_left hwb hfv.2 heq.2.2)
    | _ => exact False.elim heq
  | g₁, _, _, .proj hwe, hfv, heq => by
    cases g₁ with
    | proj s₁ i₁ e₁ =>
      obtain ⟨rfl, rfl, he⟩ := heq
      exact .proj (wrapRel_of_exprEqPW_left hwe hfv he)
    | _ => exact False.elim heq
  | _, _, _, .zeta hwz, hfv, heq =>
    .zeta (wrapRel_of_exprEqPW_left hwz hfv heq)

/-- Left-transport of `WrapDom find?` along `ExprEqPW` on fvar-free generated domains. -/
theorem wrapDom_of_exprEqPW_left {find? : KKey → Option (ConstantInfo .anon)} :
    ∀ {t₁ t₂ t' : KExpr}, WrapDom find? t₂ t' → t₁.hasFvar = false → ExprEqPW t₁ t₂ →
      WrapDom find? t₁ t'
  | _, _, _, .keep hwr, hfv, heq => .keep (wrapRel_of_exprEqPW_left hwr hfv heq)
  | _, _, _, .consume hc hrest, hfv, heq => by
    obtain ⟨a₁, hc₁, ha⟩ := exprEqPW_consumeWrapper heq hc
    exact .consume hc₁ (wrapDom_of_exprEqPW_left hrest (hasFvar_false_consumeWrapper hfv hc₁) ha)

end

theorem exprEqPW_instantiateLevelParams_congr {ks : List LevelParam} {us₁ us₂ : List Level}
    (hlen : us₁.length = us₂.length)
    (hev : ∀ φ : LevelParam → Nat, us₁.map (Level.eval φ) = us₂.map (Level.eval φ))
    {e₁ e₂ : KExpr} (heq : ExprEqPW e₁ e₂) :
    ExprEqPW (e₁.instantiateLevelParams ks us₁) (e₂.instantiateLevelParams ks us₂) := by
  have hsubFn : ∀ (φ : LevelParam → Nat) (p : LevelParam),
      Level.substFn φ ks us₁ p = Level.substFn φ ks us₂ p := by
    intro φ p
    induction ks generalizing us₁ us₂ with
    | nil => rfl
    | cons k ks ih =>
      cases us₁ with
      | nil =>
        cases us₂ with
        | nil => rfl
        | cons _ _ => simp at hlen
      | cons u₁ ur₁ =>
        cases us₂ with
        | nil => simp at hlen
        | cons u₂ ur₂ =>
          have hφ := hev φ
          simp only [List.map_cons, List.cons.injEq] at hφ
          simp only [Level.substFn]
          split
          · exact hφ.1
          · exact ih (Nat.succ.inj hlen) (fun ψ => by
              have hψ := hev ψ; simp only [List.map_cons, List.cons.injEq] at hψ; exact hψ.2)
  have hlvl : ∀ {l₁ l₂ : Level}, (∀ φ, l₁.eval φ = l₂.eval φ) →
      ∀ φ, (Level.subst ks us₁ l₁).eval φ = (Level.subst ks us₂ l₂).eval φ := by
    intro l₁ l₂ hl φ
    rw [Level.eval_subst, Level.eval_subst, hl]
    rw [funext (hsubFn φ)]
  induction e₁ generalizing e₂ with
  | bvar _ =>
    cases e₂ <;> first | exact False.elim heq | exact heq
  | fvar _ _ =>
    cases e₂ <;> first | exact False.elim heq | exact heq
  | sort _ =>
    cases e₂ <;> first | exact False.elim heq | exact hlvl heq
  | const n₁ ls₁ =>
    cases e₂ with
    | const n₂ ls₂ =>
      obtain ⟨rfl, hll, hlev⟩ := heq
      refine ⟨rfl, by simp [hll], fun φ => ?_⟩
      simp only [List.map_map]
      apply List.ext_getElem (by simp [hll])
      intro i h1 h2
      simp only [List.getElem_map, Function.comp_apply]
      apply hlvl
      intro ψ
      have hψ := congrArg (fun l => l[i]?) (hlev ψ)
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by simpa using h1),
        List.getElem?_eq_getElem (by simpa using h2), Option.map_some, Option.some.injEq] at hψ
      exact hψ
    | _ => exact False.elim heq
  | app _ _ ihf iha =>
    cases e₂ <;> first | exact False.elim heq | exact ⟨ihf heq.1, iha heq.2⟩
  | lam _ _ _ iht ihb =>
    cases e₂ with
    | lam _ _ _ =>
      refine ⟨iht heq.1, ihb heq.2.1, fun φ => ?_⟩
      have hpw := propWhen_eq_of_pwBit_eq heq.2.2
      simp only [pwBit, Level.holds_substPW, hpw]
      have hfn : Level.substFn φ ks us₁ = Level.substFn φ ks us₂ := funext (hsubFn φ)
      rw [hfn]
    | _ => exact False.elim heq
  | forallE _ _ _ iht ihb =>
    cases e₂ with
    | forallE _ _ _ =>
      refine ⟨iht heq.1, ihb heq.2.1, fun φ => ?_⟩
      have hpw := propWhen_eq_of_pwBit_eq heq.2.2
      simp only [pwBit, Level.holds_substPW, hpw]
      have hfn : Level.substFn φ ks us₁ = Level.substFn φ ks us₂ := funext (hsubFn φ)
      rw [hfn]
    | _ => exact False.elim heq
  | letE _ _ _ _ iht ihv ihb =>
    cases e₂ <;> first | exact False.elim heq | exact ⟨iht heq.1, ihv heq.2.1, ihb heq.2.2⟩
  | lit _ =>
    cases e₂ <;> first | exact False.elim heq | exact heq
  | proj _ _ _ ihe =>
    cases e₂ with
    | proj _ _ _ => exact ⟨heq.1, heq.2.1, ihe heq.2.2⟩
    | _ => exact False.elim heq

theorem exprEqPW_exprInstLevels_instantiateLevelParams (us : List Level) :
    ∀ e : KExpr, ExprEqPW (exprInstLevels us e) (e.instantiateLevelParams (List.range us.length) us) := by
  intro e
  cases us with
  | nil =>
    simp only [exprInstLevels, List.isEmpty_nil, ↓reduceIte, List.length_nil, List.range_zero]
    have hnil : ∀ x : KExpr, x.instantiateLevelParams [] [] = x := by
      intro x
      induction x with
      | bvar _ | lit _ => rfl
      | fvar _ _ ih => simp [Expr.instantiateLevelParams, ih]
      | sort u =>
        simp only [Expr.instantiateLevelParams]; congr 1
        induction u with
        | zero => rfl
        | succ _ ih => simp [Level.subst, ih]
        | max _ _ ih1 ih2 => simp [Level.subst, ih1, ih2]
        | imax _ _ ih1 ih2 => simp [Level.subst, ih1, ih2]
        | param _ => rfl
      | const _ ls =>
        simp only [Expr.instantiateLevelParams]; congr 1
        refine List.map_id'' (fun u => ?_) ls
        induction u with
        | zero => rfl
        | succ _ ih => simp [Level.subst, ih]
        | max _ _ ih1 ih2 => simp [Level.subst, ih1, ih2]
        | imax _ _ ih1 ih2 => simp [Level.subst, ih1, ih2]
        | param _ => rfl
      | app _ _ ihf iha => simp [Expr.instantiateLevelParams, ihf, iha]
      | lam _ _ m iht ihb =>
        simp only [Expr.instantiateLevelParams, iht, ihb]
        have hpw : Level.substPW [] [] m.pw = m.pw :=
          PropWhen.eq_of_holds fun φ => by simp [Level.holds_substPW, Level.substFn]
        simp [hpw]
      | forallE _ _ m iht ihb =>
        simp only [Expr.instantiateLevelParams, iht, ihb]
        have hpw : Level.substPW [] [] m.pw = m.pw :=
          PropWhen.eq_of_holds fun φ => by simp [Level.holds_substPW, Level.substFn]
        simp [hpw]
      | letE _ _ _ _ iht ihv ihb => simp [Expr.instantiateLevelParams, iht, ihv, ihb]
      | proj _ _ _ ih => simp [Expr.instantiateLevelParams, ih]
    rw [hnil]
    exact ExprEqPW.refl e
  | cons u us' =>
    simp only [exprInstLevels, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    induction e with
    | bvar _ | lit _ => exact ExprEqPW.refl _
    | fvar _ _ _ => rfl
    | sort l => exact fun φ => eval_substLevel_eq_subst φ l (u :: us')
    | const _ ls =>
      refine ⟨rfl, by simp [substLevelList], fun φ => ?_⟩
      simp only [substLevelList, List.map_map]
      apply List.map_congr_left
      intro l _
      exact eval_substLevel_eq_subst φ l (u :: us')
    | app _ _ ihf iha => exact ⟨ihf, iha⟩
    | lam _ _ _ iht ihb => exact ⟨iht, ihb, fun _ => rfl⟩
    | forallE _ _ _ iht ihb => exact ⟨iht, ihb, fun _ => rfl⟩
    | letE _ _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
    | proj _ _ _ ih => exact ⟨rfl, rfl, ih⟩

/-- Helper: `invPosOf lpsR (exprInstLevels us e)` is `ExprEqPW`-equivalent to
`e.instantiateLevelParams (List.range us.length) (us.map (invPosLevel lpsR))` when `e`'s level
parameters lie in `List.range us.length`. -/
theorem exprEqPW_invPosOf_exprInstLevels (lpsR : List LevelParam) (us : List Level) {e : KExpr}
    (hlpd : e.allLevelParamsDefined (List.range us.length) = true) :
    ExprEqPW (invPosOf lpsR (exprInstLevels us e))
      (e.instantiateLevelParams (List.range us.length) (us.map (invPosLevel lpsR))) := by
  have h1 : ExprEqPW (invPosOf lpsR (exprInstLevels us e))
      (invPosOf lpsR (e.instantiateLevelParams (List.range us.length) us)) :=
    exprEqPW_instantiateLevelParams_congr rfl (fun _ => rfl)
      (exprEqPW_exprInstLevels_instantiateLevelParams us e)
  have h2 : invPosOf lpsR (e.instantiateLevelParams (List.range us.length) us) =
      e.instantiateLevelParams (List.range us.length) (us.map (invPosLevel lpsR)) := by
    unfold invPosOf invPosLevel
    have hcomp : ∀ x : KExpr, x.allLevelParamsDefined (List.range us.length) = true →
        (x.instantiateLevelParams (List.range us.length) us).instantiateLevelParams
          (List.range lpsR.length) (lpsR.map .param) =
        x.instantiateLevelParams (List.range us.length)
          (us.map (Level.subst (List.range lpsR.length) (lpsR.map .param))) := by
      have hl : ∀ l : Level, l.allParamsDefined (List.range us.length) = true →
          Level.subst (List.range lpsR.length) (lpsR.map .param)
            (Level.subst (List.range us.length) us l) =
          Level.subst (List.range us.length)
            (us.map (Level.subst (List.range lpsR.length) (lpsR.map .param))) l := by
        intro l
        induction l with
        | zero => intro _; rfl
        | succ u ih => intro h; exact congrArg Level.succ (ih h)
        | max a b iha ihb =>
          intro h; simp only [Level.allParamsDefined, Bool.and_eq_true] at h
          exact congrArg₂ Level.max (iha h.1) (ihb h.2)
        | imax a b iha ihb =>
          intro h; simp only [Level.allParamsDefined, Bool.and_eq_true] at h
          exact congrArg₂ Level.imax (iha h.1) (ihb h.2)
        | param i =>
          intro h
          simp only [Level.allParamsDefined, List.contains_iff_mem, List.mem_range] at h
          have hg1 := InferAux.getElem?_eq_subst_go_range (us := us) h
          have hl2 : (us.map (Level.subst (List.range lpsR.length) (lpsR.map .param))).length =
              us.length := by simp
          have hg2 := InferAux.getElem?_eq_subst_go_range
            (us := us.map (Level.subst (List.range lpsR.length) (lpsR.map .param))) (hl2.symm ▸ h)
          have hg2' : (us.map (Level.subst (List.range lpsR.length) (lpsR.map .param)))[i]? =
              some (Level.subst.go (List.range us.length)
                (us.map (Level.subst (List.range lpsR.length) (lpsR.map .param))) i) := by
            simpa only [hl2] using hg2
          rw [List.getElem?_eq_getElem h] at hg1
          rw [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some] at hg2'
          change Level.subst (List.range lpsR.length) (lpsR.map .param)
              (Level.subst.go (List.range us.length) us i) =
            Level.subst.go (List.range us.length)
              (us.map (Level.subst (List.range lpsR.length) (lpsR.map .param))) i
          rw [← Option.some.inj hg1, ← Option.some.inj hg2']
      intro x
      induction x with
      | bvar _ | lit _ => intro _; rfl
      | fvar _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
      | sort l => intro h; simp [Expr.instantiateLevelParams, hl l h]
      | const _ ls =>
        intro h
        simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
        simp only [Expr.instantiateLevelParams, List.map_map]
        congr 1; apply List.map_congr_left
        intro l hlm; exact hl l (h l hlm)
      | app _ _ ihf iha =>
        intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
        simp [Expr.instantiateLevelParams, ihf h.1, iha h.2]
      | lam _ _ m iht ihb =>
        intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
        simp only [Expr.instantiateLevelParams, iht h.1.1, ihb h.1.2]
        congr 1
        have hpw : Level.substPW (List.range lpsR.length) (lpsR.map .param)
            (Level.substPW (List.range us.length) us m.pw) =
            Level.substPW (List.range us.length)
              (us.map (Level.subst (List.range lpsR.length) (lpsR.map .param))) m.pw := by
          apply PropWhen.eq_of_holds; intro φ
          rw [Level.holds_substPW, Level.holds_substPW, Level.holds_substPW]
          apply PropWhen.holds_ext h.2
          intro i hi; simp only [List.mem_range] at hi
          have hlm : (us.map (Level.subst (List.range lpsR.length) (lpsR.map .param))).length =
              us.length := by simp
          have hr1 := substFn_range (Level.substFn φ (List.range lpsR.length) (lpsR.map .param)) us hi
          have hr2 := substFn_range φ
            (us.map (Level.subst (List.range lpsR.length) (lpsR.map .param))) (hlm.symm ▸ hi)
          have hr2' : Level.substFn φ (List.range us.length)
              (us.map (Level.subst (List.range lpsR.length) (lpsR.map .param))) i =
              ((us.map (Level.subst (List.range lpsR.length) (lpsR.map .param)))[i]'(hlm.symm ▸ hi)).eval φ := by
            simpa only [hlm] using hr2
          rw [hr1, hr2', List.getElem_map, Level.eval_subst]
        simp [hpw]
      | forallE _ _ m iht ihb =>
        intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
        simp only [Expr.instantiateLevelParams, iht h.1.1, ihb h.1.2]
        congr 1
        have hpw : Level.substPW (List.range lpsR.length) (lpsR.map .param)
            (Level.substPW (List.range us.length) us m.pw) =
            Level.substPW (List.range us.length)
              (us.map (Level.subst (List.range lpsR.length) (lpsR.map .param))) m.pw := by
          apply PropWhen.eq_of_holds; intro φ
          rw [Level.holds_substPW, Level.holds_substPW, Level.holds_substPW]
          apply PropWhen.holds_ext h.2
          intro i hi; simp only [List.mem_range] at hi
          have hlm : (us.map (Level.subst (List.range lpsR.length) (lpsR.map .param))).length =
              us.length := by simp
          have hr1 := substFn_range (Level.substFn φ (List.range lpsR.length) (lpsR.map .param)) us hi
          have hr2 := substFn_range φ
            (us.map (Level.subst (List.range lpsR.length) (lpsR.map .param))) (hlm.symm ▸ hi)
          have hr2' : Level.substFn φ (List.range us.length)
              (us.map (Level.subst (List.range lpsR.length) (lpsR.map .param))) i =
              ((us.map (Level.subst (List.range lpsR.length) (lpsR.map .param)))[i]'(hlm.symm ▸ hi)).eval φ := by
            simpa only [hlm] using hr2
          rw [hr1, hr2', List.getElem_map, Level.eval_subst]
        simp [hpw]
      | letE _ _ _ _ iht ihv ihb =>
        intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
        simp [Expr.instantiateLevelParams, iht h.1.1, ihv h.1.2, ihb h.2]
      | proj _ _ _ ih => intro h; simp [Expr.instantiateLevelParams, ih h]
    exact hcomp e hlpd
  rw [← h2]; exact h1

/-! ### `ExprEqPW` compatibility with expression & telescope operations -/

theorem exprEqPW_liftLooseBVars (n : Nat) :
    ∀ {e₁ e₂ : KExpr} (c : Nat), ExprEqPW e₁ e₂ →
      ExprEqPW (e₁.liftLooseBVars n c) (e₂.liftLooseBVars n c)
  | .bvar i, .bvar j, c, h => by
    simp only [ExprEqPW] at h; subst h; exact ExprEqPW.refl _
  | .fvar i _, .fvar j _, _, h => h
  | .sort _, .sort _, _, h => h
  | .const _ _, .const _ _, _, h => h
  | .app _ _, .app _ _, c, h => ⟨exprEqPW_liftLooseBVars n c h.1, exprEqPW_liftLooseBVars n c h.2⟩
  | .lam _ _ _, .lam _ _ _, c, h =>
    ⟨exprEqPW_liftLooseBVars n c h.1, exprEqPW_liftLooseBVars n (c + 1) h.2.1, h.2.2⟩
  | .forallE _ _ _, .forallE _ _ _, c, h =>
    ⟨exprEqPW_liftLooseBVars n c h.1, exprEqPW_liftLooseBVars n (c + 1) h.2.1, h.2.2⟩
  | .letE _ _ _ _, .letE _ _ _ _, c, h =>
    ⟨exprEqPW_liftLooseBVars n c h.1, exprEqPW_liftLooseBVars n c h.2.1,
      exprEqPW_liftLooseBVars n (c + 1) h.2.2⟩
  | .lit _, .lit _, _, h => h
  | .proj _ _ _, .proj _ _ _, c, h => ⟨h.1, h.2.1, exprEqPW_liftLooseBVars n c h.2.2⟩
  | .bvar _, .fvar _ _, _, h | .bvar _, .sort _, _, h | .bvar _, .const _ _, _, h
  | .bvar _, .app _ _, _, h | .bvar _, .lam _ _ _, _, h | .bvar _, .forallE _ _ _, _, h
  | .bvar _, .letE _ _ _ _, _, h | .bvar _, .lit _, _, h | .bvar _, .proj _ _ _, _, h
  | .fvar _ _, .bvar _, _, h | .fvar _ _, .sort _, _, h | .fvar _ _, .const _ _, _, h
  | .fvar _ _, .app _ _, _, h | .fvar _ _, .lam _ _ _, _, h | .fvar _ _, .forallE _ _ _, _, h
  | .fvar _ _, .letE _ _ _ _, _, h | .fvar _ _, .lit _, _, h | .fvar _ _, .proj _ _ _, _, h
  | .sort _, .bvar _, _, h | .sort _, .fvar _ _, _, h | .sort _, .const _ _, _, h
  | .sort _, .app _ _, _, h | .sort _, .lam _ _ _, _, h | .sort _, .forallE _ _ _, _, h
  | .sort _, .letE _ _ _ _, _, h | .sort _, .lit _, _, h | .sort _, .proj _ _ _, _, h
  | .const _ _, .bvar _, _, h | .const _ _, .fvar _ _, _, h | .const _ _, .sort _, _, h
  | .const _ _, .app _ _, _, h | .const _ _, .lam _ _ _, _, h | .const _ _, .forallE _ _ _, _, h
  | .const _ _, .letE _ _ _ _, _, h | .const _ _, .lit _, _, h | .const _ _, .proj _ _ _, _, h
  | .app _ _, .bvar _, _, h | .app _ _, .fvar _ _, _, h | .app _ _, .sort _, _, h
  | .app _ _, .const _ _, _, h | .app _ _, .lam _ _ _, _, h | .app _ _, .forallE _ _ _, _, h
  | .app _ _, .letE _ _ _ _, _, h | .app _ _, .lit _, _, h | .app _ _, .proj _ _ _, _, h
  | .lam _ _ _, .bvar _, _, h | .lam _ _ _, .fvar _ _, _, h | .lam _ _ _, .sort _, _, h
  | .lam _ _ _, .const _ _, _, h | .lam _ _ _, .app _ _, _, h | .lam _ _ _, .forallE _ _ _, _, h
  | .lam _ _ _, .letE _ _ _ _, _, h | .lam _ _ _, .lit _, _, h | .lam _ _ _, .proj _ _ _, _, h
  | .forallE _ _ _, .bvar _, _, h | .forallE _ _ _, .fvar _ _, _, h | .forallE _ _ _, .sort _, _, h
  | .forallE _ _ _, .const _ _, _, h | .forallE _ _ _, .app _ _, _, h | .forallE _ _ _, .lam _ _ _, _, h
  | .forallE _ _ _, .letE _ _ _ _, _, h | .forallE _ _ _, .lit _, _, h | .forallE _ _ _, .proj _ _ _, _, h
  | .letE _ _ _ _, .bvar _, _, h | .letE _ _ _ _, .fvar _ _, _, h | .letE _ _ _ _, .sort _, _, h
  | .letE _ _ _ _, .const _ _, _, h | .letE _ _ _ _, .app _ _, _, h | .letE _ _ _ _, .lam _ _ _, _, h
  | .letE _ _ _ _, .forallE _ _ _, _, h | .letE _ _ _ _, .lit _, _, h | .letE _ _ _ _, .proj _ _ _, _, h
  | .lit _, .bvar _, _, h | .lit _, .fvar _ _, _, h | .lit _, .sort _, _, h
  | .lit _, .const _ _, _, h | .lit _, .app _ _, _, h | .lit _, .lam _ _ _, _, h
  | .lit _, .forallE _ _ _, _, h | .lit _, .letE _ _ _ _, _, h | .lit _, .proj _ _ _, _, h
  | .proj _ _ _, .bvar _, _, h | .proj _ _ _, .fvar _ _, _, h | .proj _ _ _, .sort _, _, h
  | .proj _ _ _, .const _ _, _, h | .proj _ _ _, .app _ _, _, h | .proj _ _ _, .lam _ _ _, _, h
  | .proj _ _ _, .forallE _ _ _, _, h | .proj _ _ _, .letE _ _ _ _, _, h | .proj _ _ _, .lit _, _, h =>
    False.elim h

theorem exprEqPW_instantiate1Lift {v₁ v₂ : KExpr} (hv : ExprEqPW v₁ v₂) :
    ∀ {e₁ e₂ : KExpr} (j : Nat), ExprEqPW e₁ e₂ →
      ExprEqPW (e₁.instantiate1Lift v₁ j) (e₂.instantiate1Lift v₂ j) := by
  intro e₁
  induction e₁ with
  | bvar i =>
    intro e₂ j h
    cases e₂ with
    | bvar i' =>
      simp only [ExprEqPW] at h; subst h
      simp only [Expr.instantiate1Lift]
      split
      · exact exprEqPW_liftLooseBVars j 0 hv
      · split <;> exact ExprEqPW.refl _
    | _ => exact False.elim h
  | fvar _ _ =>
    intro e₂ _ h; cases e₂ <;> first | exact False.elim h | exact h
  | sort _ =>
    intro e₂ _ h; cases e₂ <;> first | exact False.elim h | exact h
  | const _ _ =>
    intro e₂ _ h; cases e₂ <;> first | exact False.elim h | exact h
  | app _ _ ihf iha =>
    intro e₂ j h; cases e₂ <;> first | exact False.elim h | exact ⟨ihf j h.1, iha j h.2⟩
  | lam _ _ _ iht ihb =>
    intro e₂ j h
    cases e₂ <;> first | exact False.elim h | exact ⟨iht j h.1, ihb (j + 1) h.2.1, h.2.2⟩
  | forallE _ _ _ iht ihb =>
    intro e₂ j h
    cases e₂ <;> first | exact False.elim h | exact ⟨iht j h.1, ihb (j + 1) h.2.1, h.2.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro e₂ j h
    cases e₂ <;> first | exact False.elim h | exact ⟨iht j h.1, ihv j h.2.1, ihb (j + 1) h.2.2⟩
  | lit _ =>
    intro e₂ _ h; cases e₂ <;> first | exact False.elim h | exact h
  | proj _ _ _ ihe =>
    intro e₂ j h
    cases e₂ <;> first | exact False.elim h | exact ⟨h.1, h.2.1, ihe j h.2.2⟩

theorem exprEqPW_instantiate1 {v₁ v₂ : KExpr} (hv : ExprEqPW v₁ v₂) :
    ∀ {e₁ e₂ : KExpr} (j : Nat), ExprEqPW e₁ e₂ →
      ExprEqPW (e₁.instantiate1 v₁ j) (e₂.instantiate1 v₂ j) := by
  intro e₁
  induction e₁ with
  | bvar i =>
    intro e₂ j h
    cases e₂ with
    | bvar i' =>
      simp only [ExprEqPW] at h; subst h
      simp only [Expr.instantiate1]
      split
      · exact hv
      · split <;> exact ExprEqPW.refl _
    | _ => exact False.elim h
  | fvar _ _ =>
    intro e₂ _ h; cases e₂ <;> first | exact False.elim h | exact h
  | sort _ =>
    intro e₂ _ h; cases e₂ <;> first | exact False.elim h | exact h
  | const _ _ =>
    intro e₂ _ h; cases e₂ <;> first | exact False.elim h | exact h
  | app _ _ ihf iha =>
    intro e₂ j h; cases e₂ <;> first | exact False.elim h | exact ⟨ihf j h.1, iha j h.2⟩
  | lam _ _ _ iht ihb =>
    intro e₂ j h
    cases e₂ <;> first | exact False.elim h | exact ⟨iht j h.1, ihb (j + 1) h.2.1, h.2.2⟩
  | forallE _ _ _ iht ihb =>
    intro e₂ j h
    cases e₂ <;> first | exact False.elim h | exact ⟨iht j h.1, ihb (j + 1) h.2.1, h.2.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro e₂ j h
    cases e₂ <;> first | exact False.elim h | exact ⟨iht j h.1, ihv j h.2.1, ihb (j + 1) h.2.2⟩
  | lit _ =>
    intro e₂ _ h; cases e₂ <;> first | exact False.elim h | exact h
  | proj _ _ _ ihe =>
    intro e₂ j h
    cases e₂ <;> first | exact False.elim h | exact ⟨h.1, h.2.1, ihe j h.2.2⟩

theorem exprEqPW_abstractRange (d k : Nat) :
    ∀ {e₁ e₂ : KExpr} (c : Nat), ExprEqPW e₁ e₂ →
      ExprEqPW (e₁.abstractRange d k c) (e₂.abstractRange d k c) := by
  intro e₁
  induction e₁ with
  | bvar _ => intro e₂ _ h; cases e₂ <;> first | exact False.elim h | exact h
  | fvar i _ =>
    intro e₂ c h
    cases e₂ with
    | fvar j _ =>
      simp only [ExprEqPW] at h; subst h
      simp only [Expr.abstractRange]
      split <;> rfl
    | _ => exact False.elim h
  | sort _ => intro e₂ _ h; cases e₂ <;> first | exact False.elim h | exact h
  | const _ _ => intro e₂ _ h; cases e₂ <;> first | exact False.elim h | exact h
  | app _ _ ihf iha =>
    intro e₂ c h; cases e₂ <;> first | exact False.elim h | exact ⟨ihf c h.1, iha c h.2⟩
  | lam _ _ _ iht ihb =>
    intro e₂ c h
    cases e₂ <;> first | exact False.elim h | exact ⟨iht c h.1, ihb (c + 1) h.2.1, h.2.2⟩
  | forallE _ _ _ iht ihb =>
    intro e₂ c h
    cases e₂ <;> first | exact False.elim h | exact ⟨iht c h.1, ihb (c + 1) h.2.1, h.2.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro e₂ c h
    cases e₂ <;> first | exact False.elim h | exact ⟨iht c h.1, ihv c h.2.1, ihb (c + 1) h.2.2⟩
  | lit _ => intro e₂ _ h; cases e₂ <;> first | exact False.elim h | exact h
  | proj _ _ _ ihe =>
    intro e₂ c h
    cases e₂ <;> first | exact False.elim h | exact ⟨h.1, h.2.1, ihe c h.2.2⟩

theorem exprEqPW_mkAppN {f₁ f₂ : KExpr} {as₁ as₂ : List KExpr}
    (hf : ExprEqPW f₁ f₂) (has : List.Forall₂ ExprEqPW as₁ as₂) :
    ExprEqPW (Expr.mkAppN f₁ as₁) (Expr.mkAppN f₂ as₂) := by
  induction has generalizing f₁ f₂ with
  | nil => exact hf
  | cons ha _ ih => exact ih ⟨hf, ha⟩

theorem exprEqPW_instPisWith {as₁ as₂ : List KExpr} {e₁ e₂ r₁ : KExpr}
    (has : List.Forall₂ ExprEqPW as₁ as₂) (he : ExprEqPW e₁ e₂)
    (hr : instPisWith as₁ e₁ = some r₁) :
    ∃ r₂, instPisWith as₂ e₂ = some r₂ ∧ ExprEqPW r₁ r₂ := by
  induction has generalizing e₁ e₂ with
  | nil =>
    injection hr with hr; subst hr
    exact ⟨e₂, rfl, he⟩
  | cons ha _ ih =>
    cases e₁ with
    | forallE d₁ b₁ _ =>
      cases e₂ with
      | forallE d₂ b₂ _ =>
        exact ih (exprEqPW_instantiate1 ha 0 he.2.1) hr
      | _ => exact False.elim he
    | _ => simp [instPisWith] at hr

theorem exprEqPW_abstract1 (d : Nat) :
    ∀ {e₁ e₂ : KExpr} (c : Nat), ExprEqPW e₁ e₂ →
      ExprEqPW (e₁.abstract1 d c) (e₂.abstract1 d c) := by
  intro e₁
  induction e₁ with
  | bvar _ => intro e₂ _ h; cases e₂ <;> first | exact False.elim h | exact h
  | fvar i _ =>
    intro e₂ c h
    cases e₂ with
    | fvar j _ =>
      simp only [ExprEqPW] at h; subst h
      simp only [Expr.abstract1]
      split <;> rfl
    | _ => exact False.elim h
  | sort _ => intro e₂ _ h; cases e₂ <;> first | exact False.elim h | exact h
  | const _ _ => intro e₂ _ h; cases e₂ <;> first | exact False.elim h | exact h
  | app _ _ ihf iha =>
    intro e₂ c h; cases e₂ <;> first | exact False.elim h | exact ⟨ihf c h.1, iha c h.2⟩
  | lam _ _ _ iht ihb =>
    intro e₂ c h
    cases e₂ <;> first | exact False.elim h | exact ⟨iht c h.1, ihb (c + 1) h.2.1, h.2.2⟩
  | forallE _ _ _ iht ihb =>
    intro e₂ c h
    cases e₂ <;> first | exact False.elim h | exact ⟨iht c h.1, ihb (c + 1) h.2.1, h.2.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro e₂ c h
    cases e₂ <;> first | exact False.elim h | exact ⟨iht c h.1, ihv c h.2.1, ihb (c + 1) h.2.2⟩
  | lit _ => intro e₂ _ h; cases e₂ <;> first | exact False.elim h | exact h
  | proj _ _ _ ihe =>
    intro e₂ c h
    cases e₂ <;> first | exact False.elim h | exact ⟨h.1, h.2.1, ihe c h.2.2⟩

theorem exprEqPW_openPisAtFvars :
    ∀ {n d : Nat} {e₁ e₂ : KExpr} {fvs₁ : List KExpr} {res₁ : KExpr},
      ExprEqPW e₁ e₂ → openPisAtFvars n e₁ d = some (fvs₁, res₁) →
      ∃ fvs₂ res₂, openPisAtFvars n e₂ d = some (fvs₂, res₂) ∧
        fvs₁.length = fvs₂.length ∧
        (∀ (i : Nat) (fv₁ fv₂ : KExpr), fvs₁[i]? = some fv₁ → fvs₂[i]? = some fv₂ →
          fv₁ = .fvar (d + i) fv₁.fvarTypeD ∧ fv₂ = .fvar (d + i) fv₂.fvarTypeD ∧
          ExprEqPW fv₁.fvarTypeD fv₂.fvarTypeD) ∧
        ExprEqPW res₁ res₂
  | 0, _, _, _, _, _, he, hop => by
    injection hop with h; cases h
    exact ⟨[], _, rfl, rfl, fun _ _ _ h1 _ => by simp at h1, he⟩
  | n + 1, d, e₁, e₂, fvs₁, res₁, he, hop => by
    cases e₁ with
    | forallE dom₁ body₁ _ =>
      cases e₂ with
      | forallE dom₂ body₂ _ =>
        simp only [openPisAtFvars] at hop ⊢
        cases hrest : openPisAtFvars n (body₁.instantiate1 (.fvar d dom₁)) (d + 1) with
        | none => rw [hrest] at hop; cases hop
        | some p =>
          rw [hrest] at hop
          injection hop with h; cases h
          have hfvEq : ExprEqPW (.fvar d dom₁ : KExpr) (.fvar d dom₂ : KExpr) := rfl
          obtain ⟨fvs₂, res₂, hop₂, hlen, hfvs, hres⟩ :=
            exprEqPW_openPisAtFvars (exprEqPW_instantiate1 hfvEq 0 he.2.1) hrest
          rw [hop₂]
          refine ⟨.fvar d dom₂ :: fvs₂, res₂, rfl, congrArg Nat.succ hlen, ?_, hres⟩
          intro i fv₁ fv₂ h1 h2
          cases i with
          | zero =>
            injection h1 with h1; injection h2 with h2; subst h1; subst h2
            exact ⟨rfl, rfl, he.1⟩
          | succ i =>
            obtain ⟨ha, hb, hc⟩ := hfvs i fv₁ fv₂ h1 h2
            exact ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 i] using ha,
                   by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hb, hc⟩
      | _ => exact False.elim he
    | _ => simp [openPisAtFvars] at hop

theorem exprEqPW_targetPiDomsWith :
    ∀ {fvs₁ fvs₂ : List KExpr} {e₁ e₂ : KExpr} {ws₁ : List KExpr},
      List.Forall₂ ExprEqPW fvs₁ fvs₂ → ExprEqPW e₁ e₂ →
      targetPiDomsWith fvs₁ e₁ = some ws₁ →
      ∃ ws₂, targetPiDomsWith fvs₂ e₂ = some ws₂ ∧ List.Forall₂ ExprEqPW ws₁ ws₂
  | [], [], _, _, _, .nil, _, h => by
    injection h with h; subst h; exact ⟨[], rfl, .nil⟩
  | _ :: _, _ :: _, e₁, e₂, ws₁, .cons hfv hrest, he, h => by
    cases e₁ with
    | forallE d₁ b₁ _ =>
      cases e₂ with
      | forallE d₂ b₂ _ =>
        simp only [targetPiDomsWith] at h ⊢
        cases htl : targetPiDomsWith _ (b₁.instantiate1 _) with
        | none => rw [htl] at h; cases h
        | some tl₁ =>
          rw [htl] at h; injection h with h; subst h
          obtain ⟨tl₂, htl₂, htlEq⟩ :=
            exprEqPW_targetPiDomsWith hrest (exprEqPW_instantiate1 hfv 0 he.2.1) htl
          rw [htl₂]; exact ⟨d₂ :: tl₂, rfl, .cons he.1 htlEq⟩
      | _ => exact False.elim he
    | _ => simp [targetPiDomsWith] at h

theorem exprEqPW_closeTelescope (d : Nat) :
    ∀ {bs₁ bs₂ : List (KExpr × BinderMeta)} {body₁ body₂ : KExpr},
      List.Forall₂ (fun p q => ExprEqPW p.1 q.1 ∧ p.2.pw = q.2.pw) bs₁ bs₂ →
      ExprEqPW body₁ body₂ →
      ExprEqPW (closeTelescope bs₁ d body₁) (closeTelescope bs₂ d body₂)
  | [], [], _, _, .nil, hb => hb
  | _ :: _, _ :: _, _, _, .cons hhd htl, hb =>
    ⟨hhd.1, exprEqPW_abstract1 d 0 (exprEqPW_closeTelescope (d + 1) htl hb),
      fun _ => by simp [hhd.2]⟩

theorem exprEqPW_closeLams (d : Nat) :
    ∀ {bs₁ bs₂ : List (KExpr × BinderMeta)} {body₁ body₂ : KExpr},
      List.Forall₂ (fun p q => ExprEqPW p.1 q.1 ∧ p.2.pw = q.2.pw) bs₁ bs₂ →
      ExprEqPW body₁ body₂ →
      ExprEqPW (closeLams bs₁ d body₁) (closeLams bs₂ d body₂)
  | [], [], _, _, .nil, hb => hb
  | _ :: _, _ :: _, _, _, .cons hhd htl, hb =>
    ⟨hhd.1, exprEqPW_abstract1 d 0 (exprEqPW_closeLams (d + 1) htl hb),
      fun _ => by simp [hhd.2]⟩

private theorem list_forall₂_iff_getElem {α β : Type _} {R : α → β → Prop}
    {xs : List α} {ys : List β} :
    List.Forall₂ R xs ys ↔
      xs.length = ys.length ∧ ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), R xs[i] ys[i] := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons _ _ => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.forall₂_cons, ih, List.length_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨hxy, hlen, hrest⟩
        refine ⟨hlen, fun i h1 h2 => ?_⟩
        cases i with
        | zero => exact hxy
        | succ i => exact hrest i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
      · rintro ⟨hlen, hall⟩
        exact ⟨hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), hlen,
          fun i h1 h2 => hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩

private theorem opt_some_bind {α β : Type _} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

private theorem option_bind_eq_some {α β : Type _} {x : Option α} {f : α → Option β} {b : β} :
    (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_, ha, _⟩; cases ha
  | some a =>
    exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, ha, h⟩ => by injection ha with ha; subst ha; exact h⟩

private theorem list_mapM_rel {α β γ : Type _} {R : β → γ → Prop}
    {f₁ : α → Option β} {f₂ : α → Option γ}
    (hf : ∀ a b₁, f₁ a = some b₁ → ∃ b₂, f₂ a = some b₂ ∧ R b₁ b₂) :
    ∀ {xs : List α} {bs₁ : List β}, xs.mapM f₁ = some bs₁ →
      ∃ bs₂, xs.mapM f₂ = some bs₂ ∧ List.Forall₂ R bs₁ bs₂
  | [], _, h => by injection h with h; subst h; exact ⟨[], rfl, .nil⟩
  | a :: xs, _, h => by
    rw [List.mapM_cons] at h ⊢
    obtain ⟨b₁, hb₁, hrest⟩ := option_bind_eq_some.mp h
    obtain ⟨tl₁, htl₁, heq⟩ := option_bind_eq_some.mp hrest
    injection heq with heq; subst heq
    obtain ⟨b₂, hb₂, hR⟩ := hf a b₁ hb₁
    obtain ⟨tl₂, htl₂, htlR⟩ := list_mapM_rel hf htl₁
    rw [hb₂, opt_some_bind, htl₂, opt_some_bind]
    exact ⟨b₂ :: tl₂, rfl, .cons hR htlR⟩

private theorem list_filterMapM_rel {α β γ : Type _} {R : β → γ → Prop}
    {f₁ : α → Option (Option β)} {f₂ : α → Option (Option γ)}
    (hf : ∀ a ob₁, f₁ a = some ob₁ → ∃ ob₂, f₂ a = some ob₂ ∧
      match ob₁, ob₂ with
      | none, none => True
      | some b₁, some b₂ => R b₁ b₂
      | _, _ => False) :
    ∀ {xs : List α} {bs₁ : List β}, xs.filterMapM f₁ = some bs₁ →
      ∃ bs₂, xs.filterMapM f₂ = some bs₂ ∧ List.Forall₂ R bs₁ bs₂
  | [], _, h => by injection h with h; subst h; exact ⟨[], rfl, .nil⟩
  | a :: xs, _, h => by
    rw [List.filterMapM_cons] at h ⊢
    obtain ⟨ob₁, hob₁, hrest⟩ := option_bind_eq_some.mp h
    obtain ⟨ob₂, hob₂, hR⟩ := hf a ob₁ hob₁
    rw [hob₂, opt_some_bind]
    cases ob₁ with
    | none =>
      cases ob₂ with
      | none => exact list_filterMapM_rel hf hrest
      | some _ => exact False.elim hR
    | some b₁ =>
      cases ob₂ with
      | none => exact False.elim hR
      | some b₂ =>
        obtain ⟨tl₁, htl₁, heq⟩ := option_bind_eq_some.mp hrest
        injection heq with heq; subst heq
        obtain ⟨tl₂, htl₂, htlR⟩ := list_filterMapM_rel hf htl₁
        dsimp only
        rw [htl₂, opt_some_bind]
        exact ⟨b₂ :: tl₂, rfl, .cons hR htlR⟩

private theorem list_forall₂_append {α β : Type _} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact .cons hr ih

/-- Structural equivalence between two `ClassGen .anon` structures sharing identical slot layout,
field classifications, and arities, with `ExprEqPW`-equivalent types and parameters. Used to
transport `classGenRecTy` and `classGenRule` from the reconstruction-based `g_recon` (aligned with
`recTypeAt`/`ruleBody`) to the env-based `g_env` (aligned with `UniformRecsProof`). -/
structure ClassGenEqPW (g₁ g₂ : ClassGen .anon) : Prop where
  nP_eq : g₁.nP = g₂.nP
  elim_eq : g₁.elim = g₂.elim
  slots_eq : g₁.slots = g₂.slots
  params_len : g₁.params.length = g₂.params.length
  params_fvar : ∀ (i : Nat) (fv₁ fv₂ : KExpr), g₁.params[i]? = some fv₁ → g₂.params[i]? = some fv₂ →
    fv₁ = .fvar i fv₁.fvarTypeD ∧ fv₂ = .fvar i fv₂.fvarTypeD ∧
    ExprEqPW fv₁.fvarTypeD fv₂.fvarTypeD
  cls_len : g₁.cls.length = g₂.cls.length
  cls_eq : ∀ (c : Nat) (ci₁ ci₂ : TargetMajor .anon), g₁.cls[c]? = some ci₁ → g₂.cls[c]? = some ci₂ →
    ci₁.ind = ci₂.ind ∧ ci₁.nPc = ci₂.nPc ∧ ci₁.nIdx = ci₂.nIdx ∧
    ci₁.lvls.length = ci₂.lvls.length ∧
    (∀ φ : LevelParam → Nat, ci₁.lvls.map (Level.eval φ) = ci₂.lvls.map (Level.eval φ)) ∧
    List.Forall₂ ExprEqPW ci₁.ds ci₂.ds
  formerTys_len : g₁.formerTys.length = g₂.formerTys.length
  formerTys_eq : ∀ (c : Nat) (f₁ f₂ : KExpr), g₁.formerTys[c]? = some f₁ → g₂.formerTys[c]? = some f₂ →
    ExprEqPW f₁ f₂
  ctors_len : g₁.ctors.length = g₂.ctors.length
  ctors_eq : ∀ (c : Nat) (xs₁ xs₂ : List (ClassCtor .anon)), g₁.ctors[c]? = some xs₁ → g₂.ctors[c]? = some xs₂ →
    xs₁.length = xs₂.length ∧
    ∀ (j : Nat) (x₁ x₂ : ClassCtor .anon), xs₁[j]? = some x₁ → xs₂[j]? = some x₂ →
      x₁.cv.name = x₂.cv.name ∧ x₁.nF = x₂.nF ∧ x₁.kinds = x₂.kinds ∧
      ExprEqPW x₁.tyD x₂.tyD ∧ ExprEqPW x₁.tyN x₂.tyN

theorem ClassGenEqPW.bm_pw {g₁ g₂ : ClassGen .anon} (h : ClassGenEqPW g₁ g₂) :
    g₁.bm.pw = g₂.bm.pw := by
  simp [ClassGen.bm, h.elim_eq]

theorem ClassGenEqPW.motVar_eq {g₁ g₂ : ClassGen .anon} (h : ClassGenEqPW g₁ g₂) (c : Nat) :
    ExprEqPW (g₁.motVar c) (g₂.motVar c) := by
  simp only [ClassGen.motVar, ClassGen.slotVar, h.nP_eq, h.slots_eq]
  exact ExprEqPW.refl _

theorem ClassGenEqPW.slotVar_eq {g₁ g₂ : ClassGen .anon} (h : ClassGenEqPW g₁ g₂) (s : Nat) :
    ExprEqPW (g₁.slotVar s) (g₂.slotVar s) := by
  simp only [ClassGen.slotVar, h.nP_eq]
  exact ExprEqPW.refl _

theorem ClassGenEqPW.cls_getD {g₁ g₂ : ClassGen .anon} (h : ClassGenEqPW g₁ g₂) (c : Nat) :
    let ci₁ := g₁.cls.getD c default
    let ci₂ := g₂.cls.getD c default
    ci₁.ind = ci₂.ind ∧ ci₁.nPc = ci₂.nPc ∧ ci₁.nIdx = ci₂.nIdx ∧
    ci₁.lvls.length = ci₂.lvls.length ∧
    (∀ φ : LevelParam → Nat, ci₁.lvls.map (Level.eval φ) = ci₂.lvls.map (Level.eval φ)) ∧
    List.Forall₂ ExprEqPW ci₁.ds ci₂.ds := by
  by_cases hc : c < g₁.cls.length
  · have hc2 : c < g₂.cls.length := h.cls_len ▸ hc
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc,
      List.getElem?_eq_getElem hc2, Option.getD_some]
    exact h.cls_eq c _ _ (List.getElem?_eq_getElem hc) (List.getElem?_eq_getElem hc2)
  · have hc2 : ¬ c < g₂.cls.length := by rw [← h.cls_len]; exact hc
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hc),
      List.getElem?_eq_none (Nat.le_of_not_lt hc2), Option.getD_none]
    exact ⟨trivial, trivial, trivial, trivial, fun _ => trivial,
      List.forall₂_same.mpr fun _ _ => ExprEqPW.refl _⟩

theorem ClassGenEqPW.formerTys_getD {g₁ g₂ : ClassGen .anon} (h : ClassGenEqPW g₁ g₂) (c : Nat) :
    ExprEqPW (g₁.formerTys.getD c default) (g₂.formerTys.getD c default) := by
  by_cases hc : c < g₁.formerTys.length
  · have hc2 : c < g₂.formerTys.length := h.formerTys_len ▸ hc
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc,
      List.getElem?_eq_getElem hc2, Option.getD_some]
    exact h.formerTys_eq c _ _ (List.getElem?_eq_getElem hc) (List.getElem?_eq_getElem hc2)
  · have hc2 : ¬ c < g₂.formerTys.length := by rw [← h.formerTys_len]; exact hc
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hc),
      List.getElem?_eq_none (Nat.le_of_not_lt hc2), Option.getD_none]
    exact ExprEqPW.refl _

theorem ClassGenEqPW.major {g₁ g₂ : ClassGen .anon} (h : ClassGenEqPW g₁ g₂) {c rP : Nat}
    {ifs₁ : List KExpr} {maj₁ : KExpr} (hm : g₁.major c rP = some (ifs₁, maj₁)) :
    ∃ ifs₂ maj₂, g₂.major c rP = some (ifs₂, maj₂) ∧
      ifs₁.length = ifs₂.length ∧
      (∀ (i : Nat) (fv₁ fv₂ : KExpr), ifs₁[i]? = some fv₁ → ifs₂[i]? = some fv₂ →
        fv₁ = .fvar (rP + i) fv₁.fvarTypeD ∧ fv₂ = .fvar (rP + i) fv₂.fvarTypeD ∧
        ExprEqPW fv₁.fvarTypeD fv₂.fvarTypeD) ∧
      ExprEqPW maj₁ maj₂ := by
  unfold ClassGen.major at hm ⊢
  dsimp only at hm ⊢
  obtain ⟨hind, hnPc, hnIdx, hlvLen, hlvEv, hds⟩ := h.cls_getD c
  have hftEq := h.formerTys_getD c
  cases hi₁ : instPisWith (g₁.cls.getD c default).ds (g₁.formerTys.getD c default) with
  | none => rw [hi₁] at hm; cases hm
  | some inst₁ =>
    rw [hi₁] at hm
    obtain ⟨inst₂, hi₂, hinstEq⟩ := exprEqPW_instPisWith hds hftEq hi₁
    rw [hi₂]
    simp only [bind, Option.bind] at hm ⊢
    cases hop₁ : openPisAtFvars (g₁.cls.getD c default).nIdx inst₁ rP with
    | none => rw [hop₁] at hm; cases hm
    | some p₁ =>
      rw [hop₁] at hm
      simp only [bind, Option.bind, pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨ifs₂, res₂, hop₂, hlen, hifs, _⟩ := exprEqPW_openPisAtFvars hinstEq hop₁
      rw [← hnIdx, hop₂]
      refine ⟨ifs₂, Expr.mkAppN (.const (g₂.cls.getD c default).ind (g₂.cls.getD c default).lvls)
        ((g₂.cls.getD c default).ds ++ ifs₂), rfl, hlen, hifs, ?_⟩
      apply exprEqPW_mkAppN (show ExprEqPW (.const _ _) (.const _ _) from ⟨hind, hlvLen, hlvEv⟩)
      have hifsF2 : List.Forall₂ ExprEqPW p₁.1 ifs₂ := by
        rw [list_forall₂_iff_getElem]
        refine ⟨hlen, fun i h1 h2 => ?_⟩
        obtain ⟨ha, hb, _⟩ := hifs i p₁.1[i] ifs₂[i] (List.getElem?_eq_getElem h1)
          (List.getElem?_eq_getElem h2)
        rw [ha, hb]; rfl
      exact list_forall₂_append hds hifsF2

theorem ClassGenEqPW.motiveTy {g₁ g₂ : ClassGen .anon} (h : ClassGenEqPW g₁ g₂) {c d : Nat}
    {m₁ : KExpr} (hm : g₁.motiveTy c d = some m₁) :
    ∃ m₂, g₂.motiveTy c d = some m₂ ∧ ExprEqPW m₁ m₂ := by
  unfold ClassGen.motiveTy at hm ⊢
  cases hmaj₁ : g₁.major c d with
  | none => rw [hmaj₁] at hm; cases hm
  | some p₁ =>
    rw [hmaj₁] at hm
    simp only [bind, Option.bind, pure, Option.pure_def, Option.some.injEq] at hm
    subst hm
    obtain ⟨ifs₂, maj₂, hmaj₂, hlen, hifs, hmajEq⟩ := h.major hmaj₁
    rw [hmaj₂]
    refine ⟨_, rfl, ?_⟩
    apply exprEqPW_closeTelescope d
    · rw [list_forall₂_iff_getElem]
      refine ⟨by simp [hlen], fun i h1 h2 => ?_⟩
      simp only [List.length_map] at h1 h2
      simp only [List.getElem_map, classBinder]
      obtain ⟨_, _, hty⟩ := hifs i p₁.1[i] ifs₂[i] (List.getElem?_eq_getElem h1)
        (List.getElem?_eq_getElem h2)
      exact ⟨hty, trivial⟩
    · exact ⟨hmajEq, by simp only [h.elim_eq]; exact ExprEqPW.refl _, fun _ => rfl⟩

theorem ClassGenEqPW.ihParts {g₁ g₂ : ClassGen .anon} (h : ClassGenEqPW g₁ g₂)
    {t tele d : Nat} {w₁ w₂ : KExpr} {xs₁ idx₁ : List KExpr}
    (hw : ExprEqPW w₁ w₂) (hp : g₁.ihParts t tele w₁ d = some (xs₁, idx₁)) :
    ∃ xs₂ idx₂, g₂.ihParts t tele w₂ d = some (xs₂, idx₂) ∧
      xs₁.length = xs₂.length ∧
      (∀ (i : Nat) (fv₁ fv₂ : KExpr), xs₁[i]? = some fv₁ → xs₂[i]? = some fv₂ →
        fv₁ = .fvar (d + i) fv₁.fvarTypeD ∧ fv₂ = .fvar (d + i) fv₂.fvarTypeD ∧
        ExprEqPW fv₁.fvarTypeD fv₂.fvarTypeD) ∧
      List.Forall₂ ExprEqPW idx₁ idx₂ := by
  unfold ClassGen.ihParts at hp ⊢
  obtain ⟨_, hnPc, _, _, _, _⟩ := h.cls_getD t
  cases hop₁ : openPisAtFvars tele w₁ d with
  | none => rw [hop₁] at hp; cases hp
  | some p₁ =>
    rw [hop₁] at hp
    simp only [bind, Option.bind, pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨xs₂, leaf₂, hop₂, hlen, hxs, hleafEq⟩ := exprEqPW_openPisAtFvars hw hop₁
    rw [hop₂]
    refine ⟨xs₂, leaf₂.getAppArgs.drop (g₂.cls.getD t default).nPc, rfl, hlen, hxs, ?_⟩
    rw [← hnPc]
    have hargs := exprEqPW_getAppArgs hleafEq
    rw [list_forall₂_iff_getElem] at hargs ⊢
    refine ⟨by simp [hargs.1], fun i h1 h2 => ?_⟩
    simp only [List.length_drop] at h1 h2
    simp only [List.getElem_drop]
    exact hargs.2 ((g₁.cls.getD t default).nPc + i) (by omega) (by omega)

theorem ClassGenEqPW.minorTy {g₁ g₂ : ClassGen .anon} (h : ClassGenEqPW g₁ g₂)
    {c d : Nat} {x₁ x₂ : ClassCtor .anon} {m₁ : KExpr}
    (hx : x₁.cv.name = x₂.cv.name ∧ x₁.nF = x₂.nF ∧ x₁.kinds = x₂.kinds ∧
      ExprEqPW x₁.tyD x₂.tyD ∧ ExprEqPW x₁.tyN x₂.tyN)
    (hm : g₁.minorTy c x₁ d = some m₁) :
    ∃ m₂, g₂.minorTy c x₂ d = some m₂ ∧ ExprEqPW m₁ m₂ := by
  obtain ⟨hname, hnF, hkinds, htyD, htyN⟩ := hx
  unfold ClassGen.minorTy at hm ⊢
  dsimp only at hm ⊢
  obtain ⟨_, hnPc, _, hlvLen, hlvEv, hds⟩ := h.cls_getD c
  cases hop₁ : openPisAtFvars x₁.nF x₁.tyD d with
  | none => rw [hop₁] at hm; cases hm
  | some p₁ =>
    rw [hop₁] at hm
    obtain ⟨fvs₂, res₂, hop₂, hfvsLen, hfvs, hresEq⟩ := exprEqPW_openPisAtFvars htyD hop₁
    rw [← hnF, hop₂]
    simp only [opt_some_bind] at hm ⊢
    have hfvsF2 : List.Forall₂ ExprEqPW p₁.1 fvs₂ := by
      rw [list_forall₂_iff_getElem]
      refine ⟨hfvsLen, fun i h1 h2 => ?_⟩
      obtain ⟨ha, hb, _⟩ := hfvs i p₁.1[i] fvs₂[i] (List.getElem?_eq_getElem h1)
        (List.getElem?_eq_getElem h2)
      rw [ha, hb]; rfl
    cases hws₁ : targetPiDomsWith p₁.1 x₁.tyN with
    | none => rw [hws₁] at hm; cases hm
    | some ws₁ =>
      rw [hws₁] at hm
      obtain ⟨ws₂, hws₂, hwsF2⟩ := exprEqPW_targetPiDomsWith hfvsF2 htyN hws₁
      rw [hws₂]
      simp only [opt_some_bind] at hm ⊢
      set recs := (List.range x₁.nF).filterMap fun i =>
        match x₁.kinds.getD i .ordinary with
        | .recursive t tele => some (i, t, tele)
        | .ordinary => none
      obtain ⟨ihBs₁, hih₁, hm⟩ := option_bind_eq_some.mp hm
      injection hm with hm; subst hm
      rw [← hkinds]
      obtain ⟨ihBs₂, hih₂, hihF2⟩ :=
        list_mapM_rel (R := fun p q => ExprEqPW p.1 q.1 ∧ p.2.pw = q.2.pw)
          (f₂ := fun l => do
            let __x ← g₂.ihParts (recs.getD l default).2.1 (recs.getD l default).2.2
              (ws₂.getD (recs.getD l default).1 default) (d + x₁.nF + l)
            pure (closeTelescope (__x.1.map g₂.binder) (d + x₁.nF + l)
              (Expr.mkAppN (g₂.motVar (recs.getD l default).2.1)
                (__x.2 ++ [Expr.mkAppN (fvs₂.getD (recs.getD l default).1 default) __x.1])), g₂.bm))
          (fun l b₁ h1 => by
            obtain ⟨q₁, hp₁, h1⟩ := option_bind_eq_some.mp h1
            injection h1 with h1; subst h1
            set recL := recs.getD l default
            have hwiEq : ExprEqPW (ws₁.getD recL.1 default) (ws₂.getD recL.1 default) := by
              by_cases hi : recL.1 < ws₁.length
              · have hi2 : recL.1 < ws₂.length := hwsF2.length_eq ▸ hi
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
                exact (list_forall₂_iff_getElem.mp hwsF2).2 recL.1 hi hi2
              · have hi2 : ¬ recL.1 < ws₂.length := by rw [← hwsF2.length_eq]; exact hi
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                  List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi2)]
                exact ExprEqPW.refl _
            obtain ⟨xs₂, idx₂, hp₂, hxsLen, hxs, hidxF2⟩ := h.ihParts hwiEq hp₁
            erw [hp₂, opt_some_bind]
            refine ⟨_, rfl, ?_, h.bm_pw⟩
            apply exprEqPW_closeTelescope
            · rw [list_forall₂_iff_getElem]
              refine ⟨by simp [hxsLen], fun q hq1 hq2 => ?_⟩
              simp only [List.length_map] at hq1 hq2
              simp only [List.getElem_map, ClassGen.binder]
              obtain ⟨_, _, hty⟩ := hxs q q₁.1[q] xs₂[q] (List.getElem?_eq_getElem hq1)
                (List.getElem?_eq_getElem hq2)
              exact ⟨hty, h.bm_pw⟩
            · apply exprEqPW_mkAppN (h.motVar_eq recL.2.1)
              apply list_forall₂_append hidxF2
              refine .cons (exprEqPW_mkAppN ?_ ?_) .nil
              · show ExprEqPW (p₁.1.getD recL.1 default) (fvs₂.getD recL.1 default)
                by_cases hi : recL.1 < p₁.1.length
                · have hi2 : recL.1 < fvs₂.length := hfvsLen ▸ hi
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
                  exact (list_forall₂_iff_getElem.mp hfvsF2).2 recL.1 hi hi2
                · have hi2 : ¬ recL.1 < fvs₂.length := by rw [← hfvsLen]; exact hi
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                    List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi2)]
                  exact ExprEqPW.refl _
              · rw [list_forall₂_iff_getElem]
                refine ⟨hxsLen, fun q hq1 hq2 => ?_⟩
                obtain ⟨ha, hb, _⟩ := hxs q q₁.1[q] xs₂[q] (List.getElem?_eq_getElem hq1)
                  (List.getElem?_eq_getElem hq2)
                rw [ha, hb]; rfl)
          hih₁
      dsimp only [recs] at hih₂
      erw [hih₂, opt_some_bind]
      refine ⟨_, rfl, ?_⟩
      apply exprEqPW_closeTelescope d
      · apply list_forall₂_append ?_ hihF2
        rw [list_forall₂_iff_getElem]
        refine ⟨by simp [hfvsLen], fun i h1 h2 => ?_⟩
        simp only [List.length_map] at h1 h2
        simp only [List.getElem_map, ClassGen.binder]
        obtain ⟨_, _, hty⟩ := hfvs i p₁.1[i] fvs₂[i] (List.getElem?_eq_getElem h1)
          (List.getElem?_eq_getElem h2)
        exact ⟨hty, h.bm_pw⟩
      · apply exprEqPW_mkAppN (h.motVar_eq c)
        apply list_forall₂_append
        · have hargs := exprEqPW_getAppArgs hresEq
          rw [← hnPc]
          rw [list_forall₂_iff_getElem] at hargs ⊢
          refine ⟨by simp [hargs.1], fun i h1 h2 => ?_⟩
          simp only [List.length_drop] at h1 h2
          simp only [List.getElem_drop]
          exact hargs.2 ((g₁.cls.getD c default).nPc + i) (by omega) (by omega)
        · refine .cons (exprEqPW_mkAppN (show ExprEqPW (.const _ _) (.const _ _) from ⟨hname, hlvLen, hlvEv⟩)
            (list_forall₂_append hds hfvsF2)) .nil

theorem ClassGenEqPW.prefixBinders {g₁ g₂ : ClassGen .anon} (h : ClassGenEqPW g₁ g₂)
    {pre₁ : List (KExpr × BinderMeta)} (hp : g₁.prefixBinders = some pre₁) :
    ∃ pre₂, g₂.prefixBinders = some pre₂ ∧
      List.Forall₂ (fun p q => ExprEqPW p.1 q.1 ∧ p.2.pw = q.2.pw) pre₁ pre₂ := by
  unfold ClassGen.prefixBinders at hp ⊢
  obtain ⟨slotBs₁, hsb₁, hp⟩ := option_bind_eq_some.mp hp
  injection hp with hp; subst hp
  obtain ⟨slotBs₂, hsb₂, hslotF2⟩ :=
    list_mapM_rel (R := fun p q => ExprEqPW p.1 q.1 ∧ p.2.pw = q.2.pw)
      (f₂ := fun s => do
        have d := g₂.nP + s
        match g₂.slots.getD s default with
        | .motive _ =>
          have c := ((List.range s).filter fun s' =>
            match g₂.slots.getD s' default with | .motive _ => true | _ => false).length
          pure ((← g₂.motiveTy c d), g₂.bm)
        | .minor c C _ =>
          let x ← (g₂.ctors.getD c []).find? (fun x : ClassCtor .anon => x.cv.name == C)
          pure ((← g₂.minorTy c x d), g₂.bm))
      (fun s b₁ h1 => by
        dsimp only at h1 ⊢
        rw [← h.nP_eq, ← h.slots_eq]
        cases hsl : g₁.slots.getD s default with
        | motive _ =>
          rw [hsl] at h1
          dsimp only at h1 ⊢
          cases hm₁ : g₁.motiveTy _ (g₁.nP + s) with
          | none => rw [hm₁] at h1; cases h1
          | some mt₁ =>
            rw [hm₁] at h1
            simp only [opt_some_bind, pure, Option.pure_def, Option.some.injEq] at h1
            subst h1
            obtain ⟨mt₂, hm₂, hmtEq⟩ := h.motiveTy hm₁
            have hfc : ((List.range s).filter fun s' =>
                match g₁.slots.getD s' default with | .motive _ => true | _ => false) =
                ((List.range s).filter fun s' =>
                match g₁.slots.getD s' default with | .motive _ => true | _ => false) := rfl
            have hm₂' : g₂.motiveTy ((List.range s).filter fun s' =>
                match g₁.slots.getD s' default with | .motive _ => true | _ => false).length
                (g₁.nP + s) = some mt₂ := by
              convert hm₂ using 2
              congr 1
              apply List.filter_congr
              intro s' _
              cases g₁.slots.getD s' default <;> rfl
            rw [hm₂']
            simp only [opt_some_bind, pure, Option.pure_def]
            exact ⟨(mt₂, g₂.bm), rfl, hmtEq, h.bm_pw⟩
        | minor c C _ =>
          rw [hsl] at h1
          dsimp only at h1 ⊢
          have hfind : ∀ (xs₁ xs₂ : List (ClassCtor .anon)),
              xs₁.length = xs₂.length →
              (∀ (j : Nat) (x₁ x₂ : ClassCtor .anon), xs₁[j]? = some x₁ → xs₂[j]? = some x₂ →
                x₁.cv.name = x₂.cv.name ∧ x₁.nF = x₂.nF ∧ x₁.kinds = x₂.kinds ∧
                ExprEqPW x₁.tyD x₂.tyD ∧ ExprEqPW x₁.tyN x₂.tyN) →
              ∀ x₁, xs₁.find? (fun x : ClassCtor .anon => x.cv.name == C) = some x₁ →
                ∃ x₂, xs₂.find? (fun x : ClassCtor .anon => x.cv.name == C) = some x₂ ∧
                  x₁.cv.name = x₂.cv.name ∧ x₁.nF = x₂.nF ∧ x₁.kinds = x₂.kinds ∧
                  ExprEqPW x₁.tyD x₂.tyD ∧ ExprEqPW x₁.tyN x₂.tyN := by
            intro xs₁ xs₂
            induction xs₁ generalizing xs₂ with
            | nil => intro _ _ _ hf; simp at hf
            | cons a₁ r₁ ihr =>
              intro hlen hall x₁ hf
              cases xs₂ with
              | nil => simp at hlen
              | cons a₂ r₂ =>
                have h0 := hall 0 a₁ a₂ rfl rfl
                simp only [List.find?_cons, h0.1] at hf ⊢
                split at hf
                · injection hf with hf; subst hf; exact ⟨a₂, rfl, h0⟩
                · exact ihr r₂ (Nat.succ.inj hlen)
                    (fun j y₁ y₂ hy₁ hy₂ => hall (j + 1) y₁ y₂ hy₁ hy₂) x₁ hf
          cases hfx₁ : (g₁.ctors.getD c []).find? (fun x : ClassCtor .anon => x.cv.name == C) with
          | none => rw [hfx₁] at h1; cases h1
          | some x₁ =>
            rw [hfx₁] at h1
            have hc_lt : c < g₁.ctors.length := by
              by_contra hge
              have hnone : g₁.ctors[c]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
              rw [List.getD_eq_getElem?_getD, hnone] at hfx₁; simp at hfx₁
            have hc_lt₂ : c < g₂.ctors.length := h.ctors_len ▸ hc_lt
            have hg1 : g₁.ctors.getD c [] = g₁.ctors[c]'hc_lt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt]; rfl
            have hg2 : g₂.ctors.getD c [] = g₂.ctors[c]'hc_lt₂ := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt₂]; rfl
            obtain ⟨hlenX, hallX⟩ := h.ctors_eq c _ _ (List.getElem?_eq_getElem hc_lt)
              (List.getElem?_eq_getElem hc_lt₂)
            obtain ⟨x₂, hfx₂, hxEq⟩ := hfind _ _ hlenX hallX x₁ (hg1 ▸ hfx₁)
            simp only [opt_some_bind] at h1
            cases hm₁ : g₁.minorTy c x₁ (g₁.nP + s) with
            | none => rw [hm₁] at h1; cases h1
            | some mt₁ =>
              rw [hm₁] at h1
              simp only [opt_some_bind, pure, Option.pure_def, Option.some.injEq] at h1
              subst h1
              obtain ⟨mt₂, hm₂, hmtEq⟩ := h.minorTy hxEq hm₁
              rw [hg2, hfx₂]
              simp only [opt_some_bind, hm₂, pure, Option.pure_def]
              exact ⟨(mt₂, g₂.bm), rfl, hmtEq, h.bm_pw⟩)
      hsb₁
  rw [h.slots_eq] at hsb₂
  refine ⟨g₂.params.map g₂.binder ++ slotBs₂, ?_, list_forall₂_append ?_ hslotF2⟩
  · rw [option_bind_eq_some]
    refine ⟨slotBs₂, ?_, rfl⟩
    convert hsb₂ using 2
    funext s
    cases g₂.slots.getD s default with
    | motive _ =>
      dsimp only
      congr 1; congr 1; congr 1
      apply List.filter_congr
      intro s' _
      cases g₂.slots.getD s' default <;> rfl
    | minor _ _ _ => rfl
  rw [list_forall₂_iff_getElem]
  refine ⟨by simp [h.params_len], fun i h1 h2 => ?_⟩
  simp only [List.length_map] at h1 h2
  simp only [List.getElem_map, ClassGen.binder]
  obtain ⟨_, _, hty⟩ := h.params_fvar i g₁.params[i] g₂.params[i]
    (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)
  exact ⟨hty, h.bm_pw⟩

theorem ClassGenEqPW.classGenRecTy {g₁ g₂ : ClassGen .anon} (h : ClassGenEqPW g₁ g₂)
    (hpre : List.Forall₂ (fun p q => ExprEqPW p.1 q.1 ∧ p.2.pw = q.2.pw) g₁.pre g₂.pre)
    {c : Nat} {r₁ : KExpr} (hr : classGenRecTy g₁ c = some r₁) :
    ∃ r₂, classGenRecTy g₂ c = some r₂ ∧ ExprEqPW r₁ r₂ := by
  unfold _root_.Ix.Kernel.classGenRecTy at hr ⊢
  dsimp only at hr ⊢
  cases hm₁ : g₁.major c g₁.pre.length with
  | none => rw [hm₁] at hr; cases hr
  | some p₁ =>
    rw [hm₁] at hr
    simp only [bind, Option.bind, pure, Option.pure_def, Option.some.injEq] at hr
    subst hr
    obtain ⟨ifs₂, maj₂, hm₂, hlen, hifs, hmajEq⟩ := h.major hm₁
    rw [← hpre.length_eq, hm₂]
    refine ⟨_, rfl, ?_⟩
    apply exprEqPW_closeTelescope 0
    · apply list_forall₂_append (list_forall₂_append hpre ?_) (.cons ⟨hmajEq, h.bm_pw⟩ .nil)
      rw [list_forall₂_iff_getElem]
      refine ⟨by simp [hlen], fun i h1 h2 => ?_⟩
      simp only [List.length_map] at h1 h2
      simp only [List.getElem_map, ClassGen.binder]
      obtain ⟨_, _, hty⟩ := hifs i p₁.1[i] ifs₂[i] (List.getElem?_eq_getElem h1)
        (List.getElem?_eq_getElem h2)
      exact ⟨hty, h.bm_pw⟩
    · apply exprEqPW_mkAppN (h.motVar_eq c)
      apply list_forall₂_append
      · rw [list_forall₂_iff_getElem]
        refine ⟨hlen, fun i h1 h2 => ?_⟩
        obtain ⟨ha, hb, _⟩ := hifs i p₁.1[i] ifs₂[i] (List.getElem?_eq_getElem h1)
          (List.getElem?_eq_getElem h2)
        rw [ha, hb]; rfl
      · exact .cons (by simp [hlen]; rfl) .nil

theorem ClassGenEqPW.classGenRule {g₁ g₂ : ClassGen .anon} (h : ClassGenEqPW g₁ g₂)
    (hpre : List.Forall₂ (fun p q => ExprEqPW p.1 q.1 ∧ p.2.pw = q.2.pw) g₁.pre g₂.pre)
    {recOf : Nat → Option KKey} {rlvls : List Level} {c : Nat}
    {x₁ x₂ : ClassCtor .anon} {r₁ : KExpr}
    (hx : x₁.cv.name = x₂.cv.name ∧ x₁.nF = x₂.nF ∧ x₁.kinds = x₂.kinds ∧
      ExprEqPW x₁.tyD x₂.tyD ∧ ExprEqPW x₁.tyN x₂.tyN)
    (hr : classGenRule g₁ recOf rlvls c x₁ = some r₁) :
    ∃ r₂, classGenRule g₂ recOf rlvls c x₂ = some r₂ ∧ ExprEqPW r₁ r₂ := by
  obtain ⟨hname, hnF, hkinds, htyD, htyN⟩ := hx
  unfold _root_.Ix.Kernel.classGenRule at hr ⊢
  dsimp only at hr ⊢
  rw [← hpre.length_eq, ← h.slots_eq, ← hname, ← hnF, ← hkinds]
  cases hf : ((List.range g₁.slots.length).zip g₁.slots).find? _ with
  | none => rw [hf] at hr; cases hr
  | some sPair =>
    rw [hf] at hr
    simp only [opt_some_bind] at hr ⊢
    cases hop₁ : openPisAtFvars x₁.nF x₁.tyD g₁.pre.length with
    | none => rw [hop₁] at hr; cases hr
    | some p₁ =>
      rw [hop₁] at hr
      obtain ⟨fvs₂, res₂, hop₂, hfvsLen, hfvs, _⟩ := exprEqPW_openPisAtFvars htyD hop₁
      rw [hop₂]
      simp only [opt_some_bind] at hr ⊢
      have hfvsF2 : List.Forall₂ ExprEqPW p₁.1 fvs₂ := by
        rw [list_forall₂_iff_getElem]
        refine ⟨hfvsLen, fun i h1 h2 => ?_⟩
        obtain ⟨ha, hb, _⟩ := hfvs i p₁.1[i] fvs₂[i] (List.getElem?_eq_getElem h1)
          (List.getElem?_eq_getElem h2)
        rw [ha, hb]; rfl
      cases hws₁ : targetPiDomsWith p₁.1 x₁.tyN with
      | none => rw [hws₁] at hr; cases hr
      | some ws₁ =>
        rw [hws₁] at hr
        obtain ⟨ws₂, hws₂, hwsF2⟩ := exprEqPW_targetPiDomsWith hfvsF2 htyN hws₁
        rw [hws₂]
        simp only [opt_some_bind] at hr ⊢
        have hpvarsF2 : List.Forall₂ ExprEqPW
            ((List.range g₁.pre.length).map fun i =>
              if i < g₁.nP then g₁.params.getD i default else g₁.slotVar (i - g₁.nP))
            ((List.range g₁.pre.length).map fun i =>
              if i < g₂.nP then g₂.params.getD i default else g₂.slotVar (i - g₂.nP)) := by
          rw [list_forall₂_iff_getElem]
          refine ⟨by simp, fun i h1 h2 => ?_⟩
          simp only [List.length_map, List.length_range] at h1 h2
          simp only [List.getElem_map, List.getElem_range, ← h.nP_eq]
          split
          · by_cases hi : i < g₁.params.length
            · have hi2 : i < g₂.params.length := h.params_len ▸ hi
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
              obtain ⟨ha, hb, _⟩ := h.params_fvar i g₁.params[i] g₂.params[i]
                (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi2)
              rw [ha, hb]; rfl
            · have hi2 : ¬ i < g₂.params.length := by rw [← h.params_len]; exact hi
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi2)]
              exact ExprEqPW.refl _
          · exact h.slotVar_eq (i - g₁.nP)
        obtain ⟨ihs₁, hih₁, hr⟩ := option_bind_eq_some.mp hr
        injection hr with hr; subst hr
        obtain ⟨ihs₂, hih₂, hihF2⟩ :=
          list_filterMapM_rel (R := ExprEqPW)
            (f₂ := fun i =>
              match x₁.kinds.getD i .ordinary with
              | .ordinary => some none
              | .recursive t tele => do
                let __x ← g₂.ihParts t tele (ws₂.getD i default) (g₁.pre.length + x₁.nF)
                let r ← recOf t
                pure (some (closeLams (__x.1.map g₂.binder) (g₁.pre.length + x₁.nF)
                  (Expr.mkAppN (.const r rlvls)
                    (((List.range g₁.pre.length).map fun i =>
                      if i < g₂.nP then g₂.params.getD i default else g₂.slotVar (i - g₂.nP)) ++
                      __x.2 ++ [Expr.mkAppN (fvs₂.getD i default) __x.1])))))
            (fun i ob₁ h1 => by
              cases hki : x₁.kinds.getD i .ordinary with
              | ordinary =>
                rw [hki] at h1; injection h1 with h1; subst h1
                exact ⟨none, rfl, trivial⟩
              | recursive t tele =>
                rw [hki] at h1
                dsimp only at h1 ⊢
                obtain ⟨q₁, hp₁, h1⟩ := option_bind_eq_some.mp h1
                obtain ⟨rk, hrec, h1⟩ := option_bind_eq_some.mp h1
                injection h1 with h1; subst h1
                have hwiEq : ExprEqPW (ws₁.getD i default) (ws₂.getD i default) := by
                  by_cases hi : i < ws₁.length
                  · have hi2 : i < ws₂.length := hwsF2.length_eq ▸ hi
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
                      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
                    exact (list_forall₂_iff_getElem.mp hwsF2).2 i hi hi2
                  · have hi2 : ¬ i < ws₂.length := by rw [← hwsF2.length_eq]; exact hi
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                      List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi2)]
                    exact ExprEqPW.refl _
                obtain ⟨xs₂, idx₂, hp₂, hxsLen, hxs, hidxF2⟩ := h.ihParts hwiEq hp₁
                rw [hp₂, opt_some_bind, hrec, opt_some_bind]
                refine ⟨some _, rfl, ?_⟩
                apply exprEqPW_closeLams
                · rw [list_forall₂_iff_getElem]
                  refine ⟨by simp [hxsLen], fun q hq1 hq2 => ?_⟩
                  simp only [List.length_map] at hq1 hq2
                  simp only [List.getElem_map, ClassGen.binder]
                  obtain ⟨_, _, hty⟩ := hxs q q₁.1[q] xs₂[q] (List.getElem?_eq_getElem hq1)
                    (List.getElem?_eq_getElem hq2)
                  exact ⟨hty, h.bm_pw⟩
                · apply exprEqPW_mkAppN (ExprEqPW.refl _)
                  apply list_forall₂_append (list_forall₂_append hpvarsF2 hidxF2)
                  refine .cons (exprEqPW_mkAppN ?_ ?_) .nil
                  · by_cases hi : i < p₁.1.length
                    · have hi2 : i < fvs₂.length := hfvsLen ▸ hi
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
                        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
                      exact (list_forall₂_iff_getElem.mp hfvsF2).2 i hi hi2
                    · have hi2 : ¬ i < fvs₂.length := by rw [← hfvsLen]; exact hi
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                        List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi2)]
                      exact ExprEqPW.refl _
                  · rw [list_forall₂_iff_getElem]
                    refine ⟨hxsLen, fun q hq1 hq2 => ?_⟩
                    obtain ⟨ha, hb, _⟩ := hxs q q₁.1[q] xs₂[q] (List.getElem?_eq_getElem hq1)
                      (List.getElem?_eq_getElem hq2)
                    rw [ha, hb]; rfl)
            hih₁
        erw [hih₂, opt_some_bind]
        refine ⟨_, rfl, ?_⟩
        apply exprEqPW_closeLams 0
        · apply list_forall₂_append hpre
          rw [list_forall₂_iff_getElem]
          refine ⟨by simp [hfvsLen], fun i h1 h2 => ?_⟩
          simp only [List.length_map] at h1 h2
          simp only [List.getElem_map, ClassGen.binder]
          obtain ⟨_, _, hty⟩ := hfvs i p₁.1[i] fvs₂[i] (List.getElem?_eq_getElem h1)
            (List.getElem?_eq_getElem h2)
          exact ⟨hty, h.bm_pw⟩
        · exact exprEqPW_mkAppN (h.slotVar_eq sPair.1) (list_forall₂_append hfvsF2 hihF2)

end ExprEqAndClassGen

/-! ## Section 3: `Level.isNeverZero` completeness and `whnfTele` congruence / shift / keys -/

section WhnfTeleLift

/-- Every level with `isNeverZero = false` evaluates to `0` under the all-zero valuation. -/
theorem level_isNeverZero_eq_false_eval_zero :
    ∀ {l : Level}, l.isNeverZero = false → Level.eval (fun _ => 0) l = 0
  | .zero, _ => rfl
  | .param _, _ => rfl
  | .succ _, h => by simp [Level.isNeverZero] at h
  | .max a b, h => by
    simp only [Level.isNeverZero, Bool.or_eq_false_iff] at h
    simp [Level.eval, level_isNeverZero_eq_false_eval_zero h.1,
      level_isNeverZero_eq_false_eval_zero h.2]
  | .imax a b, h => by
    simp only [Level.isNeverZero] at h
    simp [Level.eval, level_isNeverZero_eq_false_eval_zero h]

/-- Every level with `isNeverZero = true` evaluates to a nonzero value at every valuation. -/
theorem level_isNeverZero_eq_true_eval_ne_zero (φ : LevelParam → Nat) :
    ∀ {l : Level}, l.isNeverZero = true → Level.eval φ l ≠ 0
  | .zero, h => by simp [Level.isNeverZero] at h
  | .param _, h => by simp [Level.isNeverZero] at h
  | .succ _, _ => Nat.succ_ne_zero _
  | .max a b, h => by
    simp only [Level.isNeverZero, Bool.or_eq_true] at h
    simp only [Level.eval]
    rcases h with ha | hb
    · have := level_isNeverZero_eq_true_eval_ne_zero φ ha; omega
    · have := level_isNeverZero_eq_true_eval_ne_zero φ hb; omega
  | .imax a b, h => by
    simp only [Level.isNeverZero] at h
    have hb := level_isNeverZero_eq_true_eval_ne_zero φ h
    simp only [Level.eval, hb, ↓reduceIte]
    omega

/-- Semantic completeness of `Level.isNeverZero`: `l.isNeverZero` is true iff `l` is nonzero
at the all-zero valuation. -/
theorem level_isNeverZero_eq_decide_eval_zero (l : Level) :
    l.isNeverZero = decide (Level.eval (fun _ => 0) l ≠ 0) := by
  cases h : l.isNeverZero with
  | false =>
    rw [level_isNeverZero_eq_false_eval_zero h]
    rfl
  | true =>
    have hnz := level_isNeverZero_eq_true_eval_ne_zero (fun _ => 0) h
    simp [hnz]

/-- `Level.isNeverZero` is invariant under pointwise `Level.eval` equivalence. -/
theorem level_isNeverZero_of_eval_eq {l₁ l₂ : Level}
    (h : ∀ φ : LevelParam → Nat, Level.eval φ l₁ = Level.eval φ l₂) :
    l₁.isNeverZero = l₂.isNeverZero := by
  rw [level_isNeverZero_eq_decide_eval_zero, level_isNeverZero_eq_decide_eval_zero, h (fun _ => 0)]

private theorem substFn_not_mem (φ : LevelParam → Nat) {i : Nat} :
    ∀ (ks : List LevelParam) (vs : List Level), i ∉ ks → Level.substFn φ ks vs i = φ i
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | k :: ks, _ :: vs, hni => by
    simp only [Level.substFn]
    split
    · next h => exact False.elim (hni (h ▸ List.mem_cons_self))
    · exact substFn_not_mem φ ks vs (fun hm => hni (List.mem_cons_of_mem _ hm))

/-- `substLevel l us₁` and `substLevel l us₂` are pointwise eval-equivalent whenever `us₁` and
`us₂` have equal length and pointwise eval-equivalent entries. -/
theorem eval_substLevel_congr (l : Level) {us₁ us₂ : List Level}
    (hlen : us₁.length = us₂.length)
    (hev : ∀ φ : LevelParam → Nat, us₁.map (Level.eval φ) = us₂.map (Level.eval φ))
    (φ : LevelParam → Nat) :
    Level.eval φ (substLevel l us₁) = Level.eval φ (substLevel l us₂) := by
  rw [eval_substLevel_eq_subst, eval_substLevel_eq_subst, Level.eval_subst, Level.eval_subst]
  have hfn : Level.substFn φ (List.range us₁.length) us₁ =
      Level.substFn φ (List.range us₂.length) us₂ := by
    funext i
    by_cases hi : i < us₁.length
    · have hi2 : i < us₂.length := hlen ▸ hi
      rw [substFn_range φ us₁ hi, substFn_range φ us₂ hi2]
      have hψ := congrArg (fun xs => xs[i]?) (hev φ)
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2,
        Option.map_some, Option.some.injEq] at hψ
      exact hψ
    · have hi2 : ¬ i < us₂.length := hlen ▸ hi
      rw [substFn_not_mem φ (List.range us₁.length) us₁ (by simp [hi]),
        substFn_not_mem φ (List.range us₂.length) us₂ (by simp [hi2])]
  rw [hfn]

/-- Unconditional shift invariance of `(substLevel l us).isNeverZero` (no `allParamsDefined`
required because unbound parameters evaluate to `0` at `φ = fun _ => 0`). -/
theorem substLevel_isNeverZero_shiftLevel (off : Nat) (l : Level) (us : List Level) :
    (substLevel l (us.map (shiftLevel off))).isNeverZero = (substLevel l us).isNeverZero := by
  rw [level_isNeverZero_eq_decide_eval_zero, level_isNeverZero_eq_decide_eval_zero]
  congr 1
  rw [eval_substLevel_eq_subst, eval_substLevel_eq_subst, Level.eval_subst, Level.eval_subst]
  have hfn : Level.substFn (fun _ => 0) (List.range (us.map (shiftLevel off)).length)
      (us.map (shiftLevel off)) = Level.substFn (fun _ => 0) (List.range us.length) us := by
    funext i
    by_cases hi : i < us.length
    · have hi' : i < (us.map (shiftLevel off)).length := by simpa using hi
      rw [substFn_range (fun _ => 0) (us.map (shiftLevel off)) hi',
        substFn_range (fun _ => 0) us hi, List.getElem_map, eval_shiftLevel]
    · have hi' : ¬ i < (us.map (shiftLevel off)).length := by simpa using hi
      rw [substFn_not_mem (fun _ => 0) _ _ (by simp only [List.mem_range]; exact hi'),
        substFn_not_mem (fun _ => 0) _ _ (by simp only [List.mem_range]; exact hi)]
  rw [hfn]

theorem typeSortNever_congr :
    ∀ (e : KExpr) (n : Nat) {us₁ us₂ : List Level},
      us₁.length = us₂.length →
      (∀ φ : LevelParam → Nat, us₁.map (Level.eval φ) = us₂.map (Level.eval φ)) →
      typeSortNever e n us₁ = typeSortNever e n us₂
  | .forallE _ b _, n + 1, _, _, hlen, hev => typeSortNever_congr b n hlen hev
  | .sort l, 0, _, _, hlen, hev => level_isNeverZero_of_eval_eq (eval_substLevel_congr l hlen hev)
  | .bvar _, _, _, _, _, _ | .fvar _ _, _, _, _, _, _ | .const _ _, _, _, _, _, _
  | .app _ _, _, _, _, _, _ | .lam _ _ _, _, _, _, _, _ | .letE _ _ _ _, _, _, _, _, _
  | .lit _, _, _, _, _, _ | .proj _ _ _, _, _, _, _, _
  | .forallE _ _ _, 0, _, _, _, _ | .sort _, _ + 1, _, _, _, _ => rfl

theorem typeSortNever_shiftLevel (off : Nat) :
    ∀ (e : KExpr) (n : Nat) (us : List Level),
      typeSortNever e n (us.map (shiftLevel off)) = typeSortNever e n us
  | .forallE _ b _, n + 1, us => typeSortNever_shiftLevel off b n us
  | .sort l, 0, us => substLevel_isNeverZero_shiftLevel off l us
  | .bvar _, _, _ | .fvar _ _, _, _ | .const _ _, _, _
  | .app _ _, _, _ | .lam _ _ _, _, _ | .letE _ _ _ _, _, _
  | .lit _, _, _ | .proj _ _ _, _, _
  | .forallE _ _ _, 0, _ | .sort _, _ + 1, _ => rfl

/-- `exprInstLevels` respects pointwise `Level.eval` equivalence of level arguments modulo `ExprEqPW`. -/
theorem exprEqPW_exprInstLevels_levels {us₁ us₂ : List Level}
    (hlen : us₁.length = us₂.length)
    (hev : ∀ φ : LevelParam → Nat, us₁.map (Level.eval φ) = us₂.map (Level.eval φ))
    (e : KExpr) :
    ExprEqPW (exprInstLevels us₁ e) (exprInstLevels us₂ e) := by
  have h1 := exprEqPW_exprInstLevels_instantiateLevelParams us₁ e
  have h2 := exprEqPW_instantiateLevelParams_congr (ks := List.range us₁.length)
    hlen hev (ExprEqPW.refl e)
  have h3 := (exprEqPW_exprInstLevels_instantiateLevelParams us₂ e).symm
  rw [hlen] at h1 h2
  exact exprEqPW_trans h1 (exprEqPW_trans h2 h3)

/-- `ReconView.ofStore` unfolds level-equivalent constant applications to `ExprEqPW`-equivalent terms. -/
theorem reconView_ofStore_unfold_eqpw (t : Ix.Kernel.RoleTable) (E : Ixon.Env)
    (k : KKey) {us₁ us₂ : List Level}
    (hlen : us₁.length = us₂.length)
    (hev : ∀ φ : LevelParam → Nat, us₁.map (Level.eval φ) = us₂.map (Level.eval φ)) :
    match (ReconView.ofStore t E).unfold k us₁, (ReconView.ofStore t E).unfold k us₂ with
    | none, none => True
    | some none, some none => True
    | some (some v₁), some (some v₂) => ExprEqPW v₁ v₂
    | _, _ => False := by
  simp only [ReconView.ofStore, unfoldAt]
  cases keyAddr t k with
  | none => trivial
  | some a =>
    dsimp only
    cases defnAt t E a with
    | none => trivial
    | some opt =>
      cases opt with
      | none => trivial
      | some p =>
        rcases p with ⟨n, v⟩
        dsimp only
        rw [hlen]
        by_cases hn : us₂.length = n
        · simp only [hn, ↓reduceIte]
          exact exprEqPW_exprInstLevels_levels hlen hev v
        · simp only [hn, ↓reduceIte]

/-- `projStep` is congruent modulo `ExprEqPW`. -/
theorem projStep_exprEqPW (V : ReconView) (s : KKey) (i : Nat) {e₁ e₂ : KExpr}
    (he : ExprEqPW e₁ e₂) :
    match projStep V s i e₁, projStep V s i e₂ with
    | none, none => True
    | some none, some none => True
    | some (some y₁), some (some y₂) => ExprEqPW y₁ y₂
    | _, _ => False := by
  unfold projStep
  have hfn := exprEqPW_getAppFn he
  have hargs := exprEqPW_getAppArgs he
  cases hf₁ : e₁.getAppFn with
  | const ck₁ cus₁ =>
    rw [hf₁] at hfn
    cases hf₂ : e₂.getAppFn with
    | const ck₂ cus₂ =>
      rw [hf₂] at hfn
      obtain ⟨rfl, hlvLen, hlvEv⟩ := hfn
      dsimp only
      cases V.addr ck₁ with
      | none => trivial
      | some ca =>
        dsimp only
        cases V.ctorOf ca with
        | none => trivial
        | some optCd =>
          cases optCd with
          | none => trivial
          | some cd =>
            dsimp only
            cases V.addr s with
            | none => trivial
            | some sa =>
              dsimp only
              cases V.ind sa with
              | none => trivial
              | some optSd =>
                cases optSd with
                | none => trivial
                | some sd =>
                  dsimp only
                  have hgate : projGate cd sd cus₁ e₁.getAppArgs i =
                      projGate cd sd cus₂ e₂.getAppArgs i := by
                    simp only [projGate, hargs.length_eq, hlvLen]
                  rw [hgate]
                  cases projGate cd sd cus₂ e₂.getAppArgs i with
                  | false => trivial
                  | true =>
                    cases V.modeled sd.blk with
                    | none => trivial
                    | some bm =>
                      cases bm with
                      | true => trivial
                      | false =>
                        rw [typeSortNever_congr sd.ty sd.np hlvLen hlvEv]
                        cases typeSortNever sd.ty sd.np cus₂ with
                        | false => trivial
                        | true =>
                          by_cases hi : cd.np + i < e₁.getAppArgs.length
                          · have hi2 : cd.np + i < e₂.getAppArgs.length := hargs.length_eq ▸ hi
                            rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2]
                            exact (list_forall₂_iff_getElem.mp hargs).2 (cd.np + i) hi hi2
                          · have hi2 : ¬ cd.np + i < e₂.getAppArgs.length := hargs.length_eq ▸ hi
                            rw [List.getElem?_eq_none (Nat.le_of_not_lt hi),
                              List.getElem?_eq_none (Nat.le_of_not_lt hi2)]
                            trivial
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      rw [hf₂] at hfn; exact False.elim hfn
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    rw [hf₁] at hfn
    cases hf₂ : e₂.getAppFn with
    | const _ _ => rw [hf₂] at hfn; exact False.elim hfn
    | _ => trivial

/-- `hnfSpine` is congruent modulo `ExprEqPW` whenever `V.unfold` respects level equivalence. -/
theorem hnfSpine_exprEqPW {V : ReconView}
    (hunfold : ∀ k us₁ us₂, us₁.length = us₂.length →
      (∀ φ : LevelParam → Nat, us₁.map (Level.eval φ) = us₂.map (Level.eval φ)) →
      match V.unfold k us₁, V.unfold k us₂ with
      | none, none => True
      | some none, some none => True
      | some (some v₁), some (some v₂) => ExprEqPW v₁ v₂
      | _, _ => False) :
    ∀ {n : Nat} {e₁ e₂ : KExpr} {sp₁ sp₂ : List KExpr} {w₁ : KExpr},
      ExprEqPW e₁ e₂ → List.Forall₂ ExprEqPW sp₁ sp₂ →
      hnfSpine V n e₁ sp₁ = some w₁ →
      ∃ w₂, hnfSpine V n e₂ sp₂ = some w₂ ∧ ExprEqPW w₁ w₂
  | 0, _, _, _, _, _, _, _, h => by simp [hnfSpine] at h
  | n + 1, e₁, e₂, sp₁, sp₂, w₁, he, hsp, h => by
    cases e₁ with
    | app f₁ a₁ =>
      cases e₂ with
      | app f₂ a₂ =>
        simp only [hnfSpine] at h ⊢
        exact hnfSpine_exprEqPW hunfold he.1 (.cons he.2 hsp) h
      | _ => exact False.elim he
    | lam d₁ b₁ m₁ =>
      cases e₂ with
      | lam d₂ b₂ m₂ =>
        cases hsp with
        | nil =>
          injection h with h; subst h
          exact ⟨.lam d₂ b₂ m₂, rfl, he⟩
        | cons ha hsp' =>
          simp only [hnfSpine] at h ⊢
          exact hnfSpine_exprEqPW hunfold (exprEqPW_instantiate1Lift ha 0 he.2.1) hsp' h
      | _ => exact False.elim he
    | const k₁ us₁ =>
      cases e₂ with
      | const k₂ us₂ =>
        obtain ⟨rfl, hlvLen, hlvEv⟩ := he
        have hu := hunfold k₁ us₁ us₂ hlvLen hlvEv
        simp only [hnfSpine] at h ⊢
        cases hu₁ : V.unfold k₁ us₁ with
        | none => rw [hu₁] at h; cases h
        | some opt₁ =>
          rw [hu₁] at h hu
          cases hu₂ : V.unfold k₁ us₂ with
          | none => rw [hu₂] at hu; cases opt₁ <;> exact False.elim hu
          | some opt₂ =>
            rw [hu₂] at hu
            cases opt₁ with
            | none =>
              cases opt₂ with
              | none =>
                injection h with h; subst h
                exact ⟨_, rfl, exprEqPW_mkAppN (show ExprEqPW (.const _ _) (.const _ _) from ⟨rfl, hlvLen, hlvEv⟩) hsp⟩
              | some _ => exact False.elim hu
            | some v₁ =>
              cases opt₂ with
              | none => exact False.elim hu
              | some v₂ => exact hnfSpine_exprEqPW hunfold hu hsp h
      | _ => exact False.elim he
    | proj s₁ i₁ x₁ =>
      cases e₂ with
      | proj s₂ i₂ x₂ =>
        obtain ⟨rfl, rfl, hx⟩ := he
        simp only [hnfSpine] at h ⊢
        cases hw₁ : hnfSpine V n x₁ [] with
        | none => rw [hw₁] at h; cases h
        | some u₁ =>
          rw [hw₁] at h
          dsimp only at h
          obtain ⟨u₂, hw₂, huEq⟩ := hnfSpine_exprEqPW hunfold hx .nil hw₁
          rw [hw₂]
          dsimp only
          have hp := projStep_exprEqPW V s₁ i₁ huEq
          cases hp₁ : projStep V s₁ i₁ u₁ with
          | none => rw [hp₁] at h; cases h
          | some opt₁ =>
            rw [hp₁] at h hp
            cases hp₂ : projStep V s₁ i₁ u₂ with
            | none => rw [hp₂] at hp; cases opt₁ <;> exact False.elim hp
            | some opt₂ =>
              rw [hp₂] at hp
              cases opt₁ with
              | none =>
                cases opt₂ with
                | none =>
                  injection h with h; subst h
                  exact ⟨_, rfl, exprEqPW_mkAppN (show ExprEqPW (.proj _ _ _) (.proj _ _ _) from ⟨rfl, rfl, huEq⟩) hsp⟩
                | some _ => exact False.elim hp
              | some y₁ =>
                cases opt₂ with
                | none => exact False.elim hp
                | some y₂ => exact hnfSpine_exprEqPW hunfold hp hsp h
      | _ => exact False.elim he
    | bvar _ =>
      cases e₂ with
      | bvar _ =>
        injection h with h; subst h
        exact ⟨_, rfl, exprEqPW_mkAppN he hsp⟩
      | _ => exact False.elim he
    | fvar _ _ =>
      cases e₂ with
      | fvar _ _ =>
        injection h with h; subst h
        exact ⟨_, rfl, exprEqPW_mkAppN he hsp⟩
      | _ => exact False.elim he
    | sort _ =>
      cases e₂ with
      | sort _ =>
        injection h with h; subst h
        exact ⟨_, rfl, exprEqPW_mkAppN he hsp⟩
      | _ => exact False.elim he
    | forallE _ _ _ =>
      cases e₂ with
      | forallE _ _ _ =>
        injection h with h; subst h
        exact ⟨_, rfl, exprEqPW_mkAppN he hsp⟩
      | _ => exact False.elim he
    | letE _ _ _ _ =>
      cases e₂ with
      | letE _ _ _ _ =>
        injection h with h; subst h
        exact ⟨_, rfl, exprEqPW_mkAppN he hsp⟩
      | _ => exact False.elim he
    | lit _ =>
      cases e₂ with
      | lit _ =>
        injection h with h; subst h
        exact ⟨_, rfl, exprEqPW_mkAppN he hsp⟩
      | _ => exact False.elim he

/-- `whnfTele` is congruent modulo `ExprEqPW` whenever `V.unfold` respects level equivalence. -/
theorem whnfTele_exprEqPW {V : ReconView}
    (hunfold : ∀ k us₁ us₂, us₁.length = us₂.length →
      (∀ φ : LevelParam → Nat, us₁.map (Level.eval φ) = us₂.map (Level.eval φ)) →
      match V.unfold k us₁, V.unfold k us₂ with
      | none, none => True
      | some none, some none => True
      | some (some v₁), some (some v₂) => ExprEqPW v₁ v₂
      | _, _ => False) (f : Nat) :
    ∀ {n : Nat} {e₁ e₂ w₁ : KExpr},
      ExprEqPW e₁ e₂ → whnfTele V f n e₁ = some w₁ →
      ∃ w₂, whnfTele V f n e₂ = some w₂ ∧ ExprEqPW w₁ w₂
  | 0, _, _, _, _, h => by simp [whnfTele] at h
  | n + 1, e₁, e₂, w₁, he, h => by
    simp only [whnfTele] at h ⊢
    cases hh₁ : hnf V f e₁ with
    | none => rw [hh₁] at h; cases h
    | some u₁ =>
      rw [hh₁] at h
      obtain ⟨u₂, hh₂, huEq⟩ := hnfSpine_exprEqPW hunfold he .nil hh₁
      change hnf V f e₂ = some u₂ at hh₂
      rw [hh₂]
      cases u₁ with
      | forallE d₁ b₁ m₁ =>
        cases u₂ with
        | forallE d₂ b₂ m₂ =>
          simp only [isForall] at h ⊢
          cases ht₁ : whnfTele V f n b₁ with
          | none => rw [ht₁] at h; cases h
          | some r₁ =>
            rw [ht₁] at h; injection h with h; subst h
            obtain ⟨r₂, ht₂, hrEq⟩ := whnfTele_exprEqPW hunfold f huEq.2.1 ht₁
            rw [ht₂]
            exact ⟨.forallE d₂ r₂ m₂, rfl, huEq.1, hrEq, huEq.2.2⟩
        | _ => exact False.elim huEq
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        cases u₂ with
        | forallE _ _ _ => exact False.elim huEq
        | _ =>
          simp only [isForall] at h ⊢
          injection h with h; subst h
          exact ⟨_, rfl, huEq⟩

/-- `whnfTele` on `ExprEqPW`-equivalent inputs (at possibly different fuels, under a `ClosedOn` view)
yields `ExprEqPW`-equivalent outputs. -/
theorem whnfTele_exprEqPW_unique {V : ReconView}
    (hunfold : ∀ k us₁ us₂, us₁.length = us₂.length →
      (∀ φ : LevelParam → Nat, us₁.map (Level.eval φ) = us₂.map (Level.eval φ)) →
      match V.unfold k us₁, V.unfold k us₂ with
      | none, none => True
      | some none, some none => True
      | some (some v₁), some (some v₂) => ExprEqPW v₁ v₂
      | _, _ => False)
    {f₁ f₂ n₁ n₂ : Nat} {e₁ e₂ w₁ w₂ : KExpr}
    (he : ExprEqPW e₁ e₂)
    (h₁ : whnfTele V f₁ n₁ e₁ = some w₁)
    (h₂ : whnfTele V f₂ n₂ e₂ = some w₂) :
    ExprEqPW w₁ w₂ := by
  let fM := max f₁ f₂
  let nM := max n₁ n₂
  have h₁' : whnfTele V fM nM e₁ = some w₁ :=
    whnfTele_leOn (ReconView.LeOn.refl V (fun _ => True)) (ReconView.closedOn_univ V)
      (Nat.le_max_left _ _) n₁ nM e₁ w₁ (Nat.le_max_left _ _) (rKeysAt_univ V e₁) h₁
  have h₂' : whnfTele V fM nM e₂ = some w₂ :=
    whnfTele_leOn (ReconView.LeOn.refl V (fun _ => True)) (ReconView.closedOn_univ V)
      (Nat.le_max_right _ _) n₂ nM e₂ w₂ (Nat.le_max_right _ _) (rKeysAt_univ V e₂) h₂
  obtain ⟨w₂', h₂'', heq⟩ := whnfTele_exprEqPW hunfold fM he h₁'
  rw [h₂'] at h₂''; injection h₂'' with h₂''; subst h₂''
  exact heq

/-- `projStep` commutes strictly with `shiftExpr off`. -/
theorem projStep_shiftExpr (V : ReconView) (off : Nat) (s : KKey) (i : Nat) (e : KExpr) :
    projStep V s i (shiftExpr off e) =
      (projStep V s i e).map (Option.map (shiftExpr off)) := by
  unfold projStep
  rw [shiftExpr_getAppFn, shiftExpr_getAppArgs]
  cases hf : e.getAppFn with
  | const ck cus =>
    simp only [shiftExpr]
    cases V.addr ck with
    | none => rfl
    | some ca =>
      dsimp only
      cases V.ctorOf ca with
      | none => rfl
      | some optCd =>
        cases optCd with
        | none => rfl
        | some cd =>
          dsimp only
          cases V.addr s with
          | none => rfl
          | some sa =>
            dsimp only
            cases V.ind sa with
            | none => rfl
            | some optSd =>
              cases optSd with
              | none => rfl
              | some sd =>
                dsimp only
                have hgate : projGate cd sd (cus.map (shiftLevel off))
                    (e.getAppArgs.map (shiftExpr off)) i =
                    projGate cd sd cus e.getAppArgs i := by
                  simp only [projGate, List.length_map]
                rw [hgate]
                cases projGate cd sd cus e.getAppArgs i with
                | false => rfl
                | true =>
                  cases V.modeled sd.blk with
                  | none => rfl
                  | some bm =>
                    cases bm with
                    | true => rfl
                    | false =>
                      rw [typeSortNever_shiftLevel]
                      cases typeSortNever sd.ty sd.np cus with
                      | false => rfl
                      | true => simp [List.getElem?_map]
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    rfl

/-- `hnfSpine` commutes with `shiftExpr off` up to `ExprEqPW` on any closed set `S` where
`V.unfold` commutes with `shiftExpr off` up to `ExprEqPW`. -/
theorem hnfSpine_shiftExpr {V : ReconView} {S : _root_.Address → Prop} {off : Nat}
    (hC : V.ClosedOn S)
    (hunfold : ∀ k us, (∀ a, V.addr k = some a → S a) →
      match V.unfold k us, V.unfold k (us.map (shiftLevel off)) with
      | none, none => True
      | some none, some none => True
      | some (some v₁), some (some v₂) => ExprEqPW (shiftExpr off v₁) v₂
      | _, _ => False)
    (hunfold_eqpw : ∀ k us₁ us₂, us₁.length = us₂.length →
      (∀ φ : LevelParam → Nat, us₁.map (Level.eval φ) = us₂.map (Level.eval φ)) →
      match V.unfold k us₁, V.unfold k us₂ with
      | none, none => True
      | some none, some none => True
      | some (some v₁), some (some v₂) => ExprEqPW v₁ v₂
      | _, _ => False) :
    ∀ {n : Nat} {e w₁ : KExpr} {sp : List KExpr},
      RKeysAt V S e → (∀ a ∈ sp, RKeysAt V S a) →
      hnfSpine V n e sp = some w₁ →
      ∃ w₂, hnfSpine V n (shiftExpr off e) (sp.map (shiftExpr off)) = some w₂ ∧
        ExprEqPW (shiftExpr off w₁) w₂ ∧ RKeysAt V S w₁
  | 0, _, _, _, _, _, h => by simp [hnfSpine] at h
  | n + 1, e, w₁, sp, hKe, hKsp, h => by
    cases e with
    | app f a =>
      simp only [shiftExpr, hnfSpine] at h ⊢
      exact hnfSpine_shiftExpr hC hunfold hunfold_eqpw
        (fun k hk => hKe k (.appFn hk))
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact fun k hk => hKe k (.appArg hk)
          · exact hKsp x hx')
        h
    | lam d b m =>
      cases sp with
      | nil =>
        injection h with h; subst h
        exact ⟨_, rfl, ExprEqPW.refl _, hKe⟩
      | cons a sp' =>
        simp only [List.map_cons, shiftExpr, hnfSpine] at h ⊢
        rw [shiftExpr_instantiate1Lift off a b 0]
        exact hnfSpine_shiftExpr hC hunfold hunfold_eqpw
          (rk_inst1Lift (fun k hk => hKe k (.lamBody hk)) (hKsp a List.mem_cons_self))
          (fun x hx => hKsp x (List.mem_cons_of_mem _ hx))
          h
    | const k us =>
      simp only [shiftExpr, hnfSpine] at h ⊢
      have hkS : ∀ a, V.addr k = some a → S a := hKe k (.const us)
      have hu := hunfold k us hkS
      cases hu₁ : V.unfold k us with
      | none => rw [hu₁] at h; cases h
      | some opt₁ =>
        rw [hu₁] at h hu
        cases hu₂ : V.unfold k (us.map (shiftLevel off)) with
        | none => rw [hu₂] at hu; cases opt₁ <;> exact False.elim hu
        | some opt₂ =>
          rw [hu₂] at hu
          cases opt₁ with
          | none =>
            cases opt₂ with
            | none =>
              injection h with h; subst h
              rw [shiftExpr_mkAppN]
              exact ⟨_, rfl, ExprEqPW.refl _, rk_mkAppN sp (.const k us) hKe hKsp⟩
            | some _ => exact False.elim hu
          | some v₁ =>
            cases opt₂ with
            | none => exact False.elim hu
            | some v₂ =>
              obtain ⟨w₂', h2', heq', hKw⟩ := hnfSpine_shiftExpr hC hunfold hunfold_eqpw
                (hC.unfold k us v₁ hkS hu₁) hKsp h
              obtain ⟨w₂, h2, heq2⟩ := hnfSpine_exprEqPW hunfold_eqpw hu
                (List.forall₂_same.mpr fun _ _ => ExprEqPW.refl _) h2'
              exact ⟨w₂, h2, exprEqPW_trans heq' heq2, hKw⟩
    | proj s i x =>
      simp only [shiftExpr, hnfSpine] at h ⊢
      cases hx₁ : hnfSpine V n x [] with
      | none => rw [hx₁] at h; cases h
      | some u₁ =>
        rw [hx₁] at h
        dsimp only at h
        obtain ⟨u₂, hx₂, huEq, hKu⟩ := hnfSpine_shiftExpr hC hunfold hunfold_eqpw
          (fun k hk => hKe k (.projBody hk)) (fun _ hm => by cases hm) hx₁
        simp only [List.map_nil] at hx₂
        rw [hx₂]
        dsimp only
        have hpS := projStep_shiftExpr V off s i u₁
        have hpEq := projStep_exprEqPW V s i huEq
        cases hp₁ : projStep V s i u₁ with
        | none => rw [hp₁] at h; cases h
        | some opt₁ =>
          rw [hp₁] at h hpS
          rw [hpS] at hpEq
          cases hp₂ : projStep V s i u₂ with
          | none => rw [hp₂] at hpEq; cases opt₁ <;> exact False.elim hpEq
          | some opt₂ =>
            rw [hp₂] at hpEq
            cases opt₁ with
            | none =>
              cases opt₂ with
              | none =>
                injection h with h; subst h
                rw [shiftExpr_mkAppN]
                refine ⟨_, rfl, exprEqPW_mkAppN
                  (show ExprEqPW (.proj _ _ _) (.proj _ _ _) from ⟨rfl, rfl, huEq⟩)
                  (List.forall₂_same.mpr fun _ _ => ExprEqPW.refl _),
                  rk_mkAppN sp (.proj s i u₁) (fun k hk => by
                    cases hk with
                    | proj _ _ => exact hKe s (.proj i x)
                    | projBody hk' => exact hKu k hk') hKsp⟩
              | some _ => exact False.elim hpEq
            | some y₁ =>
              cases opt₂ with
              | none => exact False.elim hpEq
              | some y₂ =>
                have hKy : RKeysAt V S y₁ := by
                  have hmem : y₁ ∈ u₁.getAppArgs := projStep_mem hp₁
                  have hsub : ∀ {e a : KExpr}, a ∈ e.getAppArgs →
                      ∀ k, Binding.KeyIn k a → Binding.KeyIn k e := by
                    intro e
                    induction e with
                    | app f arg ihf _ =>
                      intro a ha k hka
                      simp only [Expr.getAppArgs] at ha
                      rcases List.mem_append.mp ha with hf | harg
                      · exact .appFn (ihf hf k hka)
                      · simp only [List.mem_singleton] at harg; subst harg
                        exact .appArg hka
                    | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _
                    | letE _ _ _ _ | lit _ | proj _ _ _ =>
                      intro a ha; simp [Expr.getAppArgs] at ha
                  exact fun k hk => hKu k (hsub hmem k hk)
                obtain ⟨w₂', h2', heq', hKw⟩ := hnfSpine_shiftExpr hC hunfold hunfold_eqpw
                  hKy hKsp h
                obtain ⟨w₂, h2, heq2⟩ := hnfSpine_exprEqPW hunfold_eqpw hpEq
                  (List.forall₂_same.mpr fun _ _ => ExprEqPW.refl _) h2'
                exact ⟨w₂, h2, exprEqPW_trans heq' heq2, hKw⟩
    | bvar _ | fvar _ _ | sort _ | forallE _ _ _ | letE _ _ _ _ | lit _ =>
      injection h with h; subst h
      rw [shiftExpr_mkAppN]
      exact ⟨_, rfl, ExprEqPW.refl _, rk_mkAppN sp _ hKe hKsp⟩

/-- `whnfTele` commutes with `shiftExpr off` up to `ExprEqPW` on any closed set `S` where
`V.unfold` commutes with `shiftExpr off` up to `ExprEqPW`. -/
theorem whnfTele_shiftExpr {V : ReconView} {S : _root_.Address → Prop} {off : Nat}
    (hC : V.ClosedOn S)
    (hunfold : ∀ k us, (∀ a, V.addr k = some a → S a) →
      match V.unfold k us, V.unfold k (us.map (shiftLevel off)) with
      | none, none => True
      | some none, some none => True
      | some (some v₁), some (some v₂) => ExprEqPW (shiftExpr off v₁) v₂
      | _, _ => False)
    (hunfold_eqpw : ∀ k us₁ us₂, us₁.length = us₂.length →
      (∀ φ : LevelParam → Nat, us₁.map (Level.eval φ) = us₂.map (Level.eval φ)) →
      match V.unfold k us₁, V.unfold k us₂ with
      | none, none => True
      | some none, some none => True
      | some (some v₁), some (some v₂) => ExprEqPW v₁ v₂
      | _, _ => False) (f : Nat) :
    ∀ {n : Nat} {e w₁ : KExpr},
      RKeysAt V S e → whnfTele V f n e = some w₁ →
      ∃ w₂, whnfTele V f n (shiftExpr off e) = some w₂ ∧ ExprEqPW (shiftExpr off w₁) w₂
  | 0, _, _, _, h => by simp [whnfTele] at h
  | n + 1, e, w₁, hKe, h => by
    simp only [whnfTele] at h ⊢
    cases hh₁ : hnf V f e with
    | none => rw [hh₁] at h; cases h
    | some u₁ =>
      rw [hh₁] at h
      obtain ⟨u₂, hh₂, huEq, hKu⟩ := hnfSpine_shiftExpr hC hunfold hunfold_eqpw hKe
        (fun _ hm => by cases hm) hh₁
      simp only [List.map_nil] at hh₂
      change hnf V f (shiftExpr off e) = some u₂ at hh₂
      rw [hh₂]
      cases u₁ with
      | forallE d₁ b₁ m₁ =>
        cases u₂ with
        | forallE d₂ b₂ m₂ =>
          simp only [isForall] at h ⊢
          cases ht₁ : whnfTele V f n b₁ with
          | none => rw [ht₁] at h; cases h
          | some r₁ =>
            rw [ht₁] at h; injection h with h; subst h
            obtain ⟨r₂', ht₂', hrEq'⟩ := whnfTele_shiftExpr hC hunfold hunfold_eqpw f
              (fun k hk => hKu k (.allBody hk)) ht₁
            obtain ⟨r₂, ht₂, hrEq2⟩ := whnfTele_exprEqPW hunfold_eqpw f huEq.2.1 ht₂'
            rw [ht₂]
            exact ⟨.forallE d₂ r₂ m₂, rfl, huEq.1, exprEqPW_trans hrEq' hrEq2, huEq.2.2⟩
        | _ => exact False.elim huEq
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        cases u₂ with
        | forallE _ _ _ => exact False.elim huEq
        | _ =>
          simp only [isForall] at h ⊢
          injection h with h; subst h
          exact ⟨_, rfl, huEq⟩

private theorem rKeysAt_getAppArgs {V : ReconView} {S : _root_.Address → Prop} :
    ∀ {e : KExpr}, RKeysAt V S e → ∀ a ∈ e.getAppArgs, RKeysAt V S a
  | .app f a, h, x, hx => by
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hf | rfl
    · exact rKeysAt_getAppArgs (fun k hk => h k (.appFn hk)) x hf
    · exact fun k hk => h k (.appArg hk)
  | .bvar _, _, _, hx | .fvar _ _, _, _, hx | .sort _, _, _, hx
  | .const _ _, _, _, hx | .lam _ _ _, _, _, hx | .forallE _ _ _, _, _, hx
  | .letE _ _ _ _, _, _, hx | .lit _, _, _, hx | .proj _ _ _, _, _, hx => by
    simp [Expr.getAppArgs] at hx

/-- `hnfSpine` preserves `RKeysAt V S` whenever `V.unfold` preserves `S`. -/
theorem hnfSpine_keys {V : ReconView} {S : _root_.Address → Prop}
    (hUnf : ∀ k us v, (∀ a, V.addr k = some a → S a) → V.unfold k us = some (some v) → RKeysAt V S v) :
    ∀ {n : Nat} {e : KExpr} {sp : List KExpr} {r : KExpr},
      RKeysAt V S e → (∀ a ∈ sp, RKeysAt V S a) → hnfSpine V n e sp = some r → RKeysAt V S r
  | 0, _, _, _, _, _, h => by simp [hnfSpine] at h
  | n + 1, e, sp, r, hKe, hsp, h => by
    cases e with
    | bvar _ | fvar _ _ | sort _ | lit _ | forallE _ _ _ =>
      simp only [hnfSpine, Option.some.injEq] at h; subst h
      exact rk_mkAppN sp _ hKe hsp
    | app f a =>
      simp only [hnfSpine] at h
      exact hnfSpine_keys hUnf (fun k hk => hKe k (.appFn hk))
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact fun k hk => hKe k (.appArg hk)
          · exact hsp x hx') h
    | lam t b m =>
      cases sp with
      | nil =>
        simp only [hnfSpine, Option.some.injEq] at h; subst h; exact hKe
      | cons a sp' =>
        simp only [hnfSpine] at h
        exact hnfSpine_keys hUnf
          (rk_inst1Lift (fun k hk => hKe k (.lamBody hk)) (hsp a List.mem_cons_self))
          (fun x hx => hsp x (List.mem_cons_of_mem _ hx)) h
    | letE t v b lm =>
      simp only [hnfSpine, Option.some.injEq] at h; subst h; exact rk_mkAppN sp _ hKe hsp
    | const k us =>
      simp only [hnfSpine] at h
      cases hu : V.unfold k us with
      | none => rw [hu] at h; cases h
      | some x =>
        rw [hu] at h
        cases x with
        | none =>
          simp only [Option.some.injEq] at h; subst h
          exact rk_mkAppN sp _ hKe hsp
        | some v =>
          exact hnfSpine_keys hUnf (hUnf k us v (hKe k (.const _)) hu) hsp h
    | proj s i x =>
      simp only [hnfSpine] at h
      cases hw : hnfSpine V n x [] with
      | none => rw [hw] at h; cases h
      | some w =>
        rw [hw] at h; dsimp only at h
        have hKw := hnfSpine_keys hUnf (fun k hk => hKe k (.projBody hk)) (by simp) hw
        cases hp : projStep V s i w with
        | none => rw [hp] at h; cases h
        | some y =>
          rw [hp] at h
          cases y with
          | none =>
            simp only [Option.some.injEq] at h; subst h
            exact rk_mkAppN sp (.proj s i w) (fun k hk => by
              cases hk with
              | proj => exact hKe _ (.proj i x)
              | projBody h1 => exact hKw k h1) hsp
          | some e' =>
            exact hnfSpine_keys hUnf (rKeysAt_getAppArgs hKw e' (projStep_mem hp)) hsp h

/-- `whnfTele` preserves `RKeysAt V S` whenever `V.unfold` preserves `S`. -/
theorem whnfTele_keys {V : ReconView} {S : _root_.Address → Prop}
    (hUnf : ∀ k us v, (∀ a, V.addr k = some a → S a) → V.unfold k us = some (some v) → RKeysAt V S v)
    (f : Nat) :
    ∀ {n : Nat} {e r : KExpr}, RKeysAt V S e → whnfTele V f n e = some r → RKeysAt V S r
  | 0, _, _, _, h => by simp [whnfTele] at h
  | n + 1, e, r, hKe, h => by
    simp only [whnfTele] at h
    cases hh : hnf V f e with
    | none => rw [hh] at h; cases h
    | some w =>
      rw [hh] at h
      dsimp only at h
      have hKw := hnfSpine_keys hUnf hKe (by simp) hh
      cases hi : isForall w with
      | none =>
        rw [hi] at h; injection h with h; subst h
        exact hKw
      | some p =>
        rcases p with ⟨d, b, m⟩
        rw [hi] at h
        dsimp only at h
        cases ht : whnfTele V f n b with
        | none => rw [ht] at h; cases h
        | some q =>
          rw [ht] at h; injection h with h; subst h
          have hKb := isForall_keys hi hKw
          have hKq := whnfTele_keys hUnf f hKb.2 ht
          intro k hk
          cases hk with
          | allTy hk' => exact hKb.1 k hk'
          | allBody hk' => exact hKq k hk'

/-- `Binding.KeyIn` is invariant under `shiftExpr off`. -/
theorem keyIn_shiftExpr (off : Nat) (k : KKey) :
    ∀ e : KExpr, Binding.KeyIn k (shiftExpr off e) ↔ Binding.KeyIn k e
  | .bvar _ | .sort _ | .lit _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .fvar _ t =>
    ⟨fun h => by cases h with | fvarTy h' => exact .fvarTy ((keyIn_shiftExpr off k t).mp h'),
     fun h => by cases h with | fvarTy h' => exact .fvarTy ((keyIn_shiftExpr off k t).mpr h')⟩
  | .const c _ =>
    ⟨fun h => by cases h; exact .const _, fun h => by cases h; exact .const _⟩
  | .app f a =>
    ⟨fun h => by
      cases h with
      | appFn h' => exact .appFn ((keyIn_shiftExpr off k f).mp h')
      | appArg h' => exact .appArg ((keyIn_shiftExpr off k a).mp h'),
     fun h => by
      cases h with
      | appFn h' => exact .appFn ((keyIn_shiftExpr off k f).mpr h')
      | appArg h' => exact .appArg ((keyIn_shiftExpr off k a).mpr h')⟩
  | .lam t b _ =>
    ⟨fun h => by
      cases h with
      | lamTy h' => exact .lamTy ((keyIn_shiftExpr off k t).mp h')
      | lamBody h' => exact .lamBody ((keyIn_shiftExpr off k b).mp h'),
     fun h => by
      cases h with
      | lamTy h' => exact .lamTy ((keyIn_shiftExpr off k t).mpr h')
      | lamBody h' => exact .lamBody ((keyIn_shiftExpr off k b).mpr h')⟩
  | .forallE t b _ =>
    ⟨fun h => by
      cases h with
      | allTy h' => exact .allTy ((keyIn_shiftExpr off k t).mp h')
      | allBody h' => exact .allBody ((keyIn_shiftExpr off k b).mp h'),
     fun h => by
      cases h with
      | allTy h' => exact .allTy ((keyIn_shiftExpr off k t).mpr h')
      | allBody h' => exact .allBody ((keyIn_shiftExpr off k b).mpr h')⟩
  | .letE t v b _ =>
    ⟨fun h => by
      cases h with
      | letTy h' => exact .letTy ((keyIn_shiftExpr off k t).mp h')
      | letVal h' => exact .letVal ((keyIn_shiftExpr off k v).mp h')
      | letBody h' => exact .letBody ((keyIn_shiftExpr off k b).mp h'),
     fun h => by
      cases h with
      | letTy h' => exact .letTy ((keyIn_shiftExpr off k t).mpr h')
      | letVal h' => exact .letVal ((keyIn_shiftExpr off k v).mpr h')
      | letBody h' => exact .letBody ((keyIn_shiftExpr off k b).mpr h')⟩
  | .proj s i e =>
    ⟨fun h => by
      cases h with
      | proj _ _ => exact .proj i e
      | projBody h' => exact .projBody ((keyIn_shiftExpr off k e).mp h'),
     fun h => by
      cases h with
      | proj _ _ => exact .proj i (shiftExpr off e)
      | projBody h' => exact .projBody ((keyIn_shiftExpr off k e).mpr h')⟩

/-- `Binding.KeyIn` is invariant under `ExprEqPW` on fvar-free terms. -/
theorem keyIn_exprEqPW (k : KKey) :
    ∀ {e₁ e₂ : KExpr}, ExprEqPW e₁ e₂ → e₁.hasFvar = false → e₂.hasFvar = false →
      (Binding.KeyIn k e₁ ↔ Binding.KeyIn k e₂)
  | .bvar _, .bvar _, _, _, _ | .sort _, .sort _, _, _, _ | .lit _, .lit _, _, _, _ =>
    ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .fvar _ _, _, _, h1, _ => by simp [Expr.hasFvar] at h1
  | .const c₁ _, .const c₂ _, he, _, _ => by
    obtain ⟨rfl, _, _⟩ := he
    exact ⟨fun h => (by cases h; exact .const _), fun h => (by cases h; exact .const _)⟩
  | .app f₁ a₁, .app f₂ a₂, he, h1, h2 => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h1 h2
    have ihf := keyIn_exprEqPW k he.1 h1.1 h2.1
    have iha := keyIn_exprEqPW k he.2 h1.2 h2.2
    exact ⟨fun h => (by cases h with | appFn h' => exact .appFn (ihf.mp h') | appArg h' => exact .appArg (iha.mp h')),
           fun h => (by cases h with | appFn h' => exact .appFn (ihf.mpr h') | appArg h' => exact .appArg (iha.mpr h'))⟩
  | .lam t₁ b₁ _, .lam t₂ b₂ _, he, h1, h2 => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h1 h2
    have iht := keyIn_exprEqPW k he.1 h1.1 h2.1
    have ihb := keyIn_exprEqPW k he.2.1 h1.2 h2.2
    exact ⟨fun h => (by cases h with | lamTy h' => exact .lamTy (iht.mp h') | lamBody h' => exact .lamBody (ihb.mp h')),
           fun h => (by cases h with | lamTy h' => exact .lamTy (iht.mpr h') | lamBody h' => exact .lamBody (ihb.mpr h'))⟩
  | .forallE t₁ b₁ _, .forallE t₂ b₂ _, he, h1, h2 => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h1 h2
    have iht := keyIn_exprEqPW k he.1 h1.1 h2.1
    have ihb := keyIn_exprEqPW k he.2.1 h1.2 h2.2
    exact ⟨fun h => (by cases h with | allTy h' => exact .allTy (iht.mp h') | allBody h' => exact .allBody (ihb.mp h')),
           fun h => (by cases h with | allTy h' => exact .allTy (iht.mpr h') | allBody h' => exact .allBody (ihb.mpr h'))⟩
  | .letE t₁ v₁ b₁ _, .letE t₂ v₂ b₂ _, he, h1, h2 => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h1 h2
    have iht := keyIn_exprEqPW k he.1 h1.1.1 h2.1.1
    have ihv := keyIn_exprEqPW k he.2.1 h1.1.2 h2.1.2
    have ihb := keyIn_exprEqPW k he.2.2 h1.2 h2.2
    exact ⟨fun h => (by cases h with | letTy h' => exact .letTy (iht.mp h') | letVal h' => exact .letVal (ihv.mp h') | letBody h' => exact .letBody (ihb.mp h')),
           fun h => (by cases h with | letTy h' => exact .letTy (iht.mpr h') | letVal h' => exact .letVal (ihv.mpr h') | letBody h' => exact .letBody (ihb.mpr h'))⟩
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂, he, h1, h2 => by
    obtain ⟨rfl, rfl, he'⟩ := he
    have ihe := keyIn_exprEqPW k he' h1 h2
    exact ⟨fun h => (by cases h with | proj _ _ => exact .proj _ _ | projBody h' => exact .projBody (ihe.mp h')),
           fun h => (by cases h with | proj _ _ => exact .proj _ _ | projBody h' => exact .projBody (ihe.mpr h'))⟩
  | .bvar _, .fvar _ _, he, _, _ | .bvar _, .sort _, he, _, _ | .bvar _, .const _ _, he, _, _
  | .bvar _, .app _ _, he, _, _ | .bvar _, .lam _ _ _, he, _, _ | .bvar _, .forallE _ _ _, he, _, _
  | .bvar _, .letE _ _ _ _, he, _, _ | .bvar _, .lit _, he, _, _ | .bvar _, .proj _ _ _, he, _, _
  | .sort _, .bvar _, he, _, _ | .sort _, .fvar _ _, he, _, _ | .sort _, .const _ _, he, _, _
  | .sort _, .app _ _, he, _, _ | .sort _, .lam _ _ _, he, _, _ | .sort _, .forallE _ _ _, he, _, _
  | .sort _, .letE _ _ _ _, he, _, _ | .sort _, .lit _, he, _, _ | .sort _, .proj _ _ _, he, _, _
  | .const _ _, .bvar _, he, _, _ | .const _ _, .fvar _ _, he, _, _ | .const _ _, .sort _, he, _, _
  | .const _ _, .app _ _, he, _, _ | .const _ _, .lam _ _ _, he, _, _ | .const _ _, .forallE _ _ _, he, _, _
  | .const _ _, .letE _ _ _ _, he, _, _ | .const _ _, .lit _, he, _, _ | .const _ _, .proj _ _ _, he, _, _
  | .app _ _, .bvar _, he, _, _ | .app _ _, .fvar _ _, he, _, _ | .app _ _, .sort _, he, _, _
  | .app _ _, .const _ _, he, _, _ | .app _ _, .lam _ _ _, he, _, _ | .app _ _, .forallE _ _ _, he, _, _
  | .app _ _, .letE _ _ _ _, he, _, _ | .app _ _, .lit _, he, _, _ | .app _ _, .proj _ _ _, he, _, _
  | .lam _ _ _, .bvar _, he, _, _ | .lam _ _ _, .fvar _ _, he, _, _ | .lam _ _ _, .sort _, he, _, _
  | .lam _ _ _, .const _ _, he, _, _ | .lam _ _ _, .app _ _, he, _, _ | .lam _ _ _, .forallE _ _ _, he, _, _
  | .lam _ _ _, .letE _ _ _ _, he, _, _ | .lam _ _ _, .lit _, he, _, _ | .lam _ _ _, .proj _ _ _, he, _, _
  | .forallE _ _ _, .bvar _, he, _, _ | .forallE _ _ _, .fvar _ _, he, _, _ | .forallE _ _ _, .sort _, he, _, _
  | .forallE _ _ _, .const _ _, he, _, _ | .forallE _ _ _, .app _ _, he, _, _ | .forallE _ _ _, .lam _ _ _, he, _, _
  | .forallE _ _ _, .letE _ _ _ _, he, _, _ | .forallE _ _ _, .lit _, he, _, _ | .forallE _ _ _, .proj _ _ _, he, _, _
  | .letE _ _ _ _, .bvar _, he, _, _ | .letE _ _ _ _, .fvar _ _, he, _, _ | .letE _ _ _ _, .sort _, he, _, _
  | .letE _ _ _ _, .const _ _, he, _, _ | .letE _ _ _ _, .app _ _, he, _, _ | .letE _ _ _ _, .lam _ _ _, he, _, _
  | .letE _ _ _ _, .forallE _ _ _, he, _, _ | .letE _ _ _ _, .lit _, he, _, _ | .letE _ _ _ _, .proj _ _ _, he, _, _
  | .lit _, .bvar _, he, _, _ | .lit _, .fvar _ _, he, _, _ | .lit _, .sort _, he, _, _
  | .lit _, .const _ _, he, _, _ | .lit _, .app _ _, he, _, _ | .lit _, .lam _ _ _, he, _, _
  | .lit _, .forallE _ _ _, he, _, _ | .lit _, .letE _ _ _ _, he, _, _ | .lit _, .proj _ _ _, he, _, _
  | .proj _ _ _, .bvar _, he, _, _ | .proj _ _ _, .fvar _ _, he, _, _ | .proj _ _ _, .sort _, he, _, _
  | .proj _ _ _, .const _ _, he, _, _ | .proj _ _ _, .app _ _, he, _, _ | .proj _ _ _, .lam _ _ _, he, _, _
  | .proj _ _ _, .forallE _ _ _, he, _, _ | .proj _ _ _, .letE _ _ _ _, he, _, _ | .proj _ _ _, .lit _, he, _, _ =>
    False.elim he

/-- Any term whose keys avoid `ns` satisfies `exprMemberFree ns = true`. -/
theorem exprMemberFree_of_not_keyIn {ns : List KKey} :
    ∀ {e : KExpr}, (∀ k ∈ ns, ¬ Binding.KeyIn k e) → exprMemberFree ns e = true
  | .bvar _, _ | .sort _, _ | .fvar _ _, _ | .lit _, _ => rfl
  | .const c _, h => by
    simp only [exprMemberFree, Bool.not_eq_true']
    by_contra hc
    have hmem : c ∈ ns := List.contains_iff_mem.mp (Bool.eq_true_of_not_eq_false hc)
    exact h c hmem (.const _)
  | .app f a, h => by
    simp only [exprMemberFree, Bool.and_eq_true]
    exact ⟨exprMemberFree_of_not_keyIn fun k hk hkf => h k hk (.appFn hkf),
           exprMemberFree_of_not_keyIn fun k hk hka => h k hk (.appArg hka)⟩
  | .lam t b _, h => by
    simp only [exprMemberFree, Bool.and_eq_true]
    exact ⟨exprMemberFree_of_not_keyIn fun k hk hkt => h k hk (.lamTy hkt),
           exprMemberFree_of_not_keyIn fun k hk hkb => h k hk (.lamBody hkb)⟩
  | .forallE t b _, h => by
    simp only [exprMemberFree, Bool.and_eq_true]
    exact ⟨exprMemberFree_of_not_keyIn fun k hk hkt => h k hk (.allTy hkt),
           exprMemberFree_of_not_keyIn fun k hk hkb => h k hk (.allBody hkb)⟩
  | .letE t v b _, h => by
    simp only [exprMemberFree, Bool.and_eq_true]
    exact ⟨⟨exprMemberFree_of_not_keyIn fun k hk hkt => h k hk (.letTy hkt),
            exprMemberFree_of_not_keyIn fun k hk hkv => h k hk (.letVal hkv)⟩,
           exprMemberFree_of_not_keyIn fun k hk hkb => h k hk (.letBody hkb)⟩
  | .proj s i e, h => by
    simp only [exprMemberFree, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, exprMemberFree_of_not_keyIn fun k hk hke => h k hk (.projBody hke)⟩
    by_contra hc
    have hmem : s ∈ ns := List.contains_iff_mem.mp (Bool.eq_true_of_not_eq_false hc)
    exact h s hmem (.proj i e)

/-- Any term with `RKeysAt V S e` where `S` is disjoint from every address of `ns` is
`exprMemberFree ns`. -/
theorem exprMemberFree_of_rKeysAt {V : ReconView} {S : _root_.Address → Prop} {ns : List KKey}
    (haddr : ∀ k ∈ ns, ∃ a, V.addr k = some a ∧ ¬ S a)
    {e : KExpr} (hK : RKeysAt V S e) :
    exprMemberFree ns e = true :=
  exprMemberFree_of_not_keyIn fun k hk hki => by
    obtain ⟨a, ha, hnotS⟩ := haddr k hk
    exact hnotS (hK k hki a ha)

end WhnfTeleLift

/-! ## Section 4: Algebraic hole-substitution bridge and `CertPos*` → `RecPos*` lifting -/

section CertPosAlgebra

/-- `substBVars` cancels `liftLooseBVars (k + dvs.length)` on terms whose loose bvars lie within
`d + gParams.length`. -/
theorem substBVars_liftLooseBVars_gen {gParams dvs : List KExpr} {k : Nat} :
    ∀ (d : Nat) (e : KExpr), e.looseBVarsBounded (d + gParams.length) = true →
      substBVars (gParams ++ dvs) (k + d) (e.liftLooseBVars (k + dvs.length) d) =
        substBVars gParams d e
  | d, .bvar j, hlb => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp only [Expr.liftLooseBVars]
    by_cases hj : d ≤ j
    · have h1 : k + d ≤ j + (k + dvs.length) ∧
          j + (k + dvs.length) < k + d + (gParams ++ dvs).length := by
        simp only [List.length_append]; omega
      have h2 : d ≤ j ∧ j < d + gParams.length := by omega
      simp only [hj, ↓reduceIte, substBVars, h1, h2, and_self]
      have hidx : k + d + (gParams ++ dvs).length - 1 - (j + (k + dvs.length)) =
          d + gParams.length - 1 - j := by
        simp only [List.length_append]; omega
      have hlt : d + gParams.length - 1 - j < gParams.length := by omega
      rw [hidx, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      rfl
    · have h1 : ¬ (k + d ≤ j ∧ j < k + d + (gParams ++ dvs).length) := by omega
      have h2 : ¬ (d ≤ j ∧ j < d + gParams.length) := by omega
      simp only [hj, ↓reduceIte, substBVars, h1, h2, false_and]
  | _, .fvar _ _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | d, .app f a, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.liftLooseBVars, substBVars,
      substBVars_liftLooseBVars_gen d f hlb.1, substBVars_liftLooseBVars_gen d a hlb.2]
  | d, .lam t b m, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have hb : b.looseBVarsBounded (d + 1 + gParams.length) = true := by
      simpa only [Nat.add_right_comm] using hlb.2
    have hstep := substBVars_liftLooseBVars_gen (gParams := gParams) (dvs := dvs) (k := k) (d + 1) b hb
    simp only [Expr.liftLooseBVars, substBVars, substBVars_liftLooseBVars_gen d t hlb.1]
    rw [← Nat.add_assoc] at hstep
    rw [hstep]
  | d, .forallE t b m, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have hb : b.looseBVarsBounded (d + 1 + gParams.length) = true := by
      simpa only [Nat.add_right_comm] using hlb.2
    have hstep := substBVars_liftLooseBVars_gen (gParams := gParams) (dvs := dvs) (k := k) (d + 1) b hb
    simp only [Expr.liftLooseBVars, substBVars, substBVars_liftLooseBVars_gen d t hlb.1]
    rw [← Nat.add_assoc] at hstep
    rw [hstep]
  | d, .letE t v b l, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have hb : b.looseBVarsBounded (d + 1 + gParams.length) = true := by
      simpa only [Nat.add_right_comm] using hlb.2
    have hstep := substBVars_liftLooseBVars_gen (gParams := gParams) (dvs := dvs) (k := k) (d + 1) b hb
    simp only [Expr.liftLooseBVars, substBVars, substBVars_liftLooseBVars_gen d t hlb.1.1,
      substBVars_liftLooseBVars_gen d v hlb.1.2]
    rw [← Nat.add_assoc] at hstep
    rw [hstep]
  | d, .proj s i e, hlb => by
    simp only [Expr.liftLooseBVars, substBVars, substBVars_liftLooseBVars_gen d e hlb]

/-- `substBVars` respects `ExprEqPW` in both the substitution list and the term. -/
theorem exprEqPW_substBVars_congr {vs₁ vs₂ : List KExpr} (hvs : List.Forall₂ ExprEqPW vs₁ vs₂) :
    ∀ (c : Nat) {e₁ e₂ : KExpr}, ExprEqPW e₁ e₂ →
      ExprEqPW (substBVars vs₁ c e₁) (substBVars vs₂ c e₂)
  | c, .bvar i, .bvar j, he => by
    simp only [ExprEqPW] at he; subst he
    simp only [substBVars, hvs.length_eq]
    split
    · next h =>
      have hi1 : c + vs₁.length - 1 - i < vs₁.length := by rw [hvs.length_eq]; omega
      have hi2 : c + vs₂.length - 1 - i < vs₂.length := by omega
      rw [← hvs.length_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hvs.length_eq ▸ hi1), Option.getD_some]
      exact (list_forall₂_iff_getElem.mp hvs).2 _ hi1 (hvs.length_eq ▸ hi1)
    · rfl
  | _, .fvar _ _, .fvar _ _, he => he
  | _, .sort _, .sort _, he => he
  | _, .const _ _, .const _ _, he => he
  | _, .lit _, .lit _, he => he
  | c, .app f₁ a₁, .app f₂ a₂, he =>
    ⟨exprEqPW_substBVars_congr hvs c he.1, exprEqPW_substBVars_congr hvs c he.2⟩
  | c, .lam t₁ b₁ _, .lam t₂ b₂ _, he =>
    ⟨exprEqPW_substBVars_congr hvs c he.1, exprEqPW_substBVars_congr hvs (c + 1) he.2.1, he.2.2⟩
  | c, .forallE t₁ b₁ _, .forallE t₂ b₂ _, he =>
    ⟨exprEqPW_substBVars_congr hvs c he.1, exprEqPW_substBVars_congr hvs (c + 1) he.2.1, he.2.2⟩
  | c, .letE t₁ v₁ b₁ _, .letE t₂ v₂ b₂ _, he =>
    ⟨exprEqPW_substBVars_congr hvs c he.1, exprEqPW_substBVars_congr hvs c he.2.1,
      exprEqPW_substBVars_congr hvs (c + 1) he.2.2⟩
  | c, .proj _ _ _, .proj _ _ _, he =>
    ⟨he.1, he.2.1, exprEqPW_substBVars_congr hvs c he.2.2⟩
  | _, .bvar _, .fvar _ _, he | _, .bvar _, .sort _, he | _, .bvar _, .const _ _, he
  | _, .bvar _, .app _ _, he | _, .bvar _, .lam _ _ _, he | _, .bvar _, .forallE _ _ _, he
  | _, .bvar _, .letE _ _ _ _, he | _, .bvar _, .lit _, he | _, .bvar _, .proj _ _ _, he
  | _, .fvar _ _, .bvar _, he | _, .fvar _ _, .sort _, he | _, .fvar _ _, .const _ _, he
  | _, .fvar _ _, .app _ _, he | _, .fvar _ _, .lam _ _ _, he | _, .fvar _ _, .forallE _ _ _, he
  | _, .fvar _ _, .letE _ _ _ _, he | _, .fvar _ _, .lit _, he | _, .fvar _ _, .proj _ _ _, he
  | _, .sort _, .bvar _, he | _, .sort _, .fvar _ _, he | _, .sort _, .const _ _, he
  | _, .sort _, .app _ _, he | _, .sort _, .lam _ _ _, he | _, .sort _, .forallE _ _ _, he
  | _, .sort _, .letE _ _ _ _, he | _, .sort _, .lit _, he | _, .sort _, .proj _ _ _, he
  | _, .const _ _, .bvar _, he | _, .const _ _, .fvar _ _, he | _, .const _ _, .sort _, he
  | _, .const _ _, .app _ _, he | _, .const _ _, .lam _ _ _, he | _, .const _ _, .forallE _ _ _, he
  | _, .const _ _, .letE _ _ _ _, he | _, .const _ _, .lit _, he | _, .const _ _, .proj _ _ _, he
  | _, .app _ _, .bvar _, he | _, .app _ _, .fvar _ _, he | _, .app _ _, .sort _, he
  | _, .app _ _, .const _ _, he | _, .app _ _, .lam _ _ _, he | _, .app _ _, .forallE _ _ _, he
  | _, .app _ _, .letE _ _ _ _, he | _, .app _ _, .lit _, he | _, .app _ _, .proj _ _ _, he
  | _, .lam _ _ _, .bvar _, he | _, .lam _ _ _, .fvar _ _, he | _, .lam _ _ _, .sort _, he
  | _, .lam _ _ _, .const _ _, he | _, .lam _ _ _, .app _ _, he | _, .lam _ _ _, .forallE _ _ _, he
  | _, .lam _ _ _, .letE _ _ _ _, he | _, .lam _ _ _, .lit _, he | _, .lam _ _ _, .proj _ _ _, he
  | _, .forallE _ _ _, .bvar _, he | _, .forallE _ _ _, .fvar _ _, he | _, .forallE _ _ _, .sort _, he
  | _, .forallE _ _ _, .const _ _, he | _, .forallE _ _ _, .app _ _, he | _, .forallE _ _ _, .lam _ _ _, he
  | _, .forallE _ _ _, .letE _ _ _ _, he | _, .forallE _ _ _, .lit _, he | _, .forallE _ _ _, .proj _ _ _, he
  | _, .letE _ _ _ _, .bvar _, he | _, .letE _ _ _ _, .fvar _ _, he | _, .letE _ _ _ _, .sort _, he
  | _, .letE _ _ _ _, .const _ _, he | _, .letE _ _ _ _, .app _ _, he | _, .letE _ _ _ _, .lam _ _ _, he
  | _, .letE _ _ _ _, .forallE _ _ _, he | _, .letE _ _ _ _, .lit _, he | _, .letE _ _ _ _, .proj _ _ _, he
  | _, .lit _, .bvar _, he | _, .lit _, .fvar _ _, he | _, .lit _, .sort _, he
  | _, .lit _, .const _ _, he | _, .lit _, .app _ _, he | _, .lit _, .lam _ _ _, he
  | _, .lit _, .forallE _ _ _, he | _, .lit _, .letE _ _ _ _, he | _, .lit _, .proj _ _ _, he
  | _, .proj _ _ _, .bvar _, he | _, .proj _ _ _, .fvar _ _, he | _, .proj _ _ _, .sort _, he
  | _, .proj _ _ _, .const _ _, he | _, .proj _ _ _, .app _ _, he | _, .proj _ _ _, .lam _ _ _, he
  | _, .proj _ _ _, .forallE _ _ _, he | _, .proj _ _ _, .letE _ _ _ _, he | _, .proj _ _ _, .lit _, he =>
    False.elim he

theorem certBvarsDesc_length (top : Nat) : ∀ n : Nat, (certBvarsDesc (md := .anon) top n).length = n
  | 0 => rfl
  | n + 1 => by simp [certBvarsDesc, certBvarsDesc_length (top - 1) n]

theorem certBvarsDesc_getElem? : ∀ (top n i : Nat), i < n →
    (certBvarsDesc (md := .anon) top n)[i]? = some (.bvar (top - 1 - i))
  | _, 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | top, n + 1, 0, _ => by simp [certBvarsDesc]
  | top, n + 1, i + 1, hi => by
    simp only [certBvarsDesc, List.getElem?_cons_succ]
    rw [certBvarsDesc_getElem? (top - 1) n i (Nat.lt_of_succ_lt_succ hi)]
    congr 2; omega

theorem substBVars_certBvarsDesc (gParams : List KExpr) :
    (certBvarsDesc gParams.length gParams.length).map (substBVars gParams 0) = gParams := by
  apply List.ext_getElem
  · simp [certBvarsDesc_length]
  · intro i h1 h2
    simp only [List.getElem_map]
    have hg := certBvarsDesc_getElem? gParams.length gParams.length i h2
    have h1' : i < (certBvarsDesc (md := .anon) gParams.length gParams.length).length := by
      rw [certBvarsDesc_length]; exact h2
    have hget : (certBvarsDesc gParams.length gParams.length)[i]'h1' =
        .bvar (gParams.length - 1 - i) := by
      have := List.getElem?_eq_getElem h1'
      rw [hg] at this; exact Option.some.inj this.symm
    rw [hget]
    simp only [substBVars, Nat.zero_le, Nat.zero_add, true_and,
      show gParams.length - 1 - i < gParams.length by omega, ↓reduceIte]
    have hidx : gParams.length - 1 - (gParams.length - 1 - i) = i := by omega
    rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl

/-- Master bridge relating `uReplaceFVars (recNfBackMap ...)` (used by `RecPos*` / `BlockChecked`)
to `substBVars (gParams ++ dfvs.take loc) k (certSubstHoles ...)` (used by `CertPos*` / `ModeledRecsSpec`). -/
theorem exprEqPW_uReplaceFVars_recNfBackMap_certSubstHoles
    {nP hi loc : Nat} {gParams dfvs concTargets fvarTargets : List KExpr}
    (hle : nP ≤ hi)
    (hgpLen : gParams.length = nP)
    (hgpFv : ∀ p < nP, ∃ d, gParams[p]? = some (.fvar p d))
    (hloc : loc ≤ dfvs.length)
    (hctLen : concTargets.length = hi - nP)
    (hftLen : fvarTargets.length = hi - nP)
    (htargets : ∀ m < hi - nP,
      (concTargets.getD m (.sort .zero)).looseBVarsBounded nP = true ∧
      ExprEqPW (fvarTargets.getD m default) (substBVars gParams 0 (concTargets.getD m (.sort .zero)))) :
    ∀ (k : Nat) (e : KExpr), e.looseBVarsBounded k = true → e.fvarsBelow (hi + loc) →
      ExprEqPW (Ix.Kernel.Model.Uniform.uReplaceFVars (recNfBackMap nP hi fvarTargets dfvs) e)
        (substBVars (gParams ++ dfvs.take loc) k (certSubstHoles nP hi concTargets loc k e))
  | k, .bvar i, hlb, _ => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp only [Ix.Kernel.Model.Uniform.uReplaceFVars, certSubstHoles, substBVars]
    have hnot : ¬ (k ≤ i ∧ i < k + (gParams ++ dfvs.take loc).length) := by omega
    simp only [hnot, ↓reduceIte]
    rfl
  | k, .fvar idx ty, _, hfv => by
    have hlt : idx < hi + loc := hfv
    simp only [Ix.Kernel.Model.Uniform.uReplaceFVars, recNfBackMap, certSubstHoles]
    by_cases h1 : idx < nP
    · simp only [h1, ↓reduceIte, Option.getD_none, substBVars]
      have hdvsLen : (dfvs.take loc).length = loc := by simp [Nat.min_eq_left hloc]
      have hcond : k ≤ k + loc + (nP - 1 - idx) ∧
          k + loc + (nP - 1 - idx) < k + (gParams ++ dfvs.take loc).length := by
        simp only [List.length_append, hgpLen, hdvsLen]; omega
      simp only [hcond, and_self, ↓reduceIte]
      have hidx : k + (gParams ++ dfvs.take loc).length - 1 - (k + loc + (nP - 1 - idx)) = idx := by
        simp only [List.length_append, hgpLen, hdvsLen]; omega
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_left (hgpLen.symm ▸ h1)]
      obtain ⟨d, hd⟩ := hgpFv idx h1
      rw [hd]; rfl
    · by_cases h2 : idx < hi
      · simp only [h1, h2, ↓reduceIte]
        have hm : idx - nP < hi - nP := by omega
        obtain ⟨hlbC, heqT⟩ := htargets (idx - nP) hm
        have hdvsLen : (dfvs.take loc).length = loc := by simp [Nat.min_eq_left hloc]
        have hsub := substBVars_liftLooseBVars_gen (gParams := gParams) (dvs := dfvs.take loc)
          (k := k) 0 (concTargets.getD (idx - nP) (.sort .zero)) (by simpa [hgpLen] using hlbC)
        simp only [Nat.add_zero, hdvsLen] at hsub
        rw [hsub]
        have hft : fvarTargets[idx - nP]?.getD (.fvar idx ty) = fvarTargets.getD (idx - nP) default := by
          have hltF : idx - nP < fvarTargets.length := hftLen.symm ▸ hm
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltF]; rfl
        rw [hft]
        exact heqT
      · simp only [h1, h2, hlt, ↓reduceIte, substBVars]
        have hdvsLen : (dfvs.take loc).length = loc := by simp [Nat.min_eq_left hloc]
        have hcond : k ≤ k + (hi + loc - 1 - idx) ∧
            k + (hi + loc - 1 - idx) < k + (gParams ++ dfvs.take loc).length := by
          simp only [List.length_append, hgpLen, hdvsLen]; omega
        simp only [hcond, and_self, ↓reduceIte]
        have hidx : k + (gParams ++ dfvs.take loc).length - 1 - (k + (hi + loc - 1 - idx)) =
            nP + (idx - hi) := by
          simp only [List.length_append, hgpLen, hdvsLen]; omega
        have hr : idx - hi < loc := by omega
        have hrDf : idx - hi < dfvs.length := by omega
        rw [hidx, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hgpLen, Nat.add_sub_cancel_left,
          List.getElem?_take_of_lt hr, List.getElem?_eq_getElem hrDf]
        exact ExprEqPW.refl _
  | _, .sort _, _, _ | _, .const _ _, _, _ | _, .lit _, _, _ => ExprEqPW.refl _
  | k, .app f a, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    exact ⟨exprEqPW_uReplaceFVars_recNfBackMap_certSubstHoles hle hgpLen hgpFv hloc hctLen hftLen htargets k f hlb.1 hfv.1,
           exprEqPW_uReplaceFVars_recNfBackMap_certSubstHoles hle hgpLen hgpFv hloc hctLen hftLen htargets k a hlb.2 hfv.2⟩
  | k, .lam t b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    exact ⟨exprEqPW_uReplaceFVars_recNfBackMap_certSubstHoles hle hgpLen hgpFv hloc hctLen hftLen htargets k t hlb.1 hfv.1,
           exprEqPW_uReplaceFVars_recNfBackMap_certSubstHoles hle hgpLen hgpFv hloc hctLen hftLen htargets (k + 1) b hlb.2 hfv.2,
           fun _ => rfl⟩
  | k, .forallE t b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    exact ⟨exprEqPW_uReplaceFVars_recNfBackMap_certSubstHoles hle hgpLen hgpFv hloc hctLen hftLen htargets k t hlb.1 hfv.1,
           exprEqPW_uReplaceFVars_recNfBackMap_certSubstHoles hle hgpLen hgpFv hloc hctLen hftLen htargets (k + 1) b hlb.2 hfv.2,
           fun _ => rfl⟩
  | k, .letE t v b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    exact ⟨exprEqPW_uReplaceFVars_recNfBackMap_certSubstHoles hle hgpLen hgpFv hloc hctLen hftLen htargets k t hlb.1.1 hfv.1,
           exprEqPW_uReplaceFVars_recNfBackMap_certSubstHoles hle hgpLen hgpFv hloc hctLen hftLen htargets k v hlb.1.2 hfv.2.1,
           exprEqPW_uReplaceFVars_recNfBackMap_certSubstHoles hle hgpLen hgpFv hloc hctLen hftLen htargets (k + 1) b hlb.2 hfv.2.2⟩
  | k, .proj _ _ e, hlb, hfv =>
    ⟨rfl, rfl, exprEqPW_uReplaceFVars_recNfBackMap_certSubstHoles hle hgpLen hgpFv hloc hctLen hftLen htargets k e hlb hfv⟩

theorem certSubstHoles_mkAppN (nP hi : Nat) (targets : List KExpr) (loc k : Nat)
    (head : KExpr) (args : List KExpr) :
    certSubstHoles nP hi targets loc k (Expr.mkAppN head args) =
      Expr.mkAppN (certSubstHoles nP hi targets loc k head)
        (args.map (certSubstHoles nP hi targets loc k)) := by
  induction args generalizing head with
  | nil => rfl
  | cons a rest ih =>
    simp only [Expr.mkAppN, List.foldl_cons, List.map_cons, ih, certSubstHoles]

private theorem hasFvar_liftLooseBVars (s : Nat) :
    ∀ (c : Nat) (e : KExpr), (e.liftLooseBVars s c).hasFvar = e.hasFvar
  | _, .bvar _ => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | c, .app f a => by simp [Expr.liftLooseBVars, Expr.hasFvar, hasFvar_liftLooseBVars s c f, hasFvar_liftLooseBVars s c a]
  | c, .lam t b _ => by simp [Expr.liftLooseBVars, Expr.hasFvar, hasFvar_liftLooseBVars s c t, hasFvar_liftLooseBVars s (c + 1) b]
  | c, .forallE t b _ => by simp [Expr.liftLooseBVars, Expr.hasFvar, hasFvar_liftLooseBVars s c t, hasFvar_liftLooseBVars s (c + 1) b]
  | c, .letE t v b _ => by simp [Expr.liftLooseBVars, Expr.hasFvar, hasFvar_liftLooseBVars s c t, hasFvar_liftLooseBVars s c v, hasFvar_liftLooseBVars s (c + 1) b]
  | c, .proj _ _ e => by simp [Expr.liftLooseBVars, Expr.hasFvar, hasFvar_liftLooseBVars s c e]

theorem certSubstHoles_hasFvar_false {nP hi loc : Nat} {targets : List KExpr}
    (ht : ∀ t ∈ targets, t.hasFvar = false) :
    ∀ (k : Nat) (e : KExpr), e.fvarsBelow (hi + loc) →
      (certSubstHoles nP hi targets loc k e).hasFvar = false
  | _, .bvar _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | k, .fvar idx ty, hfv => by
    have hlt : idx < hi + loc := hfv
    by_cases h1 : idx < nP
    · simp [certSubstHoles, h1, Expr.hasFvar]
    · by_cases h2 : idx < hi
      · simp only [certSubstHoles, h1, h2, ↓reduceIte]
        have : (targets.getD (idx - nP) (.sort .zero)).hasFvar = false := by
          rw [List.getD_eq_getElem?_getD]
          cases hg : targets[idx - nP]? with
          | none => rfl
          | some t => exact ht t (List.mem_of_getElem? hg)
        rw [hasFvar_liftLooseBVars]; exact this
      · simp [certSubstHoles, h1, h2, hlt, Expr.hasFvar]
  | k, .app f a, hfv => by
    simp [certSubstHoles, Expr.hasFvar,
      certSubstHoles_hasFvar_false ht k f hfv.1, certSubstHoles_hasFvar_false ht k a hfv.2]
  | k, .lam t b _, hfv => by
    simp [certSubstHoles, Expr.hasFvar,
      certSubstHoles_hasFvar_false ht k t hfv.1, certSubstHoles_hasFvar_false ht (k + 1) b hfv.2]
  | k, .forallE t b _, hfv => by
    simp [certSubstHoles, Expr.hasFvar,
      certSubstHoles_hasFvar_false ht k t hfv.1, certSubstHoles_hasFvar_false ht (k + 1) b hfv.2]
  | k, .letE t v b _, hfv => by
    simp [certSubstHoles, Expr.hasFvar,
      certSubstHoles_hasFvar_false ht k t hfv.1, certSubstHoles_hasFvar_false ht k v hfv.2.1,
      certSubstHoles_hasFvar_false ht (k + 1) b hfv.2.2]
  | k, .proj _ _ e, hfv => certSubstHoles_hasFvar_false ht k e hfv

theorem liftLooseBVars_looseBVarsBounded_eq (s : Nat) :
    ∀ (c b : Nat) (e : KExpr), c ≤ b →
      (e.liftLooseBVars s c).looseBVarsBounded (b + s) = e.looseBVarsBounded b
  | c, b, .bvar i, hcb => by
    simp only [Expr.liftLooseBVars]
    split
    · next h => simp only [Expr.looseBVarsBounded, Nat.add_lt_add_iff_right]
    · next h => simp only [Expr.looseBVarsBounded, show i < b by omega, show i < b + s by omega, decide_true]
  | _, _, .fvar _ _, _ | _, _, .sort _, _ | _, _, .const _ _, _ | _, _, .lit _, _ => rfl
  | c, b, .app f a, hcb => by
    simp [Expr.liftLooseBVars, Expr.looseBVarsBounded,
      liftLooseBVars_looseBVarsBounded_eq s c b f hcb,
      liftLooseBVars_looseBVarsBounded_eq s c b a hcb]
  | c, b, .lam t body _, hcb => by
    simp only [Expr.liftLooseBVars, Expr.looseBVarsBounded,
      liftLooseBVars_looseBVarsBounded_eq s c b t hcb]
    have hb := liftLooseBVars_looseBVarsBounded_eq s (c + 1) (b + 1) body (by omega)
    rw [Nat.add_right_comm] at hb
    rw [hb]
  | c, b, .forallE t body _, hcb => by
    simp only [Expr.liftLooseBVars, Expr.looseBVarsBounded,
      liftLooseBVars_looseBVarsBounded_eq s c b t hcb]
    have hb := liftLooseBVars_looseBVarsBounded_eq s (c + 1) (b + 1) body (by omega)
    rw [Nat.add_right_comm] at hb
    rw [hb]
  | c, b, .letE t v body _, hcb => by
    simp only [Expr.liftLooseBVars, Expr.looseBVarsBounded,
      liftLooseBVars_looseBVarsBounded_eq s c b t hcb,
      liftLooseBVars_looseBVarsBounded_eq s c b v hcb]
    have hb := liftLooseBVars_looseBVarsBounded_eq s (c + 1) (b + 1) body (by omega)
    rw [Nat.add_right_comm] at hb
    rw [hb]
  | c, b, .proj _ _ e, hcb => liftLooseBVars_looseBVarsBounded_eq s c b e hcb

theorem certSubstHoles_looseBVarsBounded {nP hi loc : Nat} {targets : List KExpr}
    (ht : ∀ t ∈ targets, t.looseBVarsBounded nP = true) :
    ∀ (k : Nat) (e : KExpr), e.looseBVarsBounded k = true → e.fvarsBelow (hi + loc) →
      (certSubstHoles nP hi targets loc k e).looseBVarsBounded (nP + loc + k) = true
  | k, .bvar i, hlb, _ => by
    simp only [certSubstHoles, Expr.looseBVarsBounded, decide_eq_true_eq] at hlb ⊢; omega
  | k, .fvar idx ty, _, hfv => by
    have hlt : idx < hi + loc := hfv
    simp only [certSubstHoles]
    split
    · next h1 => simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; omega
    · split
      · have hlbT : (targets.getD (idx - nP) (.sort .zero)).looseBVarsBounded nP = true := by
          rw [List.getD_eq_getElem?_getD]
          cases hg : targets[idx - nP]? with
          | none => rfl
          | some t => exact ht t (List.mem_of_getElem? hg)
        have h := liftLooseBVars_looseBVarsBounded_eq (k + loc) 0 nP
          (targets.getD (idx - nP) (.sort .zero)) (Nat.zero_le _)
        have hsum : nP + (k + loc) = nP + loc + k := by omega
        rw [hsum] at h
        rw [h]; exact hlbT
      · next h1 h2 =>
        simp only [hlt, ↓reduceIte, Expr.looseBVarsBounded, decide_eq_true_eq]; omega
  | _, .sort _, _, _ | _, .const _ _, _, _ | _, .lit _, _, _ => rfl
  | k, .app f a, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp [certSubstHoles, Expr.looseBVarsBounded,
      certSubstHoles_looseBVarsBounded ht k f hlb.1 hfv.1,
      certSubstHoles_looseBVarsBounded ht k a hlb.2 hfv.2]
  | k, .lam t b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have hb := certSubstHoles_looseBVarsBounded ht (k + 1) b hlb.2 hfv.2
    simp only [certSubstHoles, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨certSubstHoles_looseBVarsBounded ht k t hlb.1 hfv.1, by simpa [Nat.add_assoc] using hb⟩
  | k, .forallE t b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have hb := certSubstHoles_looseBVarsBounded ht (k + 1) b hlb.2 hfv.2
    simp only [certSubstHoles, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨certSubstHoles_looseBVarsBounded ht k t hlb.1 hfv.1, by simpa [Nat.add_assoc] using hb⟩
  | k, .letE t v b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have hb := certSubstHoles_looseBVarsBounded ht (k + 1) b hlb.2 hfv.2.2
    simp only [certSubstHoles, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨⟨certSubstHoles_looseBVarsBounded ht k t hlb.1.1 hfv.1,
            certSubstHoles_looseBVarsBounded ht k v hlb.1.2 hfv.2.1⟩, by simpa [Nat.add_assoc] using hb⟩
  | k, .proj _ _ e, hlb, hfv => certSubstHoles_looseBVarsBounded ht k e hlb hfv

theorem exprMemberFree_liftLooseBVars (ns : List KKey) (s : Nat) :
    ∀ (c : Nat) (e : KExpr), exprMemberFree ns (e.liftLooseBVars s c) = exprMemberFree ns e
  | _, .bvar _ => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | c, .app f a => by
    simp [Expr.liftLooseBVars, exprMemberFree,
      exprMemberFree_liftLooseBVars ns s c f, exprMemberFree_liftLooseBVars ns s c a]
  | c, .lam t b _ => by
    simp [Expr.liftLooseBVars, exprMemberFree,
      exprMemberFree_liftLooseBVars ns s c t, exprMemberFree_liftLooseBVars ns s (c + 1) b]
  | c, .forallE t b _ => by
    simp [Expr.liftLooseBVars, exprMemberFree,
      exprMemberFree_liftLooseBVars ns s c t, exprMemberFree_liftLooseBVars ns s (c + 1) b]
  | c, .letE t v b _ => by
    simp [Expr.liftLooseBVars, exprMemberFree,
      exprMemberFree_liftLooseBVars ns s c t, exprMemberFree_liftLooseBVars ns s c v,
      exprMemberFree_liftLooseBVars ns s (c + 1) b]
  | c, .proj _ _ e => by
    simp [Expr.liftLooseBVars, exprMemberFree, exprMemberFree_liftLooseBVars ns s c e]

theorem exprMemberFree_shiftExpr (ns : List KKey) (off : Nat) :
    ∀ (e : KExpr), exprMemberFree ns (shiftExpr off e) = exprMemberFree ns e
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by
    simp [shiftExpr, exprMemberFree, exprMemberFree_shiftExpr ns off f, exprMemberFree_shiftExpr ns off a]
  | .lam t b _ => by
    simp [shiftExpr, exprMemberFree, exprMemberFree_shiftExpr ns off t, exprMemberFree_shiftExpr ns off b]
  | .forallE t b _ => by
    simp [shiftExpr, exprMemberFree, exprMemberFree_shiftExpr ns off t, exprMemberFree_shiftExpr ns off b]
  | .letE t v b _ => by
    simp [shiftExpr, exprMemberFree, exprMemberFree_shiftExpr ns off t,
      exprMemberFree_shiftExpr ns off v, exprMemberFree_shiftExpr ns off b]
  | .proj _ _ e => by
    simp [shiftExpr, exprMemberFree, exprMemberFree_shiftExpr ns off e]

theorem exprEqPW_exprMemberFree (ns : List KKey) :
    ∀ {e₁ e₂ : KExpr}, ExprEqPW e₁ e₂ → exprMemberFree ns e₁ = exprMemberFree ns e₂
  | .bvar _, .bvar _, _ | .fvar _ _, .fvar _ _, _ | .sort _, .sort _, _ | .lit _, .lit _, _ => rfl
  | .const c₁ _, .const c₂ _, he => by simp [exprMemberFree, he.1]
  | .app f₁ a₁, .app f₂ a₂, he => by
    simp [exprMemberFree, exprEqPW_exprMemberFree ns he.1, exprEqPW_exprMemberFree ns he.2]
  | .lam t₁ b₁ _, .lam t₂ b₂ _, he => by
    simp [exprMemberFree, exprEqPW_exprMemberFree ns he.1, exprEqPW_exprMemberFree ns he.2.1]
  | .forallE t₁ b₁ _, .forallE t₂ b₂ _, he => by
    simp [exprMemberFree, exprEqPW_exprMemberFree ns he.1, exprEqPW_exprMemberFree ns he.2.1]
  | .letE t₁ v₁ b₁ _, .letE t₂ v₂ b₂ _, he => by
    simp [exprMemberFree, exprEqPW_exprMemberFree ns he.1, exprEqPW_exprMemberFree ns he.2.1,
      exprEqPW_exprMemberFree ns he.2.2]
  | .proj s₁ _ e₁, .proj s₂ _ e₂, he => by
    simp [exprMemberFree, he.1, exprEqPW_exprMemberFree ns he.2.2]
  | .bvar _, .fvar _ _, he | .bvar _, .sort _, he | .bvar _, .const _ _, he
  | .bvar _, .app _ _, he | .bvar _, .lam _ _ _, he | .bvar _, .forallE _ _ _, he
  | .bvar _, .letE _ _ _ _, he | .bvar _, .lit _, he | .bvar _, .proj _ _ _, he
  | .fvar _ _, .bvar _, he | .fvar _ _, .sort _, he | .fvar _ _, .const _ _, he
  | .fvar _ _, .app _ _, he | .fvar _ _, .lam _ _ _, he | .fvar _ _, .forallE _ _ _, he
  | .fvar _ _, .letE _ _ _ _, he | .fvar _ _, .lit _, he | .fvar _ _, .proj _ _ _, he
  | .sort _, .bvar _, he | .sort _, .fvar _ _, he | .sort _, .const _ _, he
  | .sort _, .app _ _, he | .sort _, .lam _ _ _, he | .sort _, .forallE _ _ _, he
  | .sort _, .letE _ _ _ _, he | .sort _, .lit _, he | .sort _, .proj _ _ _, he
  | .const _ _, .bvar _, he | .const _ _, .fvar _ _, he | .const _ _, .sort _, he
  | .const _ _, .app _ _, he | .const _ _, .lam _ _ _, he | .const _ _, .forallE _ _ _, he
  | .const _ _, .letE _ _ _ _, he | .const _ _, .lit _, he | .const _ _, .proj _ _ _, he
  | .app _ _, .bvar _, he | .app _ _, .fvar _ _, he | .app _ _, .sort _, he
  | .app _ _, .const _ _, he | .app _ _, .lam _ _ _, he | .app _ _, .forallE _ _ _, he
  | .app _ _, .letE _ _ _ _, he | .app _ _, .lit _, he | .app _ _, .proj _ _ _, he
  | .lam _ _ _, .bvar _, he | .lam _ _ _, .fvar _ _, he | .lam _ _ _, .sort _, he
  | .lam _ _ _, .const _ _, he | .lam _ _ _, .app _ _, he | .lam _ _ _, .forallE _ _ _, he
  | .lam _ _ _, .letE _ _ _ _, he | .lam _ _ _, .lit _, he | .lam _ _ _, .proj _ _ _, he
  | .forallE _ _ _, .bvar _, he | .forallE _ _ _, .fvar _ _, he | .forallE _ _ _, .sort _, he
  | .forallE _ _ _, .const _ _, he | .forallE _ _ _, .app _ _, he | .forallE _ _ _, .lam _ _ _, he
  | .forallE _ _ _, .letE _ _ _ _, he | .forallE _ _ _, .lit _, he | .forallE _ _ _, .proj _ _ _, he
  | .letE _ _ _ _, .bvar _, he | .letE _ _ _ _, .fvar _ _, he | .letE _ _ _ _, .sort _, he
  | .letE _ _ _ _, .const _ _, he | .letE _ _ _ _, .app _ _, he | .letE _ _ _ _, .lam _ _ _, he
  | .letE _ _ _ _, .forallE _ _ _, he | .letE _ _ _ _, .lit _, he | .letE _ _ _ _, .proj _ _ _, he
  | .lit _, .bvar _, he | .lit _, .fvar _ _, he | .lit _, .sort _, he
  | .lit _, .const _ _, he | .lit _, .app _ _, he | .lit _, .lam _ _ _, he
  | .lit _, .forallE _ _ _, he | .lit _, .letE _ _ _ _, he | .lit _, .proj _ _ _, he
  | .proj _ _ _, .bvar _, he | .proj _ _ _, .fvar _ _, he | .proj _ _ _, .sort _, he
  | .proj _ _ _, .const _ _, he | .proj _ _ _, .app _ _, he | .proj _ _ _, .lam _ _ _, he
  | .proj _ _ _, .forallE _ _ _, he | .proj _ _ _, .letE _ _ _ _, he | .proj _ _ _, .lit _, he =>
    False.elim he

theorem exprEqPW_looseBVarsBounded :
    ∀ {e₁ e₂ : KExpr}, ExprEqPW e₁ e₂ → ∀ b, e₁.looseBVarsBounded b = e₂.looseBVarsBounded b
  | .bvar _, .bvar _, he, _ => by simp only [ExprEqPW] at he; rw [he]
  | .fvar _ _, .fvar _ _, _, _ | .sort _, .sort _, _, _ | .const _ _, .const _ _, _, _
  | .lit _, .lit _, _, _ => rfl
  | .app f₁ a₁, .app f₂ a₂, he, b => by
    simp [Expr.looseBVarsBounded, exprEqPW_looseBVarsBounded he.1 b, exprEqPW_looseBVarsBounded he.2 b]
  | .lam t₁ b₁ _, .lam t₂ b₂ _, he, b => by
    simp [Expr.looseBVarsBounded, exprEqPW_looseBVarsBounded he.1 b,
      exprEqPW_looseBVarsBounded he.2.1 (b + 1)]
  | .forallE t₁ b₁ _, .forallE t₂ b₂ _, he, b => by
    simp [Expr.looseBVarsBounded, exprEqPW_looseBVarsBounded he.1 b,
      exprEqPW_looseBVarsBounded he.2.1 (b + 1)]
  | .letE t₁ v₁ b₁ _, .letE t₂ v₂ b₂ _, he, b => by
    simp [Expr.looseBVarsBounded, exprEqPW_looseBVarsBounded he.1 b,
      exprEqPW_looseBVarsBounded he.2.1 b, exprEqPW_looseBVarsBounded he.2.2 (b + 1)]
  | .proj _ _ e₁, .proj _ _ e₂, he, b => exprEqPW_looseBVarsBounded he.2.2 b
  | .bvar _, .fvar _ _, he, _ | .bvar _, .sort _, he, _ | .bvar _, .const _ _, he, _
  | .bvar _, .app _ _, he, _ | .bvar _, .lam _ _ _, he, _ | .bvar _, .forallE _ _ _, he, _
  | .bvar _, .letE _ _ _ _, he, _ | .bvar _, .lit _, he, _ | .bvar _, .proj _ _ _, he, _
  | .fvar _ _, .bvar _, he, _ | .fvar _ _, .sort _, he, _ | .fvar _ _, .const _ _, he, _
  | .fvar _ _, .app _ _, he, _ | .fvar _ _, .lam _ _ _, he, _ | .fvar _ _, .forallE _ _ _, he, _
  | .fvar _ _, .letE _ _ _ _, he, _ | .fvar _ _, .lit _, he, _ | .fvar _ _, .proj _ _ _, he, _
  | .sort _, .bvar _, he, _ | .sort _, .fvar _ _, he, _ | .sort _, .const _ _, he, _
  | .sort _, .app _ _, he, _ | .sort _, .lam _ _ _, he, _ | .sort _, .forallE _ _ _, he, _
  | .sort _, .letE _ _ _ _, he, _ | .sort _, .lit _, he, _ | .sort _, .proj _ _ _, he, _
  | .const _ _, .bvar _, he, _ | .const _ _, .fvar _ _, he, _ | .const _ _, .sort _, he, _
  | .const _ _, .app _ _, he, _ | .const _ _, .lam _ _ _, he, _ | .const _ _, .forallE _ _ _, he, _
  | .const _ _, .letE _ _ _ _, he, _ | .const _ _, .lit _, he, _ | .const _ _, .proj _ _ _, he, _
  | .app _ _, .bvar _, he, _ | .app _ _, .fvar _ _, he, _ | .app _ _, .sort _, he, _
  | .app _ _, .const _ _, he, _ | .app _ _, .lam _ _ _, he, _ | .app _ _, .forallE _ _ _, he, _
  | .app _ _, .letE _ _ _ _, he, _ | .app _ _, .lit _, he, _ | .app _ _, .proj _ _ _, he, _
  | .lam _ _ _, .bvar _, he, _ | .lam _ _ _, .fvar _ _, he, _ | .lam _ _ _, .sort _, he, _
  | .lam _ _ _, .const _ _, he, _ | .lam _ _ _, .app _ _, he, _ | .lam _ _ _, .forallE _ _ _, he, _
  | .lam _ _ _, .letE _ _ _ _, he, _ | .lam _ _ _, .lit _, he, _ | .lam _ _ _, .proj _ _ _, he, _
  | .forallE _ _ _, .bvar _, he, _ | .forallE _ _ _, .fvar _ _, he, _ | .forallE _ _ _, .sort _, he, _
  | .forallE _ _ _, .const _ _, he, _ | .forallE _ _ _, .app _ _, he, _ | .forallE _ _ _, .lam _ _ _, he, _
  | .forallE _ _ _, .letE _ _ _ _, he, _ | .forallE _ _ _, .lit _, he, _ | .forallE _ _ _, .proj _ _ _, he, _
  | .letE _ _ _ _, .bvar _, he, _ | .letE _ _ _ _, .fvar _ _, he, _ | .letE _ _ _ _, .sort _, he, _
  | .letE _ _ _ _, .const _ _, he, _ | .letE _ _ _ _, .app _ _, he, _ | .letE _ _ _ _, .lam _ _ _, he, _
  | .letE _ _ _ _, .forallE _ _ _, he, _ | .letE _ _ _ _, .lit _, he, _ | .letE _ _ _ _, .proj _ _ _, he, _
  | .lit _, .bvar _, he, _ | .lit _, .fvar _ _, he, _ | .lit _, .sort _, he, _
  | .lit _, .const _ _, he, _ | .lit _, .app _ _, he, _ | .lit _, .lam _ _ _, he, _
  | .lit _, .forallE _ _ _, he, _ | .lit _, .letE _ _ _ _, he, _ | .lit _, .proj _ _ _, he, _
  | .proj _ _ _, .bvar _, he, _ | .proj _ _ _, .fvar _ _, he, _ | .proj _ _ _, .sort _, he, _
  | .proj _ _ _, .const _ _, he, _ | .proj _ _ _, .app _ _, he, _ | .proj _ _ _, .lam _ _ _, he, _
  | .proj _ _ _, .forallE _ _ _, he, _ | .proj _ _ _, .letE _ _ _ _, he, _ | .proj _ _ _, .lit _, he, _ =>
    False.elim he

/-- `liftLooseBVars` is injective modulo `ExprEqPW`. -/
theorem exprEqPW_of_liftLooseBVars (s : Nat) :
    ∀ (c : Nat) {e₁ e₂ : KExpr},
      ExprEqPW (e₁.liftLooseBVars s c) (e₂.liftLooseBVars s c) → ExprEqPW e₁ e₂
  | c, .bvar i, .bvar j, he => by
    simp only [Expr.liftLooseBVars, ExprEqPW] at he ⊢
    split at he <;> split at he <;> simp only [ExprEqPW] at he <;> omega
  | _, .fvar _ _, .fvar _ _, he => he
  | _, .sort _, .sort _, he => he
  | _, .const _ _, .const _ _, he => he
  | _, .lit _, .lit _, he => he
  | c, .app f₁ a₁, .app f₂ a₂, he =>
    ⟨exprEqPW_of_liftLooseBVars s c he.1, exprEqPW_of_liftLooseBVars s c he.2⟩
  | c, .lam t₁ b₁ _, .lam t₂ b₂ _, he =>
    ⟨exprEqPW_of_liftLooseBVars s c he.1, exprEqPW_of_liftLooseBVars s (c + 1) he.2.1, he.2.2⟩
  | c, .forallE t₁ b₁ _, .forallE t₂ b₂ _, he =>
    ⟨exprEqPW_of_liftLooseBVars s c he.1, exprEqPW_of_liftLooseBVars s (c + 1) he.2.1, he.2.2⟩
  | c, .letE t₁ v₁ b₁ _, .letE t₂ v₂ b₂ _, he =>
    ⟨exprEqPW_of_liftLooseBVars s c he.1, exprEqPW_of_liftLooseBVars s c he.2.1,
      exprEqPW_of_liftLooseBVars s (c + 1) he.2.2⟩
  | c, .proj _ _ _, .proj _ _ _, he => ⟨he.1, he.2.1, exprEqPW_of_liftLooseBVars s c he.2.2⟩
  | _, .bvar _, .fvar _ _, he | _, .bvar _, .sort _, he | _, .bvar _, .const _ _, he
  | _, .bvar _, .app _ _, he | _, .bvar _, .lam _ _ _, he | _, .bvar _, .forallE _ _ _, he
  | _, .bvar _, .letE _ _ _ _, he | _, .bvar _, .lit _, he | _, .bvar _, .proj _ _ _, he
  | _, .fvar _ _, .bvar _, he | _, .fvar _ _, .sort _, he | _, .fvar _ _, .const _ _, he
  | _, .fvar _ _, .app _ _, he | _, .fvar _ _, .lam _ _ _, he | _, .fvar _ _, .forallE _ _ _, he
  | _, .fvar _ _, .letE _ _ _ _, he | _, .fvar _ _, .lit _, he | _, .fvar _ _, .proj _ _ _, he
  | _, .sort _, .bvar _, he | _, .sort _, .fvar _ _, he | _, .sort _, .const _ _, he
  | _, .sort _, .app _ _, he | _, .sort _, .lam _ _ _, he | _, .sort _, .forallE _ _ _, he
  | _, .sort _, .letE _ _ _ _, he | _, .sort _, .lit _, he | _, .sort _, .proj _ _ _, he
  | _, .const _ _, .bvar _, he | _, .const _ _, .fvar _ _, he | _, .const _ _, .sort _, he
  | _, .const _ _, .app _ _, he | _, .const _ _, .lam _ _ _, he | _, .const _ _, .forallE _ _ _, he
  | _, .const _ _, .letE _ _ _ _, he | _, .const _ _, .lit _, he | _, .const _ _, .proj _ _ _, he
  | _, .app _ _, .bvar _, he | _, .app _ _, .fvar _ _, he | _, .app _ _, .sort _, he
  | _, .app _ _, .const _ _, he | _, .app _ _, .lam _ _ _, he | _, .app _ _, .forallE _ _ _, he
  | _, .app _ _, .letE _ _ _ _, he | _, .app _ _, .lit _, he | _, .app _ _, .proj _ _ _, he
  | _, .lam _ _ _, .bvar _, he | _, .lam _ _ _, .fvar _ _, he | _, .lam _ _ _, .sort _, he
  | _, .lam _ _ _, .const _ _, he | _, .lam _ _ _, .app _ _, he | _, .lam _ _ _, .forallE _ _ _, he
  | _, .lam _ _ _, .letE _ _ _ _, he | _, .lam _ _ _, .lit _, he | _, .lam _ _ _, .proj _ _ _, he
  | _, .forallE _ _ _, .bvar _, he | _, .forallE _ _ _, .fvar _ _, he | _, .forallE _ _ _, .sort _, he
  | _, .forallE _ _ _, .const _ _, he | _, .forallE _ _ _, .app _ _, he | _, .forallE _ _ _, .lam _ _ _, he
  | _, .forallE _ _ _, .letE _ _ _ _, he | _, .forallE _ _ _, .lit _, he | _, .forallE _ _ _, .proj _ _ _, he
  | _, .letE _ _ _ _, .bvar _, he | _, .letE _ _ _ _, .fvar _ _, he | _, .letE _ _ _ _, .sort _, he
  | _, .letE _ _ _ _, .const _ _, he | _, .letE _ _ _ _, .app _ _, he | _, .letE _ _ _ _, .lam _ _ _, he
  | _, .letE _ _ _ _, .forallE _ _ _, he | _, .letE _ _ _ _, .lit _, he | _, .letE _ _ _ _, .proj _ _ _, he
  | _, .lit _, .bvar _, he | _, .lit _, .fvar _ _, he | _, .lit _, .sort _, he
  | _, .lit _, .const _ _, he | _, .lit _, .app _ _, he | _, .lit _, .lam _ _ _, he
  | _, .lit _, .forallE _ _ _, he | _, .lit _, .letE _ _ _ _, he | _, .lit _, .proj _ _ _, he
  | _, .proj _ _ _, .bvar _, he | _, .proj _ _ _, .fvar _ _, he | _, .proj _ _ _, .sort _, he
  | _, .proj _ _ _, .const _ _, he | _, .proj _ _ _, .app _ _, he | _, .proj _ _ _, .lam _ _ _, he
  | _, .proj _ _ _, .forallE _ _ _, he | _, .proj _ _ _, .letE _ _ _ _, he | _, .proj _ _ _, .lit _, he => by
    simp only [Expr.liftLooseBVars] at he
    first | (split at he <;> exact False.elim he) | exact False.elim he

/-- Unconditional cancellation of `shiftLevel off` under pointwise `Level.eval` equivalence. -/
theorem eval_eq_of_shiftLevel (off : Nat) {l₁ l₂ : Level}
    (h : ∀ φ : LevelParam → Nat, Level.eval φ (shiftLevel off l₁) = Level.eval φ (shiftLevel off l₂)) :
    ∀ φ : LevelParam → Nat, Level.eval φ l₁ = Level.eval φ l₂ := by
  intro φ
  let φ' : LevelParam → Nat := fun j => if j < off then 0 else φ (j - off)
  have h1 := h φ'
  rw [eval_shiftLevel, eval_shiftLevel] at h1
  have hfn : (fun i => φ' (off + i)) = φ := by
    funext i; simp only [φ', Nat.not_lt.mpr (Nat.le_add_right off i), ↓reduceIte, Nat.add_sub_cancel_left]
  rwa [hfn] at h1

/-- Unconditional cancellation of `shiftExpr off` modulo `ExprEqPW`. -/
theorem exprEqPW_of_shiftExpr (off : Nat) :
    ∀ {e₁ e₂ : KExpr}, ExprEqPW (shiftExpr off e₁) (shiftExpr off e₂) → ExprEqPW e₁ e₂
  | .bvar _, .bvar _, he => he
  | .fvar _ _, .fvar _ _, he => he
  | .sort _, .sort _, he => eval_eq_of_shiftLevel off he
  | .const _ us₁, .const _ us₂, he => by
    obtain ⟨rfl, hlen, hev⟩ := he
    refine ⟨rfl, by simpa using hlen, fun φ => ?_⟩
    let φ' : LevelParam → Nat := fun j => if j < off then 0 else φ (j - off)
    have h1 := hev φ'
    simp only [List.map_map] at h1
    have hfn : ∀ l : Level, (Level.eval φ' ∘ shiftLevel off) l = Level.eval φ l := fun l => by
      simp only [Function.comp_apply, eval_shiftLevel]
      have hf : (fun i => φ' (off + i)) = φ := by
        funext i; simp only [φ', Nat.not_lt.mpr (Nat.le_add_right off i), ↓reduceIte, Nat.add_sub_cancel_left]
      rw [hf]
    simpa only [List.map_congr_left fun l _ => hfn l] using h1
  | .lit _, .lit _, he => he
  | .app f₁ a₁, .app f₂ a₂, he =>
    ⟨exprEqPW_of_shiftExpr off he.1, exprEqPW_of_shiftExpr off he.2⟩
  | .lam t₁ b₁ m₁, .lam t₂ b₂ m₂, he => by
    refine ⟨exprEqPW_of_shiftExpr off he.1, exprEqPW_of_shiftExpr off he.2.1, fun φ => ?_⟩
    let φ' : LevelParam → Nat := fun j => if j < off then 0 else φ (j - off)
    have h1 := he.2.2 φ'
    simp only [pwBit, holds_shiftPW] at h1 ⊢
    have hf : (fun i => φ' (off + i)) = φ := by
      funext i; simp only [φ', Nat.not_lt.mpr (Nat.le_add_right off i), ↓reduceIte, Nat.add_sub_cancel_left]
    rwa [hf] at h1
  | .forallE t₁ b₁ m₁, .forallE t₂ b₂ m₂, he => by
    refine ⟨exprEqPW_of_shiftExpr off he.1, exprEqPW_of_shiftExpr off he.2.1, fun φ => ?_⟩
    let φ' : LevelParam → Nat := fun j => if j < off then 0 else φ (j - off)
    have h1 := he.2.2 φ'
    simp only [pwBit, holds_shiftPW] at h1 ⊢
    have hf : (fun i => φ' (off + i)) = φ := by
      funext i; simp only [φ', Nat.not_lt.mpr (Nat.le_add_right off i), ↓reduceIte, Nat.add_sub_cancel_left]
    rwa [hf] at h1
  | .letE t₁ v₁ b₁ _, .letE t₂ v₂ b₂ _, he =>
    ⟨exprEqPW_of_shiftExpr off he.1, exprEqPW_of_shiftExpr off he.2.1, exprEqPW_of_shiftExpr off he.2.2⟩
  | .proj _ _ _, .proj _ _ _, he => ⟨he.1, he.2.1, exprEqPW_of_shiftExpr off he.2.2⟩
  | .bvar _, .fvar _ _, he | .bvar _, .sort _, he | .bvar _, .const _ _, he
  | .bvar _, .app _ _, he | .bvar _, .lam _ _ _, he | .bvar _, .forallE _ _ _, he
  | .bvar _, .letE _ _ _ _, he | .bvar _, .lit _, he | .bvar _, .proj _ _ _, he
  | .fvar _ _, .bvar _, he | .fvar _ _, .sort _, he | .fvar _ _, .const _ _, he
  | .fvar _ _, .app _ _, he | .fvar _ _, .lam _ _ _, he | .fvar _ _, .forallE _ _ _, he
  | .fvar _ _, .letE _ _ _ _, he | .fvar _ _, .lit _, he | .fvar _ _, .proj _ _ _, he
  | .sort _, .bvar _, he | .sort _, .fvar _ _, he | .sort _, .const _ _, he
  | .sort _, .app _ _, he | .sort _, .lam _ _ _, he | .sort _, .forallE _ _ _, he
  | .sort _, .letE _ _ _ _, he | .sort _, .lit _, he | .sort _, .proj _ _ _, he
  | .const _ _, .bvar _, he | .const _ _, .fvar _ _, he | .const _ _, .sort _, he
  | .const _ _, .app _ _, he | .const _ _, .lam _ _ _, he | .const _ _, .forallE _ _ _, he
  | .const _ _, .letE _ _ _ _, he | .const _ _, .lit _, he | .const _ _, .proj _ _ _, he
  | .app _ _, .bvar _, he | .app _ _, .fvar _ _, he | .app _ _, .sort _, he
  | .app _ _, .const _ _, he | .app _ _, .lam _ _ _, he | .app _ _, .forallE _ _ _, he
  | .app _ _, .letE _ _ _ _, he | .app _ _, .lit _, he | .app _ _, .proj _ _ _, he
  | .lam _ _ _, .bvar _, he | .lam _ _ _, .fvar _ _, he | .lam _ _ _, .sort _, he
  | .lam _ _ _, .const _ _, he | .lam _ _ _, .app _ _, he | .lam _ _ _, .forallE _ _ _, he
  | .lam _ _ _, .letE _ _ _ _, he | .lam _ _ _, .lit _, he | .lam _ _ _, .proj _ _ _, he
  | .forallE _ _ _, .bvar _, he | .forallE _ _ _, .fvar _ _, he | .forallE _ _ _, .sort _, he
  | .forallE _ _ _, .const _ _, he | .forallE _ _ _, .app _ _, he | .forallE _ _ _, .lam _ _ _, he
  | .forallE _ _ _, .letE _ _ _ _, he | .forallE _ _ _, .lit _, he | .forallE _ _ _, .proj _ _ _, he
  | .letE _ _ _ _, .bvar _, he | .letE _ _ _ _, .fvar _ _, he | .letE _ _ _ _, .sort _, he
  | .letE _ _ _ _, .const _ _, he | .letE _ _ _ _, .app _ _, he | .letE _ _ _ _, .lam _ _ _, he
  | .letE _ _ _ _, .forallE _ _ _, he | .letE _ _ _ _, .lit _, he | .letE _ _ _ _, .proj _ _ _, he
  | .lit _, .bvar _, he | .lit _, .fvar _ _, he | .lit _, .sort _, he
  | .lit _, .const _ _, he | .lit _, .app _ _, he | .lit _, .lam _ _ _, he
  | .lit _, .forallE _ _ _, he | .lit _, .letE _ _ _ _, he | .lit _, .proj _ _ _, he
  | .proj _ _ _, .bvar _, he | .proj _ _ _, .fvar _ _, he | .proj _ _ _, .sort _, he
  | .proj _ _ _, .const _ _, he | .proj _ _ _, .app _ _, he | .proj _ _ _, .lam _ _ _, he
  | .proj _ _ _, .forallE _ _ _, he | .proj _ _ _, .letE _ _ _ _, he | .proj _ _ _, .lit _, he =>
    False.elim he

/-- When `e` is member-free and contains no hole fvars `[nP, hi)`, `certSubstHoles` keeps it
member-free. -/
theorem certSubstHoles_memberFree_of_noFvarIn {ns : List KKey} {nP hi loc : Nat}
    {targets : List KExpr} :
    ∀ (k : Nat) (e : KExpr),
      exprMemberFree ns e = true → exprNoFvarIn nP hi e = true →
      exprMemberFree ns (certSubstHoles nP hi targets loc k e) = true
  | _, .bvar _, _, _ | _, .sort _, _, _ | _, .lit _, _, _ => rfl
  | _, .const _ _, hmf, _ => hmf
  | k, .fvar idx _, _, hnf => by
    simp only [exprNoFvarIn, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      Nat.not_le, Nat.not_lt] at hnf
    simp only [certSubstHoles]
    by_cases h1 : idx < nP
    · simp only [h1, ↓reduceIte]; rfl
    · have h2 : ¬ idx < hi := by omega
      simp only [h1, h2, ↓reduceIte]
      split <;> rfl
  | k, .app f a, hmf, hnf => by
    simp only [exprMemberFree, exprNoFvarIn, Bool.and_eq_true] at hmf hnf
    simp [certSubstHoles, exprMemberFree,
      certSubstHoles_memberFree_of_noFvarIn k f hmf.1 hnf.1,
      certSubstHoles_memberFree_of_noFvarIn k a hmf.2 hnf.2]
  | k, .lam t b _, hmf, hnf => by
    simp only [exprMemberFree, exprNoFvarIn, Bool.and_eq_true] at hmf hnf
    simp [certSubstHoles, exprMemberFree,
      certSubstHoles_memberFree_of_noFvarIn k t hmf.1 hnf.1,
      certSubstHoles_memberFree_of_noFvarIn (k + 1) b hmf.2 hnf.2]
  | k, .forallE t b _, hmf, hnf => by
    simp only [exprMemberFree, exprNoFvarIn, Bool.and_eq_true] at hmf hnf
    simp [certSubstHoles, exprMemberFree,
      certSubstHoles_memberFree_of_noFvarIn k t hmf.1 hnf.1,
      certSubstHoles_memberFree_of_noFvarIn (k + 1) b hmf.2 hnf.2]
  | k, .letE t v b _, hmf, hnf => by
    simp only [exprMemberFree, exprNoFvarIn, Bool.and_eq_true] at hmf hnf
    simp [certSubstHoles, exprMemberFree,
      certSubstHoles_memberFree_of_noFvarIn k t hmf.1.1 hnf.1.1,
      certSubstHoles_memberFree_of_noFvarIn k v hmf.1.2 hnf.1.2,
      certSubstHoles_memberFree_of_noFvarIn (k + 1) b hmf.2 hnf.2]
  | k, .proj s i e, hmf, hnf => by
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [certSubstHoles, exprMemberFree, hmf.1, Bool.true_and]
    exact certSubstHoles_memberFree_of_noFvarIn k e hmf.2 hnf

/-- If every target mentioning a block member fails `looseBVarsBounded (nP - 1)` (when `0 < nP`),
then any member-free term whose `certSubstHoles` image mentions a block member fails
`looseBVarsBounded (nP - 1 + (k + loc))`. -/
theorem certSubstHoles_non_memberFree_bvar {ns : List KKey} {nP hi loc : Nat}
    {targets : List KExpr} (hnP : 0 < nP)
    (ht : ∀ t ∈ targets, exprMemberFree ns t = false → t.looseBVarsBounded (nP - 1) = false) :
    ∀ (k : Nat) (e : KExpr),
      exprMemberFree ns e = true →
      exprMemberFree ns (certSubstHoles nP hi targets loc k e) = false →
      (certSubstHoles nP hi targets loc k e).looseBVarsBounded (nP - 1 + (k + loc)) = false
  | _, .bvar _, _, h => by simp [certSubstHoles, exprMemberFree] at h
  | _, .sort _, _, h => by simp [certSubstHoles, exprMemberFree] at h
  | _, .lit _, _, h => by simp [certSubstHoles, exprMemberFree] at h
  | _, .const _ _, hmf, h => by simp [certSubstHoles, hmf] at h
  | k, .fvar idx _, _, h => by
    simp only [certSubstHoles] at h ⊢
    split at h
    · simp [exprMemberFree] at h
    · split at h
      · next h1 h2 =>
        simp only [h1, h2, ↓reduceIte]
        rw [exprMemberFree_liftLooseBVars] at h
        have hlb : (targets.getD (idx - nP) (.sort .zero)).looseBVarsBounded (nP - 1) = false := by
          rw [List.getD_eq_getElem?_getD] at h ⊢
          cases hg : targets[idx - nP]? with
          | none => rw [hg] at h; simp [exprMemberFree] at h
          | some t => rw [hg] at h; exact ht t (List.mem_of_getElem? hg) h
        rw [liftLooseBVars_looseBVarsBounded_eq (k + loc) 0 (nP - 1) _ (Nat.zero_le _)]
        exact hlb
      · split at h
        · simp [exprMemberFree] at h
        · simp [exprMemberFree] at h
  | k, .app f a, hmf, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [certSubstHoles, exprMemberFree, Bool.and_eq_false_iff] at h
    simp only [certSubstHoles, Expr.looseBVarsBounded, Bool.and_eq_false_iff]
    rcases h with hf | ha
    · exact Or.inl (certSubstHoles_non_memberFree_bvar hnP ht k f hmf.1 hf)
    · exact Or.inr (certSubstHoles_non_memberFree_bvar hnP ht k a hmf.2 ha)
  | k, .lam t b _, hmf, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [certSubstHoles, exprMemberFree, Bool.and_eq_false_iff] at h
    simp only [certSubstHoles, Expr.looseBVarsBounded, Bool.and_eq_false_iff]
    rcases h with ht' | hb'
    · exact Or.inl (certSubstHoles_non_memberFree_bvar hnP ht k t hmf.1 ht')
    · have hb := certSubstHoles_non_memberFree_bvar hnP ht (k + 1) b hmf.2 hb'
      exact Or.inr (by simpa only [show nP - 1 + (k + 1 + loc) = nP - 1 + (k + loc) + 1 by omega] using hb)
  | k, .forallE t b _, hmf, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [certSubstHoles, exprMemberFree, Bool.and_eq_false_iff] at h
    simp only [certSubstHoles, Expr.looseBVarsBounded, Bool.and_eq_false_iff]
    rcases h with ht' | hb'
    · exact Or.inl (certSubstHoles_non_memberFree_bvar hnP ht k t hmf.1 ht')
    · have hb := certSubstHoles_non_memberFree_bvar hnP ht (k + 1) b hmf.2 hb'
      exact Or.inr (by simpa only [show nP - 1 + (k + 1 + loc) = nP - 1 + (k + loc) + 1 by omega] using hb)
  | k, .letE t v b _, hmf, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [certSubstHoles, exprMemberFree, Bool.and_eq_false_iff] at h
    simp only [certSubstHoles, Expr.looseBVarsBounded, Bool.and_eq_false_iff]
    rcases h with (ht' | hv') | hb'
    · exact Or.inl (Or.inl (certSubstHoles_non_memberFree_bvar hnP ht k t hmf.1.1 ht'))
    · exact Or.inl (Or.inr (certSubstHoles_non_memberFree_bvar hnP ht k v hmf.1.2 hv'))
    · have hb := certSubstHoles_non_memberFree_bvar hnP ht (k + 1) b hmf.2 hb'
      exact Or.inr (by simpa only [show nP - 1 + (k + 1 + loc) = nP - 1 + (k + loc) + 1 by omega] using hb)
  | k, .proj s i e, hmf, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [certSubstHoles, exprMemberFree, hmf.1, Bool.true_and] at h
    exact certSubstHoles_non_memberFree_bvar hnP ht k e hmf.2 h

/-- Exact binder-peeling identity for `certSubstHoles`: instantiating `.bvar k` with the new field
fvar `hi + loc` and incrementing `loc` agrees strictly with incrementing the binder depth `k`. -/
theorem certSubstHoles_instantiate1 {nP hi loc : Nat} (hle : nP ≤ hi) (targets : List KExpr)
    (dom : KExpr) :
    ∀ (k : Nat) (e : KExpr), e.looseBVarsBounded (k + 1) = true → e.fvarsBelow (hi + loc) →
      certSubstHoles nP hi targets (loc + 1) k (e.instantiate1 (.fvar (hi + loc) dom) k) =
        certSubstHoles nP hi targets loc (k + 1) e
  | k, .bvar i, hlb, _ => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp only [Expr.instantiate1]
    by_cases h1 : i = k
    · subst h1
      simp only [↓reduceIte, certSubstHoles, show ¬ (hi + i < nP) by omega,
        show ¬ (hi + loc < nP) by omega, show ¬ (hi + loc < hi) by omega,
        show hi + loc < hi + (loc + 1) by omega]
      congr 1; omega
    · have hlt : ¬ (i > k) := by omega
      simp only [h1, hlt, ↓reduceIte, certSubstHoles]
  | k, .fvar idx ty, _, hfv => by
    have hlt : idx < hi + loc := hfv
    simp only [Expr.instantiate1, certSubstHoles]
    by_cases h1 : idx < nP
    · simp only [h1, ↓reduceIte]; congr 1; omega
    · by_cases h2 : idx < hi
      · simp only [h1, h2, ↓reduceIte]; congr 1; omega
      · simp only [h1, h2, hlt, show idx < hi + (loc + 1) by omega, ↓reduceIte]; congr 1; omega
  | _, .sort _, _, _ | _, .const _ _, _, _ | _, .lit _, _, _ => rfl
  | k, .app f a, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.instantiate1, certSubstHoles,
      certSubstHoles_instantiate1 hle targets dom k f hlb.1 hfv.1,
      certSubstHoles_instantiate1 hle targets dom k a hlb.2 hfv.2]
  | k, .lam t b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.instantiate1, certSubstHoles,
      certSubstHoles_instantiate1 hle targets dom k t hlb.1 hfv.1,
      certSubstHoles_instantiate1 hle targets dom (k + 1) b hlb.2 hfv.2]
  | k, .forallE t b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.instantiate1, certSubstHoles,
      certSubstHoles_instantiate1 hle targets dom k t hlb.1 hfv.1,
      certSubstHoles_instantiate1 hle targets dom (k + 1) b hlb.2 hfv.2]
  | k, .letE t v b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.instantiate1, certSubstHoles,
      certSubstHoles_instantiate1 hle targets dom k t hlb.1.1 hfv.1,
      certSubstHoles_instantiate1 hle targets dom k v hlb.1.2 hfv.2.1,
      certSubstHoles_instantiate1 hle targets dom (k + 1) b hlb.2 hfv.2.2]
  | k, .proj _ _ e, hlb, hfv => by
    simp only [Expr.instantiate1, certSubstHoles,
      certSubstHoles_instantiate1 hle targets dom k e hlb hfv]

private theorem liftLooseBVars_liftLooseBVars_at (s₁ s₂ : Nat) :
    ∀ (c : Nat) (e : KExpr),
      (e.liftLooseBVars s₁ c).liftLooseBVars s₂ (c + s₁) = e.liftLooseBVars (s₁ + s₂) c
  | c, .bvar i => by
    simp only [Expr.liftLooseBVars]
    split
    · next h => simp only [Expr.liftLooseBVars, show i + s₁ ≥ c + s₁ by omega, ↓reduceIte, Nat.add_assoc]
    · next h => simp only [Expr.liftLooseBVars, show ¬ (i ≥ c + s₁) by omega, ↓reduceIte]
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | c, .app f a => by
    simp [Expr.liftLooseBVars, liftLooseBVars_liftLooseBVars_at s₁ s₂ c f,
      liftLooseBVars_liftLooseBVars_at s₁ s₂ c a]
  | c, .lam t b _ => by
    simp only [Expr.liftLooseBVars, liftLooseBVars_liftLooseBVars_at s₁ s₂ c t]
    have hb := liftLooseBVars_liftLooseBVars_at s₁ s₂ (c + 1) b
    simpa only [Nat.add_right_comm] using congrArg (fun x => Expr.lam _ x _) hb
  | c, .forallE t b _ => by
    simp only [Expr.liftLooseBVars, liftLooseBVars_liftLooseBVars_at s₁ s₂ c t]
    have hb := liftLooseBVars_liftLooseBVars_at s₁ s₂ (c + 1) b
    simpa only [Nat.add_right_comm] using congrArg (fun x => Expr.forallE _ x _) hb
  | c, .letE t v b _ => by
    simp only [Expr.liftLooseBVars, liftLooseBVars_liftLooseBVars_at s₁ s₂ c t,
      liftLooseBVars_liftLooseBVars_at s₁ s₂ c v]
    have hb := liftLooseBVars_liftLooseBVars_at s₁ s₂ (c + 1) b
    simpa only [Nat.add_right_comm] using congrArg (fun x => Expr.letE _ _ x _) hb
  | c, .proj _ _ e => by
    simp [Expr.liftLooseBVars, liftLooseBVars_liftLooseBVars_at s₁ s₂ c e]

/-- Extending `(baseHi, baseTargets)` to `(hi, targets)` commutes with `liftLooseBVars (k + loc)`
on any base-scoped term `e`. -/
theorem certSubstHoles_of_fvarsBelow_base {nP baseHi hi loc k : Nat}
    {baseTargets targets : List KExpr}
    (hle : baseHi ≤ hi)
    (hext : ∀ m < baseHi - nP, targets.getD m (.sort .zero) = baseTargets.getD m (.sort .zero)) :
    ∀ (d : Nat) (e : KExpr), e.looseBVarsBounded d = true → e.fvarsBelow baseHi →
      certSubstHoles nP hi targets loc (k + d) e =
        (certSubstHoles nP baseHi baseTargets 0 d e).liftLooseBVars (k + loc) d
  | d, .bvar i, hlb, _ => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp [certSubstHoles, Expr.liftLooseBVars, show ¬ (d ≤ i) by omega]
  | d, .fvar idx ty, _, hfv => by
    have hltB : idx < baseHi := hfv
    have hltH : idx < hi := by omega
    simp only [certSubstHoles]
    by_cases h1 : idx < nP
    · simp only [h1, ↓reduceIte, Expr.liftLooseBVars, show d ≤ d + 0 + (nP - 1 - idx) by omega]
      congr 1; omega
    · simp only [h1, hltB, hltH, ↓reduceIte]
      rw [hext (idx - nP) (by omega)]
      have h := liftLooseBVars_liftLooseBVars_at d (k + loc) 0
        (baseTargets.getD (idx - nP) (.sort .zero))
      simp only [Nat.zero_add] at h
      have hsum : d + (k + loc) = k + d + loc := by omega
      rw [Nat.add_zero, h, hsum]
  | _, .sort _, _, _ | _, .const _ _, _, _ | _, .lit _, _, _ => rfl
  | d, .app f a, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp [certSubstHoles, Expr.liftLooseBVars,
      certSubstHoles_of_fvarsBelow_base hle hext d f hlb.1 hfv.1,
      certSubstHoles_of_fvarsBelow_base hle hext d a hlb.2 hfv.2]
  | d, .lam t b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have hb := certSubstHoles_of_fvarsBelow_base (loc := loc) (k := k) hle hext (d + 1) b hlb.2 hfv.2
    simp only [certSubstHoles, Expr.liftLooseBVars,
      certSubstHoles_of_fvarsBelow_base hle hext d t hlb.1 hfv.1]
    rw [show k + (d + 1) = k + d + 1 by omega] at hb
    rw [hb]
  | d, .forallE t b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have hb := certSubstHoles_of_fvarsBelow_base (loc := loc) (k := k) hle hext (d + 1) b hlb.2 hfv.2
    simp only [certSubstHoles, Expr.liftLooseBVars,
      certSubstHoles_of_fvarsBelow_base hle hext d t hlb.1 hfv.1]
    rw [show k + (d + 1) = k + d + 1 by omega] at hb
    rw [hb]
  | d, .letE t v b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have hb := certSubstHoles_of_fvarsBelow_base (loc := loc) (k := k) hle hext (d + 1) b hlb.2 hfv.2.2
    simp only [certSubstHoles, Expr.liftLooseBVars,
      certSubstHoles_of_fvarsBelow_base hle hext d t hlb.1.1 hfv.1,
      certSubstHoles_of_fvarsBelow_base hle hext d v hlb.1.2 hfv.2.1]
    rw [show k + (d + 1) = k + d + 1 by omega] at hb
    rw [hb]
  | d, .proj _ _ e, hlb, hfv => by
    simp [certSubstHoles, Expr.liftLooseBVars,
      certSubstHoles_of_fvarsBelow_base hle hext d e hlb hfv]

/-! ### `certSubstHoles` cancels `uNestCrest` back to `instPisAtLift` -/

private theorem mkAppN_append (f : KExpr) (xs ys : List KExpr) :
    Expr.mkAppN f (xs ++ ys) = Expr.mkAppN (Expr.mkAppN f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons a rest ih => exact ih (.app f a)

private theorem uPhApp?_eq_some_eval
    (f : KExpr → KExpr) (hf_app : ∀ a b, f (.app a b) = .app (f a) (f b))
    (hf_const : ∀ c us, f (.const c us) = .const c us)
    (concArgs : List KExpr)
    (hf_fvar : ∀ i ty, i < concArgs.length → f (.fvar i ty) = concArgs.getD i (.sort .zero)) :
    ∀ (n : Nat) (e : KExpr) (c : KKey) (us : List Level),
      n ≤ concArgs.length →
      Ix.Kernel.Model.Uniform.uPhApp? 0 e n = some (c, us) →
      f e = Expr.mkAppN (.const c us) (concArgs.take n)
  | 0, .const c' us', c, us, _, h => by
    simp only [Ix.Kernel.Model.Uniform.uPhApp?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [hf_const, Expr.mkAppN]
  | n + 1, .app f' (.fvar j ty), c, us, hle, h => by
    simp only [Ix.Kernel.Model.Uniform.uPhApp?, Nat.zero_add] at h
    split at h
    · next hj =>
      subst j
      rw [hf_app, uPhApp?_eq_some_eval f hf_app hf_const concArgs hf_fvar n f' c us (by omega) h,
        hf_fvar n ty (by omega)]
      have htake : concArgs.take (n + 1) = concArgs.take n ++ [concArgs.getD n (.sort .zero)] := by
        rw [List.take_succ_eq_append_getElem (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [htake, mkAppN_append]; rfl
    · cases h
  | 0, .bvar _, _, _, _, h | 0, .fvar _ _, _, _, _, h | 0, .sort _, _, _, _, h
  | 0, .app _ _, _, _, _, h | 0, .lam _ _ _, _, _, _, h | 0, .forallE _ _ _, _, _, _, h
  | 0, .letE _ _ _ _, _, _, _, h | 0, .lit _, _, _, _, h | 0, .proj _ _ _, _, _, _, h
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, h | _ + 1, .forallE _ _ _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, h
  | _ + 1, .app _ (.bvar _), _, _, _, h | _ + 1, .app _ (.sort _), _, _, _, h
  | _ + 1, .app _ (.const _ _), _, _, _, h | _ + 1, .app _ (.app _ _), _, _, _, h
  | _ + 1, .app _ (.lam _ _ _), _, _, _, h | _ + 1, .app _ (.forallE _ _ _), _, _, _, h
  | _ + 1, .app _ (.letE _ _ _ _), _, _, _, h | _ + 1, .app _ (.lit _), _, _, _, h
  | _ + 1, .app _ (.proj _ _ _), _, _, _, h => by
    simp [Ix.Kernel.Model.Uniform.uPhApp?] at h

private theorem liftLooseBVars_mkAppN (s c : Nat) (f : KExpr) (args : List KExpr) :
    (Expr.mkAppN f args).liftLooseBVars s c =
      Expr.mkAppN (f.liftLooseBVars s c) (args.map (·.liftLooseBVars s c)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih =>
    simp only [Expr.mkAppN, List.foldl_cons, List.map_cons]
    exact ih (.app f a)

/-- `certSubstHoles` strictly undoes `uReplaceApps (uNestCanonSub ...)` when every new hole
target in `targets` equals `mkAppN (.const names[m] us) concArgs`. -/
theorem certSubstHoles_uReplaceApps_cancel
    {nP baseHi hi : Nat} {targets : List KExpr}
    {names : List KKey} {us : List Level} {ds holes concArgs : List KExpr}
    (hle : nP ≤ baseHi) (hhi : hi = baseHi + names.length)
    (hdsLen : concArgs.length = ds.length)
    (hholes : ∀ m < names.length, ∃ hty, holes[m]? = some (.fvar (baseHi + m) hty))
    (htargets : ∀ m < names.length,
      targets.getD (baseHi - nP + m) (.sort .zero) =
        Expr.mkAppN (.const (names.getD m default) us) concArgs)
    (hds_conc : ∀ (k : Nat) (i : Nat) (d : KExpr), ds[i]? = some d →
      certSubstHoles nP hi targets 0 k d = (concArgs.getD i (.sort .zero)).liftLooseBVars k 0) :
    ∀ (k : Nat) (e : KExpr),
      certSubstHoles nP hi targets 0 k
        (uReplaceFVars (Ix.Kernel.Model.Uniform.uNestKeyMap ds holes)
          (Ix.Kernel.Model.Uniform.uReplaceApps
            (Ix.Kernel.Model.Uniform.uNestCanonSub names us ds.length) 0 ds.length e)) =
      certSubstHoles nP hi targets 0 k
        (uReplaceFVars (Ix.Kernel.Model.Uniform.uNestKeyMap ds holes) e) := by
  intro k e
  induction e generalizing k with
  | bvar _ | fvar _ _ | sort _ | lit _ => rfl
  | lam t b m iht ihb =>
    simp only [Ix.Kernel.Model.Uniform.uReplaceApps, uReplaceFVars, certSubstHoles,
      iht k, ihb (k + 1)]
  | forallE t b m iht ihb =>
    simp only [Ix.Kernel.Model.Uniform.uReplaceApps, uReplaceFVars, certSubstHoles,
      iht k, ihb (k + 1)]
  | letE t v b l iht ihv ihb =>
    simp only [Ix.Kernel.Model.Uniform.uReplaceApps, uReplaceFVars, certSubstHoles,
      iht k, ihv k, ihb (k + 1)]
  | proj s i x ih =>
    simp only [Ix.Kernel.Model.Uniform.uReplaceApps, uReplaceFVars, certSubstHoles, ih k]
  | const c ls =>
    simp only [Ix.Kernel.Model.Uniform.uReplaceApps]
    cases hu : Ix.Kernel.Model.Uniform.uAppHole?
        (Ix.Kernel.Model.Uniform.uNestCanonSub names us ds.length) 0 ds.length (.const c ls) with
    | none => rfl
    | some h =>
      simp only [Option.getD_some]
      unfold Ix.Kernel.Model.Uniform.uAppHole? at hu
      cases hp : Ix.Kernel.Model.Uniform.uPhApp? 0 (.const c ls) ds.length with
      | none => rw [hp] at hu; cases hu
      | some p =>
        rw [hp] at hu
        simp only [Option.bind_some, Ix.Kernel.Model.Uniform.uNestCanonSub] at hu
        split at hu
        · next hveq =>
          have hv : p.2 = us := beq_iff_eq.mp hveq
          cases hfi : names.findIdx? (· == p.1) with
          | none => rw [hfi] at hu; cases hu
          | some m =>
            rw [hfi] at hu; injection hu with hh; subst hh
            have hm_lt : m < names.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfi).1
            have hnm : names.getD m default = p.1 := by
              have hget := (List.findIdx?_eq_some_iff_getElem.mp hfi).2.1
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt]
              exact beq_iff_eq.mp hget
            obtain ⟨hty, hhm⟩ := hholes m hm_lt
            simp only [uReplaceFVars, Ix.Kernel.Model.Uniform.uNestKeyMap,
              show ¬ (ds.length + m < ds.length) by omega, ↓reduceIte,
              Nat.add_sub_cancel_left, hhm, Option.getD_some, certSubstHoles,
              show ¬ (baseHi + m < nP) by omega, show baseHi + m < hi by omega]
            rw [show baseHi + m - nP = baseHi - nP + m by omega, htargets m hm_lt, hnm, ← hv]
            have hstep := uPhApp?_eq_some_eval
              (fun x => certSubstHoles nP hi targets 0 k
                (uReplaceFVars (Ix.Kernel.Model.Uniform.uNestKeyMap ds holes) x))
              (fun _ _ => rfl) (fun _ _ => rfl)
              (concArgs.map (·.liftLooseBVars k 0))
              (fun i ty hi' => by
                have hiD : i < ds.length := by simp at hi'; omega
                have hdi := List.getElem?_eq_getElem hiD
                simp only [uReplaceFVars, Ix.Kernel.Model.Uniform.uNestKeyMap, hiD, ↓reduceIte, hdi,
                  Option.getD_some, hds_conc k i _ hdi,
                  List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem (by omega : i < concArgs.length), Option.map_some,
                  Option.getD_some])
              ds.length _ p.1 p.2 (by simp [hdsLen]) hp
            change (Expr.mkAppN (.const p.1 p.2) concArgs).liftLooseBVars (k + 0) 0 =
              certSubstHoles nP hi targets 0 k
                (uReplaceFVars (Ix.Kernel.Model.Uniform.uNestKeyMap ds holes) (.const c ls))
            rw [hstep, List.take_of_length_le (by simp [hdsLen]), Nat.add_zero, liftLooseBVars_mkAppN]
            rfl
        · cases hu
  | app a x iha ihx =>
    simp only [Ix.Kernel.Model.Uniform.uReplaceApps]
    cases hu : Ix.Kernel.Model.Uniform.uAppHole?
        (Ix.Kernel.Model.Uniform.uNestCanonSub names us ds.length) 0 ds.length (.app a x) with
    | none =>
      simp only [Option.getD_none, uReplaceFVars, certSubstHoles, iha k, ihx k]
    | some h =>
      simp only [Option.getD_some]
      unfold Ix.Kernel.Model.Uniform.uAppHole? at hu
      cases hp : Ix.Kernel.Model.Uniform.uPhApp? 0 (.app a x) ds.length with
      | none => rw [hp] at hu; cases hu
      | some p =>
        rw [hp] at hu
        simp only [Option.bind_some, Ix.Kernel.Model.Uniform.uNestCanonSub] at hu
        split at hu
        · next hveq =>
          have hv : p.2 = us := beq_iff_eq.mp hveq
          cases hfi : names.findIdx? (· == p.1) with
          | none => rw [hfi] at hu; cases hu
          | some m =>
            rw [hfi] at hu; injection hu with hh; subst hh
            have hm_lt : m < names.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfi).1
            have hnm : names.getD m default = p.1 := by
              have hget := (List.findIdx?_eq_some_iff_getElem.mp hfi).2.1
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt]
              exact beq_iff_eq.mp hget
            obtain ⟨hty, hhm⟩ := hholes m hm_lt
            simp only [uReplaceFVars, Ix.Kernel.Model.Uniform.uNestKeyMap,
              show ¬ (ds.length + m < ds.length) by omega, ↓reduceIte,
              Nat.add_sub_cancel_left, hhm, Option.getD_some, certSubstHoles,
              show ¬ (baseHi + m < nP) by omega, show baseHi + m < hi by omega]
            rw [show baseHi + m - nP = baseHi - nP + m by omega, htargets m hm_lt, hnm, ← hv]
            have hstep := uPhApp?_eq_some_eval
              (fun x => certSubstHoles nP hi targets 0 k
                (uReplaceFVars (Ix.Kernel.Model.Uniform.uNestKeyMap ds holes) x))
              (fun _ _ => rfl) (fun _ _ => rfl)
              (concArgs.map (·.liftLooseBVars k 0))
              (fun i ty hi' => by
                have hiD : i < ds.length := by simp at hi'; omega
                have hdi := List.getElem?_eq_getElem hiD
                simp only [uReplaceFVars, Ix.Kernel.Model.Uniform.uNestKeyMap, hiD, ↓reduceIte, hdi,
                  Option.getD_some, hds_conc k i _ hdi,
                  List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem (by omega : i < concArgs.length), Option.map_some,
                  Option.getD_some])
              ds.length _ p.1 p.2 (by simp [hdsLen]) hp
            change (Expr.mkAppN (.const p.1 p.2) concArgs).liftLooseBVars (k + 0) 0 =
              certSubstHoles nP hi targets 0 k
                (uReplaceFVars (Ix.Kernel.Model.Uniform.uNestKeyMap ds holes) (.app a x))
            rw [hstep, List.take_of_length_le (by simp [hdsLen]), Nat.add_zero, liftLooseBVars_mkAppN]
            rfl
        · cases hu

private theorem map_uNestKeyMap_fvar_of_hasFvar_false
    {nP hi : Nat} {targets ds holes : List KExpr} :
    ∀ (k : Nat) (e : KExpr), e.hasFvar = false →
      certSubstHoles nP hi targets 0 k
        (uReplaceFVars (Ix.Kernel.Model.Uniform.uNestKeyMap ds holes) e) = e
  | _, .bvar _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | _, .fvar _ _, h => by simp [Expr.hasFvar] at h
  | k, .app f a, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [uReplaceFVars, certSubstHoles,
      map_uNestKeyMap_fvar_of_hasFvar_false k f h.1,
      map_uNestKeyMap_fvar_of_hasFvar_false k a h.2]
  | k, .lam t b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [uReplaceFVars, certSubstHoles,
      map_uNestKeyMap_fvar_of_hasFvar_false k t h.1,
      map_uNestKeyMap_fvar_of_hasFvar_false (k + 1) b h.2]
  | k, .forallE t b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [uReplaceFVars, certSubstHoles,
      map_uNestKeyMap_fvar_of_hasFvar_false k t h.1,
      map_uNestKeyMap_fvar_of_hasFvar_false (k + 1) b h.2]
  | k, .letE t v b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [uReplaceFVars, certSubstHoles,
      map_uNestKeyMap_fvar_of_hasFvar_false k t h.1.1,
      map_uNestKeyMap_fvar_of_hasFvar_false k v h.1.2,
      map_uNestKeyMap_fvar_of_hasFvar_false (k + 1) b h.2]
  | k, .proj _ _ e, h => by
    simp [uReplaceFVars, certSubstHoles, map_uNestKeyMap_fvar_of_hasFvar_false k e h]

private theorem liftLooseBVars_succ_instantiate1Lift (c : Nat) (v : KExpr) :
    ∀ (d : Nat) (y : KExpr),
      (y.liftLooseBVars (c + 1) d).instantiate1Lift v (c + d) = y.liftLooseBVars c d
  | d, .bvar m => by
    simp only [Expr.liftLooseBVars]
    split
    · next hm =>
      simp only [Expr.instantiate1Lift, show ¬ (m + (c + 1) = c + d) by omega,
        show m + (c + 1) > c + d by omega, ↓reduceIte]
      congr 1
    · next hm =>
      simp only [Expr.instantiate1Lift, show ¬ (m = c + d) by omega,
        show ¬ (m > c + d) by omega, ↓reduceIte]
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | d, .app f a => by
    simp [Expr.liftLooseBVars, Expr.instantiate1Lift,
      liftLooseBVars_succ_instantiate1Lift c v d f,
      liftLooseBVars_succ_instantiate1Lift c v d a]
  | d, .lam t b _ => by
    simp only [Expr.liftLooseBVars, Expr.instantiate1Lift,
      liftLooseBVars_succ_instantiate1Lift c v d t]
    have hb := liftLooseBVars_succ_instantiate1Lift c v (d + 1) b
    rw [← Nat.add_assoc] at hb; rw [hb]
  | d, .forallE t b _ => by
    simp only [Expr.liftLooseBVars, Expr.instantiate1Lift,
      liftLooseBVars_succ_instantiate1Lift c v d t]
    have hb := liftLooseBVars_succ_instantiate1Lift c v (d + 1) b
    rw [← Nat.add_assoc] at hb; rw [hb]
  | d, .letE t val b _ => by
    simp only [Expr.liftLooseBVars, Expr.instantiate1Lift,
      liftLooseBVars_succ_instantiate1Lift c v d t,
      liftLooseBVars_succ_instantiate1Lift c v d val]
    have hb := liftLooseBVars_succ_instantiate1Lift c v (d + 1) b
    rw [← Nat.add_assoc] at hb; rw [hb]
  | d, .proj _ _ y => by
    simp [Expr.liftLooseBVars, Expr.instantiate1Lift,
      liftLooseBVars_succ_instantiate1Lift c v d y]

private theorem certSubstHoles_uReplaceFVars_instantiate1
    {nP hi : Nat} {targets ds holes concArgs : List KExpr}
    (hdsLen : concArgs.length = ds.length)
    (hds_conc : ∀ (k : Nat) (i : Nat) (d : KExpr), ds[i]? = some d →
      certSubstHoles nP hi targets 0 k d = (concArgs.getD i (.sort .zero)).liftLooseBVars k 0)
    {i : Nat} (hi_lt : i < ds.length) :
    ∀ (k : Nat) (e : KExpr), e.fvarsBelow ds.length →
      certSubstHoles nP hi targets 0 k
        (uReplaceFVars (Ix.Kernel.Model.Uniform.uNestKeyMap ds holes)
          (e.instantiate1 (.fvar i (.sort .zero)) k)) =
      (certSubstHoles nP hi targets 0 (k + 1)
        (uReplaceFVars (Ix.Kernel.Model.Uniform.uNestKeyMap ds holes) e)).instantiate1Lift
        (concArgs.getD i (.sort .zero)) k
  | k, .bvar j, _ => by
    simp only [Expr.instantiate1, uReplaceFVars, certSubstHoles, Expr.instantiate1Lift]
    by_cases h1 : j = k
    · subst j
      have hdi := List.getElem?_eq_getElem hi_lt
      simp only [↓reduceIte, uReplaceFVars, Ix.Kernel.Model.Uniform.uNestKeyMap, hi_lt, hdi,
        Option.getD_some, hds_conc k i _ hdi]
    · by_cases h2 : j > k
      · simp only [h1, h2, ↓reduceIte, uReplaceFVars, certSubstHoles]
      · simp only [h1, h2, ↓reduceIte, uReplaceFVars, certSubstHoles]
  | k, .fvar idx ty, hfv => by
    have hlt : idx < ds.length := hfv
    have hd := List.getElem?_eq_getElem hlt
    simp only [Expr.instantiate1, uReplaceFVars, Ix.Kernel.Model.Uniform.uNestKeyMap, hlt,
      ↓reduceIte, hd, Option.getD_some, hds_conc k idx _ hd, hds_conc (k + 1) idx _ hd]
    have h := liftLooseBVars_succ_instantiate1Lift k (concArgs.getD i (.sort .zero)) 0
      (concArgs.getD idx (.sort .zero))
    simp only [Nat.add_zero] at h
    exact h.symm
  | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | k, .app f a, hfv => by
    simp [Expr.instantiate1, uReplaceFVars, certSubstHoles, Expr.instantiate1Lift,
      certSubstHoles_uReplaceFVars_instantiate1 hdsLen hds_conc hi_lt k f hfv.1,
      certSubstHoles_uReplaceFVars_instantiate1 hdsLen hds_conc hi_lt k a hfv.2]
  | k, .lam t b _, hfv => by
    simp [Expr.instantiate1, uReplaceFVars, certSubstHoles, Expr.instantiate1Lift,
      certSubstHoles_uReplaceFVars_instantiate1 hdsLen hds_conc hi_lt k t hfv.1,
      certSubstHoles_uReplaceFVars_instantiate1 hdsLen hds_conc hi_lt (k + 1) b hfv.2]
  | k, .forallE t b _, hfv => by
    simp [Expr.instantiate1, uReplaceFVars, certSubstHoles, Expr.instantiate1Lift,
      certSubstHoles_uReplaceFVars_instantiate1 hdsLen hds_conc hi_lt k t hfv.1,
      certSubstHoles_uReplaceFVars_instantiate1 hdsLen hds_conc hi_lt (k + 1) b hfv.2]
  | k, .letE t v b _, hfv => by
    simp [Expr.instantiate1, uReplaceFVars, certSubstHoles, Expr.instantiate1Lift,
      certSubstHoles_uReplaceFVars_instantiate1 hdsLen hds_conc hi_lt k t hfv.1,
      certSubstHoles_uReplaceFVars_instantiate1 hdsLen hds_conc hi_lt k v hfv.2.1,
      certSubstHoles_uReplaceFVars_instantiate1 hdsLen hds_conc hi_lt (k + 1) b hfv.2.2]
  | k, .proj _ _ e, hfv => by
    simp [Expr.instantiate1, uReplaceFVars, certSubstHoles, Expr.instantiate1Lift,
      certSubstHoles_uReplaceFVars_instantiate1 hdsLen hds_conc hi_lt k e hfv]

private theorem certSubstHoles_uInstPisWith_range
    {nP hi : Nat} {targets ds holes concArgs : List KExpr}
    (hdsLen : concArgs.length = ds.length)
    (hds_conc : ∀ (k : Nat) (i : Nat) (d : KExpr), ds[i]? = some d →
      certSubstHoles nP hi targets 0 k d = (concArgs.getD i (.sort .zero)).liftLooseBVars k 0) :
    ∀ (n j : Nat) (e res : KExpr), j + n ≤ ds.length → e.fvarsBelow ds.length →
      uInstPisWith ((List.range n).map fun r => .fvar (j + r) (.sort .zero)) e = some res →
      (certSubstHoles nP hi targets 0 0
        (uReplaceFVars (Ix.Kernel.Model.Uniform.uNestKeyMap ds holes) e)).instPisAtLift
        ((List.range n).map fun r => concArgs.getD (j + r) (.sort .zero)) =
        some (certSubstHoles nP hi targets 0 0
          (uReplaceFVars (Ix.Kernel.Model.Uniform.uNestKeyMap ds holes) res))
  | 0, _, e, res, _, _, h => by
    simp only [List.range_zero, List.map_nil, uInstPisWith, Option.some.injEq] at h
    subst h; rfl
  | n + 1, j, e, res, hle, hfv, h => by
    cases e with
    | forallE dom body bm =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map] at h ⊢
      simp only [uInstPisWith, Ix.Kernel.Expr.instPisAtLift, Function.comp_def, Nat.add_zero] at h ⊢
      have hmap : List.map (fun x => Expr.fvar (j + (x + 1)) (.sort .zero) : Nat → KExpr) (List.range n) =
          List.map (fun r => Expr.fvar ((j + 1) + r) (.sort .zero) : Nat → KExpr) (List.range n) :=
        List.map_congr_left fun r _ => by congr 1; omega
      have hmap2 : List.map (fun x => concArgs.getD (j + (x + 1)) (.sort .zero)) (List.range n) =
          List.map (fun r => concArgs.getD ((j + 1) + r) (.sort .zero)) (List.range n) :=
        List.map_congr_left fun r _ => by congr 1; omega
      rw [hmap] at h
      rw [hmap2]
      have hfvB : (body.instantiate1 (.fvar j (.sort .zero))).fvarsBelow ds.length :=
        Expr.fvarsBelow_instantiate1_gen (show Expr.fvarsBelow ds.length (.fvar j (.sort .zero)) from by
          show j < ds.length; omega) 0 hfv.2
      have hih := certSubstHoles_uInstPisWith_range (holes := holes) hdsLen hds_conc n (j + 1)
        (body.instantiate1 (.fvar j (.sort .zero))) res (by omega) hfvB h
      rw [certSubstHoles_uReplaceFVars_instantiate1 hdsLen hds_conc (by omega) 0 body hfv.2] at hih
      exact hih
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      rw [List.range_succ_eq_map, List.map_cons] at h; cases h

/-- Master `uNestCrest` bridge: `certSubstHoles nP hi targets 0 0` sends the opened crest
`uNestCrest names us ds holes cty` strictly to `cty.instPisAtLift concArgs` (matching
`peelMotiveParams`). -/
theorem certSubstHoles_uNestCrest
    {nP baseHi hi : Nat} {targets : List KExpr}
    {names : List KKey} {us : List Level} {ds holes concArgs : List KExpr}
    {cty instCur : KExpr}
    (hle : nP ≤ baseHi) (hhi : hi = baseHi + names.length)
    (hdsLen : concArgs.length = ds.length)
    (hholes : ∀ m < names.length, ∃ hty, holes[m]? = some (.fvar (baseHi + m) hty))
    (htargets : ∀ m < names.length,
      targets.getD (baseHi - nP + m) (.sort .zero) =
        Expr.mkAppN (.const (names.getD m default) us) concArgs)
    (hds_conc : ∀ (k : Nat) (i : Nat) (d : KExpr), ds[i]? = some d →
      certSubstHoles nP hi targets 0 k d = (concArgs.getD i (.sort .zero)).liftLooseBVars k 0)
    (hcty_fv : cty.hasFvar = false)
    (hcrest : uNestCrest names us ds holes cty = some instCur) :
    cty.instPisAtLift concArgs = some (certSubstHoles nP hi targets 0 0 instCur) := by
  unfold uNestCrest Ix.Kernel.Model.Uniform.uNestCanonCrest at hcrest
  cases hi1 : uInstPisWith (Ix.Kernel.Model.Uniform.uNestPhs ds.length) cty with
  | none => rw [hi1] at hcrest; cases hcrest
  | some e1 =>
    rw [hi1] at hcrest
    simp only [Option.map_some, Option.some.injEq] at hcrest
    subst hcrest
    rw [certSubstHoles_uReplaceApps_cancel hle hhi hdsLen hholes htargets hds_conc 0 e1]
    have hfv_cty : cty.fvarsBelow ds.length := fvarsBelow_of_hasFvar_false cty hcty_fv
    have hi1' : uInstPisWith ((List.range ds.length).map fun r => .fvar (0 + r) (.sort .zero)) cty =
        some e1 := by
      simpa [Ix.Kernel.Model.Uniform.uNestPhs] using hi1
    have hstep := certSubstHoles_uInstPisWith_range (holes := holes) hdsLen hds_conc ds.length 0 cty e1
      (by omega) hfv_cty hi1'
    rw [map_uNestKeyMap_fvar_of_hasFvar_false 0 cty hcty_fv] at hstep
    have hargs : ((List.range ds.length).map fun r => concArgs.getD (0 + r) (.sort .zero)) = concArgs := by
      apply List.ext_getElem
      · simp [hdsLen]
      · intro r h1 h2
        simp only [List.getElem_map, List.getElem_range, Nat.zero_add, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h2, Option.getD_some]
    rwa [hargs] at hstep

/-! ### Auxiliary entries in `derivedFlatAt` mention the block, and `specPrefix` lifting -/

theorem mentions_lowerBVars (V : FlatView) (B : _root_.Address) (d : Nat) :
    ∀ (c : Nat) (e : KExpr), mentions V B (e.lowerBVars d c) = mentions V B e
  | _, .bvar _ => by simp [Expr.lowerBVars]; split <;> rfl
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | c, .app f a => by
    simp [Expr.lowerBVars, mentions, mentions_lowerBVars V B d c f, mentions_lowerBVars V B d c a]
  | c, .lam t b _ => by
    simp [Expr.lowerBVars, mentions, mentions_lowerBVars V B d c t, mentions_lowerBVars V B d (c + 1) b]
  | c, .forallE t b _ => by
    simp [Expr.lowerBVars, mentions, mentions_lowerBVars V B d c t, mentions_lowerBVars V B d (c + 1) b]
  | c, .letE t v b _ => by
    simp [Expr.lowerBVars, mentions, mentions_lowerBVars V B d c t,
      mentions_lowerBVars V B d c v, mentions_lowerBVars V B d (c + 1) b]
  | c, .proj _ _ e => by
    simp [Expr.lowerBVars, mentions, mentions_lowerBVars V B d c e]

private theorem orB_eq_some_true {x y : Option Bool} (h : orB x y = some true) :
    x = some true ∨ y = some true := by
  cases x with
  | none => cases h
  | some b =>
    cases b with
    | true => exact Or.inl rfl
    | false => exact Or.inr h

theorem mentions_true_not_memberFree {V : FlatView} {B : _root_.Address} {memberNames : List KKey}
    (hpeer : ∀ k, peer V B k = some true → k ∈ memberNames) :
    ∀ {e : KExpr}, mentions V B e = some true → exprMemberFree memberNames e = false
  | .bvar _, h | .fvar _ _, h | .sort _, h | .lit _, h => by simp [mentions] at h
  | .const k _, h => by
    simp only [exprMemberFree, Bool.not_eq_false', List.contains_iff_mem]
    exact hpeer k h
  | .app f a, h => by
    simp only [exprMemberFree, Bool.and_eq_false_iff]
    rcases orB_eq_some_true h with hf | ha
    · exact Or.inl (mentions_true_not_memberFree hpeer hf)
    · exact Or.inr (mentions_true_not_memberFree hpeer ha)
  | .lam t b _, h => by
    simp only [exprMemberFree, Bool.and_eq_false_iff]
    rcases orB_eq_some_true h with ht | hb
    · exact Or.inl (mentions_true_not_memberFree hpeer ht)
    · exact Or.inr (mentions_true_not_memberFree hpeer hb)
  | .forallE t b _, h => by
    simp only [exprMemberFree, Bool.and_eq_false_iff]
    rcases orB_eq_some_true h with ht | hb
    · exact Or.inl (mentions_true_not_memberFree hpeer ht)
    · exact Or.inr (mentions_true_not_memberFree hpeer hb)
  | .letE t v b _, h => by
    simp only [exprMemberFree, Bool.and_eq_false_iff]
    rcases orB_eq_some_true h with ht | hvb
    · exact Or.inl (Or.inl (mentions_true_not_memberFree hpeer ht))
    · rcases orB_eq_some_true hvb with hv | hb
      · exact Or.inl (Or.inr (mentions_true_not_memberFree hpeer hv))
      · exact Or.inr (mentions_true_not_memberFree hpeer hb)
  | .proj _ _ e, h => by
    simp only [exprMemberFree, Bool.and_eq_false_iff]
    exact Or.inr (mentions_true_not_memberFree hpeer h)

private theorem occParamsLower_mentions (V : FlatView) (B : _root_.Address) (d : Nat) :
    ∀ {xs sp : List KExpr}, occParamsLower xs d = some sp →
      mentionsList V B xs = some true → ∃ s ∈ sp, mentions V B s = some true
  | [], _, _, hm => by simp [mentionsList] at hm
  | x :: xs, sp, h, hm => by
    simp only [occParamsLower] at h
    split at h
    · cases h
    · cases hrest : occParamsLower xs d with
      | none => rw [hrest] at h; cases h
      | some ys =>
        rw [hrest] at h; injection h with hsp; subst hsp
        rcases orB_eq_some_true hm with hx | hxs
        · exact ⟨x.lowerBVars d 0, List.mem_cons_self, by rw [mentions_lowerBVars]; exact hx⟩
        · obtain ⟨s, hs, hms⟩ := occParamsLower_mentions V B d hrest hxs
          exact ⟨s, List.mem_cons_of_mem _ hs, hms⟩

private theorem addBlockMembers_aux_mentions (V : FlatView) (B : _root_.Address)
    (ms : List _root_.Address) (sp : List KExpr) (us : List Level)
    (hsp : ∃ s ∈ sp, mentions V B s = some true) :
    ∀ (acc : List FlatEntry),
      (∀ e ∈ acc, e.aux = true → ∃ s ∈ e.params, mentions V B s = some true) →
      ∀ e ∈ addBlockMembers ms sp us acc,
        e.aux = true → ∃ s ∈ e.params, mentions V B s = some true := by
  induction ms with
  | nil => intro acc hacc; exact hacc
  | cons m rest ih =>
    intro acc hacc
    simp only [addBlockMembers]
    split
    · exact ih acc hacc
    · apply ih
      intro e he haux
      rcases List.mem_append.mp he with he1 | he2
      · exact hacc e he1 haux
      · simp only [List.mem_singleton] at he2; subst he2; exact hsp

private theorem occScanF_aux_mentions (V : FlatView) (B : _root_.Address) :
    ∀ (n : Nat) (e : KExpr) (d : Nat) (acc res : List FlatEntry),
      (∀ x ∈ acc, x.aux = true → ∃ s ∈ x.params, mentions V B s = some true) →
      occScanF V B n e d acc = some res →
      ∀ x ∈ res, x.aux = true → ∃ s ∈ x.params, mentions V B s = some true
  | 0, _, _, _, _, _, h => by simp [occScanF] at h
  | n + 1, e, d, acc, res, hacc, h => by
    have hscan : ∀ (xs : List KExpr) (a r : List FlatEntry),
        (∀ x ∈ a, x.aux = true → ∃ s ∈ x.params, mentions V B s = some true) →
        scanList (fun x a => occScanF V B n x d a) xs a = some r →
        ∀ x ∈ r, x.aux = true → ∃ s ∈ x.params, mentions V B s = some true := by
      intro xs
      induction xs with
      | nil => intro a r ha hr; injection hr with hr; subst hr; exact ha
      | cons x xs ih =>
        intro a r ha hr
        simp only [scanList] at hr
        cases hx : occScanF V B n x d a with
        | none => rw [hx] at hr; cases hr
        | some a1 =>
          rw [hx] at hr
          exact ih a1 r (occScanF_aux_mentions V B n x d a a1 ha hx) hr
    simp only [occScanF] at h
    cases hm : mentions V B e with
    | none => rw [hm] at h; cases h
    | some b =>
      rw [hm] at h
      cases b with
      | false => injection h with h; subst h; exact hacc
      | true =>
        dsimp only at h
        cases e with
        | app f a =>
          simp only [appCase] at h
          cases hfn : constOf (Expr.app f a).getAppFn with
          | none =>
            rw [hfn] at h
            cases h1 : occScanF V B n (Expr.app f a).getAppFn d acc with
            | none => rw [h1] at h; cases h
            | some a1 =>
              rw [h1] at h
              exact hscan _ a1 res (occScanF_aux_mentions V B n _ d acc a1 hacc h1) h
          | some p =>
            rcases p with ⟨c, us⟩
            rw [hfn] at h; dsimp only at h
            cases ha : V.addr c with
            | none => rw [ha] at h; cases h
            | some ca =>
              rw [ha] at h; dsimp only at h
              cases hci : V.ci ca with
              | none => rw [hci] at h; cases h
              | some optI =>
                rw [hci] at h
                cases optI with
                | none => exact hscan _ acc res hacc h
                | some info =>
                  dsimp only at h
                  cases hne : nestedAt V B info (Expr.app f a).getAppArgs with
                  | none => rw [hne] at h; cases h
                  | some nb =>
                    rw [hne] at h
                    cases nb with
                    | false => exact hscan _ acc res hacc h
                    | true =>
                      dsimp only at h
                      have hml : mentionsList V B ((Expr.app f a).getAppArgs.take info.np) = some true := by
                        unfold nestedAt at hne
                        split at hne
                        · cases hne
                        · exact hne
                      cases hms : V.members info.blk with
                      | none => rw [hms] at h; cases h
                      | some ms =>
                        rw [hms] at h; dsimp only at h
                        cases hsp : occParamsLower ((Expr.app f a).getAppArgs.take info.np) d with
                        | none => rw [hsp] at h; cases h
                        | some sp =>
                          rw [hsp] at h; injection h with h; subst h
                          exact addBlockMembers_aux_mentions V B ms sp us
                            (occParamsLower_mentions V B d hsp hml) acc hacc
        | lam t b m =>
          dsimp only at h
          cases h1 : occScanF V B n t d acc with
          | none => rw [h1] at h; cases h
          | some a1 =>
            rw [h1] at h; dsimp only at h
            exact occScanF_aux_mentions V B n b (d + 1) a1 res
              (occScanF_aux_mentions V B n t d acc a1 hacc h1) h
        | forallE t b m =>
          dsimp only at h
          cases h1 : occScanF V B n t d acc with
          | none => rw [h1] at h; cases h
          | some a1 =>
            rw [h1] at h; dsimp only at h
            exact occScanF_aux_mentions V B n b (d + 1) a1 res
              (occScanF_aux_mentions V B n t d acc a1 hacc h1) h
        | letE t v b l =>
          dsimp only at h
          cases h1 : occScanF V B n t d acc with
          | none => rw [h1] at h; cases h
          | some a1 =>
            rw [h1] at h; dsimp only at h
            cases h2 : occScanF V B n v d a1 with
            | none => rw [h2] at h; cases h
            | some a2 =>
              rw [h2] at h; dsimp only at h
              exact occScanF_aux_mentions V B n b (d + 1) a2 res
                (occScanF_aux_mentions V B n v d a1 a2
                  (occScanF_aux_mentions V B n t d acc a1 hacc h1) h2) h
        | proj s i x => exact occScanF_aux_mentions V B n x d acc res hacc h
        | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ =>
          injection h with h; subst h; exact hacc

private theorem ctorsLoop_aux_mentions (V : FlatView) (B : _root_.Address) (info : IndInfo)
    (aux : Bool) (sp : List KExpr) (us : List Level) :
    ∀ (cs : List Nat) (acc res : List FlatEntry),
      (∀ x ∈ acc, x.aux = true → ∃ s ∈ x.params, mentions V B s = some true) →
      ctorsLoop V B info aux sp us cs acc = some res →
      ∀ x ∈ res, x.aux = true → ∃ s ∈ x.params, mentions V B s = some true
  | [], acc, res, hacc, h => by injection h with h; subst h; exact hacc
  | c :: cs, acc, res, hacc, h => by
    simp only [ctorsLoop] at h
    cases h1 : ctorScan V B info aux sp us acc c with
    | none => rw [h1] at h; cases h
    | some a1 =>
      rw [h1] at h
      simp only [ctorScan] at h1
      cases hc : V.ctorType info.blk info.idx c with
      | none => rw [hc] at h1; cases h1
      | some cty =>
        rw [hc] at h1; dsimp only at h1
        cases hb : ctorBody aux info.np sp (exprInstLevels us cty) with
        | none => rw [hb] at h1; cases h1
        | some body =>
          rw [hb] at h1
          exact ctorsLoop_aux_mentions V B info aux sp us cs a1 res
            (occScanF_aux_mentions V B _ body 0 acc a1 hacc h1) h

private theorem nestedWalk_aux_mentions (V : FlatView) (B : _root_.Address) :
    ∀ (n idx : Nat) (acc res : List FlatEntry),
      (∀ x ∈ acc, x.aux = true → ∃ s ∈ x.params, mentions V B s = some true) →
      nestedWalk V B n idx acc = some res →
      ∀ x ∈ res, x.aux = true → ∃ s ∈ x.params, mentions V B s = some true
  | 0, _, _, _, _, h => by simp [nestedWalk] at h
  | n + 1, idx, acc, res, hacc, h => by
    simp only [nestedWalk] at h
    cases hget : acc[idx]? with
    | none => rw [hget] at h; injection h with h; subst h; exact hacc
    | some e =>
      rw [hget] at h; dsimp only at h
      cases hci : V.ci e.addr with
      | none => rw [hci] at h; cases h
      | some optI =>
        rw [hci] at h
        cases optI with
        | none => cases h
        | some info =>
          dsimp only at h
          cases hcs : ctorsScan V B info e.aux e.params e.levels acc with
          | none => rw [hcs] at h; cases h
          | some a1 =>
            rw [hcs] at h
            exact nestedWalk_aux_mentions V B n (idx + 1) a1 res
              (ctorsLoop_aux_mentions V B info e.aux e.params e.levels _ acc a1 hacc hcs) h

private theorem originals_aux_false (V : FlatView) (off : Nat) :
    ∀ (addrs : List _root_.Address) (orig : List FlatEntry),
      originals V off addrs = some orig →
      ∀ x ∈ orig, x.aux = false
  | [], orig, h => by injection h with h; subst h; intro _ hx; cases hx
  | a :: as, orig, h => by
    simp only [originals] at h
    cases hci : V.ci a with
    | none => rw [hci] at h; cases h
    | some optI =>
      rw [hci] at h
      cases optI with
      | none => cases h
      | some info =>
        cases hr : originals V off as with
        | none => rw [hr] at h; cases h
        | some rest =>
          rw [hr] at h; injection h with h; subst h
          intro x hx
          cases List.mem_cons.mp hx with
          | inl hx => subst hx; rfl
          | inr hx => exact originals_aux_false V off as rest hr x hx

/-- Raw form of `derivedFlatAt_aux_mentions`: every auxiliary entry (`e.aux = true`) produced by
`derivedFlatAt V B off n` has a parameter `s` satisfying `mentions V B s = some true`. -/
theorem derivedFlatAt_aux_mentions_raw {V : FlatView} {B : _root_.Address}
    {off n : Nat} {flat : List FlatEntry}
    (hder : derivedFlatAt V B off n = some flat) :
    ∀ e ∈ flat, e.aux = true → ∃ s ∈ e.params, mentions V B s = some true := by
  unfold derivedFlatAt at hder
  cases hm : V.members B with
  | none => rw [hm] at hder; cases hder
  | some addrs =>
    rw [hm] at hder; dsimp only at hder
    cases ho : originals V off addrs with
    | none => rw [ho] at hder; cases hder
    | some orig =>
      rw [ho] at hder
      have horig : ∀ x ∈ orig, x.aux = true → ∃ s ∈ x.params, mentions V B s = some true := by
        intro x hx haux
        have hf := originals_aux_false V off addrs orig ho x hx
        rw [hf] at haux; cases haux
      exact nestedWalk_aux_mentions V B n 0 orig flat horig hder

/-- Every auxiliary entry (`e.aux = true`) produced by `derivedFlatAt V B off n` mentions a block
member of `B` in at least one of its parameters. -/
theorem derivedFlatAt_aux_mentions {V : FlatView} {B : _root_.Address} {memberNames : List KKey}
    {off n : Nat} {flat : List FlatEntry}
    (hpeer : ∀ k, peer V B k = some true → k ∈ memberNames)
    (hder : derivedFlatAt V B off n = some flat) :
    ∀ e ∈ flat, e.aux = true → ∃ s ∈ e.params, exprMemberFree memberNames s = false := fun e he haux => by
  obtain ⟨s, hs, hms⟩ := derivedFlatAt_aux_mentions_raw hder e he haux
  exact ⟨s, hs, mentions_true_not_memberFree hpeer hms⟩

private theorem liftLooseBVars_of_looseBVarsBounded (s : Nat) :
    ∀ (c b : Nat) (e : KExpr), e.looseBVarsBounded b = true → b ≤ c →
      e.liftLooseBVars s c = e
  | c, b, .bvar i, hlb, hle => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp [Expr.liftLooseBVars, show ¬ (i ≥ c) by omega]
  | _, _, .fvar _ _, _, _ | _, _, .sort _, _, _ | _, _, .const _ _, _, _ | _, _, .lit _, _, _ => rfl
  | c, b, .app f a, hlb, hle => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp [Expr.liftLooseBVars, liftLooseBVars_of_looseBVarsBounded s c b f hlb.1 hle,
      liftLooseBVars_of_looseBVarsBounded s c b a hlb.2 hle]
  | c, b, .lam t bd _, hlb, hle => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp [Expr.liftLooseBVars, liftLooseBVars_of_looseBVarsBounded s c b t hlb.1 hle,
      liftLooseBVars_of_looseBVarsBounded s (c + 1) (b + 1) bd hlb.2 (by omega)]
  | c, b, .forallE t bd _, hlb, hle => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp [Expr.liftLooseBVars, liftLooseBVars_of_looseBVarsBounded s c b t hlb.1 hle,
      liftLooseBVars_of_looseBVarsBounded s (c + 1) (b + 1) bd hlb.2 (by omega)]
  | c, b, .letE t v bd _, hlb, hle => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp [Expr.liftLooseBVars, liftLooseBVars_of_looseBVarsBounded s c b t hlb.1.1 hle,
      liftLooseBVars_of_looseBVarsBounded s c b v hlb.1.2 hle,
      liftLooseBVars_of_looseBVarsBounded s (c + 1) (b + 1) bd hlb.2 (by omega)]
  | c, b, .proj _ _ x, hlb, hle => by
    simp [Expr.liftLooseBVars, liftLooseBVars_of_looseBVarsBounded s c b x hlb hle]

/-- **Algebraic parameter-lifting theorem**: if an auxiliary flat entry `e` mentions the block in
some parameter `s ∈ e.params` (and all its parameters are bounded by `nP`), and `specPrefix`
matches `e.params` lifted by `i` against `leafArgs` which are `ExprEqPW`-equivalent to
`shiftExpr off (concArgs[p].liftLooseBVars (tl + i) 0)` where every block-mentioning `concArgs[p]`
contains `.bvar (nP - 1)` when `0 < nP`, then:
1. `0 < nP → tl = 0` (so `tl = 0 ∨ ∀ s ∈ e.params, s.looseBVarsBounded 0 = true`), AND
2. `∀ p < e.params.length, ExprEqPW (shiftExpr off (concArgs.getD p default)) (e.params.getD p default)`. -/
theorem specPrefix_aux_implies_tl_zero_or_closed
    {memberNames : List KKey} {off nP i tl : Nat} {e : FlatEntry}
    {concArgs leafArgs : List KExpr}
    (hmentions : ∃ s ∈ e.params, exprMemberFree memberNames s = false)
    (hparams_lb : ∀ s ∈ e.params, s.looseBVarsBounded nP = true)
    (hconc_len : concArgs.length = e.params.length)
    (hconc_ok : ∀ p < concArgs.length,
      (concArgs.getD p default).looseBVarsBounded nP = true ∧
      (0 < nP → exprMemberFree memberNames (concArgs.getD p default) = false →
        (concArgs.getD p default).looseBVarsBounded (nP - 1) = false))
    (hsp : specPrefix e.params leafArgs i = true)
    (hleaf : ∀ p < e.params.length,
      ExprEqPW (shiftExpr off ((concArgs.getD p default).liftLooseBVars (tl + i) 0))
        (leafArgs.getD p default)) :
    (0 < nP → tl = 0) ∧
    (tl = 0 ∨ ∀ s ∈ e.params, s.looseBVarsBounded 0 = true) ∧
    (∀ p < e.params.length,
      ExprEqPW (shiftExpr off (concArgs.getD p default)) (e.params.getD p default)) := by
  have htl0 : 0 < nP → tl = 0 := by
    intro hnP
    obtain ⟨s0, hs0_mem, hs0_mf⟩ := hmentions
    obtain ⟨p0, hp0, hs0_get⟩ := List.mem_iff_getElem.mp hs0_mem
    have hs0_getD : e.params.getD p0 default = s0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp0, Option.getD_some, hs0_get]
    have ha0_get := specPrefix_getElem? e.params leafArgs i p0 s0 hsp
      (by rw [List.getElem?_eq_getElem hp0, hs0_get])
    have ha0_getD : leafArgs.getD p0 default = s0.liftLooseBVars i 0 := by
      rw [List.getD_eq_getElem?_getD, ha0_get, Option.getD_some]
    have heq0 := hleaf p0 hp0
    rw [ha0_getD] at heq0
    have hmf_conc : exprMemberFree memberNames (concArgs.getD p0 default) = false := by
      have h1 := exprEqPW_exprMemberFree memberNames heq0
      rw [exprMemberFree_shiftExpr, exprMemberFree_liftLooseBVars, exprMemberFree_liftLooseBVars] at h1
      exact h1.trans hs0_mf
    have hlb_conc_false : (concArgs.getD p0 default).looseBVarsBounded (nP - 1) = false :=
      (hconc_ok p0 (hconc_len.symm ▸ hp0)).2 hnP hmf_conc
    have hlb_lhs_false : (shiftExpr off ((concArgs.getD p0 default).liftLooseBVars (tl + i) 0)).looseBVarsBounded
        ((nP - 1) + (tl + i)) = false := by
      rw [shiftExpr_looseBVarsBounded,
        liftLooseBVars_looseBVarsBounded_eq (tl + i) 0 (nP - 1) _ (Nat.zero_le _)]
      exact hlb_conc_false
    have hlb_rhs_true : (s0.liftLooseBVars i 0).looseBVarsBounded (nP + i) = true := by
      rw [liftLooseBVars_looseBVarsBounded_eq i 0 nP _ (Nat.zero_le _)]
      exact hparams_lb s0 hs0_mem
    by_contra htl_ne
    have hle : nP + i ≤ (nP - 1) + (tl + i) := by omega
    have hlb_lhs_true : (shiftExpr off ((concArgs.getD p0 default).liftLooseBVars (tl + i) 0)).looseBVarsBounded
        (nP + i) = true := by
      rw [exprEqPW_looseBVarsBounded heq0 (nP + i)]
      exact hlb_rhs_true
    have hmono := Expr.looseBVarsBounded_mono hle hlb_lhs_true
    rw [hlb_lhs_false] at hmono
    cases hmono
  refine ⟨htl0, ?_, ?_⟩
  · by_cases hnP : 0 < nP
    · exact Or.inl (htl0 hnP)
    · have hn0 : nP = 0 := by omega
      subst hn0
      exact Or.inr hparams_lb
  · intro p hp
    have heq_p := hleaf p hp
    have hap_get := specPrefix_getElem? e.params leafArgs i p (e.params[p]'hp) hsp (List.getElem?_eq_getElem hp)
    have hap_getD : leafArgs.getD p default = (e.params[p]'hp).liftLooseBVars i 0 := by
      rw [List.getD_eq_getElem?_getD, hap_get, Option.getD_some]
    have hep_getD : e.params.getD p default = e.params[p]'hp := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
    rw [hap_getD] at heq_p
    rw [hep_getD]
    by_cases hnP : 0 < nP
    · have h0 := htl0 hnP
      subst h0
      rw [Nat.zero_add, ← shiftExpr_liftLooseBVars] at heq_p
      exact exprEqPW_of_liftLooseBVars i 0 heq_p
    · have hn0 : nP = 0 := by omega
      subst hn0
      have hlbC : (concArgs.getD p default).looseBVarsBounded 0 = true :=
        (hconc_ok p (hconc_len.symm ▸ hp)).1
      have hlbE : (e.params[p]'hp).looseBVarsBounded 0 = true := hparams_lb _ (List.getElem_mem hp)
      rw [liftLooseBVars_of_looseBVarsBounded (tl + i) 0 0 _ hlbC (Nat.zero_le _),
        liftLooseBVars_of_looseBVarsBounded i 0 0 _ hlbE (Nat.zero_le _)] at heq_p
      exact heq_p

/-! ### Section 4C.1: `abstract1`, `targets_lb_pred`, `stripPis`/`peelAll`, `RKeysAt`, and `RecFieldK53J` -/

/-- Exact binder-closing identity for `certSubstHoles`: abstracting the top local fvar `hi + loc`
at binder depth `k` and substituting at `(loc, k + 1)` agrees strictly with substituting at
`(loc + 1, k)`. -/
theorem certSubstHoles_abstract1 {nP hi loc : Nat} (hle : nP ≤ hi) (targets : List KExpr) :
    ∀ (k : Nat) (e : KExpr), e.fvarsBelow (hi + loc + 1) →
      certSubstHoles nP hi targets loc (k + 1) (e.abstract1 (hi + loc) k) =
        certSubstHoles nP hi targets (loc + 1) k e
  | _, .bvar _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | k, .fvar idx ty, hfv => by
    have hlt : idx < hi + loc + 1 := hfv
    simp only [Expr.abstract1]
    by_cases heq : idx = hi + loc
    · subst heq
      simp only [↓reduceIte, certSubstHoles, show ¬ (hi + loc < nP) by omega,
        show ¬ (hi + loc < hi) by omega, show hi + loc < hi + (loc + 1) by omega]
      congr 1; omega
    · simp only [heq, ↓reduceIte, certSubstHoles]
      by_cases h1 : idx < nP
      · simp only [h1, ↓reduceIte]; congr 1; omega
      · by_cases h2 : idx < hi
        · simp only [h1, h2, ↓reduceIte]; congr 1; omega
        · simp only [h1, h2, show idx < hi + loc by omega, show idx < hi + (loc + 1) by omega, ↓reduceIte]
          congr 1; omega
  | k, .app f a, hfv => by
    simp [Expr.abstract1, certSubstHoles,
      certSubstHoles_abstract1 hle targets k f hfv.1,
      certSubstHoles_abstract1 hle targets k a hfv.2]
  | k, .lam t b _, hfv => by
    simp [Expr.abstract1, certSubstHoles,
      certSubstHoles_abstract1 hle targets k t hfv.1,
      certSubstHoles_abstract1 hle targets (k + 1) b hfv.2]
  | k, .forallE t b _, hfv => by
    simp [Expr.abstract1, certSubstHoles,
      certSubstHoles_abstract1 hle targets k t hfv.1,
      certSubstHoles_abstract1 hle targets (k + 1) b hfv.2]
  | k, .letE t v b _, hfv => by
    simp [Expr.abstract1, certSubstHoles,
      certSubstHoles_abstract1 hle targets k t hfv.1,
      certSubstHoles_abstract1 hle targets k v hfv.2.1,
      certSubstHoles_abstract1 hle targets (k + 1) b hfv.2.2]
  | k, .proj _ _ e, hfv => by
    simp [Expr.abstract1, certSubstHoles, certSubstHoles_abstract1 hle targets k e hfv]

theorem abstract1_looseBVarsBounded_of (d : Nat) :
    ∀ (k : Nat) (e : KExpr), e.looseBVarsBounded k = true →
      (e.abstract1 d k).looseBVarsBounded (k + 1) = true
  | k, .bvar i, hlb => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp [Expr.abstract1, Expr.looseBVarsBounded]; omega
  | k, .fvar idx _, _ => by
    simp only [Expr.abstract1]
    split
    · simp [Expr.looseBVarsBounded]
    · rfl
  | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | k, .app f a, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp [Expr.abstract1, Expr.looseBVarsBounded,
      abstract1_looseBVarsBounded_of d k f hlb.1, abstract1_looseBVarsBounded_of d k a hlb.2]
  | k, .lam t b _, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp [Expr.abstract1, Expr.looseBVarsBounded,
      abstract1_looseBVarsBounded_of d k t hlb.1, abstract1_looseBVarsBounded_of d (k + 1) b hlb.2]
  | k, .forallE t b _, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp [Expr.abstract1, Expr.looseBVarsBounded,
      abstract1_looseBVarsBounded_of d k t hlb.1, abstract1_looseBVarsBounded_of d (k + 1) b hlb.2]
  | k, .letE t v b _, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp [Expr.abstract1, Expr.looseBVarsBounded,
      abstract1_looseBVarsBounded_of d k t hlb.1.1,
      abstract1_looseBVarsBounded_of d k v hlb.1.2,
      abstract1_looseBVarsBounded_of d (k + 1) b hlb.2]
  | k, .proj _ _ e, hlb => abstract1_looseBVarsBounded_of d k e hlb

theorem abstract1_fvarsBelow_of (d : Nat) :
    ∀ (k : Nat) (e : KExpr), e.fvarsBelow (d + 1) → (e.abstract1 d k).fvarsBelow d
  | _, .bvar _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => trivial
  | k, .fvar idx _, hfv => by
    have hlt : idx < d + 1 := hfv
    simp only [Expr.abstract1]
    split
    · trivial
    · next hne => show idx < d; omega
  | k, .app f a, hfv =>
    ⟨abstract1_fvarsBelow_of d k f hfv.1, abstract1_fvarsBelow_of d k a hfv.2⟩
  | k, .lam t b _, hfv =>
    ⟨abstract1_fvarsBelow_of d k t hfv.1, abstract1_fvarsBelow_of d (k + 1) b hfv.2⟩
  | k, .forallE t b _, hfv =>
    ⟨abstract1_fvarsBelow_of d k t hfv.1, abstract1_fvarsBelow_of d (k + 1) b hfv.2⟩
  | k, .letE t v b _, hfv =>
    ⟨abstract1_fvarsBelow_of d k t hfv.1, abstract1_fvarsBelow_of d k v hfv.2.1,
      abstract1_fvarsBelow_of d (k + 1) b hfv.2.2⟩
  | k, .proj _ _ e, hfv => abstract1_fvarsBelow_of d k e hfv

theorem exprMemberFree_abstract1 (ns : List KKey) (d : Nat) :
    ∀ (k : Nat) (e : KExpr), exprMemberFree ns e = true →
      exprMemberFree ns (e.abstract1 d k) = true
  | _, .bvar _, _ | _, .sort _, _ | _, .lit _, _ => rfl
  | _, .const _ _, h => h
  | _, .fvar _ _, _ => by simp only [Expr.abstract1]; split <;> rfl
  | k, .app f a, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    simp [Expr.abstract1, exprMemberFree,
      exprMemberFree_abstract1 ns d k f h.1, exprMemberFree_abstract1 ns d k a h.2]
  | k, .lam t b _, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    simp [Expr.abstract1, exprMemberFree,
      exprMemberFree_abstract1 ns d k t h.1, exprMemberFree_abstract1 ns d (k + 1) b h.2]
  | k, .forallE t b _, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    simp [Expr.abstract1, exprMemberFree,
      exprMemberFree_abstract1 ns d k t h.1, exprMemberFree_abstract1 ns d (k + 1) b h.2]
  | k, .letE t v b _, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    simp [Expr.abstract1, exprMemberFree,
      exprMemberFree_abstract1 ns d k t h.1.1,
      exprMemberFree_abstract1 ns d k v h.1.2,
      exprMemberFree_abstract1 ns d (k + 1) b h.2]
  | k, .proj s _ e, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    simp only [Expr.abstract1, exprMemberFree, h.1, exprMemberFree_abstract1 ns d k e h.2, Bool.and_self]

theorem exprMemberFree_mkAppN_of {ns : List KKey} (f : KExpr) (args : List KExpr)
    (hf : exprMemberFree ns f = true) (ha : ∀ a ∈ args, exprMemberFree ns a = true) :
    exprMemberFree ns (Expr.mkAppN f args) = true := by
  induction args generalizing f with
  | nil => exact hf
  | cons a rest ih =>
    exact ih (.app f a)
      (by simp [exprMemberFree, hf, ha a (List.mem_cons_self ..)])
      (fun x hx => ha x (List.mem_cons_of_mem _ hx))

theorem exprMemberFree_mkAppN_iff {ns : List KKey} (f : KExpr) (args : List KExpr) :
    exprMemberFree ns (Expr.mkAppN f args) = true ↔
      exprMemberFree ns f = true ∧ ∀ a ∈ args, exprMemberFree ns a = true := by
  induction args generalizing f with
  | nil => simp [Expr.mkAppN]
  | cons a rest ih =>
    simp only [Expr.mkAppN, ih (.app f a), exprMemberFree, Bool.and_eq_true, List.mem_cons,
      forall_eq_or_imp]
    tauto

theorem looseBVarsBounded_mkAppN_iff (k : Nat) (f : KExpr) (args : List KExpr) :
    (Expr.mkAppN f args).looseBVarsBounded k = true ↔
      f.looseBVarsBounded k = true ∧ ∀ a ∈ args, a.looseBVarsBounded k = true := by
  induction args generalizing f with
  | nil => simp [Expr.mkAppN]
  | cons a rest ih =>
    simp only [Expr.mkAppN, ih (.app f a), Expr.looseBVarsBounded, Bool.and_eq_true, List.mem_cons,
      forall_eq_or_imp]
    tauto

theorem hasFvar_mkAppN_false (f : KExpr) (args : List KExpr)
    (hf : f.hasFvar = false) (ha : ∀ a ∈ args, a.hasFvar = false) :
    (Expr.mkAppN f args).hasFvar = false := by
  induction args generalizing f with
  | nil => exact hf
  | cons a rest ih =>
    exact ih (.app f a)
      (by simp [Expr.hasFvar, hf, ha a (List.mem_cons_self ..)])
      (fun x hx => ha x (List.mem_cons_of_mem _ hx))

theorem fvarsBelow_of_mkAppN {n : Nat} {f : KExpr} {args : List KExpr}
    (h : (Expr.mkAppN f args).fvarsBelow n) :
    f.fvarsBelow n ∧ ∀ a ∈ args, a.fvarsBelow n := by
  induction args generalizing f with
  | nil => exact ⟨h, fun _ hm => nomatch hm⟩
  | cons a rest ih =>
    obtain ⟨hfa, hrest⟩ := ih h
    exact ⟨hfa.1, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hfa.2
      · exact hrest x hx⟩

theorem looseBVarsBounded_of_mkAppN {k : Nat} {f : KExpr} {args : List KExpr}
    (h : (Expr.mkAppN f args).looseBVarsBounded k = true) :
    f.looseBVarsBounded k = true ∧ ∀ a ∈ args, a.looseBVarsBounded k = true :=
  (looseBVarsBounded_mkAppN_iff k f args).mp h

theorem certBvarsDesc_hasFvar_false : ∀ (top n : Nat),
    ∀ a ∈ certBvarsDesc (md := .anon) top n, a.hasFvar = false
  | _, 0, _, h => nomatch h
  | top, n + 1, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact certBvarsDesc_hasFvar_false (top - 1) n a h

theorem certBvarsDesc_looseBVarsBounded : ∀ (top n b : Nat), n ≤ top → top ≤ b →
    ∀ a ∈ certBvarsDesc (md := .anon) top n, a.looseBVarsBounded b = true
  | _, 0, _, _, _, _, h => nomatch h
  | top, n + 1, b, hn, hle, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; omega
    · exact certBvarsDesc_looseBVarsBounded (top - 1) n b (by omega) (by omega) a h

/-- If every block-mentioning target in `targets` fails `looseBVarsBounded (nP - 1)` (i.e. contains
`.bvar (nP - 1)` or higher), then substituting a member-free base-scoped term `d` preserves this
property at every binder depth `k`. -/
theorem certSubstHoles_not_memberFree_implies_not_lb_pred
    {memberNames : List KKey} {nP hi : Nat} {targets : List KExpr}
    (htargets : ∀ m < hi - nP,
      exprMemberFree memberNames (targets.getD m (.sort .zero)) = false →
      (targets.getD m (.sort .zero)).looseBVarsBounded (nP - 1) = false) :
    ∀ (k : Nat) (d : KExpr),
      d.fvarsBelow hi →
      exprMemberFree memberNames d = true →
      exprMemberFree memberNames (certSubstHoles nP hi targets 0 k d) = false →
      (certSubstHoles nP hi targets 0 k d).looseBVarsBounded ((nP - 1) + k) = false
  | _, .bvar _, _, _, h => by simp [certSubstHoles, exprMemberFree] at h
  | _, .sort _, _, _, h => by simp [certSubstHoles, exprMemberFree] at h
  | _, .lit _, _, _, h => by simp [certSubstHoles, exprMemberFree] at h
  | _, .const _ _, _, hmf, h => by simp [certSubstHoles, hmf] at h
  | k, .fvar idx ty, hfv, _, h => by
    have hlt : idx < hi := hfv
    simp only [certSubstHoles] at h ⊢
    by_cases h1 : idx < nP
    · simp [h1, exprMemberFree] at h
    · simp only [h1, hlt, ↓reduceIte, Nat.add_zero] at h ⊢
      rw [exprMemberFree_liftLooseBVars] at h
      have hlb := htargets (idx - nP) (by omega) h
      rw [liftLooseBVars_looseBVarsBounded_eq k 0 (nP - 1) _ (Nat.zero_le _)]
      exact hlb
  | k, .app f a, hfv, hmf, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [certSubstHoles, exprMemberFree, Bool.and_eq_false_iff] at h
    simp only [certSubstHoles, Expr.looseBVarsBounded, Bool.and_eq_false_iff]
    rcases h with hf | ha
    · exact Or.inl (certSubstHoles_not_memberFree_implies_not_lb_pred htargets k f hfv.1 hmf.1 hf)
    · exact Or.inr (certSubstHoles_not_memberFree_implies_not_lb_pred htargets k a hfv.2 hmf.2 ha)
  | k, .lam t b _, hfv, hmf, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [certSubstHoles, exprMemberFree, Bool.and_eq_false_iff] at h
    simp only [certSubstHoles, Expr.looseBVarsBounded, Bool.and_eq_false_iff]
    rcases h with ht | hb
    · exact Or.inl (certSubstHoles_not_memberFree_implies_not_lb_pred htargets k t hfv.1 hmf.1 ht)
    · have ih := certSubstHoles_not_memberFree_implies_not_lb_pred htargets (k + 1) b hfv.2 hmf.2 hb
      exact Or.inr (by simpa only [Nat.add_assoc] using ih)
  | k, .forallE t b _, hfv, hmf, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [certSubstHoles, exprMemberFree, Bool.and_eq_false_iff] at h
    simp only [certSubstHoles, Expr.looseBVarsBounded, Bool.and_eq_false_iff]
    rcases h with ht | hb
    · exact Or.inl (certSubstHoles_not_memberFree_implies_not_lb_pred htargets k t hfv.1 hmf.1 ht)
    · have ih := certSubstHoles_not_memberFree_implies_not_lb_pred htargets (k + 1) b hfv.2 hmf.2 hb
      exact Or.inr (by simpa only [Nat.add_assoc] using ih)
  | k, .letE t v b _, hfv, hmf, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [certSubstHoles, exprMemberFree, Bool.and_eq_false_iff] at h
    simp only [certSubstHoles, Expr.looseBVarsBounded, Bool.and_eq_false_iff]
    rcases h with (ht | hv) | hb
    · exact Or.inl (Or.inl (certSubstHoles_not_memberFree_implies_not_lb_pred htargets k t hfv.1 hmf.1.1 ht))
    · exact Or.inl (Or.inr (certSubstHoles_not_memberFree_implies_not_lb_pred htargets k v hfv.2.1 hmf.1.2 hv))
    · have ih := certSubstHoles_not_memberFree_implies_not_lb_pred htargets (k + 1) b hfv.2.2 hmf.2 hb
      exact Or.inr (by simpa only [Nat.add_assoc] using ih)
  | k, .proj s _ x, hfv, hmf, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at hmf
    simp only [certSubstHoles, exprMemberFree, hmf.1, Bool.true_and] at h
    exact certSubstHoles_not_memberFree_implies_not_lb_pred htargets k x hfv hmf.2 h

theorem certRootHoleTargets_lb_pred {memberNames : List KKey} {us : List Level} {nP : Nat}
    (hnP : 0 < nP) (m : Nat) (hm : m < memberNames.length) :
    ((certRootHoleTargets memberNames us nP).getD m (.sort .zero)).looseBVarsBounded (nP - 1) = false := by
  have hget : (certRootHoleTargets memberNames us nP).getD m (.sort .zero) =
      Expr.mkAppN (.const (memberNames.getD m default) us) (certBvarsDesc nP nP) := by
    rw [List.getD_eq_getElem?_getD, certRootHoleTargets, List.getElem?_map,
      List.getElem?_range hm]; rfl
  rw [hget]
  cases hn : ((Expr.mkAppN (.const (memberNames.getD m default) us) (certBvarsDesc nP nP)).looseBVarsBounded (nP - 1)) with
  | false => rfl
  | true =>
    have hall := (looseBVarsBounded_mkAppN_iff (nP - 1) _ _).mp hn
    have hmem : (.bvar (nP - 1) : KExpr) ∈ certBvarsDesc nP nP := by
      cases hnp : nP with
      | zero => omega
      | succ n => simp [certBvarsDesc]
    have hbad := hall.2 _ hmem
    simp [Expr.looseBVarsBounded] at hbad

/-- `Expr.instPisAtLift` respects `ExprEqPW` in both the expression and the argument list. -/
theorem exprEqPW_instPisAtLift :
    ∀ {args₁ args₂ : List KExpr} {e₁ e₂ r₁ r₂ : KExpr},
      List.Forall₂ ExprEqPW args₁ args₂ →
      ExprEqPW e₁ e₂ →
      e₁.instPisAtLift args₁ = some r₁ →
      e₂.instPisAtLift args₂ = some r₂ →
      ExprEqPW r₁ r₂
  | [], [], _, _, _, _, .nil, he, h1, h2 => by
    simp only [Expr.instPisAtLift, Option.some.injEq] at h1 h2
    subst h1 h2; exact he
  | a₁ :: as₁, a₂ :: as₂, .forallE d₁ b₁ m₁, .forallE d₂ b₂ m₂, r₁, r₂, .cons ha has, he, h1, h2 => by
    simp only [Expr.instPisAtLift] at h1 h2
    exact exprEqPW_instPisAtLift has (exprEqPW_instantiate1Lift ha 0 he.2.1) h1 h2
  | _ :: _, _ :: _, .forallE _ _ _, .bvar _, _, _, _, he, _, _
  | _ :: _, _ :: _, .forallE _ _ _, .fvar _ _, _, _, _, he, _, _
  | _ :: _, _ :: _, .forallE _ _ _, .sort _, _, _, _, he, _, _
  | _ :: _, _ :: _, .forallE _ _ _, .const _ _, _, _, _, he, _, _
  | _ :: _, _ :: _, .forallE _ _ _, .app _ _, _, _, _, he, _, _
  | _ :: _, _ :: _, .forallE _ _ _, .lam _ _ _, _, _, _, he, _, _
  | _ :: _, _ :: _, .forallE _ _ _, .letE _ _ _ _, _, _, _, he, _, _
  | _ :: _, _ :: _, .forallE _ _ _, .lit _, _, _, _, he, _, _
  | _ :: _, _ :: _, .forallE _ _ _, .proj _ _ _, _, _, _, he, _, _ => False.elim he
  | _ :: _, _ :: _, .bvar _, _, _, _, _, _, h1, _
  | _ :: _, _ :: _, .fvar _ _, _, _, _, _, _, h1, _
  | _ :: _, _ :: _, .sort _, _, _, _, _, _, h1, _
  | _ :: _, _ :: _, .const _ _, _, _, _, _, _, h1, _
  | _ :: _, _ :: _, .app _ _, _, _, _, _, _, h1, _
  | _ :: _, _ :: _, .lam _ _ _, _, _, _, _, _, h1, _
  | _ :: _, _ :: _, .letE _ _ _ _, _, _, _, _, _, h1, _
  | _ :: _, _ :: _, .lit _, _, _, _, _, _, h1, _
  | _ :: _, _ :: _, .proj _ _ _, _, _, _, _, _, h1, _ => nomatch h1

theorem shiftExpr_instPisAtLift (off : Nat) :
    ∀ (args : List KExpr) (e r : KExpr),
      e.instPisAtLift args = some r →
      (shiftExpr off e).instPisAtLift (args.map (shiftExpr off)) = some (shiftExpr off r)
  | [], _, _, h => by simp only [Expr.instPisAtLift, Option.some.injEq] at h; subst h; rfl
  | a :: as, .forallE d b m, r, h => by
    simp only [Expr.instPisAtLift] at h
    simp only [List.map_cons, shiftExpr, Expr.instPisAtLift, shiftExpr_instantiate1Lift]
    exact shiftExpr_instPisAtLift off as (b.instantiate1Lift a 0) r h
  | _ :: _, .bvar _, _, h | _ :: _, .fvar _ _, _, h | _ :: _, .sort _, _, h
  | _ :: _, .const _ _, _, h | _ :: _, .app _ _, _, h | _ :: _, .lam _ _ _, _, h
  | _ :: _, .letE _ _ _ _, _, h | _ :: _, .lit _, _, h | _ :: _, .proj _ _ _, _, h => nomatch h

/-- `Expr.stripPis` respects `ExprEqPW`, preserving binder count, pairwise domain `ExprEqPW`,
`pwBit` equality on `BinderMeta`, and `ExprEqPW` on the body. -/
theorem exprEqPW_stripPis :
    ∀ (n : Nat) {e₁ e₂ : KExpr} {bs₁ : List (KExpr × BinderMeta)} {r₁ : KExpr},
      ExprEqPW e₁ e₂ → e₁.stripPis n = some (bs₁, r₁) →
      ∃ bs₂ r₂, e₂.stripPis n = some (bs₂, r₂) ∧
        bs₁.length = bs₂.length ∧
        (∀ q < bs₁.length,
          ExprEqPW (bs₁.getD q default).1 (bs₂.getD q default).1 ∧
          ∀ φ : LevelParam → Nat,
            Ix.Kernel.Model.pwBit φ (bs₁.getD q default).2.pw =
              Ix.Kernel.Model.pwBit φ (bs₂.getD q default).2.pw) ∧
        ExprEqPW r₁ r₂
  | 0, _, _, bs₁, r₁, he, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], _, rfl, rfl, (fun q hq => by simp at hq), he⟩
  | n + 1, .forallE d₁ b₁ m₁, .forallE d₂ b₂ m₂, bs₁, r₁, he, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs₁', r₁'⟩, h1, hp⟩ := h
    injection hp with hbs hr; subst hbs hr
    obtain ⟨bs₂', r₂', h2, hlen, hdoms, hreq⟩ := exprEqPW_stripPis n he.2.1 h1
    refine ⟨(d₂, m₂) :: bs₂', r₂', by simp [Expr.stripPis, h2], by simp [hlen], fun q hq => ?_, hreq⟩
    cases q with
    | zero => exact ⟨he.1, he.2.2⟩
    | succ q' =>
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ] using
        hdoms q' (Nat.lt_of_succ_lt_succ hq)
  | _ + 1, .forallE _ _ _, .bvar _, _, _, he, _
  | _ + 1, .forallE _ _ _, .fvar _ _, _, _, he, _
  | _ + 1, .forallE _ _ _, .sort _, _, _, he, _
  | _ + 1, .forallE _ _ _, .const _ _, _, _, he, _
  | _ + 1, .forallE _ _ _, .app _ _, _, _, he, _
  | _ + 1, .forallE _ _ _, .lam _ _ _, _, _, he, _
  | _ + 1, .forallE _ _ _, .letE _ _ _ _, _, _, he, _
  | _ + 1, .forallE _ _ _, .lit _, _, _, he, _
  | _ + 1, .forallE _ _ _, .proj _ _ _, _, _, he, _ => False.elim he
  | _ + 1, .bvar _, _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, _, h
  | _ + 1, .sort _, _, _, _, _, h | _ + 1, .const _ _, _, _, _, _, h
  | _ + 1, .app _ _, _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, _, h | _ + 1, .lit _, _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, _, h => nomatch h

theorem stripPis_shiftExpr (off : Nat) :
    ∀ (n : Nat) (e : KExpr) (bs : List (KExpr × BinderMeta)) (r : KExpr),
      e.stripPis n = some (bs, r) →
      (shiftExpr off e).stripPis n =
        some (bs.map (fun p => (shiftExpr off p.1, { p.2 with pw := shiftPW off p.2.pw })),
          shiftExpr off r)
  | 0, _, _, _, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | n + 1, .forallE d b m, bs, r, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', r'⟩, h1, hp⟩ := h
    injection hp with hbs hr; subst hbs hr
    simp [shiftExpr, Expr.stripPis, stripPis_shiftExpr off n b bs' r' h1]
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => nomatch h

theorem stripPis_eq_peelAll_of_not_forallE :
    ∀ (n : Nat) (e : KExpr) (bs : List (KExpr × BinderMeta)) (r : KExpr),
      e.stripPis n = some (bs, r) →
      (∀ d b m, r ≠ .forallE d b m) →
      (peelAll e).1 = bs.map Prod.fst ∧ (peelAll e).2 = r ∧ n = (peelAll e).1.length
  | 0, e, bs, r, h, hnf => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases e with
    | forallE d b m => exact False.elim (hnf d b m rfl)
    | _ => simp [peelAll]
  | n + 1, .forallE d b m, bs, r, h, hnf => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', r'⟩, h1, hp⟩ := h
    injection hp with hbs hr; subst hbs hr
    obtain ⟨h1d, h1r, h1n⟩ := stripPis_eq_peelAll_of_not_forallE n b bs' r' h1 hnf
    simp [peelAll, h1d, h1r, h1n]
  | _ + 1, .bvar _, _, _, h, _ | _ + 1, .fvar _ _, _, _, h, _ | _ + 1, .sort _, _, _, h, _
  | _ + 1, .const _ _, _, _, h, _ | _ + 1, .app _ _, _, _, h, _ | _ + 1, .lam _ _ _, _, _, h, _
  | _ + 1, .letE _ _ _ _, _, _, h, _ | _ + 1, .lit _, _, _, h, _ | _ + 1, .proj _ _ _, _, _, h, _ => nomatch h

theorem exprEqPW_peelAll :
    ∀ {e₁ e₂ : KExpr}, ExprEqPW e₁ e₂ →
      List.Forall₂ ExprEqPW (peelAll e₁).1 (peelAll e₂).1 ∧
      ExprEqPW (peelAll e₁).2 (peelAll e₂).2
  | .forallE d₁ b₁ _, .forallE d₂ b₂ _, he => by
    obtain ⟨hds, hr⟩ := exprEqPW_peelAll he.2.1
    exact ⟨.cons he.1 hds, hr⟩
  | .forallE _ _ _, .bvar _, he | .forallE _ _ _, .fvar _ _, he | .forallE _ _ _, .sort _, he
  | .forallE _ _ _, .const _ _, he | .forallE _ _ _, .app _ _, he | .forallE _ _ _, .lam _ _ _, he
  | .forallE _ _ _, .letE _ _ _ _, he | .forallE _ _ _, .lit _, he | .forallE _ _ _, .proj _ _ _, he
  | .bvar _, .forallE _ _ _, he | .fvar _ _, .forallE _ _ _, he | .sort _, .forallE _ _ _, he
  | .const _ _, .forallE _ _ _, he | .app _ _, .forallE _ _ _, he | .lam _ _ _, .forallE _ _ _, he
  | .letE _ _ _ _, .forallE _ _ _, he | .lit _, .forallE _ _ _, he | .proj _ _ _, .forallE _ _ _, he =>
    False.elim he
  | .bvar _, .bvar _, he | .fvar _ _, .fvar _ _, he | .sort _, .sort _, he
  | .const _ _, .const _ _, he | .app _ _, .app _ _, he | .lam _ _ _, .lam _ _ _, he
  | .letE _ _ _ _, .letE _ _ _ _, he | .lit _, .lit _, he | .proj _ _ _, .proj _ _ _, he =>
    ⟨.nil, he⟩
  | .bvar _, .fvar _ _, he | .bvar _, .sort _, he | .bvar _, .const _ _, he
  | .bvar _, .app _ _, he | .bvar _, .lam _ _ _, he | .bvar _, .letE _ _ _ _, he
  | .bvar _, .lit _, he | .bvar _, .proj _ _ _, he
  | .fvar _ _, .bvar _, he | .fvar _ _, .sort _, he | .fvar _ _, .const _ _, he
  | .fvar _ _, .app _ _, he | .fvar _ _, .lam _ _ _, he | .fvar _ _, .letE _ _ _ _, he
  | .fvar _ _, .lit _, he | .fvar _ _, .proj _ _ _, he
  | .sort _, .bvar _, he | .sort _, .fvar _ _, he | .sort _, .const _ _, he
  | .sort _, .app _ _, he | .sort _, .lam _ _ _, he | .sort _, .letE _ _ _ _, he
  | .sort _, .lit _, he | .sort _, .proj _ _ _, he
  | .const _ _, .bvar _, he | .const _ _, .fvar _ _, he | .const _ _, .sort _, he
  | .const _ _, .app _ _, he | .const _ _, .lam _ _ _, he | .const _ _, .letE _ _ _ _, he
  | .const _ _, .lit _, he | .const _ _, .proj _ _ _, he
  | .app _ _, .bvar _, he | .app _ _, .fvar _ _, he | .app _ _, .sort _, he
  | .app _ _, .const _ _, he | .app _ _, .lam _ _ _, he | .app _ _, .letE _ _ _ _, he
  | .app _ _, .lit _, he | .app _ _, .proj _ _ _, he
  | .lam _ _ _, .bvar _, he | .lam _ _ _, .fvar _ _, he | .lam _ _ _, .sort _, he
  | .lam _ _ _, .const _ _, he | .lam _ _ _, .app _ _, he | .lam _ _ _, .letE _ _ _ _, he
  | .lam _ _ _, .lit _, he | .lam _ _ _, .proj _ _ _, he
  | .letE _ _ _ _, .bvar _, he | .letE _ _ _ _, .fvar _ _, he | .letE _ _ _ _, .sort _, he
  | .letE _ _ _ _, .const _ _, he | .letE _ _ _ _, .app _ _, he | .letE _ _ _ _, .lam _ _ _, he
  | .letE _ _ _ _, .lit _, he | .letE _ _ _ _, .proj _ _ _, he
  | .lit _, .bvar _, he | .lit _, .fvar _ _, he | .lit _, .sort _, he
  | .lit _, .const _ _, he | .lit _, .app _ _, he | .lit _, .lam _ _ _, he
  | .lit _, .letE _ _ _ _, he | .lit _, .proj _ _ _, he
  | .proj _ _ _, .bvar _, he | .proj _ _ _, .fvar _ _, he | .proj _ _ _, .sort _, he
  | .proj _ _ _, .const _ _, he | .proj _ _ _, .app _ _, he | .proj _ _ _, .lam _ _ _, he
  | .proj _ _ _, .letE _ _ _ _, he | .proj _ _ _, .lit _, he => False.elim he

theorem mkAppN_ne_forallE (k : KKey) (us : List Level) (args : List KExpr) :
    ∀ d b m, Expr.mkAppN (.const k us) args ≠ .forallE d b m := by
  intro d b m h
  cases args with
  | nil => cases h
  | cons a rest =>
    have hfn : (Expr.mkAppN (.const k us) (a :: rest)).getAppFn = .const k us := by
      have : ∀ (f : KExpr) (xs : List KExpr), (Expr.mkAppN f xs).getAppFn = f.getAppFn := by
        intro f xs
        induction xs generalizing f with
        | nil => rfl
        | cons x xs ih => rw [Expr.mkAppN, ih]; rfl
      exact this (.const k us) (a :: rest)
    rw [h] at hfn; cases hfn

theorem getAppFn_mkAppN (f : KExpr) (args : List KExpr) :
    (Expr.mkAppN f args).getAppFn = f.getAppFn := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih => rw [Expr.mkAppN, ih]; rfl

theorem getAppArgs_mkAppN (f : KExpr) (args : List KExpr) :
    (Expr.mkAppN f args).getAppArgs = f.getAppArgs ++ args := by
  induction args generalizing f with
  | nil => simp [Expr.mkAppN]
  | cons a rest ih =>
    rw [Expr.mkAppN, ih (.app f a)]
    simp [Expr.getAppArgs, List.append_assoc]

theorem exprMemberFree_peelAll_iff (ns : List KKey) :
    ∀ (e : KExpr), exprMemberFree ns e = true ↔
      (∀ d ∈ (peelAll e).1, exprMemberFree ns d = true) ∧
      exprMemberFree ns (peelAll e).2 = true
  | .forallE d b _ => by
    simp only [peelAll, exprMemberFree, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp,
      exprMemberFree_peelAll_iff ns b]
    tauto
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _ | .letE _ _ _ _
  | .lit _ | .proj _ _ _ => by simp [peelAll]

theorem exprMemberFree_getApp_iff (ns : List KKey) :
    ∀ (e : KExpr), exprMemberFree ns e = true ↔
      exprMemberFree ns e.getAppFn = true ∧ ∀ a ∈ e.getAppArgs, exprMemberFree ns a = true
  | .app f a => by
    simp only [Expr.getAppFn, Expr.getAppArgs, exprMemberFree, Bool.and_eq_true,
      exprMemberFree_getApp_iff ns f, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨⟨hf, hfa⟩, ha⟩
      refine ⟨hf, fun x hx => ?_⟩
      rcases hx with h | rfl
      · exact hfa x h
      · exact ha
    · rintro ⟨hf, hall⟩
      exact ⟨⟨hf, fun x hx => hall x (Or.inl hx)⟩, hall a (Or.inr rfl)⟩
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ _
  | .lit _ | .proj _ _ _ => by simp [Expr.getAppFn, Expr.getAppArgs]

private theorem constsResolve_getAppFn_cl {env : Env .anon} :
    ∀ {e : KExpr}, e.constsResolve env = true → e.getAppFn.constsResolve env = true
  | .app f _, h => by simp only [Expr.constsResolve, Bool.and_eq_true] at h; exact constsResolve_getAppFn_cl (e := f) h.1
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .lam _ _ _, h
  | .forallE _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => h

private theorem constsResolve_peelAll_cl {env : Env .anon} :
    ∀ {e : KExpr}, e.constsResolve env = true → (peelAll e).2.constsResolve env = true
  | .forallE _ b _, h => by simp only [Expr.constsResolve, Bool.and_eq_true] at h; exact constsResolve_peelAll_cl (e := b) h.2
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .app _ _, h
  | .lam _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => h

private theorem keyIn_constsResolve_some {env : Env .anon} {k : KKey} :
    ∀ {e : KExpr}, e.constsResolve env = true → Binding.KeyIn k e → (env.find? k).isSome = true
  | .fvar _ ty, h, .fvarTy hk => keyIn_constsResolve_some (e := ty) h hk
  | .const _ _, h, .const _ => by simpa [Expr.constsResolve] using h
  | .app f _, h, .appFn hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h; exact keyIn_constsResolve_some (e := f) h.1 hk
  | .app _ a, h, .appArg hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h; exact keyIn_constsResolve_some (e := a) h.2 hk
  | .lam t _ _, h, .lamTy hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h; exact keyIn_constsResolve_some (e := t) h.1 hk
  | .lam _ b _, h, .lamBody hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h; exact keyIn_constsResolve_some (e := b) h.2 hk
  | .forallE t _ _, h, .allTy hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h; exact keyIn_constsResolve_some (e := t) h.1 hk
  | .forallE _ b _, h, .allBody hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h; exact keyIn_constsResolve_some (e := b) h.2 hk
  | .letE t _ _ _, h, .letTy hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h; exact keyIn_constsResolve_some (e := t) h.1.1 hk
  | .letE _ v _ _, h, .letVal hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h; exact keyIn_constsResolve_some (e := v) h.1.2 hk
  | .letE _ _ b _, h, .letBody hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h; exact keyIn_constsResolve_some (e := b) h.2 hk
  | .proj _ _ _, h, .proj _ _ => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h; exact h.1
  | .proj _ _ x, h, .projBody hk => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h; exact keyIn_constsResolve_some (e := x) h.2 hk

/-- If `nd` is member-free w.r.t. `memberNames`, then `isRecField V flat i nd = none` (whenever
every non-aux entry of `flat` has key in `memberNames` and every aux entry mentions `memberNames`
in at least one parameter). -/
theorem isRecField_none_of_exprMemberFree
    {env : Env .anon} {V : ReconView} {flat : List FlatEntry} {memberNames : List KKey} {i : Nat} {nd : KExpr}
    (haddr_key : ∀ k a, (env.find? k).isSome = true → V.addr k = some a → k = V.key a)
    (hnonaux : ∀ e ∈ flat, e.aux = false → V.key e.addr ∈ memberNames)
    (haux_mentions : ∀ e ∈ flat, e.aux = true → ∃ s ∈ e.params, exprMemberFree memberNames s = false)
    (hnd_cr : nd.constsResolve env = true)
    (hmf : exprMemberFree memberNames nd = true) :
    isRecField V flat i nd = none := by
  cases hir : isRecField V flat i nd with
  | none => rfl
  | some t =>
    exfalso
    unfold isRecField at hir
    cases hfn : (peelAll nd).2.getAppFn with
    | const k us =>
      rw [hfn] at hir; dsimp only at hir
      cases ha : V.addr k with
      | none => rw [ha] at hir; cases hir
      | some a =>
        rw [ha] at hir
        have hfind := List.findIdx?_eq_some_iff_getElem.mp hir
        have ht_lt : t < flat.length := hfind.1
        set et := flat[t]'ht_lt
        have hpred := hfind.2.1
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hpred
        have hleaf_mf := (exprMemberFree_peelAll_iff memberNames nd).mp hmf |>.2
        obtain ⟨hfn_mf, hargs_mf⟩ := (exprMemberFree_getApp_iff memberNames (peelAll nd).2).mp hleaf_mf
        rw [hfn] at hfn_mf
        cases haux : et.aux with
        | false =>
          have hk_st : (env.find? k).isSome = true := by
            have h := constsResolve_getAppFn_cl (constsResolve_peelAll_cl hnd_cr)
            rw [hfn] at h; simpa [Expr.constsResolve] using h
          have hmem : V.key et.addr ∈ memberNames := hnonaux et (List.getElem_mem ht_lt) haux
          rw [hpred.1, ← haddr_key k a hk_st ha] at hmem
          simp only [exprMemberFree, Bool.not_eq_true'] at hfn_mf
          have hbad := List.contains_iff_mem.mpr hmem
          rw [hfn_mf] at hbad; cases hbad
        | true =>
          rw [haux] at hpred
          rcases hpred.2 with hbad | hsp
          · cases hbad
          · obtain ⟨s, hs_mem, hs_mf⟩ := haux_mentions et (List.getElem_mem ht_lt) haux
            obtain ⟨p, hp_lt, hs_eq⟩ := List.mem_iff_getElem.mp hs_mem
            have harg_p := specPrefix_getElem? et.params (peelAll nd).2.getAppArgs i p s hsp.1
              (by rw [List.getElem?_eq_getElem hp_lt, hs_eq])
            have harg_mf := hargs_mf (s.liftLooseBVars i 0) (List.mem_of_getElem? harg_p)
            rw [exprMemberFree_liftLooseBVars, hs_mf] at harg_mf
            cases harg_mf
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rw [hfn] at hir; cases hir

/-- `RKeysAt` is preserved by `liftLooseBVars`. -/
theorem rKeysAt_liftLooseBVars (V : ReconView) (S : _root_.Address → Prop) (s : Nat) :
    ∀ (c : Nat) (e : KExpr), RKeysAt V S e → RKeysAt V S (e.liftLooseBVars s c)
  | _, .bvar _, _ => by simp only [Expr.liftLooseBVars]; split <;> exact fun _ hk => nomatch hk
  | _, .fvar _ _, h | _, .sort _, h | _, .const _ _, h | _, .lit _, h => h
  | c, .app f a, h => fun k hk => by
    cases hk with
    | appFn hf => exact rKeysAt_liftLooseBVars V S s c f (fun k' h' => h k' (.appFn h')) k hf
    | appArg ha => exact rKeysAt_liftLooseBVars V S s c a (fun k' h' => h k' (.appArg h')) k ha
  | c, .lam t b _, h => fun k hk => by
    cases hk with
    | lamTy ht => exact rKeysAt_liftLooseBVars V S s c t (fun k' h' => h k' (.lamTy h')) k ht
    | lamBody hb => exact rKeysAt_liftLooseBVars V S s (c + 1) b (fun k' h' => h k' (.lamBody h')) k hb
  | c, .forallE t b _, h => fun k hk => by
    cases hk with
    | allTy ht => exact rKeysAt_liftLooseBVars V S s c t (fun k' h' => h k' (.allTy h')) k ht
    | allBody hb => exact rKeysAt_liftLooseBVars V S s (c + 1) b (fun k' h' => h k' (.allBody h')) k hb
  | c, .letE t v b _, h => fun k hk => by
    cases hk with
    | letTy ht => exact rKeysAt_liftLooseBVars V S s c t (fun k' h' => h k' (.letTy h')) k ht
    | letVal hv => exact rKeysAt_liftLooseBVars V S s c v (fun k' h' => h k' (.letVal h')) k hv
    | letBody hb => exact rKeysAt_liftLooseBVars V S s (c + 1) b (fun k' h' => h k' (.letBody h')) k hb
  | c, .proj _ _ x, h => fun k hk => by
    cases hk with
    | proj => exact h _ (.proj _ _)
    | projBody hx => exact rKeysAt_liftLooseBVars V S s c x (fun k' h' => h k' (.projBody h')) k hx

/-- `RKeysAt` is preserved by `instantiate1Lift`. -/
theorem rKeysAt_instantiate1Lift (V : ReconView) (S : _root_.Address → Prop) {v : KExpr}
    (hv : RKeysAt V S v) :
    ∀ (c : Nat) (e : KExpr), RKeysAt V S e → RKeysAt V S (e.instantiate1Lift v c)
  | c, .bvar i, _ => by
    simp only [Expr.instantiate1Lift]
    split
    · exact rKeysAt_liftLooseBVars V S c 0 v hv
    · split <;> exact fun _ hk => nomatch hk
  | _, .fvar _ _, h | _, .sort _, h | _, .const _ _, h | _, .lit _, h => h
  | c, .app f a, h => fun k hk => by
    cases hk with
    | appFn hf => exact rKeysAt_instantiate1Lift V S hv c f (fun k' h' => h k' (.appFn h')) k hf
    | appArg ha => exact rKeysAt_instantiate1Lift V S hv c a (fun k' h' => h k' (.appArg h')) k ha
  | c, .lam t b _, h => fun k hk => by
    cases hk with
    | lamTy ht => exact rKeysAt_instantiate1Lift V S hv c t (fun k' h' => h k' (.lamTy h')) k ht
    | lamBody hb => exact rKeysAt_instantiate1Lift V S hv (c + 1) b (fun k' h' => h k' (.lamBody h')) k hb
  | c, .forallE t b _, h => fun k hk => by
    cases hk with
    | allTy ht => exact rKeysAt_instantiate1Lift V S hv c t (fun k' h' => h k' (.allTy h')) k ht
    | allBody hb => exact rKeysAt_instantiate1Lift V S hv (c + 1) b (fun k' h' => h k' (.allBody h')) k hb
  | c, .letE t val b _, h => fun k hk => by
    cases hk with
    | letTy ht => exact rKeysAt_instantiate1Lift V S hv c t (fun k' h' => h k' (.letTy h')) k ht
    | letVal hval => exact rKeysAt_instantiate1Lift V S hv c val (fun k' h' => h k' (.letVal h')) k hval
    | letBody hb => exact rKeysAt_instantiate1Lift V S hv (c + 1) b (fun k' h' => h k' (.letBody h')) k hb
  | c, .proj _ _ x, h => fun k hk => by
    cases hk with
    | proj => exact h _ (.proj _ _)
    | projBody hx => exact rKeysAt_instantiate1Lift V S hv c x (fun k' h' => h k' (.projBody h')) k hx

/-- `RKeysAt` is preserved by `instPisAtLift`. -/
theorem rKeysAt_instPisAtLift (V : ReconView) (S : _root_.Address → Prop) :
    ∀ (args : List KExpr) (e r : KExpr),
      (∀ a ∈ args, RKeysAt V S a) →
      RKeysAt V S e →
      e.instPisAtLift args = some r →
      RKeysAt V S r
  | [], _, _, _, he, h => by simp only [Expr.instPisAtLift, Option.some.injEq] at h; subst h; exact he
  | a :: as, .forallE d b m, r, hargs, he, h => by
    simp only [Expr.instPisAtLift] at h
    exact rKeysAt_instPisAtLift V S as (b.instantiate1Lift a 0) r
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))
      (rKeysAt_instantiate1Lift V S (hargs a (List.mem_cons_self ..)) 0 b (fun k hk => he k (.allBody hk)))
      h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h | _ :: _, .proj _ _ _, _, _, _, h => nomatch h

/-- `RKeysAt` descends into every domain of `peelAll`. -/
theorem rKeysAt_peelAll (V : ReconView) (S : _root_.Address → Prop) :
    ∀ (e : KExpr), RKeysAt V S e →
      (∀ d ∈ (peelAll e).1, RKeysAt V S d) ∧ RKeysAt V S (peelAll e).2
  | .forallE d b _, h => by
    obtain ⟨hds, hr⟩ := rKeysAt_peelAll V S b (fun k hk => h k (.allBody hk))
    refine ⟨fun x hx => ?_, hr⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact fun k hk => h k (.allTy hk)
    · exact hds x hx
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .app _ _, h | .lam _ _ _, h
  | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => ⟨(fun _ hm => nomatch hm), h⟩

/-- If every key of an fvar-free `e` is either in `memberNames` or mapped by `V.addr` into `S`,
and `e` is member-free w.r.t. `memberNames`, then `RKeysAt V S e` holds directly. -/
theorem rKeysAt_of_nonmember_in_S {V : ReconView} {S : _root_.Address → Prop}
    {memberNames : List KKey} {e : KExpr}
    (he_fv : e.hasFvar = false)
    (hkeys : ∀ k, Binding.KeyIn k e → k ∉ memberNames → ∀ a, V.addr k = some a → S a)
    (hmf : exprMemberFree memberNames e = true) :
    RKeysAt V S e := by
  intro k hk a ha
  have hgo : ∀ (x : KExpr), x.hasFvar = false → Binding.KeyIn k x →
      exprMemberFree memberNames x = true → k ∉ memberNames := by
    intro x
    induction x with
    | const k' _ =>
      intro _ hk' hmf'
      cases hk'
      simp only [exprMemberFree, Bool.not_eq_true'] at hmf'
      intro hmem; have hbad := List.contains_iff_mem.mpr hmem; rw [hmf'] at hbad; cases hbad
    | app f a ihf iha =>
      intro hfv hk' hmf'
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
      simp only [exprMemberFree, Bool.and_eq_true] at hmf'
      cases hk' with
      | appFn hf => exact ihf hfv.1 hf hmf'.1
      | appArg ha => exact iha hfv.2 ha hmf'.2
    | lam t b _ iht ihb =>
      intro hfv hk' hmf'
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
      simp only [exprMemberFree, Bool.and_eq_true] at hmf'
      cases hk' with
      | lamTy ht => exact iht hfv.1 ht hmf'.1
      | lamBody hb => exact ihb hfv.2 hb hmf'.2
    | forallE t b _ iht ihb =>
      intro hfv hk' hmf'
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
      simp only [exprMemberFree, Bool.and_eq_true] at hmf'
      cases hk' with
      | allTy ht => exact iht hfv.1 ht hmf'.1
      | allBody hb => exact ihb hfv.2 hb hmf'.2
    | letE t v b _ iht ihv ihb =>
      intro hfv hk' hmf'
      simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
      simp only [exprMemberFree, Bool.and_eq_true] at hmf'
      cases hk' with
      | letTy ht => exact iht hfv.1.1 ht hmf'.1.1
      | letVal hv => exact ihv hfv.1.2 hv hmf'.1.2
      | letBody hb => exact ihb hfv.2 hb hmf'.2
    | proj s _ x ihx =>
      intro hfv hk' hmf'
      simp only [exprMemberFree, Bool.and_eq_true] at hmf'
      cases hk' with
      | proj =>
        simp only [Bool.not_eq_true'] at hmf'
        intro hmem; have hbad := List.contains_iff_mem.mpr hmem; rw [hmf'.1] at hbad; cases hbad
      | projBody hx => exact ihx hfv hx hmf'.2
    | fvar _ _ => intro hfv; simp [Expr.hasFvar] at hfv
    | bvar _ | sort _ | lit _ => intro _ hk'; cases hk'
  exact hkeys k hk (hgo e he_fv hk hmf) a ha

/-- Standalone `RecFieldK53J` builder: whenever `ExprEqPW nfBack wRef` holds and `wRef` strips `tele`
Pis to a head application matching `ct` modulo `ExprEqPW`, `RecFieldK53J` follows immediately via
the `ExprEqPW` arm of `RecClassMatchJ`. -/
theorem recFieldK53J_of_exprEqPW
    {J : JudgementsW .anon} {env : Env .anon} {spec : UniformBlockSpec .anon}
    {memberSynTys params : List KExpr} {ct : TargetMajor .anon} {tele : Nat}
    {wRef nfBack : KExpr} {teleRef : List (KExpr × BinderMeta)} {leafRef : KExpr}
    {usRef : List Level}
    (hback_eq : ExprEqPW nfBack wRef)
    (hmf_false : exprMemberFree spec.memberNames wRef = false)
    (hstrip_ref : wRef.stripPis tele = some (teleRef, leafRef))
    (hfn_ref : leafRef.getAppFn = .const ct.ind usRef)
    (hus_len : usRef.length = ct.lvls.length)
    (hus_ev : ∀ φ : LevelParam → Nat, usRef.map (Level.eval φ) = ct.lvls.map (Level.eval φ))
    (halen_ref : leafRef.getAppArgs.length = ct.nPc + ct.nIdx)
    (hds_len : ct.ds.length = ct.nPc)
    (hds_eq : ∀ p < ct.nPc, ExprEqPW (ct.ds.getD p default) (leafRef.getAppArgs.getD p default)) :
    RecFieldK53J J env spec memberSynTys params ct tele wRef nfBack := by
  have hmf_nf : exprMemberFree spec.memberNames nfBack = false := by
    rw [exprEqPW_exprMemberFree spec.memberNames hback_eq]; exact hmf_false
  obtain ⟨teleW, leafW, hstrip_w, hlen_w, hdoms_w, hleaf_eq⟩ :=
    exprEqPW_stripPis tele hback_eq.symm hstrip_ref
  have hfn_eq := exprEqPW_getAppFn hleaf_eq
  rw [hfn_ref] at hfn_eq
  cases hfn_w : leafW.getAppFn with
  | const I' usW =>
    rw [hfn_w] at hfn_eq
    obtain ⟨hI_eq, husW_len, husW_ev⟩ := hfn_eq
    subst hI_eq
    have hargs_eq := exprEqPW_getAppArgs hleaf_eq
    have halen_w : leafW.getAppArgs.length = ct.nPc + ct.nIdx := by
      rw [← hargs_eq.length_eq, halen_ref]
    refine ⟨hmf_nf, teleRef, leafRef, teleW, leafW, ct.ind, usW,
      hstrip_ref, hstrip_w, hlen_w.symm, fun q hq => ?_,
      hfn_w, rfl, halen_w, halen_ref, fun q hq => ?_, ?_⟩
    · obtain ⟨hd, hpw⟩ := hdoms_w q hq
      exact ⟨hd.symm, fun φ => (hpw φ).symm⟩
    · have hidx : ct.nPc + q < leafRef.getAppArgs.length := by omega
      have hidxW : ct.nPc + q < leafW.getAppArgs.length := by omega
      have hget := (list_forall₂_iff_getElem.mp hargs_eq).2 (ct.nPc + q) hidx hidxW
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hidxW, List.getElem?_eq_getElem hidx,
        Option.getD_some, Option.getD_some]
      exact hget.symm
    · refine ⟨hus_len.symm.trans husW_len, fun φ => (hus_ev φ).symm.trans (husW_ev φ),
        by simp [hds_len, halen_w], fun p hp => ?_⟩
      have hp_pc : p < ct.nPc := hds_len ▸ hp
      have hp_ref : p < leafRef.getAppArgs.length := by omega
      have hp_w : p < leafW.getAppArgs.length := by omega
      refine ⟨ct.ds[p]'hp, leafW.getAppArgs[p]'hp_w,
        List.getElem?_eq_getElem hp,
        by rw [List.getElem?_take_of_lt hp_pc, List.getElem?_eq_getElem hp_w],
        Or.inl ?_⟩
      have h1 := hds_eq p hp_pc
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hp_ref,
        Option.getD_some, Option.getD_some] at h1
      have h2 := (list_forall₂_iff_getElem.mp hargs_eq).2 p hp_ref hp_w
      exact exprEqPW_trans h1 h2
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rw [hfn_w] at hfn_eq; exact False.elim hfn_eq

/-! ### Section 4C.2: `uNestCrest` scoping, `CertRecLiftCtx`, `CertFrameAligned`, and `certTelePost_extract_fields` -/

private theorem looseBVarsBounded_instantiate1_of_zero {a : KExpr} (ha : a.looseBVarsBounded 0 = true) :
    ∀ (k : Nat) (e : KExpr), e.looseBVarsBounded (k + 1) = true →
      (e.instantiate1 a k).looseBVarsBounded k = true
  | k, .bvar j, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.instantiate1]
    by_cases h1 : j = k
    · simp only [h1, ↓reduceIte]; exact Expr.looseBVarsBounded_mono (Nat.zero_le k) ha
    · have h2 : ¬ (j > k) := by omega
      simp only [h1, h2, ↓reduceIte, Expr.looseBVarsBounded, decide_eq_true_eq]; omega
  | _, .fvar _ _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | k, .app f x, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiate1_of_zero ha k f h.1,
      looseBVarsBounded_instantiate1_of_zero ha k x h.2]
  | k, .lam t b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiate1_of_zero ha k t h.1,
      looseBVarsBounded_instantiate1_of_zero ha (k + 1) b h.2]
  | k, .forallE t b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiate1_of_zero ha k t h.1,
      looseBVarsBounded_instantiate1_of_zero ha (k + 1) b h.2]
  | k, .letE t v b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiate1_of_zero ha k t h.1.1,
      looseBVarsBounded_instantiate1_of_zero ha k v h.1.2,
      looseBVarsBounded_instantiate1_of_zero ha (k + 1) b h.2]
  | k, .proj _ _ x, h => looseBVarsBounded_instantiate1_of_zero ha k x h

private theorem uInstPisWith_scoping {d : Nat} :
    ∀ (args : List KExpr) (e r : KExpr),
      (∀ a ∈ args, a.looseBVarsBounded 0 = true ∧ a.fvarsBelow d) →
      e.looseBVarsBounded 0 = true → e.fvarsBelow d →
      uInstPisWith args e = some r →
      r.looseBVarsBounded 0 = true ∧ r.fvarsBelow d
  | [], _, _, _, hlb, hfv, h => by
    simp only [uInstPisWith, Option.some.injEq] at h; subst h; exact ⟨hlb, hfv⟩
  | a :: as, .forallE _ b _, r, hargs, hlb, hfv, h => by
    simp only [uInstPisWith] at h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have ha := hargs a (List.mem_cons_self ..)
    exact uInstPisWith_scoping as (b.instantiate1 a) r
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))
      (looseBVarsBounded_instantiate1_of_zero ha.1 0 b hlb.2)
      (Expr.fvarsBelow_instantiate1_gen ha.2 0 hfv.2)
      h
  | _ :: _, .bvar _, _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, _, h | _ :: _, .sort _, _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, _, h | _ :: _, .app _ _, _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, _, h | _ :: _, .lit _, _, _, _, _, h | _ :: _, .proj _ _ _, _, _, _, _, h =>
    nomatch h

private theorem uReplaceApps_scoping {names : List KKey} {us : List Level} {nPh : Nat} :
    ∀ (k : Nat) (e : KExpr),
      e.looseBVarsBounded k = true → e.fvarsBelow (nPh + names.length) →
      (Ix.Kernel.Model.Uniform.uReplaceApps
        (Ix.Kernel.Model.Uniform.uNestCanonSub names us nPh) 0 nPh e).looseBVarsBounded k = true ∧
      (Ix.Kernel.Model.Uniform.uReplaceApps
        (Ix.Kernel.Model.Uniform.uNestCanonSub names us nPh) 0 nPh e).fvarsBelow (nPh + names.length)
  | _, .bvar _, hlb, hfv | _, .fvar _ _, hlb, hfv | _, .sort _, hlb, hfv | _, .lit _, hlb, hfv =>
    ⟨hlb, hfv⟩
  | k, .const c ls, hlb, hfv => by
    simp only [Ix.Kernel.Model.Uniform.uReplaceApps]
    cases hu : Ix.Kernel.Model.Uniform.uAppHole?
        (Ix.Kernel.Model.Uniform.uNestCanonSub names us nPh) 0 nPh (.const c ls) with
    | none => exact ⟨hlb, hfv⟩
    | some h =>
      unfold Ix.Kernel.Model.Uniform.uAppHole? at hu
      cases hp : Ix.Kernel.Model.Uniform.uPhApp? 0 (.const c ls) nPh with
      | none => rw [hp] at hu; cases hu
      | some p =>
        rw [hp] at hu; simp only [Option.bind_some, Ix.Kernel.Model.Uniform.uNestCanonSub] at hu
        split at hu
        · cases hfi : names.findIdx? (· == p.1) with
          | none => rw [hfi] at hu; cases hu
          | some m =>
            rw [hfi] at hu; injection hu with hh; subst hh
            have hm_lt := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfi).1
            exact ⟨rfl, by show nPh + m < nPh + names.length; omega⟩
        · cases hu
  | k, .app a x, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Ix.Kernel.Model.Uniform.uReplaceApps]
    cases hu : Ix.Kernel.Model.Uniform.uAppHole?
        (Ix.Kernel.Model.Uniform.uNestCanonSub names us nPh) 0 nPh (.app a x) with
    | none =>
      have iha := uReplaceApps_scoping (us := us) k a hlb.1 hfv.1
      have ihx := uReplaceApps_scoping (us := us) k x hlb.2 hfv.2
      exact ⟨by simp [Expr.looseBVarsBounded, iha.1, ihx.1], ⟨iha.2, ihx.2⟩⟩
    | some h =>
      unfold Ix.Kernel.Model.Uniform.uAppHole? at hu
      cases hp : Ix.Kernel.Model.Uniform.uPhApp? 0 (.app a x) nPh with
      | none => rw [hp] at hu; cases hu
      | some p =>
        rw [hp] at hu; simp only [Option.bind_some, Ix.Kernel.Model.Uniform.uNestCanonSub] at hu
        split at hu
        · cases hfi : names.findIdx? (· == p.1) with
          | none => rw [hfi] at hu; cases hu
          | some m =>
            rw [hfi] at hu; injection hu with hh; subst hh
            have hm_lt := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfi).1
            exact ⟨rfl, by show nPh + m < nPh + names.length; omega⟩
        · cases hu
  | k, .lam t b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have iht := uReplaceApps_scoping (us := us) k t hlb.1 hfv.1
    have ihb := uReplaceApps_scoping (us := us) (k + 1) b hlb.2 hfv.2
    exact ⟨by simp [Ix.Kernel.Model.Uniform.uReplaceApps, Expr.looseBVarsBounded, iht.1, ihb.1],
      ⟨iht.2, ihb.2⟩⟩
  | k, .forallE t b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have iht := uReplaceApps_scoping (us := us) k t hlb.1 hfv.1
    have ihb := uReplaceApps_scoping (us := us) (k + 1) b hlb.2 hfv.2
    exact ⟨by simp [Ix.Kernel.Model.Uniform.uReplaceApps, Expr.looseBVarsBounded, iht.1, ihb.1],
      ⟨iht.2, ihb.2⟩⟩
  | k, .letE t v b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have iht := uReplaceApps_scoping (us := us) k t hlb.1.1 hfv.1
    have ihv := uReplaceApps_scoping (us := us) k v hlb.1.2 hfv.2.1
    have ihb := uReplaceApps_scoping (us := us) (k + 1) b hlb.2 hfv.2.2
    exact ⟨by simp [Ix.Kernel.Model.Uniform.uReplaceApps, Expr.looseBVarsBounded, iht.1, ihv.1, ihb.1],
      ⟨iht.2, ihv.2, ihb.2⟩⟩
  | k, .proj _ _ x, hlb, hfv => uReplaceApps_scoping (us := us) k x hlb hfv

private theorem uReplaceFVars_uNestKeyMap_scoping {ds holes : List KExpr} {hi : Nat}
    (hds : ∀ d ∈ ds, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow hi)
    (hholes : ∀ h ∈ holes, h.looseBVarsBounded 0 = true ∧ h.fvarsBelow hi)
    (hlen : holes.length ≤ hi) :
    ∀ (k : Nat) (e : KExpr),
      e.looseBVarsBounded k = true → e.fvarsBelow (ds.length + holes.length) →
      (uReplaceFVars (Ix.Kernel.Model.Uniform.uNestKeyMap ds holes) e).looseBVarsBounded k = true ∧
      (uReplaceFVars (Ix.Kernel.Model.Uniform.uNestKeyMap ds holes) e).fvarsBelow hi
  | _, .bvar _, hlb, _ | _, .sort _, hlb, _ | _, .const _ _, hlb, _ | _, .lit _, hlb, _ =>
    ⟨hlb, trivial⟩
  | k, .fvar idx ty, _, hfv => by
    have hlt : idx < ds.length + holes.length := hfv
    simp only [uReplaceFVars, Ix.Kernel.Model.Uniform.uNestKeyMap]
    by_cases h1 : idx < ds.length
    · have hget := List.getElem?_eq_getElem h1
      simp only [h1, ↓reduceIte, hget, Option.getD_some]
      have hd := hds (ds[idx]'h1) (List.getElem_mem h1)
      exact ⟨Expr.looseBVarsBounded_mono (Nat.zero_le k) hd.1, hd.2⟩
    · have h2 : idx - ds.length < holes.length := by omega
      have hget := List.getElem?_eq_getElem h2
      simp only [h1, ↓reduceIte, hget, Option.getD_some]
      have hh := hholes (holes[idx - ds.length]'h2) (List.getElem_mem h2)
      exact ⟨Expr.looseBVarsBounded_mono (Nat.zero_le k) hh.1, hh.2⟩
  | k, .app f a, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have ihf := uReplaceFVars_uNestKeyMap_scoping hds hholes hlen k f hlb.1 hfv.1
    have iha := uReplaceFVars_uNestKeyMap_scoping hds hholes hlen k a hlb.2 hfv.2
    exact ⟨by simp [uReplaceFVars, Expr.looseBVarsBounded, ihf.1, iha.1], ⟨ihf.2, iha.2⟩⟩
  | k, .lam t b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have iht := uReplaceFVars_uNestKeyMap_scoping hds hholes hlen k t hlb.1 hfv.1
    have ihb := uReplaceFVars_uNestKeyMap_scoping hds hholes hlen (k + 1) b hlb.2 hfv.2
    exact ⟨by simp [uReplaceFVars, Expr.looseBVarsBounded, iht.1, ihb.1], ⟨iht.2, ihb.2⟩⟩
  | k, .forallE t b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have iht := uReplaceFVars_uNestKeyMap_scoping hds hholes hlen k t hlb.1 hfv.1
    have ihb := uReplaceFVars_uNestKeyMap_scoping hds hholes hlen (k + 1) b hlb.2 hfv.2
    exact ⟨by simp [uReplaceFVars, Expr.looseBVarsBounded, iht.1, ihb.1], ⟨iht.2, ihb.2⟩⟩
  | k, .letE t v b _, hlb, hfv => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have iht := uReplaceFVars_uNestKeyMap_scoping hds hholes hlen k t hlb.1.1 hfv.1
    have ihv := uReplaceFVars_uNestKeyMap_scoping hds hholes hlen k v hlb.1.2 hfv.2.1
    have ihb := uReplaceFVars_uNestKeyMap_scoping hds hholes hlen (k + 1) b hlb.2 hfv.2.2
    exact ⟨by simp [uReplaceFVars, Expr.looseBVarsBounded, iht.1, ihv.1, ihb.1], ⟨iht.2, ihv.2, ihb.2⟩⟩
  | k, .proj _ _ x, hlb, hfv => uReplaceFVars_uNestKeyMap_scoping hds hholes hlen k x hlb hfv

/-- `uNestCrest` produces a closed term scoped strictly below `hi`. -/
theorem uNestCrest_scoping {names : List KKey} {us : List Level} {ds holes : List KExpr}
    {cty instCur : KExpr} {hi : Nat}
    (hholes_len : holes.length = names.length)
    (hnames_le : names.length ≤ hi)
    (hds : ∀ d ∈ ds, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow hi)
    (hholes : ∀ h ∈ holes, h.looseBVarsBounded 0 = true ∧ h.fvarsBelow hi)
    (hcty_fv : cty.hasFvar = false)
    (hcty_lb : cty.looseBVarsBounded 0 = true)
    (hcrest : uNestCrest names us ds holes cty = some instCur) :
    instCur.looseBVarsBounded 0 = true ∧ instCur.fvarsBelow hi := by
  unfold uNestCrest Ix.Kernel.Model.Uniform.uNestCanonCrest at hcrest
  cases hi1 : uInstPisWith (Ix.Kernel.Model.Uniform.uNestPhs ds.length) cty with
  | none => rw [hi1] at hcrest; cases hcrest
  | some e1 =>
    rw [hi1] at hcrest
    simp only [Option.map_some, Option.some.injEq] at hcrest
    subst hcrest
    have hphs : ∀ a ∈ Ix.Kernel.Model.Uniform.uNestPhs (md := .anon) ds.length,
        a.looseBVarsBounded 0 = true ∧ a.fvarsBelow ds.length := by
      intro a ha
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      exact ⟨rfl, List.mem_range.mp hr⟩
    have he1 := uInstPisWith_scoping _ cty e1 hphs hcty_lb
      (fvarsBelow_of_hasFvar_false cty hcty_fv) hi1
    have he2 := uReplaceApps_scoping (names := names) (us := us) (nPh := ds.length) 0 e1 he1.1
      (Expr.fvarsBelow_mono (Nat.le_add_right _ _) he1.2)
    exact uReplaceFVars_uNestKeyMap_scoping hds hholes (hholes_len ▸ hnames_le) 0 _ he2.1
      (hholes_len.symm ▸ he2.2)

/-- Unconditional `invPosLevel (recLevelParams bnl off)` evaluation transfer from shifted
`Level.eval` equality (zero `allParamsDefined` needed on `us`). -/
theorem eval_invPosLevel_eq_of_shiftLevel_eval {bnl off : Nat} (hoff : off ≤ 1)
    {us₁ us₂ : List Level}
    (h1_lpd : ∀ l ∈ us₁, l.allParamsDefined (List.range bnl) = true)
    (heval : ∀ φ : LevelParam → Nat,
      (us₁.map (shiftLevel off)).map (Level.eval φ) = us₂.map (Level.eval φ)) :
    ∀ φ : LevelParam → Nat,
      (us₂.map (invPosLevel (recLevelParams bnl off))).map (Level.eval φ) =
        us₁.map (Level.eval φ) := by
  intro φ
  let lpsR := recLevelParams bnl off
  let ψ : LevelParam → Nat := fun j =>
    if j < lpsR.length then φ (lpsR.getD j 0) else φ j
  have hev_inv : ∀ l : Level, Level.eval φ (invPosLevel lpsR l) = Level.eval ψ l := by
    intro l
    induction l with
    | zero => rfl
    | succ l ih => exact congrArg Nat.succ ih
    | max a b iha ihb => exact congrArg₂ Nat.max iha ihb
    | imax a b iha ihb =>
      change (if Level.eval φ (invPosLevel lpsR b) = 0 then 0
        else Nat.max (Level.eval φ (invPosLevel lpsR a)) (Level.eval φ (invPosLevel lpsR b))) =
        if Level.eval ψ b = 0 then 0 else Nat.max (Level.eval ψ a) (Level.eval ψ b)
      rw [iha, ihb]
    | param k =>
      have hgo : ∀ (i : Nat) (ks : List LevelParam) (vs : List Level),
          ks.length = vs.length →
          (∀ r < ks.length, ks[r]? = some (i + r)) →
          Level.eval φ (Level.subst.go ks vs k) =
            if i ≤ k ∧ k < i + ks.length then Level.eval φ (vs.getD (k - i) .zero) else φ k := by
        intro i ks
        induction ks generalizing i with
        | nil =>
          intro vs hlen _
          cases vs with
          | nil => simp [Level.subst.go, Level.eval]
          | cons _ _ => cases hlen
        | cons k0 kr ih =>
          intro vs hlen hks
          cases vs with
          | nil => cases hlen
          | cons v0 vr =>
            have hk0 : k0 = i := by
              have h0 := hks 0 (by simp)
              simp at h0; exact h0
            subst k0
            simp only [Level.subst.go]
            by_cases heq : k = i
            · subst k
              simp only [↓reduceIte, Nat.le_refl, true_and,
                show i < i + (i :: kr).length by simp, Nat.sub_self, List.getD_cons_zero]
            · simp only [show ¬ (i = k) from Ne.symm heq, ↓reduceIte]
              have ih' := ih (i + 1) vr (by simp at hlen; exact hlen) fun r hr => by
                have h1 := hks (r + 1) (by simp; omega)
                simp only [List.getElem?_cons_succ] at h1
                rw [h1]; congr 1; omega
              rw [ih']
              have hlen_c : (i :: kr).length = kr.length + 1 := rfl
              by_cases hlt : i + 1 ≤ k ∧ k < i + 1 + kr.length
              · have hc : i ≤ k ∧ k < i + (i :: kr).length := by
                  rw [hlen_c, ← Nat.add_assoc, Nat.add_right_comm]
                  exact ⟨Nat.le_of_succ_le hlt.1, hlt.2⟩
                simp only [hlt, hc, ↓reduceIte]
                obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hlt.1
                have hsub : k - i = (k - (i + 1)) + 1 := by
                  rw [hm, Nat.add_assoc, Nat.add_sub_cancel_left, ← Nat.add_assoc,
                    Nat.add_sub_cancel_left, Nat.add_comm]
                rw [hsub]; rfl
              · have hc : ¬ (i ≤ k ∧ k < i + (i :: kr).length) := by
                  intro ⟨h1, h2⟩
                  rw [hlen_c, ← Nat.add_assoc, Nat.add_right_comm] at h2
                  exact hlt ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h1 (Ne.symm heq)), h2⟩
                simp only [hlt, hc, ↓reduceIte]
      have hsub := hgo 0 (List.range lpsR.length) (lpsR.map .param) (by simp) fun r hr => by
        simp only [List.length_range] at hr
        rw [List.getElem?_range hr]; simp
      simp only [invPosLevel, Level.subst, hsub, Nat.zero_le, Nat.zero_add, true_and,
        List.length_range, Nat.sub_zero]
      by_cases hk : k < lpsR.length
      · simp only [hk, ↓reduceIte, ψ, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, Level.eval]
      · simp only [hk, ↓reduceIte, ψ, Level.eval]
  have hrhs : (us₂.map (invPosLevel lpsR)).map (Level.eval φ) = us₂.map (Level.eval ψ) := by
    rw [List.map_map]
    exact List.map_congr_left fun l _ => hev_inv l
  rw [hrhs, ← heval ψ, List.map_map]
  apply List.map_congr_left
  intro l hl
  simp only [Function.comp_apply, ← hev_inv (shiftLevel off l)]
  rw [show invPosLevel lpsR (shiftLevel off l) = l from invPosLevel_shiftLevel hoff (h1_lpd l hl)]

/-- Global context bundle for lifting `CertPos*` derivations over a framed judgement package `J`
to `RecPos*`, `RecRootCtorWalkJ`, and `UniformRecsProof.aux_seeds`. -/
structure CertRecLiftCtx (J : JudgementsW .anon) where
  V : ReconView
  f : Nat
  env : Env .anon
  spec : UniformBlockSpec .anon
  g : ClassGen .anon
  memberSynTys : List KExpr
  off : Nat
  bnl : Nat
  hoff : off ≤ 1
  flat : List FlatEntry
  derivedF : List FlatEntry
  S_before : _root_.Address → Prop
  S_shift : _root_.Address → Prop
  WsGoal : KExpr → KExpr → Prop
  hJ_hom : Ix.Kernel.Model.Uniform.JudgementsWHom J rulesJW
  hJ_framed : ∀ {d : Nat} {e w : KExpr}, J.whnf env d e w →
    w.looseBVarsBounded 0 = true ∧ w.fvarsBelow d
  hWsGoal : ∀ dom_conc ws, WsGoal dom_conc ws → ∃ a, whnfTele V a a dom_conc = some ws
  hV_unfold : ∀ k us₁ us₂, us₁.length = us₂.length →
    (∀ φ : LevelParam → Nat, us₁.map (Level.eval φ) = us₂.map (Level.eval φ)) →
    match V.unfold k us₁, V.unfold k us₂ with
    | none, none => True
    | some none, some none => True
    | some (some v₁), some (some v₂) => ExprEqPW v₁ v₂
    | _, _ => False
  hV_shift_closed : V.ClosedOn S_shift
  hV_unfold_shift : ∀ k us, (∀ a, V.addr k = some a → S_shift a) →
    match V.unfold k us, V.unfold k (us.map (shiftLevel off)) with
    | none, none => True
    | some none, some none => True
    | some (some v₁), some (some v₂) => ExprEqPW (shiftExpr off v₁) v₂
    | _, _ => False
  hV_unfold_closed : ∀ k us v, (∀ a, V.addr k = some a → S_before a) →
    V.unfold k us = some (some v) → RKeysAt V S_before v
  hV_disj : ∀ k ∈ spec.memberNames, ∀ a, V.addr k = some a → ¬ S_before a
  hV_addr_key : ∀ k a, (env.find? k).isSome = true → V.addr k = some a → k = V.key a
  hspec_mem_stored : ∀ k ∈ spec.memberNames, (env.find? k).isSome = true
  hV_key_addr : ∀ c < flat.length, ∀ et, flat[c]? = some et → V.addr (V.key et.addr) = some et.addr
  henv_ctor_closed : ∀ ctorKey cvCj nPc nFj,
    env.find? ctorKey = some (.ctorInfo cvCj nPc nFj) →
    cvCj.type.hasFvar = false ∧ cvCj.type.looseBVarsBounded 0 = true
  hflat_eq : flat = derivedF.map (shiftFlatEntry off)
  hspec_lps : spec.lps = List.range bnl
  hspec_k_len : spec.memberNames.length = spec.members.length
  hspec_k_le : spec.members.length ≤ flat.length
  hspec_nIdxs_len : spec.memberNIdxs.length = spec.members.length
  hg_cls_len : g.cls.length = flat.length
  hg_ctors_len : g.ctors.length = flat.length
  hg_nP : g.nP = spec.nP
  hg_params_len : g.params.length = spec.nP
  hg_params_fvar : ∀ p < spec.nP, ∃ d, g.params[p]? = some (.fvar p d)
  hflat_nonaux_lt : ∀ c < flat.length, ∀ et, flat[c]? = some et → (et.aux = false ↔ c < spec.members.length)
  hflat_member : ∀ m < spec.members.length, ∃ eF,
    derivedF[m]? = some eF ∧ eF.aux = false ∧ eF.params = [] ∧
    eF.levels = (List.range bnl).map .param ∧
    V.key eF.addr = spec.memberNames.getD m default ∧
    ∀ t < flat.length, ∀ et, flat[t]? = some et → et.addr = eF.addr → t = m
  hflat_aux_mentions : ∀ e ∈ flat, e.aux = true → ∃ s ∈ e.params, exprMemberFree spec.memberNames s = false
  hflat_entry : ∀ c < flat.length, ∃ eF ci indD,
    derivedF[c]? = some eF ∧ g.cls[c]? = some ci ∧ V.ind eF.addr = some (some indD) ∧
    ci.ind = V.key eF.addr ∧ ci.nPc = indD.np ∧ ci.nIdx = indD.ni ∧ ci.lvls = eF.levels ∧
    (∀ l ∈ eF.levels, l.allParamsDefined (List.range bnl) = true) ∧
    (eF.aux = false → ci.nPc = spec.nP ∧ ci.ds = g.params ∧ indD.ni = spec.memberNIdxs.getD c 0) ∧
    (eF.aux = true → eF.params.length = indD.np ∧
      (∀ s ∈ eF.params, s.hasFvar = false ∧ s.looseBVarsBounded spec.nP = true ∧
        s.allLevelParamsDefined (List.range bnl) = true ∧
        RKeysAt V S_shift s ∧
        (∀ k, Binding.KeyIn k s → k ∉ spec.memberNames → ∀ a, V.addr k = some a → S_before a)) ∧
      ci.ds = eF.params.map (substBVars g.params 0))
  henv_ind_block_disj : ∀ C cvC capsC,
    env.find? C = some (.indInfo cvC capsC) →
    spec.memberNames.contains C = false →
    ∀ x ∈ capsC.all, spec.memberNames.contains x = false ∧
      ∀ cvX capsX, env.find? x = some (.indInfo cvX capsX) → capsX.nparams = capsC.nparams
  henv_ind_eq : ∀ c < flat.length, ∀ eF ci indD cvC capsC,
    derivedF[c]? = some eF → g.cls[c]? = some ci → V.ind eF.addr = some (some indD) →
    env.find? ci.ind = some (.indInfo cvC capsC) →
    capsC.nparams = indD.np ∧
    ∀ us pArgs instTy k ibs sM,
      uInstPisWith pArgs (cvC.type.instantiateLevelParams cvC.levelParams us) = some instTy →
      instTy.stripPis k = some (ibs, .sort sM) →
      pArgs.length = capsC.nparams →
      k = indD.ni
  henv_ctor_eq : ∀ c < flat.length, ∀ eF ci indD cvCm capsCm,
    derivedF[c]? = some eF → g.cls[c]? = some ci → V.ind eF.addr = some (some indD) →
    env.find? ci.ind = some (.indInfo cvCm capsCm) →
    capsCm.ctors.length = indD.nctors ∧
    ∀ j < indD.nctors,
      capsCm.ctors.getD j default = V.key (V.ctorAddr indD.blk indD.idx j) ∧
      ∀ xs' x', g.ctors[c]? = some xs' → xs'[j]? = some x' →
        env.find? (capsCm.ctors.getD j default) = some (.ctorInfo x'.cv indD.np x'.nF)
  hflat_ctor_len : ∀ c < flat.length, ∀ eF indD xs',
    derivedF[c]? = some eF → V.ind eF.addr = some (some indD) →
    g.ctors[c]? = some xs' → xs'.length = indD.nctors
  hflat_ctor : ∀ c < flat.length, ∀ eF ci indD xs' j x',
    derivedF[c]? = some eF → g.cls[c]? = some ci → V.ind eF.addr = some (some indD) →
    g.ctors[c]? = some xs' → xs'[j]? = some x' →
    ∃ cty np after pfDoms ri rm pfRet pfNorm,
      V.ctor indD.blk indD.idx j = some (cty, np) ∧
      np = indD.np ∧
      cty.hasFvar = false ∧
      cty.looseBVarsBounded 0 = true ∧
      cty.allLevelParamsDefined (List.range indD.nl) = true ∧
      eF.levels.length = indD.nl ∧
      RKeysAt V S_shift cty ∧
      (∀ k, Binding.KeyIn k cty → k ∉ spec.memberNames → ∀ a, V.addr k = some a → S_before a) ∧
      ExprEqPW x'.cv.type cty ∧
      x'.cv.levelParams = List.range indD.nl ∧
      peelMotiveParams spec.nP eF.aux (eF.params.map (shiftExpr off)) np 0
        (exprInstLevels (eF.levels.map (shiftLevel off)) cty) = some after ∧
      fieldsClassify V f flat 0 0 after = some (pfDoms, ri, rm, pfRet, pfNorm) ∧
      (∀ d ∈ pfDoms, d.constsResolve env = true) ∧
      (∀ nd ∈ pfNorm, nd.constsResolve env = true) ∧
      x'.nF = pfDoms.length ∧
      x'.kinds = kindsOfFields V flat 0 pfNorm ∧
      (∀ dfvs' dres' ws',
        openPisAtFvars x'.nF x'.tyD spec.nP = some (dfvs', dres') →
        Ix.Kernel.targetPiDomsWith dfvs' x'.tyN = some ws' →
        ∀ i nd, pfNorm[i]? = some nd → (isRecField V flat i nd).isSome = true →
          ∃ nd0, nd = shiftExpr off nd0 ∧
            ExprEqPW (ws'.getD i default) (substBVars (g.params ++ dfvs'.take i) 0 nd0))

theorem CertRecLiftCtx.derivedF_len {J : JudgementsW .anon} (ctxL : CertRecLiftCtx J) :
    ctxL.derivedF.length = ctxL.flat.length := by
  rw [ctxL.hflat_eq, List.length_map]

theorem CertRecLiftCtx.flat_getElem? {J : JudgementsW .anon} (ctxL : CertRecLiftCtx J)
    {c : Nat} {eF : FlatEntry} (h : ctxL.derivedF[c]? = some eF) :
    ctxL.flat[c]? = some (shiftFlatEntry ctxL.off eF) := by
  rw [ctxL.hflat_eq, List.getElem?_map, h]; rfl

theorem CertRecLiftCtx.flat_to_derivedF {J : JudgementsW .anon} (ctxL : CertRecLiftCtx J)
    {c : Nat} {et : FlatEntry} (h : ctxL.flat[c]? = some et) :
    ∃ eF, ctxL.derivedF[c]? = some eF ∧ et = shiftFlatEntry ctxL.off eF := by
  rw [ctxL.hflat_eq, List.getElem?_map] at h
  cases hF : ctxL.derivedF[c]? with
  | none => rw [hF] at h; cases h
  | some eF =>
    rw [hF] at h; injection h with h; exact ⟨eF, rfl, h.symm⟩

/-- Canonical container-slot-to-class relation matching a container group `(grpNames, us, pArgs)`
in base hole context `(baseHi, baseTargets)` against auxiliary classes `c_cls < flat.length`. -/
def mkGrpClsRel {J : JudgementsW .anon} (ctxL : CertRecLiftCtx J)
    (baseHi : Nat) (baseTargets : List KExpr) (grpNames : List KKey)
    (us : List Level) (pArgs : List KExpr) (c c_cls : Nat) : Prop :=
  ∃ (hlt : c_cls < ctxL.flat.length) (et : FlatEntry),
    ctxL.flat[c_cls]? = some et ∧
    et.aux = true ∧
    ctxL.V.key et.addr = grpNames.getD c default ∧
    us.length = et.levels.length ∧
    (∀ φ : LevelParam → Nat, (us.map (shiftLevel ctxL.off)).map (Level.eval φ) = et.levels.map (Level.eval φ)) ∧
    pArgs.length = et.params.length ∧
    ∀ p < et.params.length,
      ExprEqPW
        (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP baseHi baseTargets 0 0 (pArgs.getD p default)))
        (et.params.getD p default)

/-- Frame alignment invariant threaded across every frame of the private theorem openPisAtFvars_len :
    ∀ {n d : Nat} {e rest : KExpr} {fvs : List KExpr},
      openPisAtFvars n e d = some (fvs, rest) → fvs.length = n
  | 0, _, _, _, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, d, .forallE dom body _, rest, fvs, h => by
    simp only [openPisAtFvars] at h
    cases ho : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [ho] at h; cases h
    | some p =>
      rw [ho] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, List.length_cons, openPisAtFvars_len ho]
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar _ _, _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const _ _, _, _, h | _ + 1, _, .app _ _, _, _, h | _ + 1, _, .lam _ _ _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .proj _ _ _, _, _, h => by
    simp [openPisAtFvars] at h

mutual positivity lift. -/
structure CertFrameAligned {J : JudgementsW .anon} (ctxL : CertRecLiftCtx J)
    (ctx : PosCtx .anon) (concTargets fvarTargets : List KExpr) (holeCls : Nat → Nat → Prop) : Prop where
  names_eq : ctx.names = ctxL.spec.memberNames
  nP_eq : ctx.nP = ctxL.spec.nP
  k_eq : ctx.k = ctxL.spec.members.length
  nIdxs_eq : ctx.nIdxs = ctxL.spec.memberNIdxs
  sort_eq : ctx.sort = some ctxL.spec.resSort
  concTargets_len : concTargets.length = ctx.totalHoles
  fvarTargets_len : fvarTargets.length = ctx.totalHoles
  root_prefix : ∀ m < ctxL.spec.members.length,
    concTargets.getD m (.sort .zero) =
      (certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP).getD m (.sort .zero)
  targets_ok : ∀ m < ctx.totalHoles,
    (concTargets.getD m (.sort .zero)).hasFvar = false ∧
    (concTargets.getD m (.sort .zero)).looseBVarsBounded ctxL.spec.nP = true ∧
    (0 < ctxL.spec.nP → exprMemberFree ctxL.spec.memberNames (concTargets.getD m (.sort .zero)) = false →
      (concTargets.getD m (.sort .zero)).looseBVarsBounded (ctxL.spec.nP - 1) = false) ∧
    ExprEqPW (fvarTargets.getD m default)
      (substBVars ctxL.g.params 0 (concTargets.getD m (.sort .zero)))
  hole_shape : ∀ m < ctx.totalHoles,
    (m < ctxL.spec.members.length ∧
      concTargets.getD m (.sort .zero) =
        Expr.mkAppN (.const (ctxL.spec.memberNames.getD m default) ((List.range ctxL.bnl).map .param))
          (certBvarsDesc ctxL.spec.nP ctxL.spec.nP) ∧
      ctx.holeAr m = ctxL.spec.memberNIdxs.getD m 0 ∧
      holeCls m m) ∨
    (ctxL.spec.members.length ≤ m ∧
      ∃ (cKey : KKey) (us : List Level) (concArgs : List KExpr),
        ctxL.spec.memberNames.contains cKey = false ∧
        concTargets.getD m (.sort .zero) = Expr.mkAppN (.const cKey us) concArgs ∧
        (∀ t < ctxL.flat.length, ∀ et, ctxL.flat[t]? = some et →
          ctxL.V.key et.addr = cKey →
          concArgs.length = (ctxL.g.cls.getD t default).nPc ∧
          ctx.holeAr m = (ctxL.g.cls.getD t default).nIdx) ∧
        (∀ p < concArgs.length,
          (concArgs.getD p default).looseBVarsBounded ctxL.spec.nP = true ∧
          (0 < ctxL.spec.nP → exprMemberFree ctxL.spec.memberNames (concArgs.getD p default) = false →
            (concArgs.getD p default).looseBVarsBounded (ctxL.spec.nP - 1) = false)) ∧
        ∀ t < ctxL.flat.length, ∀ et, ctxL.flat[t]? = some et →
          et.aux = true → ctxL.V.key et.addr = cKey →
          us.length = et.levels.length →
          (∀ φ : LevelParam → Nat, (us.map (shiftLevel ctxL.off)).map (Level.eval φ) = et.levels.map (Level.eval φ)) →
          concArgs.length = et.params.length →
          (∀ p < et.params.length,
            ExprEqPW (shiftExpr ctxL.off (concArgs.getD p default)) (et.params.getD p default)) →
          holeCls m t)

theorem CertFrameAligned.hi_eq {J : JudgementsW .anon} {ctxL : CertRecLiftCtx J}
    {ctx : PosCtx .anon} {concTargets fvarTargets : List KExpr} {holeCls : Nat → Nat → Prop}
    (hA : CertFrameAligned ctxL ctx concTargets fvarTargets holeCls) :
    ctx.hi = ctxL.spec.nP + ctx.totalHoles := by
  simp [PosCtx.hi, hA.nP_eq]

theorem CertFrameAligned.nP_le_hi {J : JudgementsW .anon} {ctxL : CertRecLiftCtx J}
    {ctx : PosCtx .anon} {concTargets fvarTargets : List KExpr} {holeCls : Nat → Nat → Prop}
    (hA : CertFrameAligned ctxL ctx concTargets fvarTargets holeCls) :
    ctxL.spec.nP ≤ ctx.hi := by
  rw [hA.hi_eq]; exact Nat.le_add_right _ _

theorem CertFrameAligned.rootFrame {J : JudgementsW .anon} (ctxL : CertRecLiftCtx J) :
    CertFrameAligned ctxL ctxL.spec.posCtx
      (certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP)
      (rootMemberTargets ctxL.spec ctxL.g)
      (rootHoleCls ctxL.spec.members.length) := by
  have htot : ctxL.spec.posCtx.totalHoles = ctxL.spec.members.length := by
    simp [UniformBlockSpec.posCtx, PosCtx.totalHoles, PosCtx.k, ctxL.hspec_k_len]
  refine ⟨rfl, rfl, ctxL.hspec_k_len, rfl, rfl,
    by simp [certRootHoleTargets, htot, ctxL.hspec_k_len],
    by simp [rootMemberTargets, htot],
    fun _ _ => rfl, ?_, ?_⟩
  · intro m hm
    rw [htot] at hm
    have hm_mn : m < ctxL.spec.memberNames.length := ctxL.hspec_k_len.symm ▸ hm
    have hgetC : (certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP).getD m (.sort .zero) =
        Expr.mkAppN (.const (ctxL.spec.memberNames.getD m default) ((List.range ctxL.bnl).map .param))
          (certBvarsDesc ctxL.spec.nP ctxL.spec.nP) := by
      rw [List.getD_eq_getElem?_getD, certRootHoleTargets, List.getElem?_map,
        List.getElem?_range hm_mn]; rfl
    have hgetF : (rootMemberTargets ctxL.spec ctxL.g).getD m default =
        Expr.mkAppN (.const (ctxL.spec.memberNames.getD m default) (ctxL.spec.lps.map .param)) ctxL.g.params := by
      rw [List.getD_eq_getElem?_getD, rootMemberTargets, List.getElem?_map,
        List.getElem?_range hm]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hgetC]; exact hasFvar_mkAppN_false _ _ rfl (certBvarsDesc_hasFvar_false _ _)
    · rw [hgetC]
      exact (looseBVarsBounded_mkAppN_iff _ _ _).mpr
        ⟨rfl, certBvarsDesc_looseBVarsBounded _ _ _ (Nat.le_refl _) (Nat.le_refl _)⟩
    · intro hnP _
      exact certRootHoleTargets_lb_pred hnP m hm_mn
    · rw [hgetC, hgetF, ctxL.hspec_lps]
      have hsub : substBVars ctxL.g.params 0
          (Expr.mkAppN (.const (ctxL.spec.memberNames.getD m default) ((List.range ctxL.bnl).map .param))
            (certBvarsDesc ctxL.spec.nP ctxL.spec.nP)) =
          Expr.mkAppN (.const (ctxL.spec.memberNames.getD m default) ((List.range ctxL.bnl).map .param))
            ctxL.g.params := by
        have hmk : ∀ (f : KExpr) (xs : List KExpr),
            substBVars ctxL.g.params 0 (Expr.mkAppN f xs) =
              Expr.mkAppN (substBVars ctxL.g.params 0 f) (xs.map (substBVars ctxL.g.params 0)) := by
          intro f xs
          induction xs generalizing f with
          | nil => rfl
          | cons a rest ih => simp [Expr.mkAppN, ih (.app f a), substBVars]
        rw [hmk]
        simp only [substBVars]
        rw [← ctxL.hg_params_len, substBVars_certBvarsDesc]
      rw [hsub]
      exact ExprEqPW.refl _
  · intro m hm
    rw [htot] at hm
    have hm_mn : m < ctxL.spec.memberNames.length := ctxL.hspec_k_len.symm ▸ hm
    refine Or.inl ⟨hm, ?_, ?_, hm, rfl⟩
    · rw [List.getD_eq_getElem?_getD, certRootHoleTargets, List.getElem?_map,
        List.getElem?_range hm_mn]; rfl
    · simp [UniformBlockSpec.posCtx, PosCtx.holeAr, PosCtx.k, ctxL.hspec_k_len, hm,
        List.getD_eq_getElem?_getD]

theorem CertFrameAligned.pushCont {J : JudgementsW .anon} {ctxL : CertRecLiftCtx J}
    {ctxBase : PosCtx .anon} {baseTargets fvarTargetsBase : List KExpr}
    {holeClsBase : Nat → Nat → Prop}
    {grpNames : List KKey} {cIdxs : List Nat} {us : List Level} {pArgs : List KExpr}
    (hA : CertFrameAligned ctxL ctxBase baseTargets fvarTargetsBase holeClsBase)
    (hcLen : cIdxs.length = grpNames.length)
    (hgrp_not_mem : ∀ c < grpNames.length, ctxL.spec.memberNames.contains (grpNames.getD c default) = false)
    (hgrp_dims : ∀ c < grpNames.length, ∀ t < ctxL.flat.length, ∀ et,
      ctxL.flat[t]? = some et → ctxL.V.key et.addr = grpNames.getD c default →
      pArgs.length = (ctxL.g.cls.getD t default).nPc ∧
      cIdxs.getD c 0 = (ctxL.g.cls.getD t default).nIdx)
    (hpArgs_ok : ∀ d ∈ pArgs, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow ctxBase.hi ∧
      exprMemberFree ctxL.spec.memberNames d = true) :
    CertFrameAligned ctxL (ctxBase.pushCont cIdxs)
      (baseTargets ++ certContHoleTargets ctxL.spec.nP ctxBase.hi baseTargets grpNames us pArgs)
      (recContTargets ctxL.spec.nP ctxBase.hi fvarTargetsBase us pArgs grpNames)
      (pushHoleCls ctxBase.totalHoles holeClsBase (mkGrpClsRel ctxL ctxBase.hi baseTargets grpNames us pArgs)) := by
  have htot_push : (ctxBase.pushCont cIdxs).totalHoles = ctxBase.totalHoles + grpNames.length := by
    simp [PosCtx.pushCont, PosCtx.totalHoles, PosCtx.k, hcLen, Nat.add_assoc]
  have hbase_targets_hfv : ∀ t ∈ baseTargets, t.hasFvar = false := by
    intro t ht
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ht
    have h := (hA.targets_ok m (hA.concTargets_len ▸ hm)).1
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some] at h
  have hbase_targets_lb : ∀ t ∈ baseTargets, t.looseBVarsBounded ctxL.spec.nP = true := by
    intro t ht
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ht
    have h := (hA.targets_ok m (hA.concTargets_len ▸ hm)).2.1
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some] at h
  have hbase_targets_lb_pred : 0 < ctxL.spec.nP → ∀ m < ctxBase.hi - ctxL.spec.nP,
      exprMemberFree ctxL.spec.memberNames (baseTargets.getD m (.sort .zero)) = false →
      (baseTargets.getD m (.sort .zero)).looseBVarsBounded (ctxL.spec.nP - 1) = false := by
    intro hnP m hm
    have hm' : m < ctxBase.totalHoles := by rw [hA.hi_eq] at hm; omega
    exact (hA.targets_ok m hm').2.2.1 hnP
  let concArgs := pArgs.map (certSubstHoles ctxL.spec.nP ctxBase.hi baseTargets 0 0)
  have hconcArgs_ok : ∀ p < concArgs.length,
      (concArgs.getD p default).hasFvar = false ∧
      (concArgs.getD p default).looseBVarsBounded ctxL.spec.nP = true ∧
      (0 < ctxL.spec.nP → exprMemberFree ctxL.spec.memberNames (concArgs.getD p default) = false →
        (concArgs.getD p default).looseBVarsBounded (ctxL.spec.nP - 1) = false) := by
    intro p hp
    have hp' : p < pArgs.length := by simpa [concArgs] using hp
    have hd := hpArgs_ok (pArgs[p]'hp') (List.getElem_mem hp')
    have hget : concArgs.getD p default =
        certSubstHoles ctxL.spec.nP ctxBase.hi baseTargets 0 0 (pArgs[p]'hp') := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp']; rfl
    rw [hget]
    refine ⟨certSubstHoles_hasFvar_false hbase_targets_hfv 0 _ (by simpa using hd.2.1), ?_, ?_⟩
    · have hlb := certSubstHoles_looseBVarsBounded (loc := 0) hbase_targets_lb 0 _ hd.1
        (by rw [Nat.add_zero]; exact hd.2.1)
      simpa only [Nat.add_zero] using hlb
    · intro hnP hmf
      have hlb := certSubstHoles_not_memberFree_implies_not_lb_pred (hbase_targets_lb_pred hnP)
        0 _ hd.2.1 hd.2.2 hmf
      simpa using hlb
  have hk_le_base : ctxL.spec.members.length ≤ ctxBase.totalHoles := by
    have h1 : ctxBase.k ≤ ctxBase.totalHoles := by simp [PosCtx.totalHoles]
    have h2 := hA.k_eq
    omega
  have hcl_eq := hA.concTargets_len
  have hfl_eq := hA.fvarTargets_len
  refine ⟨hA.names_eq, hA.nP_eq, hA.k_eq, hA.nIdxs_eq, hA.sort_eq,
    by simp [htot_push, hcl_eq, certContHoleTargets],
    by simp [htot_push, hfl_eq, recContTargets], ?_, ?_, ?_⟩
  · intro m hm
    have hm_b : m < baseTargets.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hm_b,
      ← List.getD_eq_getElem?_getD]
    exact hA.root_prefix m hm
  · intro m hm
    rw [htot_push] at hm
    by_cases hmb : m < ctxBase.totalHoles
    · have hm_cl : m < baseTargets.length := hA.concTargets_len.symm ▸ hmb
      have hm_fl : m < fvarTargetsBase.length := hA.fvarTargets_len.symm ▸ hmb
      have hgetC : (baseTargets ++ certContHoleTargets ctxL.spec.nP ctxBase.hi baseTargets grpNames us pArgs).getD m (.sort .zero) =
          baseTargets.getD m (.sort .zero) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hm_cl, ← List.getD_eq_getElem?_getD]
      have hgetF : (recContTargets ctxL.spec.nP ctxBase.hi fvarTargetsBase us pArgs grpNames).getD m default =
          fvarTargetsBase.getD m default := by
        rw [recContTargets, List.getD_eq_getElem?_getD, List.getElem?_append_left hm_fl,
          ← List.getD_eq_getElem?_getD]
      rw [hgetC, hgetF]
      exact hA.targets_ok m hmb
    · have hc : m - ctxBase.totalHoles < grpNames.length := by omega
      have hgetC : (baseTargets ++ certContHoleTargets ctxL.spec.nP ctxBase.hi baseTargets grpNames us pArgs).getD m (.sort .zero) =
          Expr.mkAppN (.const (grpNames.getD (m - ctxBase.totalHoles) default) us) concArgs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hA.concTargets_len,
          certContHoleTargets, List.getElem?_map, List.getElem?_range hc]; rfl
      have hgetF : (recContTargets ctxL.spec.nP ctxBase.hi fvarTargetsBase us pArgs grpNames).getD m default =
          Expr.mkAppN (.const (grpNames.getD (m - ctxBase.totalHoles) default) us)
            (pArgs.map (uReplaceFVars (recNfBackMap ctxL.spec.nP ctxBase.hi fvarTargetsBase []))) := by
        rw [recContTargets, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          hA.fvarTargets_len, List.getElem?_map, List.getElem?_eq_getElem hc]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
      rw [hgetC, hgetF]
      refine ⟨hasFvar_mkAppN_false _ _ rfl (fun a ha => by
          obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp ha
          have h := (hconcArgs_ok p hp).1
          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some] at h),
        (looseBVarsBounded_mkAppN_iff _ _ _).mpr ⟨rfl, fun a ha => by
          obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp ha
          have h := (hconcArgs_ok p hp).2.1
          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some] at h⟩, ?_, ?_⟩
      · intro hnP hmf
        have hnot_head : exprMemberFree ctxL.spec.memberNames
            (.const (grpNames.getD (m - ctxBase.totalHoles) default) us) = true := by
          simp only [exprMemberFree, hgrp_not_mem (m - ctxBase.totalHoles) hc]; rfl
        cases hlb : (Expr.mkAppN (.const (grpNames.getD (m - ctxBase.totalHoles) default) us) concArgs).looseBVarsBounded (ctxL.spec.nP - 1) with
        | false => rfl
        | true =>
          exfalso
          have hlb_all := (looseBVarsBounded_mkAppN_iff _ _ _).mp hlb
          have hmf_all : ∀ a ∈ concArgs, exprMemberFree ctxL.spec.memberNames a = true := by
            intro a ha
            obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp ha
            cases hma : exprMemberFree ctxL.spec.memberNames (concArgs[p]'hp) with
            | true => rfl
            | false =>
              have hbad := (hconcArgs_ok p hp).2.2 hnP (by
                rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some])
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some] at hbad
              rw [hlb_all.2 _ (List.getElem_mem hp)] at hbad; cases hbad
          have htrue := exprMemberFree_mkAppN_of _ _ hnot_head hmf_all
          rw [htrue] at hmf; cases hmf
      · have hmk : ∀ (f : KExpr) (xs : List KExpr),
            substBVars ctxL.g.params 0 (Expr.mkAppN f xs) =
              Expr.mkAppN (substBVars ctxL.g.params 0 f) (xs.map (substBVars ctxL.g.params 0)) := by
          intro f xs
          induction xs generalizing f with
          | nil => rfl
          | cons a rest ih => simp [Expr.mkAppN, ih (.app f a), substBVars]
        rw [hmk]
        simp only [substBVars]
        apply exprEqPW_mkAppN (ExprEqPW.refl _)
        rw [list_forall₂_iff_getElem]
        refine ⟨by simp [concArgs], fun p h1 h2 => ?_⟩
        have hp' : p < pArgs.length := by simpa using h1
        have hd := hpArgs_ok (pArgs[p]'hp') (List.getElem_mem hp')
        simp only [List.getElem_map, concArgs]
        have hstep := exprEqPW_uReplaceFVars_recNfBackMap_certSubstHoles (loc := 0) (dfvs := [])
          hA.nP_le_hi ctxL.hg_params_len ctxL.hg_params_fvar (Nat.le_refl _)
          (by rw [hA.concTargets_len, hA.hi_eq]; omega)
          (by rw [hA.fvarTargets_len, hA.hi_eq]; omega)
          (fun q hq => by
            have hq' : q < ctxBase.totalHoles := by rw [hA.hi_eq] at hq; omega
            have htok := hA.targets_ok q hq'
            exact ⟨htok.2.1, htok.2.2.2⟩)
          0 (pArgs[p]'hp') hd.1 (by simpa using hd.2.1)
        simpa using hstep
  · intro m hm
    rw [htot_push] at hm
    by_cases hmb : m < ctxBase.totalHoles
    · have hm_cl : m < baseTargets.length := hA.concTargets_len.symm ▸ hmb
      have hgetC : (baseTargets ++ certContHoleTargets ctxL.spec.nP ctxBase.hi baseTargets grpNames us pArgs).getD m (.sort .zero) =
          baseTargets.getD m (.sort .zero) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hm_cl, ← List.getD_eq_getElem?_getD]
      rw [hgetC]
      rcases hA.hole_shape m hmb with ⟨hm_k, hct, har, hcl⟩ | ⟨hm_ge, cKey, us', concArgs', hnm, hct, hdims, hcok, hcl⟩
      · refine Or.inl ⟨hm_k, hct, ?_, ?_⟩
        · have har_eq : (ctxBase.pushCont cIdxs).holeAr m = ctxBase.holeAr m := by
            have hm_k' : m < ctxBase.names.length := by
              have := hA.k_eq; simp only [PosCtx.k] at this; omega
            simp only [PosCtx.holeAr, PosCtx.pushCont, PosCtx.k, hm_k', ↓reduceIte]
          rw [har_eq, har]
        · simp [pushHoleCls, hmb, hcl]
      · refine Or.inr ⟨hm_ge, cKey, us', concArgs', hnm, hct, ?_, hcok, fun t ht et het haux hkey husl husv hclen hce => ?_⟩
        · intro t ht et het hkey
          have har_eq : (ctxBase.pushCont cIdxs).holeAr m = ctxBase.holeAr m := by
            have hnot_k : ¬ (m < ctxBase.names.length) := by
              have := hA.k_eq; simp only [PosCtx.k] at this; omega
            have hm_c : m - ctxBase.names.length < ctxBase.extraArs.length := by
              simp only [PosCtx.totalHoles, PosCtx.k] at hmb; omega
            simp only [PosCtx.holeAr, PosCtx.pushCont, PosCtx.k, hnot_k, ↓reduceIte,
              List.getD_eq_getElem?_getD, List.getElem?_append_left hm_c]
          rw [har_eq]
          exact hdims t ht et het hkey
        · simp only [pushHoleCls, hmb, ↓reduceIte]
          exact hcl t ht et het haux hkey husl husv hclen hce
    · have hc : m - ctxBase.totalHoles < grpNames.length := by omega
      have hgetC : (baseTargets ++ certContHoleTargets ctxL.spec.nP ctxBase.hi baseTargets grpNames us pArgs).getD m (.sort .zero) =
          Expr.mkAppN (.const (grpNames.getD (m - ctxBase.totalHoles) default) us) concArgs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hcl_eq,
          certContHoleTargets, List.getElem?_map, List.getElem?_range hc]; rfl
      refine Or.inr ⟨by omega, grpNames.getD (m - ctxBase.totalHoles) default, us, concArgs,
        hgrp_not_mem _ hc, hgetC, ?_, fun p hp => ⟨(hconcArgs_ok p hp).2.1, (hconcArgs_ok p hp).2.2⟩, ?_⟩
      · intro t ht et het hkey
        have hnot_k : ¬ (m < ctxBase.names.length) := by
          have := hA.k_eq; simp only [PosCtx.k] at this; omega
        have hge_ex : ctxBase.extraArs.length ≤ m - ctxBase.names.length := by
          simp only [PosCtx.totalHoles, PosCtx.k] at hmb; omega
        have hsub : m - ctxBase.names.length - ctxBase.extraArs.length = m - ctxBase.totalHoles := by
          simp only [PosCtx.totalHoles, PosCtx.k]; omega
        have har_eq : (ctxBase.pushCont cIdxs).holeAr m = cIdxs.getD (m - ctxBase.totalHoles) 0 := by
          simp only [PosCtx.holeAr, PosCtx.pushCont, PosCtx.k, hnot_k, ↓reduceIte, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right hge_ex, hsub]
        rw [har_eq]
        have hd := hgrp_dims (m - ctxBase.totalHoles) hc t ht et het hkey
        exact ⟨by simpa [concArgs] using hd.1, hd.2⟩
      intro t ht et het haux hkey husl husv hclen hce
      simp only [pushHoleCls, hmb, ↓reduceIte]
      refine ⟨ht, et, het, haux, hkey, husl, husv, by simpa [concArgs] using hclen, fun p hp => ?_⟩
      have hp' : p < pArgs.length := by
        have : p < concArgs.length := hclen.symm ▸ hp
        simpa [concArgs] using this
      have h1 := hce p hp
      have hget : concArgs.getD p default =
          certSubstHoles ctxL.spec.nP ctxBase.hi baseTargets 0 0 (pArgs.getD p default) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hp']; rfl
      rwa [← hget]

/-- Structural postcondition returned by `certPosFieldD_to_recPos` for every field normal form `nf`. -/
def CertFieldPost {J : JudgementsW .anon} (ctxL : CertRecLiftCtx J)
    (ctx : PosCtx .anon) (concTargets : List KExpr) (dep : Nat)
    (calleeCls : Nat → Prop) (tl : Nat) (nf : KExpr) : Prop :=
  nf.looseBVarsBounded 0 = true ∧
  nf.fvarsBelow dep ∧
  exprMemberFree ctxL.spec.memberNames nf = true ∧
  ∃ (bs_nf : List (KExpr × BinderMeta)) (leaf_nf : KExpr),
    (certSubstHoles ctxL.spec.nP ctx.hi concTargets (dep - ctx.hi) 0 nf).stripPis tl = some (bs_nf, leaf_nf) ∧
    (∀ b ∈ bs_nf, exprMemberFree ctxL.spec.memberNames b.1 = true) ∧
    (exprMemberFree ctxL.spec.memberNames leaf_nf = true ∨
      ∃ (cKey : KKey) (us : List Level) (concArgs idxArgs : List KExpr),
        leaf_nf = Expr.mkAppN (.const cKey us)
          (concArgs.map (·.liftLooseBVars (dep - ctx.hi + tl) 0) ++ idxArgs) ∧
        (∀ a ∈ idxArgs, exprMemberFree ctxL.spec.memberNames a = true) ∧
        (∀ p < concArgs.length,
          (concArgs.getD p default).looseBVarsBounded ctxL.spec.nP = true ∧
          (0 < ctxL.spec.nP → exprMemberFree ctxL.spec.memberNames (concArgs.getD p default) = false →
            (concArgs.getD p default).looseBVarsBounded (ctxL.spec.nP - 1) = false)) ∧
        ((∃ m < ctxL.spec.members.length,
            cKey = ctxL.spec.memberNames.getD m default ∧
            us = (List.range ctxL.bnl).map .param ∧
            concArgs = certBvarsDesc ctxL.spec.nP ctxL.spec.nP ∧
            idxArgs.length = ctxL.spec.memberNIdxs.getD m 0 ∧
            calleeCls m) ∨
          (ctxL.spec.memberNames.contains cKey = false ∧
            (∀ t < ctxL.flat.length, ∀ et, ctxL.flat[t]? = some et →
              ctxL.V.key et.addr = cKey →
              concArgs.length = (ctxL.g.cls.getD t default).nPc ∧
              idxArgs.length = (ctxL.g.cls.getD t default).nIdx) ∧
            ∀ t < ctxL.flat.length, ∀ et, ctxL.flat[t]? = some et →
              et.aux = true → ctxL.V.key et.addr = cKey →
              us.length = et.levels.length →
              (∀ φ : LevelParam → Nat, (us.map (shiftLevel ctxL.off)).map (Level.eval φ) = et.levels.map (Level.eval φ)) →
              concArgs.length = et.params.length →
              (∀ p < et.params.length,
                ExprEqPW (shiftExpr ctxL.off (concArgs.getD p default)) (et.params.getD p default)) →
              calleeCls t)))

/-- Postcondition returned by `certPosTeleD_to_recPos` for a walked constructor telescope. -/
structure CertTelePost {J : JudgementsW .anon} (ctxL : CertRecLiftCtx J)
    (ctx : PosCtx .anon) (concTargets fvarTargets : List KExpr) (holeCls : Nat → Nat → Prop)
    (base nF j m : Nat) (cur : KExpr) (ords : List Bool) (domNfs resArgs : List KExpr)
    (domNfs' : List KExpr) (fieldCalls : List ((Nat → Prop) × Nat)) : Prop where
  recTele : RecPosTeleD rulesJW ctxL.env ctxL.spec ctxL.g ctxL.memberSynTys
    ctx fvarTargets holeCls base nF j cur ords domNfs' fieldCalls m resArgs
  len_nfs' : domNfs'.length = nF
  len_calls : fieldCalls.length = nF
  res_mf : ∀ r ∈ resArgs, exprMemberFree ctxL.spec.memberNames r = true
  res_noFvar : ∀ r ∈ resArgs, exprNoFvarIn ctxL.spec.nP ctx.hi r = true
  res_len : resArgs.length = ctx.holeAr m
  m_lt : m < ctx.totalHoles
  noFvar_pres : ∀ lo hi, hi ≤ base + j → exprNoFvarIn lo hi cur = true →
    ∀ nf' ∈ domNfs', nf' ∈ domNfs ∨ exprNoFvarIn lo hi nf' = true
  field_post : ∀ k < nF, ∃ calleeCls tl,
    fieldCalls[k]? = some (calleeCls, tl) ∧
    CertFieldPost ctxL ctx concTargets (base + (j + k)) calleeCls tl (domNfs'.getD k default)
  lockstep : ∀ after,
    ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets (base + j - ctx.hi) 0 cur)) after →
    (peelAll after).1.length = nF ∧
    ExprEqPW
      (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets (base + j + nF - ctx.hi) 0
        (Expr.mkAppN (.fvar (ctxL.spec.nP + m) (.sort .zero)) resArgs)))
      (peelAll after).2 ∧
    ∀ k < nF,
      let dk := (peelAll after).1.getD k default
      (exprMemberFree ctxL.spec.memberNames dk = true ∧
        ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets (base + j + k - ctx.hi) 0
          (domNfs'.getD k default))) dk) ∨
      ∃ dom_conc ws_c,
        ExprEqPW (shiftExpr ctxL.off dom_conc) dk ∧
        ctxL.WsGoal dom_conc ws_c ∧
        ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets (base + j + k - ctx.hi) 0
          (domNfs'.getD k default))) (shiftExpr ctxL.off ws_c)

private theorem substBVars_not_memberFree (ns : List KKey) (vs : List KExpr) :
    ∀ (c : Nat) (e : KExpr), exprMemberFree ns e = false →
      exprMemberFree ns (substBVars vs c e) = false
  | _, .bvar _, h | _, .fvar _ _, h | _, .sort _, h | _, .lit _, h => by simp [exprMemberFree] at h
  | _, .const _ _, h => h
  | c, .app f a, h => by
    simp only [exprMemberFree, Bool.and_eq_false_iff] at h
    simp only [substBVars, exprMemberFree, Bool.and_eq_false_iff]
    rcases h with hf | ha
    · exact Or.inl (substBVars_not_memberFree ns vs c f hf)
    · exact Or.inr (substBVars_not_memberFree ns vs c a ha)
  | c, .lam t b _, h => by
    simp only [exprMemberFree, Bool.and_eq_false_iff] at h
    simp only [substBVars, exprMemberFree, Bool.and_eq_false_iff]
    rcases h with ht | hb
    · exact Or.inl (substBVars_not_memberFree ns vs c t ht)
    · exact Or.inr (substBVars_not_memberFree ns vs (c + 1) b hb)
  | c, .forallE t b _, h => by
    simp only [exprMemberFree, Bool.and_eq_false_iff] at h
    simp only [substBVars, exprMemberFree, Bool.and_eq_false_iff]
    rcases h with ht | hb
    · exact Or.inl (substBVars_not_memberFree ns vs c t ht)
    · exact Or.inr (substBVars_not_memberFree ns vs (c + 1) b hb)
  | c, .letE t v b _, h => by
    simp only [exprMemberFree, Bool.and_eq_false_iff] at h
    simp only [substBVars, exprMemberFree, Bool.and_eq_false_iff]
    rcases h with (ht | hv) | hb
    · exact Or.inl (Or.inl (substBVars_not_memberFree ns vs c t ht))
    · exact Or.inl (Or.inr (substBVars_not_memberFree ns vs c v hv))
    · exact Or.inr (substBVars_not_memberFree ns vs (c + 1) b hb)
  | c, .proj s _ x, h => by
    simp only [exprMemberFree, Bool.and_eq_false_iff] at h
    simp only [substBVars, exprMemberFree, Bool.and_eq_false_iff]
    rcases h with hs | hx
    · exact Or.inl hs
    · exact Or.inr (substBVars_not_memberFree ns vs c x hx)

private theorem substBVars_mkAppN (vs : List KExpr) (c : Nat) (f : KExpr) (args : List KExpr) :
    substBVars vs c (Expr.mkAppN f args) =
      Expr.mkAppN (substBVars vs c f) (args.map (substBVars vs c)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih => simp [Expr.mkAppN, ih (.app f a), substBVars]

/-- Shared `RecFieldK53J` discharge for both root-hole and container-hole/cont recursive fields. -/
private theorem recFieldK53J_of_leaf_nf {J : JudgementsW .anon} {ctxL : CertRecLiftCtx J}
    {ctx : PosCtx .anon} {concTargets fvarTargets : List KExpr} {holeCls : Nat → Nat → Prop}
    {i tl_c : Nat} {nf_i nd nd0 wRef leaf_nf : KExpr}
    {dfvs' : List KExpr} {ci_t : TargetMajor .anon}
    {us_l : List Level} {concArgs_l idxArgs_l : List KExpr}
    (hA : CertFrameAligned ctxL ctx concTargets fvarTargets holeCls)
    (hi_le : i ≤ dfvs'.length)
    (hnf_lb : nf_i.looseBVarsBounded 0 = true)
    (hnf_fv : nf_i.fvarsBelow (ctx.hi + i))
    (hnf_nd : ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets i 0 nf_i)) nd)
    (hnd_sh : nd = shiftExpr ctxL.off nd0)
    (hwRef_eq : ExprEqPW wRef (substBVars (ctxL.g.params ++ dfvs'.take i) 0 nd0))
    (htl_eq : tl_c = (peelAll nd).1.length)
    (hleaf_sh_eq : ExprEqPW (shiftExpr ctxL.off leaf_nf) (peelAll nd).2)
    (hleaf_eq : leaf_nf = Expr.mkAppN (.const ci_t.ind us_l)
      (concArgs_l.map (·.liftLooseBVars (i + tl_c) 0) ++ idxArgs_l))
    (hus_len : us_l.length = ci_t.lvls.length)
    (hus_ev : ∀ φ : LevelParam → Nat, us_l.map (Level.eval φ) = ci_t.lvls.map (Level.eval φ))
    (hconc_len : concArgs_l.length = ci_t.nPc)
    (hidx_len : idxArgs_l.length = ci_t.nIdx)
    (hds_len : ci_t.ds.length = ci_t.nPc)
    (hconc_lb : ∀ p < ci_t.nPc, (concArgs_l.getD p default).looseBVarsBounded ctxL.spec.nP = true)
    (hconc_ds : ∀ p < ci_t.nPc,
      ExprEqPW (ci_t.ds.getD p default) (substBVars ctxL.g.params 0 (concArgs_l.getD p default)))
    (hmf_nd : exprMemberFree ctxL.spec.memberNames nd = false) :
    RecFieldK53J rulesJW ctxL.env ctxL.spec ctxL.memberSynTys ctxL.g.params ci_t (peelAll nd).1.length wRef
      (uReplaceFVars (recNfBackMap ctxL.spec.nP ctx.hi fvarTargets dfvs') nf_i) := by
  have hback_nf := exprEqPW_uReplaceFVars_recNfBackMap_certSubstHoles (loc := i) (dfvs := dfvs')
    hA.nP_le_hi ctxL.hg_params_len ctxL.hg_params_fvar hi_le
    (by rw [hA.concTargets_len, hA.hi_eq]; omega)
    (by rw [hA.fvarTargets_len, hA.hi_eq]; omega)
    (fun q hq => by
      have hq' : q < ctx.totalHoles := by rw [hA.hi_eq] at hq; omega
      have htok := hA.targets_ok q hq'
      exact ⟨htok.2.1, htok.2.2.2⟩)
    0 nf_i hnf_lb hnf_fv
  have hcert_nd0 : ExprEqPW (certSubstHoles ctxL.spec.nP ctx.hi concTargets i 0 nf_i) nd0 :=
    exprEqPW_of_shiftExpr ctxL.off (hnd_sh ▸ hnf_nd)
  have hback_wRef : ExprEqPW
      (uReplaceFVars (recNfBackMap ctxL.spec.nP ctx.hi fvarTargets dfvs') nf_i) wRef :=
    exprEqPW_trans hback_nf
      (exprEqPW_trans
        (exprEqPW_substBVars_congr (list_forall₂_iff_getElem.mpr ⟨rfl, fun _ _ _ => ExprEqPW.refl _⟩) 0 hcert_nd0)
        hwRef_eq.symm)
  have hmf_nd0 : exprMemberFree ctxL.spec.memberNames nd0 = false := by
    rw [hnd_sh, exprMemberFree_shiftExpr] at hmf_nd; exact hmf_nd
  have hmf_wRef : exprMemberFree ctxL.spec.memberNames wRef = false := by
    rw [exprEqPW_exprMemberFree ctxL.spec.memberNames hwRef_eq]
    exact substBVars_not_memberFree _ _ 0 nd0 hmf_nd0
  have hpeel_nd0 : (peelAll nd).1 = (peelAll nd0).1.map (shiftExpr ctxL.off) ∧
      (peelAll nd).2 = shiftExpr ctxL.off (peelAll nd0).2 := by
    have hgo : ∀ e : KExpr, (peelAll (shiftExpr ctxL.off e)).1 = (peelAll e).1.map (shiftExpr ctxL.off) ∧
        (peelAll (shiftExpr ctxL.off e)).2 = shiftExpr ctxL.off (peelAll e).2 := by
      intro e
      induction e with
      | forallE d b m _ ihb => simp [shiftExpr, peelAll, ihb]
      | _ => simp [shiftExpr, peelAll]
    rw [hnd_sh]; exact hgo nd0
  obtain ⟨bs0, hstrip_nd0, _⟩ := stripPis_eq_of_peelAll nd0
  have hstrip_nd0' : nd0.stripPis (peelAll nd).1.length = some (bs0, (peelAll nd0).2) := by
    rw [hpeel_nd0.1, List.length_map]; exact hstrip_nd0
  have hstrip_sub : ∃ bsS, (substBVars (ctxL.g.params ++ dfvs'.take i) 0 nd0).stripPis (peelAll nd).1.length =
      some (bsS, substBVars (ctxL.g.params ++ dfvs'.take i) (peelAll nd).1.length (peelAll nd0).2) := by
    have hgo : ∀ (n k : Nat) (e r : KExpr) (bs : List (KExpr × BinderMeta)),
        e.stripPis n = some (bs, r) →
        ∃ bsS, (substBVars (ctxL.g.params ++ dfvs'.take i) k e).stripPis n =
          some (bsS, substBVars (ctxL.g.params ++ dfvs'.take i) (k + n) r) := by
      intro n
      induction n with
      | zero =>
        intro k e r bs hs
        simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs; exact ⟨[], rfl⟩
      | succ n' ih =>
        intro k e r bs hs
        cases e with
        | forallE d b m =>
          simp only [Expr.stripPis, Option.map_eq_some_iff] at hs
          obtain ⟨⟨bs', r'⟩, hs', hp⟩ := hs
          injection hp with _ hr; subst hr
          obtain ⟨bsS', hsS'⟩ := ih (k + 1) b r' bs' hs'
          exact ⟨(substBVars (ctxL.g.params ++ dfvs'.take i) k d, m) :: bsS', by
            rw [show k + (n' + 1) = k + 1 + n' by omega]
            simp [substBVars, Expr.stripPis, hsS']⟩
        | _ => cases hs
    simpa using hgo (peelAll nd).1.length 0 nd0 (peelAll nd0).2 bs0 hstrip_nd0'
  obtain ⟨bsS, hstrip_sub⟩ := hstrip_sub
  obtain ⟨teleRef, leafRef, hstrip_ref, _, _, hleaf_sub_ref⟩ :=
    exprEqPW_stripPis (peelAll nd).1.length hwRef_eq.symm hstrip_sub
  have hleaf_nd0_eq : ExprEqPW leaf_nf (peelAll nd0).2 :=
    exprEqPW_of_shiftExpr ctxL.off (by rw [← hpeel_nd0.2]; exact hleaf_sh_eq)
  have hleaf_sub_eq : ExprEqPW
      (substBVars (ctxL.g.params ++ dfvs'.take i) (peelAll nd).1.length leaf_nf) leafRef :=
    exprEqPW_trans
      (exprEqPW_substBVars_congr (list_forall₂_iff_getElem.mpr ⟨rfl, fun _ _ _ => ExprEqPW.refl _⟩) _ hleaf_nd0_eq)
      hleaf_sub_ref
  have hsub_leaf_nf : substBVars (ctxL.g.params ++ dfvs'.take i) (peelAll nd).1.length leaf_nf =
      Expr.mkAppN (.const ci_t.ind us_l)
        ((concArgs_l.map (fun a => substBVars (ctxL.g.params ++ dfvs'.take i) (peelAll nd).1.length
            (a.liftLooseBVars (i + tl_c) 0))) ++
          idxArgs_l.map (substBVars (ctxL.g.params ++ dfvs'.take i) (peelAll nd).1.length)) := by
    rw [hleaf_eq, substBVars_mkAppN, List.map_append, List.map_map]; rfl
  rw [hsub_leaf_nf] at hleaf_sub_eq
  have hfn_sub_ref := exprEqPW_getAppFn hleaf_sub_eq
  rw [getAppFn_mkAppN] at hfn_sub_ref
  cases hfn_ref : leafRef.getAppFn with
  | const I_r usRef =>
    rw [hfn_ref] at hfn_sub_ref
    obtain ⟨hI_eq, husRef_len, husRef_ev⟩ := hfn_sub_ref
    subst hI_eq
    have hargs_sub_ref := exprEqPW_getAppArgs hleaf_sub_eq
    rw [getAppArgs_mkAppN] at hargs_sub_ref
    simp only [Expr.getAppArgs, List.nil_append] at hargs_sub_ref
    have halen_ref : leafRef.getAppArgs.length = ci_t.nPc + ci_t.nIdx := by
      rw [← hargs_sub_ref.length_eq, List.length_append, List.length_map, List.length_map,
        hconc_len, hidx_len]
    refine recFieldK53J_of_exprEqPW hback_wRef hmf_wRef hstrip_ref hfn_ref
      (husRef_len.symm.trans hus_len) (fun φ => (husRef_ev φ).symm.trans (hus_ev φ))
      halen_ref hds_len ?_
    intro p hp
    have hidx_l : p < ((concArgs_l.map (fun a => substBVars (ctxL.g.params ++ dfvs'.take i) (peelAll nd).1.length
        (a.liftLooseBVars (i + tl_c) 0))) ++
      idxArgs_l.map (substBVars (ctxL.g.params ++ dfvs'.take i) (peelAll nd).1.length)).length := by
      simp [hconc_len]; omega
    have hidx_r : p < leafRef.getAppArgs.length := by omega
    have hget := (list_forall₂_iff_getElem.mp hargs_sub_ref).2 p hidx_l hidx_r
    rw [List.getElem_append_left (by simp [hconc_len, hp]), List.getElem_map] at hget
    have hdvs_len : (dfvs'.take i).length = i := by simp [Nat.min_eq_left hi_le]
    have hcancel := substBVars_liftLooseBVars_gen (gParams := ctxL.g.params) (dvs := dfvs'.take i)
      (k := (peelAll nd).1.length) 0 (concArgs_l[p]'(hconc_len.symm ▸ hp)) (by
        have hlb := hconc_lb p hp
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hconc_len.symm ▸ hp), Option.getD_some] at hlb
        simpa [ctxL.hg_params_len] using hlb)
    simp only [Nat.add_zero, hdvs_len] at hcancel
    rw [show i + tl_c = (peelAll nd).1.length + i by omega, hcancel] at hget
    have h1 := hconc_ds p hp
    have hp_ds : p < ci_t.ds.length := hds_len.symm ▸ hp
    have hp_c : p < concArgs_l.length := hconc_len.symm ▸ hp
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_ds,
      List.getElem?_eq_getElem hp_c, List.getElem?_eq_getElem hidx_r, Option.getD_some] at h1 ⊢
    exact exprEqPW_trans h1 hget
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    rw [hfn_ref] at hfn_sub_ref; exact False.elim hfn_sub_ref

/-- Master field/return extraction from `CertTelePost` + `fieldsClassify`, discharging:
1. Per-field Arm 1 (`isRecField = none`, `ExprEqPW` to `pfDoms[i]`) vs Arm 2 (`ExprEqPW` to `pfNorm[i]`);
2. Return-type shape (`pfRet.getAppArgs.length`, index member-freeness, root parameter bvars);
3. For every `isRecField V flat i nd = some t`: `fieldCalls` alignment, `tele_mf`, `leaf_alen`,
   `leaf_idxmf`, `auxF_ok`, `auxT_ok`, and `RecFieldK53J`! -/
theorem certTelePost_extract_fields {J : JudgementsW .anon} {ctxL : CertRecLiftCtx J}
    {ctx : PosCtx .anon} {concTargets fvarTargets : List KExpr} {holeCls : Nat → Nat → Prop}
    {nF m_ret : Nat} {cur : KExpr} {ords : List Bool} {domNfs resArgs domNfs' : List KExpr}
    {fieldCalls : List ((Nat → Prop) × Nat)}
    {c_cls : Nat} {ci : TargetMajor .anon} {after pfRet : KExpr}
    {pfDoms pfNorm : List KExpr} {ri rm : List Nat}
    (hA : CertFrameAligned ctxL ctx concTargets fvarTargets holeCls)
    (hpost : CertTelePost ctxL ctx concTargets fvarTargets holeCls ctx.hi nF 0 m_ret cur ords domNfs resArgs domNfs' fieldCalls)
    (hc_lt : c_cls < ctxL.flat.length)
    (hci : ctxL.g.cls[c_cls]? = some ci)
    (hcur_after : ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets 0 0 cur)) after)
    (hfc : fieldsClassify ctxL.V ctxL.f ctxL.flat 0 0 after = some (pfDoms, ri, rm, pfRet, pfNorm))
    (hpfNorm_cr : ∀ nd ∈ pfNorm, nd.constsResolve ctxL.env = true)
    (hafter_keys : ∀ d ∈ pfDoms, d.hasFvar = false ∧
      RKeysAt ctxL.V ctxL.S_shift d ∧
      ∀ k, Binding.KeyIn k d → k ∉ ctxL.spec.memberNames → ∀ a, ctxL.V.addr k = some a → ctxL.S_before a)
    (hret_target : ∃ (us_r : List Level) (concArgs_r : List KExpr),
      concTargets.getD m_ret (.sort .zero) = Expr.mkAppN (.const ci.ind us_r) concArgs_r ∧
      concArgs_r.length = ci.nPc ∧
      ctx.holeAr m_ret = ci.nIdx ∧
      (c_cls < ctxL.spec.members.length → concArgs_r = certBvarsDesc ctxL.spec.nP ctxL.spec.nP)) :
    pfDoms.length = nF ∧
    (∀ i < nF,
      (isRecField ctxL.V ctxL.flat i (pfNorm.getD i default) = none ∧
        ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets i 0 (domNfs'.getD i default)))
          (pfDoms.getD i default)) ∨
      ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets i 0 (domNfs'.getD i default)))
        (pfNorm.getD i default)) ∧
    pfRet.getAppArgs.length = ci.nPc + ci.nIdx ∧
    (∀ a ∈ pfRet.getAppArgs.drop ci.nPc, exprMemberFree ctxL.spec.memberNames a = true) ∧
    (c_cls < ctxL.spec.members.length →
      pfRet.getAppArgs.take ctxL.spec.nP =
        (List.range ctxL.spec.nP).map fun p => .bvar (ctxL.spec.nP + pfDoms.length - 1 - p)) ∧
    (∀ i nd t, pfNorm[i]? = some nd → isRecField ctxL.V ctxL.flat i nd = some t →
      ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets i 0 (domNfs'.getD i default))) nd ∧
      ∃ hlt : t < ctxL.flat.length,
        let et := ctxL.flat[t]'hlt
        let ct := ctxL.g.cls.getD t default
        let leafR := (peelAll nd).2
        let tele := (peelAll nd).1.length
        (∃ callP : Nat → Prop, fieldCalls[i]? = some (callP, tele) ∧ callP t) ∧
        (∀ d ∈ (peelAll nd).1, exprMemberFree ctxL.spec.memberNames d = true) ∧
        leafR.getAppArgs.length = ct.nPc + ct.nIdx ∧
        (∀ a ∈ leafR.getAppArgs.drop ct.nPc, exprMemberFree ctxL.spec.memberNames a = true) ∧
        (et.aux = false →
          (∀ k_fn us_fn, leafR.getAppFn = .const k_fn us_fn →
            us_fn.length = et.levels.length ∧
            ∀ φ : LevelParam → Nat,
              (us_fn.map (invPosLevel (recLevelParams ctxL.bnl ctxL.off))).map (Level.eval φ) =
                ct.lvls.map (Level.eval φ)) ∧
          leafR.getAppArgs.take ct.nPc =
            (List.range ct.nPc).map fun p => .bvar (ctxL.spec.nP + i + tele - 1 - p)) ∧
        (et.aux = true → tele = 0 ∨ ∀ s ∈ et.params, s.looseBVarsBounded 0 = true) ∧
        (∀ dfvs' wRef nd0,
          i ≤ dfvs'.length →
          nd = shiftExpr ctxL.off nd0 →
          ExprEqPW wRef (substBVars (ctxL.g.params ++ dfvs'.take i) 0 nd0) →
          RecFieldK53J rulesJW ctxL.env ctxL.spec ctxL.memberSynTys ctxL.g.params ct tele wRef
            (uReplaceFVars (recNfBackMap ctxL.spec.nP ctx.hi fvarTargets dfvs') (domNfs'.getD i default)))) := by
  obtain ⟨hpfd_peel, hpfr_peel, hnorm_len, _, hwhnf_fc, _, _⟩ := fieldsClassify_spec 0 hfc
  have hlock := hpost.lockstep after (by simpa using hcur_after)
  obtain ⟨hdoms_len, hret_eq, hfield_step⟩ := hlock
  rw [← hpfd_peel] at hdoms_len
  rw [← hpfr_peel] at hret_eq
  have hnonaux_in_mn : ∀ e ∈ ctxL.flat, e.aux = false → ctxL.V.key e.addr ∈ ctxL.spec.memberNames := by
    intro e he haux
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
    have hlt_k : idx < ctxL.spec.members.length :=
      (ctxL.hflat_nonaux_lt idx hidx _ (List.getElem?_eq_getElem hidx)).mp haux
    obtain ⟨eF, heF, _, _, _, hkey, _⟩ := ctxL.hflat_member idx hlt_k
    have hflat_i := ctxL.flat_getElem? heF
    rw [List.getElem?_eq_getElem hidx, Option.some.injEq] at hflat_i
    rw [hflat_i, shiftFlatEntry, hkey]
    have hidx_mn : idx < ctxL.spec.memberNames.length := ctxL.hspec_k_len.symm ▸ hlt_k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_mn, Option.getD_some]
    exact List.getElem_mem hidx_mn
  -- Per-field Arm 1 vs Arm 2 disjunction
  have hper_field : ∀ i < nF,
      (isRecField ctxL.V ctxL.flat i (pfNorm.getD i default) = none ∧
        ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets i 0 (domNfs'.getD i default)))
          (pfDoms.getD i default)) ∨
      ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets i 0 (domNfs'.getD i default)))
        (pfNorm.getD i default) := by
    intro i hi
    have hi_d : i < pfDoms.length := hdoms_len.symm ▸ hi
    have hi_n : i < pfNorm.length := hnorm_len.symm ▸ hi_d
    have hstep := hfield_step i hi
    simp only [Nat.add_zero, Nat.add_sub_cancel_left, ← hpfd_peel] at hstep
    have hwhnf_i : whnfTele ctxL.V ctxL.f ctxL.f (pfDoms.getD i default) = some (pfNorm.getD i default) := by
      have hd_get := List.getElem?_eq_getElem hi_d
      have hn_get := List.getElem?_eq_getElem hi_n
      have hw := hwhnf_fc i _ _ hd_get hn_get
      simpa [List.getD_eq_getElem?_getD, hd_get, hn_get] using hw
    rcases hstep with ⟨hmf_d, heq_d⟩ | ⟨dom_conc, ws_c, hdom_c, hws_g, hnf_ws⟩
    · left
      refine ⟨?_, heq_d⟩
      have hd_mem : pfDoms.getD i default ∈ pfDoms := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_d, Option.getD_some]
        exact List.getElem_mem hi_d
      obtain ⟨hd_fv, -, hd_keys⟩ := hafter_keys _ hd_mem
      have hrk_d : RKeysAt ctxL.V ctxL.S_before (pfDoms.getD i default) :=
        rKeysAt_of_nonmember_in_S hd_fv hd_keys hmf_d
      have hrk_n : RKeysAt ctxL.V ctxL.S_before (pfNorm.getD i default) :=
        whnfTele_keys ctxL.hV_unfold_closed ctxL.f hrk_d hwhnf_i
      have hdisj_ex : ∀ k ∈ ctxL.spec.memberNames, ∃ a, ctxL.V.addr k = some a ∧ ¬ ctxL.S_before a := by
        intro k hk
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hk
        have hidx_k : idx < ctxL.spec.members.length := ctxL.hspec_k_len ▸ hidx
        obtain ⟨eF, heF, _, _, _, hkey, _⟩ := ctxL.hflat_member idx hidx_k
        have hidx_fl : idx < ctxL.flat.length := by have := ctxL.hspec_k_le; omega
        have hka : ctxL.V.addr (ctxL.V.key eF.addr) = some eF.addr := by
          simpa [shiftFlatEntry] using ctxL.hV_key_addr idx hidx_fl _ (ctxL.flat_getElem? heF)
        have hget_k : ctxL.spec.memberNames[idx]'hidx = ctxL.V.key eF.addr := by
          rw [hkey, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
        rw [hget_k]
        exact ⟨eF.addr, hka, ctxL.hV_disj _ (hget_k ▸ List.getElem_mem hidx) eF.addr hka⟩
      have hmf_n : exprMemberFree ctxL.spec.memberNames (pfNorm.getD i default) = true :=
        exprMemberFree_of_rKeysAt hdisj_ex hrk_n
      have hn_mem : pfNorm.getD i default ∈ pfNorm := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_n, Option.getD_some]
        exact List.getElem_mem hi_n
      exact isRecField_none_of_exprMemberFree ctxL.hV_addr_key hnonaux_in_mn ctxL.hflat_aux_mentions (hpfNorm_cr _ hn_mem) hmf_n
    · right
      have hd_mem : pfDoms.getD i default ∈ pfDoms := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_d, Option.getD_some]
        exact List.getElem_mem hi_d
      have hrk_dom : RKeysAt ctxL.V ctxL.S_shift dom_conc := by
        have hrk_d := (hafter_keys _ hd_mem).2.1
        have hfv_d := (hafter_keys _ hd_mem).1
        have hkey_eq : ∀ (e₁ e₂ : KExpr), e₂.hasFvar = false → ExprEqPW e₁ e₂ →
            ∀ k, Binding.KeyIn k e₁ → Binding.KeyIn k e₂ := by
          intro e₁
          induction e₁ with
          | bvar _ | sort _ | lit _ => intro _ _ _ _ hk; cases hk
          | fvar _ _ =>
            intro e₂ hfv h _ _
            cases e₂ with
            | fvar _ _ => cases hfv
            | _ => exact False.elim h
          | const _ _ =>
            intro e₂ _ h k hk
            cases e₂ with
            | const _ _ => cases hk; rw [h.1]; exact .const _
            | _ => exact False.elim h
          | app _ _ ihf iha =>
            intro e₂ hfv h k hk
            cases e₂ with
            | app _ _ =>
              simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
              cases hk with
              | appFn h' => exact .appFn (ihf _ hfv.1 h.1 k h')
              | appArg h' => exact .appArg (iha _ hfv.2 h.2 k h')
            | _ => exact False.elim h
          | lam _ _ _ iht ihb =>
            intro e₂ hfv h k hk
            cases e₂ with
            | lam _ _ _ =>
              simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
              cases hk with
              | lamTy h' => exact .lamTy (iht _ hfv.1 h.1 k h')
              | lamBody h' => exact .lamBody (ihb _ hfv.2 h.2.1 k h')
            | _ => exact False.elim h
          | forallE _ _ _ iht ihb =>
            intro e₂ hfv h k hk
            cases e₂ with
            | forallE _ _ _ =>
              simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
              cases hk with
              | allTy h' => exact .allTy (iht _ hfv.1 h.1 k h')
              | allBody h' => exact .allBody (ihb _ hfv.2 h.2.1 k h')
            | _ => exact False.elim h
          | letE _ _ _ _ iht ihv ihb =>
            intro e₂ hfv h k hk
            cases e₂ with
            | letE _ _ _ _ =>
              simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
              cases hk with
              | letTy h' => exact .letTy (iht _ hfv.1.1 h.1 k h')
              | letVal h' => exact .letVal (ihv _ hfv.1.2 h.2.1 k h')
              | letBody h' => exact .letBody (ihb _ hfv.2 h.2.2 k h')
            | _ => exact False.elim h
          | proj _ _ _ ih =>
            intro e₂ hfv h k hk
            cases e₂ with
            | proj _ _ e₂' =>
              cases hk with
              | proj => rw [h.1]; exact .proj _ _
              | projBody h' => exact .projBody (ih e₂' hfv h.2.2 k h')
            | _ => exact False.elim h
        intro k hk a ha
        exact hrk_d k (hkey_eq _ _ hfv_d hdom_c k ((keyIn_shiftExpr ctxL.off k dom_conc).mpr hk)) a ha
      obtain ⟨a, ha⟩ := ctxL.hWsGoal dom_conc ws_c hws_g
      obtain ⟨w2, hw2, hw2_eq⟩ := whnfTele_shiftExpr ctxL.hV_shift_closed ctxL.hV_unfold_shift
        ctxL.hV_unfold a hrk_dom ha
      have hws_eq := whnfTele_exprEqPW_unique ctxL.hV_unfold hdom_c hw2 hwhnf_i
      exact exprEqPW_trans hnf_ws (exprEqPW_trans hw2_eq hws_eq)
  -- Return type properties from `hret_eq`
  obtain ⟨us_r, concArgs_r, hret_ct, hret_clen, hret_ar, hret_root⟩ := hret_target
  have hret_sub : certSubstHoles ctxL.spec.nP ctx.hi concTargets nF 0
      (Expr.mkAppN (.fvar (ctxL.spec.nP + m_ret) (.sort .zero)) resArgs) =
      Expr.mkAppN (.const ci.ind us_r)
        (concArgs_r.map (·.liftLooseBVars nF 0) ++
          resArgs.map (certSubstHoles ctxL.spec.nP ctx.hi concTargets nF 0)) := by
    rw [certSubstHoles_mkAppN]
    have hhi_m : ctxL.spec.nP + m_ret < ctx.hi := by rw [hA.hi_eq]; have := hpost.m_lt; omega
    simp only [certSubstHoles, show ¬ (ctxL.spec.nP + m_ret < ctxL.spec.nP) by omega,
      hhi_m, ↓reduceIte, Nat.add_sub_cancel_left, Nat.zero_add, hret_ct,
      liftLooseBVars_mkAppN, Expr.liftLooseBVars, ← mkAppN_append]
  have hret_shift_eq : ExprEqPW
      (Expr.mkAppN (.const ci.ind (us_r.map (shiftLevel ctxL.off)))
        ((concArgs_r.map (fun a => shiftExpr ctxL.off (a.liftLooseBVars nF 0))) ++
          resArgs.map (fun a => shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets nF 0 a))))
      pfRet := by
    simp only [Nat.add_zero, Nat.add_sub_cancel_left] at hret_eq
    rw [hret_sub] at hret_eq
    have hsh_mk : ∀ (f : KExpr) (xs : List KExpr),
        shiftExpr ctxL.off (Expr.mkAppN f xs) =
          Expr.mkAppN (shiftExpr ctxL.off f) (xs.map (shiftExpr ctxL.off)) := by
      intro f xs
      induction xs generalizing f with
      | nil => rfl
      | cons a rest ih => simp [Expr.mkAppN, ih (.app f a), shiftExpr]
    rw [hsh_mk, List.map_append, List.map_map, List.map_map] at hret_eq
    exact hret_eq
  have hret_args_eq := exprEqPW_getAppArgs hret_shift_eq
  rw [getAppArgs_mkAppN] at hret_args_eq
  simp only [Expr.getAppArgs, List.nil_append] at hret_args_eq
  have hret_alen : pfRet.getAppArgs.length = ci.nPc + ci.nIdx := by
    rw [← hret_args_eq.length_eq, List.length_append, List.length_map, List.length_map,
      hret_clen, hpost.res_len, hret_ar]
  have hret_idxmf : ∀ a ∈ pfRet.getAppArgs.drop ci.nPc, exprMemberFree ctxL.spec.memberNames a = true := by
    intro a ha
    obtain ⟨q, hq_lt, rfl⟩ := List.mem_iff_getElem.mp ha
    have hq_res : q < resArgs.length := by
      rw [List.length_drop, hret_alen] at hq_lt
      rw [hpost.res_len, hret_ar]; omega
    have hidx_l : ci.nPc + q < ((concArgs_r.map (fun a => shiftExpr ctxL.off (a.liftLooseBVars nF 0))) ++
        resArgs.map (fun a => shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets nF 0 a))).length := by
      simp [hret_clen]; omega
    have hidx_r : ci.nPc + q < pfRet.getAppArgs.length := by
      rw [hret_alen, ← hret_ar, ← hpost.res_len]; omega
    have hget := (list_forall₂_iff_getElem.mp hret_args_eq).2 (ci.nPc + q) hidx_l hidx_r
    rw [List.getElem_append_right (by simp [hret_clen])] at hget
    simp only [List.length_map, hret_clen, Nat.add_sub_cancel_left, List.getElem_map] at hget
    rw [List.getElem_drop]
    rw [← exprEqPW_exprMemberFree ctxL.spec.memberNames hget, exprMemberFree_shiftExpr]
    exact certSubstHoles_memberFree_of_noFvarIn 0 _
      (hpost.res_mf _ (List.getElem_mem hq_res)) (hpost.res_noFvar _ (List.getElem_mem hq_res))
  have hret_par : c_cls < ctxL.spec.members.length →
      pfRet.getAppArgs.take ctxL.spec.nP =
        (List.range ctxL.spec.nP).map fun p => .bvar (ctxL.spec.nP + pfDoms.length - 1 - p) := by
    intro hc_mem
    have hc_args := hret_root hc_mem
    obtain ⟨eF, ci', indD, heF, hci', _, _, _, _, _, _, hauxF, _⟩ := ctxL.hflat_entry c_cls hc_lt
    have hci_eq : ci = ci' := Option.some.inj (hci.symm.trans hci'); subst hci_eq
    have heF_aux : eF.aux = false := by
      have hfl := ctxL.flat_getElem? heF
      exact (ctxL.hflat_nonaux_lt c_cls hc_lt _ hfl).mpr hc_mem
    have hnPc_eq : ci.nPc = ctxL.spec.nP := (hauxF heF_aux).1
    apply List.ext_getElem
    · simp [hret_alen, hnPc_eq]
    · intro p h1 h2
      have hp_lt : p < ctxL.spec.nP := by simp at h2; exact h2
      have hidx_l : p < ((concArgs_r.map (fun a => shiftExpr ctxL.off (a.liftLooseBVars nF 0))) ++
          resArgs.map (fun a => shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets nF 0 a))).length := by
        simp [hret_clen, hnPc_eq]; omega
      have hidx_r : p < pfRet.getAppArgs.length := by omega
      have hget := (list_forall₂_iff_getElem.mp hret_args_eq).2 p hidx_l hidx_r
      rw [List.getElem_append_left (by simp [hret_clen, hnPc_eq, hp_lt]), List.getElem_map] at hget
      have hcb_get : concArgs_r[p]'(by omega) = .bvar (ctxL.spec.nP - 1 - p) := by
        have h3 := certBvarsDesc_getElem? ctxL.spec.nP ctxL.spec.nP p hp_lt
        rw [← hc_args, List.getElem?_eq_getElem (by omega)] at h3
        exact Option.some.inj h3
      rw [hcb_get] at hget
      simp only [Expr.liftLooseBVars, Nat.zero_le, ↓reduceIte, shiftExpr] at hget
      simp only [List.getElem_take, List.getElem_map, List.getElem_range]
      cases hpf : pfRet.getAppArgs[p]'hidx_r with
      | bvar j =>
        rw [hpf] at hget
        simp only [ExprEqPW] at hget
        congr 1; omega
      | _ => rw [hpf] at hget; exact False.elim hget
  refine ⟨hdoms_len, hper_field, hret_alen, hret_idxmf, hret_par, ?_⟩
  -- Per-recursive-field extraction (`isRecField = some t`)
  intro i nd t hnd_get hir
  have hi_n : i < pfNorm.length := (List.getElem?_eq_some_iff.mp hnd_get).1
  have hi_nF : i < nF := by omega
  have hnd_getD : pfNorm.getD i default = nd := by rw [List.getD_eq_getElem?_getD, hnd_get]; rfl
  have hnf_nd : ExprEqPW
      (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets i 0 (domNfs'.getD i default)))
      nd := by
    rcases hper_field i hi_nF with ⟨hnone, _⟩ | hok
    · rw [hnd_getD, hir] at hnone; cases hnone
    · rwa [hnd_getD] at hok
  obtain ⟨calleeCls, tl_c, hcall_get, hnf_lb, hnf_fv, hnf_mf, bs_nf, leaf_nf, hstrip_nf, hbs_mf, hleaf_case⟩ :=
    hpost.field_post i hi_nF
  simp only [Nat.zero_add, Nat.add_sub_cancel_left] at hstrip_nf hleaf_case
  -- Unpack `isRecField = some t`
  have hir_copy := hir
  unfold isRecField at hir_copy
  cases hfn_r : (peelAll nd).2.getAppFn with
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    rw [hfn_r] at hir_copy; cases hir_copy
  | const k_fn us_fn =>
    rw [hfn_r] at hir_copy; dsimp only at hir_copy
    cases ha_fn : ctxL.V.addr k_fn with
    | none => rw [ha_fn] at hir_copy; cases hir_copy
    | some a_fn =>
      rw [ha_fn] at hir_copy
      have hfind := List.findIdx?_eq_some_iff_getElem.mp hir_copy
      have ht_lt : t < ctxL.flat.length := hfind.1
      have hpred := hfind.2.1
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hpred
      set et := ctxL.flat[t]'ht_lt
      have het_get : ctxL.flat[t]? = some et := List.getElem?_eq_getElem ht_lt
      -- `leaf_nf` cannot be member-free (else `nd` is member-free, contradicting `hir`)
      rcases hleaf_case with hleaf_mf | ⟨cKey, us_l, concArgs_l, idxArgs_l, hleaf_eq, hidx_mf, hconc_ok, hcallee_case⟩
      · exfalso
        have hcert_mf : exprMemberFree ctxL.spec.memberNames
            (certSubstHoles ctxL.spec.nP ctx.hi concTargets i 0 (domNfs'.getD i default)) = true := by
          have hgo : ∀ (n : Nat) (e r : KExpr) (bs : List (KExpr × BinderMeta)),
              e.stripPis n = some (bs, r) →
              (∀ b ∈ bs, exprMemberFree ctxL.spec.memberNames b.1 = true) →
              exprMemberFree ctxL.spec.memberNames r = true →
              exprMemberFree ctxL.spec.memberNames e = true := by
            intro n
            induction n with
            | zero =>
              intro e r bs hs _ hr
              simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs; exact hr
            | succ n' ih =>
              intro e r bs hs hbs hr
              cases e with
              | forallE d b m =>
                simp only [Expr.stripPis, Option.map_eq_some_iff] at hs
                obtain ⟨⟨bs', r'⟩, hs', hp⟩ := hs
                injection hp with h1 h2; subst h1 h2
                simp only [exprMemberFree, Bool.and_eq_true]
                exact ⟨hbs _ (List.mem_cons_self ..),
                  ih b r' bs' hs' (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) hr⟩
              | _ => cases hs
          exact hgo tl_c _ leaf_nf bs_nf hstrip_nf hbs_mf hleaf_mf
        have hnd_mf : exprMemberFree ctxL.spec.memberNames nd = true := by
          rw [← exprEqPW_exprMemberFree ctxL.spec.memberNames hnf_nd, exprMemberFree_shiftExpr]
          exact hcert_mf
        have hnone := isRecField_none_of_exprMemberFree (i := i) ctxL.hV_addr_key hnonaux_in_mn ctxL.hflat_aux_mentions (hpfNorm_cr nd (List.mem_of_getElem? hnd_get)) hnd_mf
        rw [hir] at hnone; cases hnone
      · -- Hole/Cont leaf: `leaf_nf = mkAppN (.const cKey us_l) (...)`, NOT a `forallE`!
        have hstrip_sh := stripPis_shiftExpr ctxL.off tl_c _ bs_nf leaf_nf hstrip_nf
        have hleaf_sh : shiftExpr ctxL.off leaf_nf =
            Expr.mkAppN (.const cKey (us_l.map (shiftLevel ctxL.off)))
              ((concArgs_l.map (fun a => shiftExpr ctxL.off (a.liftLooseBVars (i + tl_c) 0))) ++
                idxArgs_l.map (shiftExpr ctxL.off)) := by
          rw [hleaf_eq]
          have hsh_mk : ∀ (f : KExpr) (xs : List KExpr),
              shiftExpr ctxL.off (Expr.mkAppN f xs) =
                Expr.mkAppN (shiftExpr ctxL.off f) (xs.map (shiftExpr ctxL.off)) := by
            intro f xs
            induction xs generalizing f with
            | nil => rfl
            | cons a rest ih => simp [Expr.mkAppN, ih (.app f a), shiftExpr]
          rw [hsh_mk, List.map_append, List.map_map]
          rfl
        have hpeel_sh := stripPis_eq_peelAll_of_not_forallE tl_c _ _ _ hstrip_sh (by
          rw [hleaf_sh]; exact mkAppN_ne_forallE _ _ _)
        obtain ⟨hpeel_doms_eq, hpeel_leaf_eq⟩ := exprEqPW_peelAll hnf_nd
        have htl_eq : tl_c = (peelAll nd).1.length := by
          rw [← hpeel_doms_eq.length_eq]; exact hpeel_sh.2.2
        have hleaf_eqpw : ExprEqPW (shiftExpr ctxL.off leaf_nf) (peelAll nd).2 := by
          rwa [hpeel_sh.2.1] at hpeel_leaf_eq
        rw [hleaf_sh] at hleaf_eqpw
        have hfn_eqpw := exprEqPW_getAppFn hleaf_eqpw
        rw [getAppFn_mkAppN, hfn_r] at hfn_eqpw
        obtain ⟨hcKey_eq, hus_l_len, hus_l_ev⟩ := hfn_eqpw
        have hargs_eqpw := exprEqPW_getAppArgs hleaf_eqpw
        rw [getAppArgs_mkAppN] at hargs_eqpw
        simp only [Expr.getAppArgs, List.nil_append] at hargs_eqpw
        -- `tele_mf`: every binder domain of `peelAll nd` is member-free
        have htele_mf : ∀ d ∈ (peelAll nd).1, exprMemberFree ctxL.spec.memberNames d = true := by
          intro d hd
          obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
          have hq_l : q < (peelAll (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets i 0
              (domNfs'.getD i default)))).1.length := hpeel_doms_eq.length_eq.symm ▸ hq
          have hget := (list_forall₂_iff_getElem.mp hpeel_doms_eq).2 q hq_l hq
          rw [← exprEqPW_exprMemberFree ctxL.spec.memberNames hget]
          have hmem_l : (peelAll (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets i 0
              (domNfs'.getD i default)))).1[q]'hq_l ∈
              (bs_nf.map fun p => (shiftExpr ctxL.off p.1, { p.2 with pw := shiftPW ctxL.off p.2.pw })).map Prod.fst := by
            rw [← hpeel_sh.1]; exact List.getElem_mem hq_l
          rw [List.map_map] at hmem_l
          obtain ⟨b, hb, hb_eq⟩ := List.mem_map.mp hmem_l
          rw [← hb_eq, Function.comp_apply, exprMemberFree_shiftExpr]
          exact hbs_mf b hb
        obtain ⟨eF_t, ci_t, indD_t, heF_t, hci_t, _, hci_ind, hci_nPc, hci_nIdx, hci_lvls, hlv_t_lpd, hauxF_t, hauxT_t⟩ :=
          ctxL.hflat_entry t ht_lt
        have het_eq_sh : et = shiftFlatEntry ctxL.off eF_t := by
          have h := ctxL.flat_getElem? heF_t
          rw [het_get, Option.some.injEq] at h; exact h
        have hct_eq : ctxL.g.cls.getD t default = ci_t := by
          rw [List.getD_eq_getElem?_getD, hci_t]; rfl
        have hk_fn_eq : k_fn = ctxL.V.key et.addr := by
          have hk_st : (ctxL.env.find? k_fn).isSome = true := by
            have h := constsResolve_getAppFn_cl (constsResolve_peelAll_cl (hpfNorm_cr nd (List.mem_of_getElem? hnd_get)))
            rw [hfn_r] at h; simpa [Expr.constsResolve] using h
          rw [ctxL.hV_addr_key k_fn a_fn hk_st ha_fn, ← hpred.1]
        have hkey_cKey : ctxL.V.key et.addr = cKey := hk_fn_eq.symm.trans hcKey_eq.symm
        -- Case split: root hole vs container hole/cont
        rcases hcallee_case with ⟨m, hm_k, hcKey_m, hus_m, hconc_m, hidx_m, hcall_m⟩ | ⟨hcKey_nm, hdims_c, hcall_cont⟩
        · -- Root hole `m < k`
          obtain ⟨eF_m, heF_m, heFm_aux, _, heFm_lvls, heFm_key, heFm_uniq⟩ := ctxL.hflat_member m hm_k
          have ha_m : ctxL.V.addr (ctxL.V.key eF_m.addr) = some eF_m.addr := by
            have hm_fl : m < ctxL.flat.length := by have := ctxL.hspec_k_le; omega
            have hfl_m := ctxL.flat_getElem? heF_m
            simpa [shiftFlatEntry] using ctxL.hV_key_addr m hm_fl _ hfl_m
          have ht_eq_m : t = m := by
            have h1 : ctxL.V.addr cKey = some eF_m.addr := by rw [hcKey_m, ← heFm_key]; exact ha_m
            rw [hcKey_eq, ha_fn, Option.some.injEq] at h1
            exact heFm_uniq t ht_lt et het_get (hpred.1.trans h1)
          subst ht_eq_m
          have heFt_aux : eF_t.aux = false := by
            have := Option.some.inj (heF_t.symm.trans heF_m); rw [this]; exact heFm_aux
          have het_aux : et.aux = false := by rw [het_eq_sh, shiftFlatEntry, heFt_aux]
          have hci_nPc_nP : ci_t.nPc = ctxL.spec.nP := (hauxF_t heFt_aux).1
          have hci_nIdx_m : ci_t.nIdx = ctxL.spec.memberNIdxs.getD t 0 := by
            rw [hci_nIdx, (hauxF_t heFt_aux).2.2]
          have hleaf_alen : (peelAll nd).2.getAppArgs.length = ci_t.nPc + ci_t.nIdx := by
            rw [← hargs_eqpw.length_eq, List.length_append, List.length_map, List.length_map,
              hconc_m, certBvarsDesc_length, hidx_m, hci_nPc_nP, hci_nIdx_m]
          have hleaf_idxmf : ∀ a ∈ (peelAll nd).2.getAppArgs.drop ci_t.nPc,
              exprMemberFree ctxL.spec.memberNames a = true := by
            intro a ha
            obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp ha
            have hq_i : q < idxArgs_l.length := by
              simp only [List.length_drop, hleaf_alen, hidx_m, hci_nIdx_m] at hq ⊢; omega
            have hidx_l : ci_t.nPc + q < ((concArgs_l.map (fun a => shiftExpr ctxL.off (a.liftLooseBVars (i + tl_c) 0))) ++
                idxArgs_l.map (shiftExpr ctxL.off)).length := by
              simp [hconc_m, certBvarsDesc_length, hci_nPc_nP]; omega
            have hidx_r : ci_t.nPc + q < (peelAll nd).2.getAppArgs.length := by omega
            have hget := (list_forall₂_iff_getElem.mp hargs_eqpw).2 (ci_t.nPc + q) hidx_l hidx_r
            rw [List.getElem_append_right (by simp [hconc_m, certBvarsDesc_length, hci_nPc_nP])] at hget
            simp only [List.length_map, hconc_m, certBvarsDesc_length, hci_nPc_nP,
              Nat.add_sub_cancel_left, List.getElem_map] at hget
            rw [List.getElem_drop]
            simp only [hci_nPc_nP]
            rw [← exprEqPW_exprMemberFree ctxL.spec.memberNames hget,
              exprMemberFree_shiftExpr]
            exact hidx_mf _ (List.getElem_mem hq_i)
          have hleaf_par : (peelAll nd).2.getAppArgs.take ci_t.nPc =
              (List.range ci_t.nPc).map fun p => .bvar (ctxL.spec.nP + i + (peelAll nd).1.length - 1 - p) := by
            apply List.ext_getElem
            · simp [hleaf_alen]
            · intro p h1 h2
              have hp_nP : p < ctxL.spec.nP := by simp [hci_nPc_nP] at h2; exact h2
              have hidx_l : p < ((concArgs_l.map (fun a => shiftExpr ctxL.off (a.liftLooseBVars (i + tl_c) 0))) ++
                  idxArgs_l.map (shiftExpr ctxL.off)).length := by
                simp [hconc_m, certBvarsDesc_length]; omega
              have hidx_r : p < (peelAll nd).2.getAppArgs.length := by omega
              have hget := (list_forall₂_iff_getElem.mp hargs_eqpw).2 p hidx_l hidx_r
              rw [List.getElem_append_left (by simp [hconc_m, certBvarsDesc_length, hp_nP]),
                List.getElem_map] at hget
              have hcb_get : concArgs_l[p]'(by rw [hconc_m, certBvarsDesc_length]; exact hp_nP) =
                  .bvar (ctxL.spec.nP - 1 - p) := by
                have h3 := certBvarsDesc_getElem? ctxL.spec.nP ctxL.spec.nP p hp_nP
                rw [← hconc_m, List.getElem?_eq_getElem (by rw [hconc_m, certBvarsDesc_length]; exact hp_nP)] at h3
                exact Option.some.inj h3
              rw [hcb_get] at hget
              simp only [Expr.liftLooseBVars, Nat.zero_le, ↓reduceIte, shiftExpr] at hget
              simp only [List.getElem_take, List.getElem_map, List.getElem_range]
              cases hpa : (peelAll nd).2.getAppArgs[p]'hidx_r with
              | bvar j =>
                rw [hpa] at hget; simp only [ExprEqPW] at hget
                congr 1; omega
              | _ => rw [hpa] at hget; exact False.elim hget
          have hlvls_et : et.levels = us_l.map (shiftLevel ctxL.off) := by
            have := Option.some.inj (heF_t.symm.trans heF_m)
            rw [het_eq_sh, shiftFlatEntry, this, heFm_lvls, hus_m]
          have hlvls_ci : ci_t.lvls = us_l := by
            have := Option.some.inj (heF_t.symm.trans heF_m)
            rw [hci_lvls, this, heFm_lvls, hus_m]
          refine ⟨hnf_nd, ht_lt, ⟨calleeCls, htl_eq ▸ hcall_get, hcall_m⟩, htele_mf,
            hct_eq ▸ hleaf_alen, hct_eq ▸ hleaf_idxmf, ?_, ?_, ?_⟩
          · intro _
            refine ⟨fun k' us' hfn' => ?_, hct_eq ▸ hleaf_par⟩
            rw [hfn_r] at hfn'; injection hfn' with _ hus'; subst hus'
            refine ⟨by rw [hlvls_et]; exact hus_l_len.symm, ?_⟩
            rw [hct_eq, hlvls_ci]
            exact eval_invPosLevel_eq_of_shiftLevel_eval ctxL.hoff
              (by rw [← hlvls_ci, hci_lvls]; exact hlv_t_lpd) hus_l_ev
          · intro hbad; rw [het_aux] at hbad; cases hbad
          · -- `RecFieldK53J` for root target `t < k`
            intro dfvs' wRef nd0 hi_le hnd_sh hwRef_eq
            have hmf_nd : exprMemberFree ctxL.spec.memberNames nd = false := by
              cases hmf : exprMemberFree ctxL.spec.memberNames nd with
              | false => rfl
              | true =>
                have hnone := isRecField_none_of_exprMemberFree (i := i) ctxL.hV_addr_key hnonaux_in_mn ctxL.hflat_aux_mentions (hpfNorm_cr nd (List.mem_of_getElem? hnd_get)) hmf
                rw [hir] at hnone; cases hnone
            rw [hct_eq]
            refine recFieldK53J_of_leaf_nf hA hi_le hnf_lb (by simpa [Nat.add_comm] using hnf_fv)
              hnf_nd hnd_sh hwRef_eq htl_eq (hpeel_sh.2.1 ▸ hpeel_leaf_eq)
              (by rw [hleaf_eq, hci_ind, ← hkey_cKey, het_eq_sh]; rfl)
              (by rw [hlvls_ci]) (fun _ => by rw [hlvls_ci])
              (by rw [hconc_m, certBvarsDesc_length, hci_nPc_nP])
              (by rw [hidx_m, hci_nIdx_m])
              (by rw [(hauxF_t heFt_aux).2.1, ctxL.hg_params_len, hci_nPc_nP])
              (fun p hp => (hconc_ok p (by rw [hconc_m, certBvarsDesc_length, ← hci_nPc_nP]; exact hp)).1)
              (fun p hp => by
                have hp_nP : p < ctxL.spec.nP := hci_nPc_nP ▸ hp
                rw [(hauxF_t heFt_aux).2.1, hconc_m, List.getD_eq_getElem?_getD,
                  List.getD_eq_getElem?_getD,
                  certBvarsDesc_getElem? ctxL.spec.nP ctxL.spec.nP p hp_nP, Option.getD_some]
                simp only [substBVars, Nat.zero_le, Nat.zero_add, true_and,
                  ctxL.hg_params_len, show ctxL.spec.nP - 1 - p < ctxL.spec.nP by omega, ↓reduceIte]
                have hidx : ctxL.spec.nP - 1 - (ctxL.spec.nP - 1 - p) = p := by omega
                rw [hidx, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (ctxL.hg_params_len.symm ▸ hp_nP)]
                exact ExprEqPW.refl _)
              hmf_nd
        · -- Container hole/cont (`cKey ∉ spec.memberNames`)
          have het_aux : et.aux = true := by
            cases hax : et.aux with
            | true => rfl
            | false =>
              exfalso
              have hmem := hnonaux_in_mn et (List.getElem_mem ht_lt) hax
              rw [hkey_cKey] at hmem
              have hbad := List.contains_iff_mem.mpr hmem
              rw [hcKey_nm] at hbad; cases hbad
          have heFt_aux : eF_t.aux = true := by rw [het_eq_sh, shiftFlatEntry] at het_aux; exact het_aux
          rw [het_aux] at hpred
          rcases hpred.2 with hbad | ⟨hsp, hlv_eq⟩
          · cases hbad
          · have hdims := hdims_c t ht_lt et het_get hkey_cKey
            rw [hct_eq] at hdims
            have hparams_len_eq : et.params.length = ci_t.nPc := by
              rw [het_eq_sh, shiftFlatEntry, List.length_map, (hauxT_t heFt_aux).1, hci_nPc]
            have hconc_len : concArgs_l.length = et.params.length := hdims.1.trans hparams_len_eq.symm
            have hparams_lb : ∀ s ∈ et.params, s.looseBVarsBounded ctxL.spec.nP = true := by
              intro s hs
              rw [het_eq_sh, shiftFlatEntry] at hs
              obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
              rw [shiftExpr_looseBVarsBounded]
              exact ((hauxT_t heFt_aux).2.1 s0 hs0).2.1
            have hleaf_alen : (peelAll nd).2.getAppArgs.length = ci_t.nPc + ci_t.nIdx := by
              rw [← hargs_eqpw.length_eq, List.length_append, List.length_map, List.length_map,
                hdims.1, hdims.2]
            have hleaf_sp := specPrefix_aux_implies_tl_zero_or_closed
              (ctxL.hflat_aux_mentions et (List.getElem_mem ht_lt) het_aux)
              hparams_lb hconc_len hconc_ok hsp (fun p hp => by
                have hp_c : p < concArgs_l.length := hconc_len.symm ▸ hp
                have hidx_l : p < ((concArgs_l.map (fun a => shiftExpr ctxL.off (a.liftLooseBVars (i + tl_c) 0))) ++
                    idxArgs_l.map (shiftExpr ctxL.off)).length := by simp; omega
                have hidx_r : p < (peelAll nd).2.getAppArgs.length := by omega
                have hget := (list_forall₂_iff_getElem.mp hargs_eqpw).2 p hidx_l hidx_r
                rw [List.getElem_append_left (by simp [hp_c]), List.getElem_map] at hget
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hp_c, List.getElem?_eq_getElem hidx_r,
                  Option.getD_some, Option.getD_some, Nat.add_comm]
                exact hget)
            have hus_ev_et : ∀ φ : LevelParam → Nat,
                (us_l.map (shiftLevel ctxL.off)).map (Level.eval φ) = et.levels.map (Level.eval φ) := by
              intro φ; rw [hlv_eq]; exact hus_l_ev φ
            have hus_len_et : us_l.length = et.levels.length := by
              rw [hlv_eq]; simpa using hus_l_len
            have hcall_t : calleeCls t :=
              hcall_cont t ht_lt et het_get het_aux hkey_cKey hus_len_et hus_ev_et hconc_len hleaf_sp.2.2
            have hleaf_idxmf : ∀ a ∈ (peelAll nd).2.getAppArgs.drop ci_t.nPc,
                exprMemberFree ctxL.spec.memberNames a = true := by
              intro a ha
              obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp ha
              have hq_i : q < idxArgs_l.length := by
                simp only [List.length_drop, hleaf_alen, hdims.2] at hq ⊢; omega
              have hidx_l : ci_t.nPc + q < ((concArgs_l.map (fun a => shiftExpr ctxL.off (a.liftLooseBVars (i + tl_c) 0))) ++
                  idxArgs_l.map (shiftExpr ctxL.off)).length := by simp [hdims.1]; omega
              have hidx_r : ci_t.nPc + q < (peelAll nd).2.getAppArgs.length := by omega
              have hget := (list_forall₂_iff_getElem.mp hargs_eqpw).2 (ci_t.nPc + q) hidx_l hidx_r
              rw [List.getElem_append_right (by simp [hdims.1])] at hget
              simp only [List.length_map, hdims.1, Nat.add_sub_cancel_left, List.getElem_map] at hget
              rw [List.getElem_drop, ← exprEqPW_exprMemberFree ctxL.spec.memberNames hget,
                exprMemberFree_shiftExpr]
              exact hidx_mf _ (List.getElem_mem hq_i)
            refine ⟨hnf_nd, ht_lt, ⟨calleeCls, htl_eq ▸ hcall_get, hcall_t⟩, htele_mf,
              hct_eq ▸ hleaf_alen, hct_eq ▸ hleaf_idxmf,
              (fun hbad => by rw [het_aux] at hbad; cases hbad),
              (fun _ => htl_eq ▸ hleaf_sp.2.1), ?_⟩
            -- `RecFieldK53J` for container target `t ≥ k`
            intro dfvs' wRef nd0 hi_le hnd_sh hwRef_eq
            have hmf_nd : exprMemberFree ctxL.spec.memberNames nd = false := by
              cases hmf : exprMemberFree ctxL.spec.memberNames nd with
              | false => rfl
              | true =>
                have hnone := isRecField_none_of_exprMemberFree (i := i) ctxL.hV_addr_key hnonaux_in_mn ctxL.hflat_aux_mentions (hpfNorm_cr nd (List.mem_of_getElem? hnd_get)) hmf
                rw [hir] at hnone; cases hnone
            have hus_len_ci : us_l.length = ci_t.lvls.length := by
              rw [hci_lvls]; simpa [het_eq_sh, shiftFlatEntry] using hus_len_et
            have hus_ev_ci : ∀ φ : LevelParam → Nat, us_l.map (Level.eval φ) = ci_t.lvls.map (Level.eval φ) := by
              intro φ
              rw [hci_lvls]
              apply List.ext_getElem
              · simp [hci_lvls] at hus_len_ci; simp [hus_len_ci]
              · intro r h1 h2
                simp only [List.length_map] at h1 h2
                simp only [List.getElem_map]
                apply eval_eq_of_shiftLevel ctxL.off
                intro ψ
                have hev := hus_ev_et ψ
                rw [het_eq_sh, shiftFlatEntry] at hev
                have hget := congrArg (fun l => l[r]?) hev
                simp only [List.getElem?_map, List.getElem?_eq_getElem h1,
                  List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] at hget
                exact hget
            have hds_len_ci : ci_t.ds.length = ci_t.nPc := by
              rw [(hauxT_t heFt_aux).2.2, List.length_map, (hauxT_t heFt_aux).1, hci_nPc]
            rw [hct_eq]
            refine recFieldK53J_of_leaf_nf hA hi_le hnf_lb (by simpa [Nat.add_comm] using hnf_fv)
              hnf_nd hnd_sh hwRef_eq htl_eq (hpeel_sh.2.1 ▸ hpeel_leaf_eq)
              (by rw [hleaf_eq, hci_ind, ← hkey_cKey, het_eq_sh]; rfl)
              hus_len_ci hus_ev_ci hdims.1 hdims.2 hds_len_ci
              (fun p hp => (hconc_ok p (hdims.1.symm ▸ hp)).1)
              (fun p hp => by
                have hp_et : p < et.params.length := hparams_len_eq.symm ▸ hp
                have hp_eF : p < eF_t.params.length := by simpa [het_eq_sh, shiftFlatEntry] using hp_et
                have h1 := hleaf_sp.2.2 p hp_et
                have hget_et : et.params.getD p default = shiftExpr ctxL.off (eF_t.params.getD p default) := by
                  rw [het_eq_sh, shiftFlatEntry, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_map, List.getElem?_eq_getElem hp_eF]; rfl
                rw [hget_et] at h1
                have h2 := exprEqPW_of_shiftExpr ctxL.off h1
                have hget_ds : ci_t.ds.getD p default = substBVars ctxL.g.params 0 (eF_t.params.getD p default) := by
                  rw [(hauxT_t heFt_aux).2.2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_map, List.getElem?_eq_getElem hp_eF]; rfl
                rw [hget_ds]
                exact (exprEqPW_substBVars_congr
                  (list_forall₂_iff_getElem.mpr ⟨rfl, fun _ _ _ => ExprEqPW.refl _⟩) 0 h2).symm)
              hmf_nd

/-! ### Section 4C.3: Mutual `CertPos*` → `RecPos*` lift, `recRootCtorWalkJ_of_cert`, and `auxSeed_of_cert` -/

private theorem instantiate1_of_looseBVarsBounded (v : KExpr) :
    ∀ (k : Nat) (e : KExpr), e.looseBVarsBounded k = true → e.instantiate1 v k = e
  | k, .bvar i, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp [Expr.instantiate1, show ¬ (i = k) by omega, show ¬ (i > k) by omega]
  | _, .fvar _ _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | k, .app f a, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, instantiate1_of_looseBVarsBounded v k f h.1,
      instantiate1_of_looseBVarsBounded v k a h.2]
  | k, .lam t b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, instantiate1_of_looseBVarsBounded v k t h.1,
      instantiate1_of_looseBVarsBounded v (k + 1) b h.2]
  | k, .forallE t b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, instantiate1_of_looseBVarsBounded v k t h.1,
      instantiate1_of_looseBVarsBounded v (k + 1) b h.2]
  | k, .letE t val b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, instantiate1_of_looseBVarsBounded v k t h.1.1,
      instantiate1_of_looseBVarsBounded v k val h.1.2,
      instantiate1_of_looseBVarsBounded v (k + 1) b h.2]
  | k, .proj _ _ x, h => by
    simp [Expr.instantiate1, instantiate1_of_looseBVarsBounded v k x h]

private theorem exprNoFvarIn_of_fvarsBelow {lo hi : Nat} :
    ∀ (e : KExpr), e.fvarsBelow lo → exprNoFvarIn lo hi e = true
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar idx _, hfv => by
    have hlt : idx < lo := hfv
    simp [exprNoFvarIn, show ¬ (lo ≤ idx) by omega]
  | .app f a, hfv => by
    simp [exprNoFvarIn, exprNoFvarIn_of_fvarsBelow f hfv.1, exprNoFvarIn_of_fvarsBelow a hfv.2]
  | .lam t b _, hfv => by
    simp [exprNoFvarIn, exprNoFvarIn_of_fvarsBelow t hfv.1, exprNoFvarIn_of_fvarsBelow b hfv.2]
  | .forallE t b _, hfv => by
    simp [exprNoFvarIn, exprNoFvarIn_of_fvarsBelow t hfv.1, exprNoFvarIn_of_fvarsBelow b hfv.2]
  | .letE t v b _, hfv => by
    simp [exprNoFvarIn, exprNoFvarIn_of_fvarsBelow t hfv.1, exprNoFvarIn_of_fvarsBelow v hfv.2.1,
      exprNoFvarIn_of_fvarsBelow b hfv.2.2]
  | .proj _ _ x, hfv => exprNoFvarIn_of_fvarsBelow x hfv

private theorem hasFvar_instantiate1Lift {v : KExpr} (hv : v.hasFvar = false) :
    ∀ (c : Nat) (e : KExpr), e.hasFvar = false → (e.instantiate1Lift v c).hasFvar = false
  | c, .bvar i, _ => by
    simp only [Expr.instantiate1Lift]
    split
    · rw [hasFvar_liftLooseBVars]; exact hv
    · split <;> rfl
  | _, .fvar _ _, h => by simp [Expr.hasFvar] at h
  | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | c, .app f a, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiate1Lift, Expr.hasFvar,
      hasFvar_instantiate1Lift hv c f h.1, hasFvar_instantiate1Lift hv c a h.2]
  | c, .lam t b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiate1Lift, Expr.hasFvar,
      hasFvar_instantiate1Lift hv c t h.1, hasFvar_instantiate1Lift hv (c + 1) b h.2]
  | c, .forallE t b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiate1Lift, Expr.hasFvar,
      hasFvar_instantiate1Lift hv c t h.1, hasFvar_instantiate1Lift hv (c + 1) b h.2]
  | c, .letE t val b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.instantiate1Lift, Expr.hasFvar,
      hasFvar_instantiate1Lift hv c t h.1.1, hasFvar_instantiate1Lift hv c val h.1.2,
      hasFvar_instantiate1Lift hv (c + 1) b h.2]
  | c, .proj _ _ x, h => hasFvar_instantiate1Lift hv c x h

private theorem hasFvar_instPisAtLift :
    ∀ (args : List KExpr) (e r : KExpr),
      (∀ a ∈ args, a.hasFvar = false) → e.hasFvar = false →
      e.instPisAtLift args = some r → r.hasFvar = false
  | [], _, _, _, he, h => by simp only [Expr.instPisAtLift, Option.some.injEq] at h; subst h; exact he
  | a :: as, .forallE d b _, r, hargs, he, h => by
    simp only [Expr.instPisAtLift] at h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at he
    exact hasFvar_instPisAtLift as (b.instantiate1Lift a 0) r
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))
      (hasFvar_instantiate1Lift (hargs a (List.mem_cons_self ..)) 0 b he.2) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h | _ :: _, .proj _ _ _, _, _, _, h =>
    nomatch h

private theorem hasFvar_peelAll :
    ∀ (e : KExpr), e.hasFvar = false →
      (∀ d ∈ (peelAll e).1, d.hasFvar = false) ∧ (peelAll e).2.hasFvar = false
  | .forallE d b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    obtain ⟨hds, hr⟩ := hasFvar_peelAll b h.2
    refine ⟨fun x hx => ?_, hr⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact hds x hx
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .app _ _, h | .lam _ _ _, h
  | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => ⟨(fun _ hm => nomatch hm), h⟩

private theorem hasFvar_exprInstLevelsWalk (us : List Level) :
    ∀ (e : KExpr), (exprInstLevelsWalk us e).hasFvar = e.hasFvar
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ _ => rfl
  | .app f a => by simp [exprInstLevelsWalk, Expr.hasFvar, hasFvar_exprInstLevelsWalk us f, hasFvar_exprInstLevelsWalk us a]
  | .lam t b _ => by simp [exprInstLevelsWalk, Expr.hasFvar, hasFvar_exprInstLevelsWalk us t, hasFvar_exprInstLevelsWalk us b]
  | .forallE t b _ => by simp [exprInstLevelsWalk, Expr.hasFvar, hasFvar_exprInstLevelsWalk us t, hasFvar_exprInstLevelsWalk us b]
  | .letE t v b _ => by simp [exprInstLevelsWalk, Expr.hasFvar, hasFvar_exprInstLevelsWalk us t, hasFvar_exprInstLevelsWalk us v, hasFvar_exprInstLevelsWalk us b]
  | .proj _ _ x => hasFvar_exprInstLevelsWalk us x

private theorem hasFvar_exprInstLevels (us : List Level) (e : KExpr) :
    (exprInstLevels us e).hasFvar = e.hasFvar := by
  unfold exprInstLevels
  split
  · rfl
  · exact hasFvar_exprInstLevelsWalk us e

private theorem keyIn_exprInstLevelsWalk (us : List Level) (k : KKey) :
    ∀ (e : KExpr), Binding.KeyIn k (exprInstLevelsWalk us e) ↔ Binding.KeyIn k e
  | .bvar _ | .lit _ => Iff.rfl
  | .sort _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | .const _ _ =>
    ⟨fun h => by cases h; exact .const _, fun h => by cases h; exact .const _⟩
  | .fvar _ t =>
    ⟨fun h => by cases h with | fvarTy ht => exact .fvarTy ((keyIn_exprInstLevelsWalk us k t).mp ht),
     fun h => by cases h with | fvarTy ht => exact .fvarTy ((keyIn_exprInstLevelsWalk us k t).mpr ht)⟩
  | .app f a =>
    ⟨fun h => by
      cases h with
      | appFn hf => exact .appFn ((keyIn_exprInstLevelsWalk us k f).mp hf)
      | appArg ha => exact .appArg ((keyIn_exprInstLevelsWalk us k a).mp ha),
     fun h => by
      cases h with
      | appFn hf => exact .appFn ((keyIn_exprInstLevelsWalk us k f).mpr hf)
      | appArg ha => exact .appArg ((keyIn_exprInstLevelsWalk us k a).mpr ha)⟩
  | .lam t b _ =>
    ⟨fun h => by
      cases h with
      | lamTy ht => exact .lamTy ((keyIn_exprInstLevelsWalk us k t).mp ht)
      | lamBody hb => exact .lamBody ((keyIn_exprInstLevelsWalk us k b).mp hb),
     fun h => by
      cases h with
      | lamTy ht => exact .lamTy ((keyIn_exprInstLevelsWalk us k t).mpr ht)
      | lamBody hb => exact .lamBody ((keyIn_exprInstLevelsWalk us k b).mpr hb)⟩
  | .forallE t b _ =>
    ⟨fun h => by
      cases h with
      | allTy ht => exact .allTy ((keyIn_exprInstLevelsWalk us k t).mp ht)
      | allBody hb => exact .allBody ((keyIn_exprInstLevelsWalk us k b).mp hb),
     fun h => by
      cases h with
      | allTy ht => exact .allTy ((keyIn_exprInstLevelsWalk us k t).mpr ht)
      | allBody hb => exact .allBody ((keyIn_exprInstLevelsWalk us k b).mpr hb)⟩
  | .letE t v b _ =>
    ⟨fun h => by
      cases h with
      | letTy ht => exact .letTy ((keyIn_exprInstLevelsWalk us k t).mp ht)
      | letVal hv => exact .letVal ((keyIn_exprInstLevelsWalk us k v).mp hv)
      | letBody hb => exact .letBody ((keyIn_exprInstLevelsWalk us k b).mp hb),
     fun h => by
      cases h with
      | letTy ht => exact .letTy ((keyIn_exprInstLevelsWalk us k t).mpr ht)
      | letVal hv => exact .letVal ((keyIn_exprInstLevelsWalk us k v).mpr hv)
      | letBody hb => exact .letBody ((keyIn_exprInstLevelsWalk us k b).mpr hb)⟩
  | .proj s i x =>
    ⟨fun h => by
      cases h with
      | proj => exact .proj i x
      | projBody hx => exact .projBody ((keyIn_exprInstLevelsWalk us k x).mp hx),
     fun h => by
      cases h with
      | proj => exact .proj i _
      | projBody hx => exact .projBody ((keyIn_exprInstLevelsWalk us k x).mpr hx)⟩

private theorem keyIn_exprInstLevels (us : List Level) (k : KKey) (e : KExpr) :
    Binding.KeyIn k (exprInstLevels us e) ↔ Binding.KeyIn k e := by
  unfold exprInstLevels
  split
  · exact Iff.rfl
  · exact keyIn_exprInstLevelsWalk us k e

private theorem hasFvar_shiftExpr (off : Nat) :
    ∀ (e : KExpr), (shiftExpr off e).hasFvar = e.hasFvar
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by simp [shiftExpr, Expr.hasFvar, hasFvar_shiftExpr off f, hasFvar_shiftExpr off a]
  | .lam t b _ => by simp [shiftExpr, Expr.hasFvar, hasFvar_shiftExpr off t, hasFvar_shiftExpr off b]
  | .forallE t b _ => by simp [shiftExpr, Expr.hasFvar, hasFvar_shiftExpr off t, hasFvar_shiftExpr off b]
  | .letE t v b _ => by simp [shiftExpr, Expr.hasFvar, hasFvar_shiftExpr off t, hasFvar_shiftExpr off v, hasFvar_shiftExpr off b]
  | .proj _ _ x => hasFvar_shiftExpr off x

/-- Extract `hafter_keys` (fvar-freeness and `S_before`-containment of every non-member key) for
every field domain `d ∈ pfDoms` produced by `peelMotiveParams` + `fieldsClassify`. -/
private theorem certPos_extract_after_keys {J : JudgementsW .anon} {ctxL : CertRecLiftCtx J}
    {eF : FlatEntry} {indD : IndData} {cty after pfRet : KExpr}
    {pfDoms pfNorm : List KExpr} {ri rm : List Nat} {np : Nat}
    (hnp : np = indD.np)
    (hcty_fv : cty.hasFvar = false)
    (hcty_shift : RKeysAt ctxL.V ctxL.S_shift cty)
    (hcty_keys : ∀ k, Binding.KeyIn k cty → k ∉ ctxL.spec.memberNames →
      ∀ a, ctxL.V.addr k = some a → ctxL.S_before a)
    (haux_false : eF.aux = false → indD.np = ctxL.spec.nP)
    (haux_true : eF.aux = true → eF.params.length = indD.np ∧
      ∀ s ∈ eF.params, s.hasFvar = false ∧
        RKeysAt ctxL.V ctxL.S_shift s ∧
        ∀ k, Binding.KeyIn k s → k ∉ ctxL.spec.memberNames →
          ∀ a, ctxL.V.addr k = some a → ctxL.S_before a)
    (hpeel : peelMotiveParams ctxL.spec.nP eF.aux (eF.params.map (shiftExpr ctxL.off)) np 0
      (exprInstLevels (eF.levels.map (shiftLevel ctxL.off)) cty) = some after)
    (hfc : fieldsClassify ctxL.V ctxL.f ctxL.flat 0 0 after = some (pfDoms, ri, rm, pfRet, pfNorm))
    (hpfDoms_cr : ∀ d ∈ pfDoms, d.constsResolve ctxL.env = true) :
    ∀ d ∈ pfDoms, d.hasFvar = false ∧
      RKeysAt ctxL.V ctxL.S_shift d ∧
      ∀ k, Binding.KeyIn k d → k ∉ ctxL.spec.memberNames →
        ∀ a, ctxL.V.addr k = some a → ctxL.S_before a := by
  let S_ext : _root_.Address → Prop := fun a =>
    ctxL.S_before a ∨ ∃ k ∈ ctxL.spec.memberNames, ctxL.V.addr k = some a
  rw [peelMotiveParams_eq_instPisAtLift] at hpeel
  have hargs_ok : ∀ a ∈ (List.range np).map (fun i =>
      substParamFor (0 + i) ctxL.spec.nP eF.aux (eF.params.map (shiftExpr ctxL.off))),
      a.hasFvar = false ∧ RKeysAt ctxL.V ctxL.S_shift a ∧ RKeysAt ctxL.V S_ext a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi_lt : i < np := List.mem_range.mp hi
    cases hax : eF.aux with
    | false =>
      simp only [substParamFor, hax]
      exact ⟨rfl, (fun _ hk => nomatch hk), (fun _ hk => nomatch hk)⟩
    | true =>
      obtain ⟨hplen, hsp⟩ := haux_true hax
      have hi_p : i < eF.params.length := by omega
      simp only [substParamFor, hax, Nat.zero_add, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hi_p, Option.map_some, Option.getD_some]
      obtain ⟨hs_fv, hs_sh, hs_keys⟩ := hsp (eF.params[i]'hi_p) (List.getElem_mem hi_p)
      refine ⟨by rw [hasFvar_shiftExpr]; exact hs_fv,
        fun k hk a' ha' => hs_sh k ((keyIn_shiftExpr ctxL.off k _).mp hk) a' ha',
        fun k hk a' ha' => ?_⟩
      have hk0 := (keyIn_shiftExpr ctxL.off k _).mp hk
      by_cases hmem : k ∈ ctxL.spec.memberNames
      · exact Or.inr ⟨k, hmem, ha'⟩
      · exact Or.inl (hs_keys k hk0 hmem a' ha')
  have hcty_rk_sh : RKeysAt ctxL.V ctxL.S_shift (exprInstLevels (eF.levels.map (shiftLevel ctxL.off)) cty) :=
    fun k hk a ha => hcty_shift k ((keyIn_exprInstLevels _ k cty).mp hk) a ha
  have hcty_rk : RKeysAt ctxL.V S_ext (exprInstLevels (eF.levels.map (shiftLevel ctxL.off)) cty) := by
    intro k hk a ha
    have hk0 := (keyIn_exprInstLevels _ k cty).mp hk
    by_cases hmem : k ∈ ctxL.spec.memberNames
    · exact Or.inr ⟨k, hmem, ha⟩
    · exact Or.inl (hcty_keys k hk0 hmem a ha)
  have hafter_fv : after.hasFvar = false :=
    hasFvar_instPisAtLift _ _ after (fun a ha => (hargs_ok a ha).1)
      (by rw [hasFvar_exprInstLevels]; exact hcty_fv) hpeel
  have hafter_rk_sh : RKeysAt ctxL.V ctxL.S_shift after :=
    rKeysAt_instPisAtLift ctxL.V ctxL.S_shift _ _ after (fun a ha => (hargs_ok a ha).2.1) hcty_rk_sh hpeel
  have hafter_rk : RKeysAt ctxL.V S_ext after :=
    rKeysAt_instPisAtLift ctxL.V S_ext _ _ after (fun a ha => (hargs_ok a ha).2.2) hcty_rk hpeel
  have hpfd_eq := (fieldsClassify_spec 0 hfc).1
  intro d hd
  rw [hpfd_eq] at hd
  refine ⟨(hasFvar_peelAll after hafter_fv).1 d hd,
    (rKeysAt_peelAll ctxL.V ctxL.S_shift after hafter_rk_sh).1 d hd, fun k hk hnm a ha => ?_⟩
  rcases (rKeysAt_peelAll ctxL.V S_ext after hafter_rk).1 d hd k hk a ha with hS | ⟨k', hk', ha'⟩
  · exact hS
  · exfalso
    have hk_st : (ctxL.env.find? k).isSome = true :=
      keyIn_constsResolve_some (hpfDoms_cr d (hpfd_eq.symm ▸ hd)) hk
    have hkeq : k = k' :=
      (ctxL.hV_addr_key k a hk_st ha).trans (ctxL.hV_addr_key k' a (ctxL.hspec_mem_stored k' hk') ha').symm
    exact hnm (hkeq ▸ hk')

/-- `shiftExpr off` preserves `ExprEqPW`. -/
theorem exprEqPW_shiftExpr (off : Nat) :
    ∀ {e₁ e₂ : KExpr}, ExprEqPW e₁ e₂ → ExprEqPW (shiftExpr off e₁) (shiftExpr off e₂)
  | .bvar _, .bvar _, h => h
  | .fvar _ _, .fvar _ _, h => h
  | .sort _, .sort _, h => fun φ => by
    simp only [eval_shiftLevel]; exact h (fun i => φ (off + i))
  | .const _ _, .const _ _, ⟨hk, hlen, hev⟩ =>
    ⟨hk, by simp [hlen], fun φ => by
      simp only [List.map_map]
      have h1 := hev (fun i => φ (off + i))
      have hcongr : ∀ ls : List Level,
          ls.map (Level.eval φ ∘ shiftLevel off) = ls.map (Level.eval (fun i => φ (off + i))) :=
        fun ls => List.map_congr_left fun l _ => eval_shiftLevel φ off l
      rw [hcongr, hcongr, h1]⟩
  | .app _ _, .app _ _, ⟨hf, ha⟩ => ⟨exprEqPW_shiftExpr off hf, exprEqPW_shiftExpr off ha⟩
  | .lam _ _ _, .lam _ _ _, ⟨ht, hb, hpw⟩ =>
    ⟨exprEqPW_shiftExpr off ht, exprEqPW_shiftExpr off hb, fun φ => by
      simp only [pwBit, holds_shiftPW]; exact hpw (fun i => φ (off + i))⟩
  | .forallE _ _ _, .forallE _ _ _, ⟨ht, hb, hpw⟩ =>
    ⟨exprEqPW_shiftExpr off ht, exprEqPW_shiftExpr off hb, fun φ => by
      simp only [pwBit, holds_shiftPW]; exact hpw (fun i => φ (off + i))⟩
  | .letE _ _ _ _, .letE _ _ _ _, ⟨ht, hv, hb⟩ =>
    ⟨exprEqPW_shiftExpr off ht, exprEqPW_shiftExpr off hv, exprEqPW_shiftExpr off hb⟩
  | .lit _, .lit _, h => h
  | .proj _ _ _, .proj _ _ _, ⟨hs, hi, hx⟩ => ⟨hs, hi, exprEqPW_shiftExpr off hx⟩
  | .bvar _, .fvar _ _, h | .bvar _, .sort _, h | .bvar _, .const _ _, h
  | .bvar _, .app _ _, h | .bvar _, .lam _ _ _, h | .bvar _, .forallE _ _ _, h
  | .bvar _, .letE _ _ _ _, h | .bvar _, .lit _, h | .bvar _, .proj _ _ _, h
  | .fvar _ _, .bvar _, h | .fvar _ _, .sort _, h | .fvar _ _, .const _ _, h
  | .fvar _ _, .app _ _, h | .fvar _ _, .lam _ _ _, h | .fvar _ _, .forallE _ _ _, h
  | .fvar _ _, .letE _ _ _ _, h | .fvar _ _, .lit _, h | .fvar _ _, .proj _ _ _, h
  | .sort _, .bvar _, h | .sort _, .fvar _ _, h | .sort _, .const _ _, h
  | .sort _, .app _ _, h | .sort _, .lam _ _ _, h | .sort _, .forallE _ _ _, h
  | .sort _, .letE _ _ _ _, h | .sort _, .lit _, h | .sort _, .proj _ _ _, h
  | .const _ _, .bvar _, h | .const _ _, .fvar _ _, h | .const _ _, .sort _, h
  | .const _ _, .app _ _, h | .const _ _, .lam _ _ _, h | .const _ _, .forallE _ _ _, h
  | .const _ _, .letE _ _ _ _, h | .const _ _, .lit _, h | .const _ _, .proj _ _ _, h
  | .app _ _, .bvar _, h | .app _ _, .fvar _ _, h | .app _ _, .sort _, h
  | .app _ _, .const _ _, h | .app _ _, .lam _ _ _, h | .app _ _, .forallE _ _ _, h
  | .app _ _, .letE _ _ _ _, h | .app _ _, .lit _, h | .app _ _, .proj _ _ _, h
  | .lam _ _ _, .bvar _, h | .lam _ _ _, .fvar _ _, h | .lam _ _ _, .sort _, h
  | .lam _ _ _, .const _ _, h | .lam _ _ _, .app _ _, h | .lam _ _ _, .forallE _ _ _, h
  | .lam _ _ _, .letE _ _ _ _, h | .lam _ _ _, .lit _, h | .lam _ _ _, .proj _ _ _, h
  | .forallE _ _ _, .bvar _, h | .forallE _ _ _, .fvar _ _, h | .forallE _ _ _, .sort _, h
  | .forallE _ _ _, .const _ _, h | .forallE _ _ _, .app _ _, h | .forallE _ _ _, .lam _ _ _, h
  | .forallE _ _ _, .letE _ _ _ _, h | .forallE _ _ _, .lit _, h | .forallE _ _ _, .proj _ _ _, h
  | .letE _ _ _ _, .bvar _, h | .letE _ _ _ _, .fvar _ _, h | .letE _ _ _ _, .sort _, h
  | .letE _ _ _ _, .const _ _, h | .letE _ _ _ _, .app _ _, h | .letE _ _ _ _, .lam _ _ _, h
  | .letE _ _ _ _, .forallE _ _ _, h | .letE _ _ _ _, .lit _, h | .letE _ _ _ _, .proj _ _ _, h
  | .lit _, .bvar _, h | .lit _, .fvar _ _, h | .lit _, .sort _, h
  | .lit _, .const _ _, h | .lit _, .app _ _, h | .lit _, .lam _ _ _, h
  | .lit _, .forallE _ _ _, h | .lit _, .letE _ _ _ _, h | .lit _, .proj _ _ _, h
  | .proj _ _ _, .bvar _, h | .proj _ _ _, .fvar _ _, h | .proj _ _ _, .sort _, h
  | .proj _ _ _, .const _ _, h | .proj _ _ _, .app _ _, h | .proj _ _ _, .lam _ _ _, h
  | .proj _ _ _, .forallE _ _ _, h | .proj _ _ _, .letE _ _ _ _, h | .proj _ _ _, .lit _, h =>
    False.elim h

/-- Shared crest-to-`after` `ExprEqPW` bridge for both root constructors and container constructors. -/
private theorem certPos_crest_after_eq {J : JudgementsW .anon} {ctxL : CertRecLiftCtx J}
    {baseHi hi : Nat} {targets : List KExpr} {names : List KKey}
    {us : List Level} {ds holes concArgs : List KExpr}
    {eF : FlatEntry} {indD : IndData} {cvCj : ConstantVal .anon}
    {cty instCur after : KExpr} {np : Nat}
    (hle : ctxL.spec.nP ≤ baseHi)
    (hhi : hi = baseHi + names.length)
    (hnp : np = indD.np)
    (hdsLen : concArgs.length = ds.length)
    (hds_np : ds.length = np)
    (hholes : ∀ m < names.length, ∃ hty, holes[m]? = some (.fvar (baseHi + m) hty))
    (htargets : ∀ m < names.length,
      targets.getD (baseHi - ctxL.spec.nP + m) (.sort .zero) =
        Expr.mkAppN (.const (names.getD m default) us) concArgs)
    (hds_conc : ∀ (k : Nat) (i : Nat) (d : KExpr), ds[i]? = some d →
      certSubstHoles ctxL.spec.nP hi targets 0 k d = (concArgs.getD i (.sort .zero)).liftLooseBVars k 0)
    (hcty_fv : cty.hasFvar = false)
    (hcty_lpd : cty.allLevelParamsDefined (List.range indD.nl) = true)
    (hcv_eq : ExprEqPW cvCj.type cty)
    (hcv_lps : cvCj.levelParams = List.range indD.nl)
    (hus_len : us.length = indD.nl)
    (hus_ev : ∀ φ : LevelParam → Nat,
      (us.map (shiftLevel ctxL.off)).map (Level.eval φ) =
        (eF.levels.map (shiftLevel ctxL.off)).map (Level.eval φ))
    (hargs_eq : ∀ p < np,
      ExprEqPW (shiftExpr ctxL.off (concArgs.getD p (.sort .zero)))
        (substParamFor (0 + p) ctxL.spec.nP eF.aux (eF.params.map (shiftExpr ctxL.off))))
    (hcrest : uNestCrest names us ds holes (cvCj.type.instantiateLevelParams cvCj.levelParams us) = some instCur)
    (hpeel : peelMotiveParams ctxL.spec.nP eF.aux (eF.params.map (shiftExpr ctxL.off)) np 0
      (exprInstLevels (eF.levels.map (shiftLevel ctxL.off)) cty) = some after) :
    ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP hi targets 0 0 instCur)) after := by
  have hcv_inst_fv : (cvCj.type.instantiateLevelParams cvCj.levelParams us).hasFvar = false := by
    rw [Expr.hasFvar_instantiateLevelParams, exprEqPW_hasFvar hcv_eq]; exact hcty_fv
  have hinst_conc := certSubstHoles_uNestCrest hle hhi hdsLen hholes htargets hds_conc hcv_inst_fv hcrest
  have hinst_sh := shiftExpr_instPisAtLift ctxL.off concArgs _ _ hinst_conc
  rw [peelMotiveParams_eq_instPisAtLift] at hpeel
  -- `ExprEqPW (shiftExpr off (cvCj.type.instantiateLevelParams ... us)) (exprInstLevels (eF.levels.map (shiftLevel off)) cty)`
  have h1 : ExprEqPW (cvCj.type.instantiateLevelParams cvCj.levelParams us) (exprInstLevels us cty) := by
    rw [hcv_lps, ← hus_len]
    have hcv_inst := exprEqPW_instantiateLevelParams_congr (ks := List.range us.length)
      (us₁ := us) (us₂ := us) rfl (fun _ => rfl) hcv_eq
    exact exprEqPW_trans hcv_inst
      (exprEqPW_exprInstLevels_instantiateLevelParams us cty).symm
  have h2 : ExprEqPW (shiftExpr ctxL.off (cvCj.type.instantiateLevelParams cvCj.levelParams us))
      (shiftExpr ctxL.off (exprInstLevels us cty)) :=
    exprEqPW_shiftExpr ctxL.off h1
  have h3 : shiftExpr ctxL.off (exprInstLevels us cty) = exprInstLevels (us.map (shiftLevel ctxL.off)) cty :=
    (shiftExpr_exprInstLevels ctxL.off us (hus_len ▸ hcty_lpd)).symm
  have h4 : ExprEqPW (exprInstLevels (us.map (shiftLevel ctxL.off)) cty)
      (exprInstLevels (eF.levels.map (shiftLevel ctxL.off)) cty) :=
    exprEqPW_exprInstLevels_levels
      (by have := congrArg List.length (hus_ev (fun _ => 0)); simpa using this)
      hus_ev cty
  have hhead_eq : ExprEqPW (shiftExpr ctxL.off (cvCj.type.instantiateLevelParams cvCj.levelParams us))
      (exprInstLevels (eF.levels.map (shiftLevel ctxL.off)) cty) :=
    exprEqPW_trans h2 (h3 ▸ h4)
  have hargs_f2 : List.Forall₂ ExprEqPW (concArgs.map (shiftExpr ctxL.off))
      ((List.range np).map fun i => substParamFor (0 + i) ctxL.spec.nP eF.aux (eF.params.map (shiftExpr ctxL.off))) := by
    rw [list_forall₂_iff_getElem]
    refine ⟨by simp [hdsLen, hds_np], fun p h1' h2' => ?_⟩
    have hp_np : p < np := by simp at h2'; exact h2'
    have hp_c : p < concArgs.length := by omega
    simp only [List.getElem_map, List.getElem_range]
    have h := hargs_eq p hp_np
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_c, Option.getD_some] at h
  exact exprEqPW_instPisAtLift hargs_f2 hhead_eq hinst_sh hpeel

private theorem openPisAtFvars_len :
    ∀ {n d : Nat} {e rest : KExpr} {fvs : List KExpr},
      openPisAtFvars n e d = some (fvs, rest) → fvs.length = n
  | 0, _, _, _, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, d, .forallE dom body _, rest, fvs, h => by
    simp only [openPisAtFvars] at h
    cases ho : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [ho] at h; cases h
    | some p =>
      rw [ho] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, List.length_cons, openPisAtFvars_len ho]
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar _ _, _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const _ _, _, _, h | _ + 1, _, .app _ _, _, _, h | _ + 1, _, .lam _ _ _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .proj _ _ _, _, _, h => by
    simp [openPisAtFvars] at h

mutual

/-- Lift a single-field certified positivity derivation `CertPosFieldD` to `RecPosFieldD` with
structural postcondition `CertFieldPost`. -/
theorem certPosFieldD_to_recPos {J : JudgementsW .anon} (ctxL : CertRecLiftCtx J)
    {rootTargets : List KExpr}
    (hroot : rootTargets = certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP)
    {ctx : PosCtx .anon} {concTargets fvarTargets : List KExpr} {holeCls : Nat → Nat → Prop}
    {dep : Nat} {e nf : KExpr}
    (hA : CertFrameAligned ctxL ctx concTargets fvarTargets holeCls)
    (hdep : ctx.hi ≤ dep)
    (he_sc : e.looseBVarsBounded 0 = true ∧ e.fvarsBelow dep)
    (hfd : CertPosFieldD J ctxL.WsGoal ctxL.env rootTargets ctx concTargets dep e nf) :
    ∃ calleeCls tl,
      RecPosFieldD rulesJW ctxL.env ctxL.spec ctxL.g ctxL.memberSynTys ctx fvarTargets holeCls dep calleeCls tl e nf ∧
      CertFieldPost ctxL ctx concTargets dep calleeCls tl nf := by
  match hfd with
  | .constSelf hmf hnf =>
    refine ⟨fun _ => False, 0, .constSelf hmf hnf (fun _ h => h), he_sc.1, he_sc.2,
      hA.names_eq ▸ hmf, [], _, rfl, (fun _ hm => nomatch hm), Or.inl ?_⟩
    exact certSubstHoles_memberFree_of_noFvarIn 0 _ (hA.names_eq ▸ hmf) (hA.nP_eq ▸ hnf)
  | .const hw hmf hnf =>
    have hw_sc := ctxL.hJ_framed hw
    refine ⟨fun _ => False, 0, .const (ctxL.hJ_hom.whnf hw) hmf hnf (fun _ h => h),
      hw_sc.1, hw_sc.2, hA.names_eq ▸ hmf, [], _, rfl, (fun _ hm => nomatch hm), Or.inl ?_⟩
    exact certSubstHoles_memberFree_of_noFvarIn 0 _ (hA.names_eq ▸ hmf) (hA.nP_eq ▸ hnf)
  | .pi (d := d) (b := b) (bNf := bNf) (bm := bm) hw hmf hnf hb =>
    have hw_sc := ctxL.hJ_framed hw
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hw_sc
    have hbi_lb : (b.instantiate1 (.fvar dep d)).looseBVarsBounded 0 = true :=
      looseBVarsBounded_instantiate1_of_zero rfl 0 b hw_sc.1.2
    have hbi_fv : (b.instantiate1 (.fvar dep d)).fvarsBelow (dep + 1) :=
      Expr.fvarsBelow_instantiate1_gen (show Expr.fvarsBelow (dep + 1) (.fvar dep d) from Nat.lt_succ_self dep)
        0 (Expr.fvarsBelow_mono (Nat.le_succ dep) hw_sc.2.2)
    obtain ⟨calleeCls, tl, hrec_b, hpost_b⟩ :=
      certPosFieldD_to_recPos ctxL hroot hA (by omega) ⟨hbi_lb, hbi_fv⟩ hb
    obtain ⟨hb_lb, hb_fv, hb_mf, bs_nf, leaf_nf, hstrip_b, hbs_mf, hleaf_b⟩ := hpost_b
    have hloc_succ : dep + 1 - ctx.hi = (dep - ctx.hi) + 1 := by omega
    have hdep_eq : ctx.hi + (dep - ctx.hi) = dep := by omega
    have hab_eq : certSubstHoles ctxL.spec.nP ctx.hi concTargets (dep - ctx.hi) 1 (bNf.abstract1 dep) =
        certSubstHoles ctxL.spec.nP ctx.hi concTargets (dep + 1 - ctx.hi) 0 bNf := by
      rw [hloc_succ]
      simpa only [hdep_eq] using
        certSubstHoles_abstract1 (loc := dep - ctx.hi) hA.nP_le_hi concTargets 0 bNf (by rw [hdep_eq]; exact hb_fv)
    have hd_sub_mf : exprMemberFree ctxL.spec.memberNames
        (certSubstHoles ctxL.spec.nP ctx.hi concTargets (dep - ctx.hi) 0 d) = true :=
      certSubstHoles_memberFree_of_noFvarIn 0 d (hA.names_eq ▸ hmf) (hA.nP_eq ▸ hnf)
    refine ⟨calleeCls, tl + 1, .pi (ctxL.hJ_hom.whnf hw) hmf hnf hrec_b,
      by simp [Expr.looseBVarsBounded, hw_sc.1.1, abstract1_looseBVarsBounded_of dep 0 bNf hb_lb],
      ⟨hw_sc.2.1, abstract1_fvarsBelow_of dep 0 bNf hb_fv⟩,
      by simp [exprMemberFree, hA.names_eq ▸ hmf, exprMemberFree_abstract1 _ dep 0 bNf hb_mf],
      (certSubstHoles ctxL.spec.nP ctx.hi concTargets (dep - ctx.hi) 0 d, bm) :: bs_nf, leaf_nf,
      by simp only [certSubstHoles, Expr.stripPis, hab_eq, hstrip_b, Option.map_some],
      fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hd_sub_mf
        · exact hbs_mf x hx, ?_⟩
    rcases hleaf_b with hmf_l | ⟨cKey, us_l, concArgs_l, idxArgs_l, hleaf_eq, hidx_mf, hconc_ok, hcal⟩
    · exact Or.inl hmf_l
    · refine Or.inr ⟨cKey, us_l, concArgs_l, idxArgs_l, ?_, hidx_mf, hconc_ok, hcal⟩
      rw [show dep - ctx.hi + (tl + 1) = dep + 1 - ctx.hi + tl by omega]
      exact hleaf_eq
  | .hole (m := m) (hty := hty) (args := args) hw hm har hargs =>
    have hw_sc := ctxL.hJ_framed hw
    have hnf_mf : exprMemberFree ctxL.spec.memberNames
        (Expr.mkAppN (.fvar (ctx.nP + m) hty) args) = true :=
      exprMemberFree_mkAppN_of _ _ rfl (fun a ha => hA.names_eq ▸ (hargs a ha).1)
    have hsub_eq : certSubstHoles ctxL.spec.nP ctx.hi concTargets (dep - ctx.hi) 0
        (Expr.mkAppN (.fvar (ctx.nP + m) hty) args) =
        Expr.mkAppN ((concTargets.getD m (.sort .zero)).liftLooseBVars (dep - ctx.hi) 0)
          (args.map (certSubstHoles ctxL.spec.nP ctx.hi concTargets (dep - ctx.hi) 0)) := by
      rw [certSubstHoles_mkAppN, hA.nP_eq]
      have hhi_m : ctxL.spec.nP + m < ctx.hi := by rw [hA.hi_eq]; omega
      simp only [certSubstHoles, show ¬ (ctxL.spec.nP + m < ctxL.spec.nP) by omega,
        hhi_m, ↓reduceIte, Nat.add_sub_cancel_left, Nat.zero_add]
    have hidx_mf : ∀ a ∈ args.map (certSubstHoles ctxL.spec.nP ctx.hi concTargets (dep - ctx.hi) 0),
        exprMemberFree ctxL.spec.memberNames a = true := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact certSubstHoles_memberFree_of_noFvarIn 0 x (hA.names_eq ▸ (hargs x hx).1)
        (hA.nP_eq ▸ (hargs x hx).2)
    refine ⟨holeCls m, 0, .hole (ctxL.hJ_hom.whnf hw) hm har hargs (fun _ h => h),
      hw_sc.1, hw_sc.2, hnf_mf, [], _, rfl, (fun _ hm => nomatch hm), Or.inr ?_⟩
    rcases hA.hole_shape m hm with ⟨hm_k, hct, har_m, hcl_m⟩ | ⟨_, cKey, us_c, concArgs_c, hnm, hct, hdims, hcok, hcl_c⟩
    · refine ⟨ctxL.spec.memberNames.getD m default, (List.range ctxL.bnl).map .param,
        certBvarsDesc ctxL.spec.nP ctxL.spec.nP,
        args.map (certSubstHoles ctxL.spec.nP ctx.hi concTargets (dep - ctx.hi) 0),
        by rw [hsub_eq, hct, liftLooseBVars_mkAppN, Expr.liftLooseBVars, ← mkAppN_append, Nat.add_zero],
        hidx_mf, ?_, Or.inl ⟨m, hm_k, rfl, rfl, rfl, by simp [har, har_m], hcl_m⟩⟩
      intro p hp
      have hp_nP : p < ctxL.spec.nP := by simpa [certBvarsDesc_length] using hp
      have hget : (certBvarsDesc (md := .anon) ctxL.spec.nP ctxL.spec.nP).getD p default =
          .bvar (ctxL.spec.nP - 1 - p) := by
        rw [List.getD_eq_getElem?_getD, certBvarsDesc_getElem? _ _ p hp_nP]; rfl
      rw [hget]
      exact ⟨by simp [Expr.looseBVarsBounded]; omega, fun _ hbad => by simp [exprMemberFree] at hbad⟩
    · refine ⟨cKey, us_c, concArgs_c,
        args.map (certSubstHoles ctxL.spec.nP ctx.hi concTargets (dep - ctx.hi) 0),
        by rw [hsub_eq, hct, liftLooseBVars_mkAppN, Expr.liftLooseBVars, ← mkAppN_append, Nat.add_zero],
        hidx_mf, hcok, Or.inr ⟨hnm, ?_, hcl_c⟩⟩
      intro t ht et het hkey
      have hd := hdims t ht et het hkey
      exact ⟨hd.1, by simp [har, hd.2]⟩
  | .cont (ctxBase := ctxBase) (baseTargets := baseTargets) (C := C) (cvC := cvC) (capsC := capsC)
      (us := us) (pArgs := pArgs) (iArgs := iArgs) (bs := bs) (grpNames := grpNames)
      (cIdxs := cIdxs) (instTys := instTys)
      hbase hw hf hnq hnc hall hus hnp hpArgs hiArgs hsort hnd hiff hcLen hiLen
      ⟨cC, hcC, hC, hia⟩ hinfF hmem =>
    have hw_sc := ctxL.hJ_framed hw
    -- Select base frame `(fvarTargetsBase, holeClsBase, hA_base)` matching `hbase`
    have hbase_frame : ∃ fvarTargetsBase holeClsBase,
        ((ctxBase = ctx ∧ fvarTargetsBase = fvarTargets ∧ holeClsBase = holeCls) ∨
         (ctxBase = ctx.resetCont ∧ fvarTargetsBase = rootMemberTargets ctxL.spec ctxL.g ∧
           holeClsBase = rootHoleCls ctxL.spec.members.length)) ∧
        CertFrameAligned ctxL ctxBase baseTargets fvarTargetsBase holeClsBase ∧
        ctxBase.hi ≤ ctx.hi ∧
        (∀ m < ctxBase.hi - ctxL.spec.nP,
          concTargets.getD m (.sort .zero) = baseTargets.getD m (.sort .zero)) := by
      rcases hbase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fvarTargets, holeCls, Or.inl ⟨rfl, rfl, rfl⟩, hA, Nat.le_refl _, fun _ _ => rfl⟩
      · have hreset_eq : ctx.resetCont = ctxL.spec.posCtx := by
          unfold PosCtx.resetCont UniformBlockSpec.posCtx
          rw [hA.names_eq, hA.nP_eq, hA.nIdxs_eq, hA.sort_eq]
        have hhi_le : ctx.resetCont.hi ≤ ctx.hi := by
          simp [PosCtx.resetCont, PosCtx.hi, PosCtx.totalHoles, PosCtx.k]
        refine ⟨rootMemberTargets ctxL.spec ctxL.g, rootHoleCls ctxL.spec.members.length,
          Or.inr ⟨rfl, rfl, rfl⟩, hreset_eq ▸ hroot ▸ CertFrameAligned.rootFrame ctxL, hhi_le, ?_⟩
        intro m hm
        have hm_k : m < ctxL.spec.members.length := by
          rw [hreset_eq] at hm
          simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k, ctxL.hspec_k_len] at hm
          omega
        rw [hroot]
        exact hA.root_prefix m hm_k
    obtain ⟨fvarTargetsBase, holeClsBase, hbase_rec, hA_base, hhi_base_le, htargets_prefix⟩ := hbase_frame
    have hC_nm : ctxL.spec.memberNames.contains C = false := hA.names_eq ▸ hnc
    have hgrp_not_mem : ∀ c < grpNames.length,
        ctxL.spec.memberNames.contains (grpNames.getD c default) = false := by
      intro c hc
      have hmem_g : grpNames.getD c default ∈ grpNames := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
        exact List.getElem_mem hc
      exact (ctxL.henv_ind_block_disj C cvC capsC hf hC_nm _ ((hiff _).mp hmem_g)).1
    have hgrp_dims : ∀ c < grpNames.length, ∀ t < ctxL.flat.length, ∀ et,
        ctxL.flat[t]? = some et → ctxL.V.key et.addr = grpNames.getD c default →
        pArgs.length = (ctxL.g.cls.getD t default).nPc ∧
        cIdxs.getD c 0 = (ctxL.g.cls.getD t default).nIdx := by
      intro c hc t ht et het hkey
      cases hmc : hmem c hc with
      | mk hf_cm hlps_cm hinst_cm hstrip_cm _ _ _ _ =>
        obtain ⟨eF_t, ci_t, indD_t, heF_t, hci_t, hind_t, hci_ind, hci_nPc, hci_nIdx, _⟩ :=
          ctxL.hflat_entry t ht
        have hfl_t := ctxL.flat_getElem? heF_t
        rw [het, Option.some.injEq] at hfl_t
        have hci_eq_c : ci_t.ind = grpNames.getD c default := by
          rw [hci_ind, ← hkey, hfl_t]; rfl
        have hmem_g : grpNames.getD c default ∈ grpNames := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
          exact List.getElem_mem hc
        have hnparams_eq := (ctxL.henv_ind_block_disj C cvC capsC hf hC_nm _ ((hiff _).mp hmem_g)).2 _ _ hf_cm
        have hind_eq := ctxL.henv_ind_eq t ht eF_t ci_t indD_t _ _ heF_t hci_t hind_t (hci_eq_c.symm ▸ hf_cm)
        have hct_get : ctxL.g.cls.getD t default = ci_t := by
          rw [List.getD_eq_getElem?_getD, hci_t]; rfl
        rw [hct_get, hci_nPc, hci_nIdx]
        refine ⟨by omega, ?_⟩
        exact (hind_eq.2 us pArgs (instTys.getD c default) (cIdxs.getD c 0) _ _
          (hlps_cm ▸ hinst_cm) hstrip_cm (by omega))
    let grpClsRel := mkGrpClsRel ctxL ctxBase.hi baseTargets grpNames us pArgs
    have hrec_mems : ∀ c < grpNames.length,
        RecPosContMem rulesJW ctxL.env ctxL.spec ctxL.g ctxL.memberSynTys
          ctx ctxBase fvarTargetsBase holeClsBase cvC.levelParams capsC.nparams us pArgs bs
          grpNames cIdxs instTys grpClsRel c := fun c hc =>
      certPosContMem_to_recPos ctxL hroot hA hA_base hcLen hgrp_not_mem hgrp_dims
        (fun d hd => ⟨(hpArgs d hd).1, (hpArgs d hd).2.1, hA.names_eq ▸ (hpArgs d hd).2.2⟩)
        (hmem c hc)
    let concArgs := pArgs.map (certSubstHoles ctxL.spec.nP ctxBase.hi baseTargets 0 0)
    have hsub_eq : certSubstHoles ctxL.spec.nP ctx.hi concTargets (dep - ctx.hi) 0
        (Expr.mkAppN (.const C us) (pArgs ++ iArgs)) =
        Expr.mkAppN (.const C us)
          (concArgs.map (·.liftLooseBVars (dep - ctx.hi) 0) ++
            iArgs.map (certSubstHoles ctxL.spec.nP ctx.hi concTargets (dep - ctx.hi) 0)) := by
      rw [certSubstHoles_mkAppN, List.map_append, certSubstHoles]
      congr 1; congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro d hd
      have hd_ok := hpArgs d hd
      simpa using certSubstHoles_of_fvarsBelow_base (k := 0) (loc := dep - ctx.hi)
        hhi_base_le htargets_prefix 0 d hd_ok.1 hd_ok.2.1
    have hbase_targets_lb : ∀ t ∈ baseTargets, t.looseBVarsBounded ctxL.spec.nP = true := by
      intro t ht
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ht
      have h := (hA_base.targets_ok m (hA_base.concTargets_len ▸ hm)).2.1
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some] at h
    have hbase_targets_lb_pred : 0 < ctxL.spec.nP → ∀ m < ctxBase.hi - ctxL.spec.nP,
        exprMemberFree ctxL.spec.memberNames (baseTargets.getD m (.sort .zero)) = false →
        (baseTargets.getD m (.sort .zero)).looseBVarsBounded (ctxL.spec.nP - 1) = false := by
      intro hnP m hm
      have hm' : m < ctxBase.totalHoles := by rw [hA_base.hi_eq] at hm; omega
      exact (hA_base.targets_ok m hm').2.2.1 hnP
    have hconc_ok : ∀ p < concArgs.length,
        (concArgs.getD p default).looseBVarsBounded ctxL.spec.nP = true ∧
        (0 < ctxL.spec.nP → exprMemberFree ctxL.spec.memberNames (concArgs.getD p default) = false →
          (concArgs.getD p default).looseBVarsBounded (ctxL.spec.nP - 1) = false) := by
      intro p hp
      have hp' : p < pArgs.length := by simpa [concArgs] using hp
      have hd := hpArgs (pArgs[p]'hp') (List.getElem_mem hp')
      have hget : concArgs.getD p default =
          certSubstHoles ctxL.spec.nP ctxBase.hi baseTargets 0 0 (pArgs[p]'hp') := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp']; rfl
      rw [hget]
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_zero] using
          (certSubstHoles_looseBVarsBounded (loc := 0) hbase_targets_lb 0 _ hd.1
            (by rw [Nat.add_zero]; exact hd.2.1))
      · intro hnP hmf
        simpa only [Nat.add_zero] using
          (certSubstHoles_not_memberFree_implies_not_lb_pred (hbase_targets_lb_pred hnP)
            0 _ hd.2.1 (hA.names_eq ▸ hd.2.2) hmf)
    have hnf_mf : exprMemberFree ctxL.spec.memberNames
        (Expr.mkAppN (.const C us) (pArgs ++ iArgs)) = true :=
      exprMemberFree_mkAppN_of _ _ (by simp only [exprMemberFree, hC_nm]; rfl) fun a ha => by
        rcases List.mem_append.mp ha with hp | hi
        · exact hA.names_eq ▸ (hpArgs a hp).2.2
        · exact hA.names_eq ▸ (hiArgs a hi).1
    refine ⟨grpClsRel cC, 0,
      .cont hbase_rec (ctxL.hJ_hom.whnf hw) hf hnq hnc hall hus hnp hpArgs hiArgs hsort hnd hiff
        hcLen hiLen hcC hC hia (fun _ h => h)
        (let ⟨tyF, hinf⟩ := hinfF; ⟨tyF, ctxL.hJ_hom.infer hinf⟩) hrec_mems,
      hw_sc.1, hw_sc.2, hnf_mf, [], _, rfl, (fun _ hm => nomatch hm), Or.inr ?_⟩
    refine ⟨C, us, concArgs,
      iArgs.map (certSubstHoles ctxL.spec.nP ctx.hi concTargets (dep - ctx.hi) 0),
      by rw [hsub_eq, Nat.add_zero],
      fun a ha => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        exact certSubstHoles_memberFree_of_noFvarIn 0 x (hA.names_eq ▸ (hiArgs x hx).1)
          (hA.nP_eq ▸ (hiArgs x hx).2),
      hconc_ok, Or.inr ⟨hC_nm, ?_, ?_⟩⟩
    · intro t ht et het hkey
      have hd := hgrp_dims cC hcC t ht et het (by rwa [hC])
      exact ⟨by simpa [concArgs] using hd.1, by rw [List.length_map, hia, hd.2]⟩
    · intro t ht et het haux hkey husl husv hclen hce
      refine ⟨ht, et, het, haux, by rwa [hC], husl, husv, by simpa [concArgs] using hclen, fun p hp => ?_⟩
      have hp' : p < pArgs.length := by
        have : p < concArgs.length := hclen.symm ▸ hp
        simpa [concArgs] using this
      have h1 := hce p hp
      have hget : concArgs.getD p default =
          certSubstHoles ctxL.spec.nP ctxBase.hi baseTargets 0 0 (pArgs.getD p default) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hp']; rfl
      rwa [← hget]
termination_by structural hfd

/-- Lift a per-member container witness `CertPosContMem` to `RecPosContMem`. -/
theorem certPosContMem_to_recPos {J : JudgementsW .anon} (ctxL : CertRecLiftCtx J)
    {rootTargets : List KExpr}
    (hroot : rootTargets = certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP)
    {ctx ctxBase : PosCtx .anon} {baseTargets fvarTargetsBase : List KExpr}
    {holeClsBase : Nat → Nat → Prop}
    {lpsC : List LevelParam} {nPc : Nat} {us : List Level} {pArgs : List KExpr}
    {bs : Level} {grpNames : List KKey} {cIdxs : List Nat} {instTys : List KExpr} {c : Nat}
    (hA_ctx : CertFrameAligned ctxL ctx concTargets_unused fvarTargets_unused holeCls_unused)
    (hA_base : CertFrameAligned ctxL ctxBase baseTargets fvarTargetsBase holeClsBase)
    (hcLen : cIdxs.length = grpNames.length)
    (hgrp_not_mem : ∀ c' < grpNames.length, ctxL.spec.memberNames.contains (grpNames.getD c' default) = false)
    (hgrp_dims : ∀ c' < grpNames.length, ∀ t < ctxL.flat.length, ∀ et,
      ctxL.flat[t]? = some et → ctxL.V.key et.addr = grpNames.getD c' default →
      pArgs.length = (ctxL.g.cls.getD t default).nPc ∧
      cIdxs.getD c' 0 = (ctxL.g.cls.getD t default).nIdx)
    (hpArgs_ok : ∀ d ∈ pArgs, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow ctxBase.hi ∧
      exprMemberFree ctxL.spec.memberNames d = true)
    (hcm : CertPosContMem J ctxL.WsGoal ctxL.env rootTargets ctx ctxBase baseTargets
      lpsC nPc us pArgs bs grpNames cIdxs instTys c) :
    RecPosContMem rulesJW ctxL.env ctxL.spec ctxL.g ctxL.memberSynTys
      ctx ctxBase fvarTargetsBase holeClsBase lpsC nPc us pArgs bs
      grpNames cIdxs instTys (mkGrpClsRel ctxL ctxBase.hi baseTargets grpNames us pArgs) c := by
  match hcm with
  | .mk (cvCm := cvCm) (capsCm := capsCm) (ibs := ibs) (ctors := ctors)
      hf hlps hinst hstrip hsM hibs hclen hctors =>
    refine .mk hf hlps hinst hstrip hsM hibs ?_ hclen fun j hj =>
      certPosContCtor_to_recPos ctxL hroot hA_base hcLen hgrp_not_mem hgrp_dims hpArgs_ok hf rfl (hctors j hj)
    -- `grpClsRel c c_cls → RecClassMatchJ`
    intro c_cls hrel
    obtain ⟨hlt, et, het, het_aux, hkey, hus_len, hus_ev, hpArgs_len, hparams_eq⟩ := hrel
    obtain ⟨eF, ci', indD, heF, hci', _, hci_ind, hci_nPc, _, hci_lvls, _, _, hauxT⟩ :=
      ctxL.hflat_entry c_cls hlt
    have het_sh : et = shiftFlatEntry ctxL.off eF := by
      have h := ctxL.flat_getElem? heF
      rw [het, Option.some.injEq] at h; exact h
    have heF_aux : eF.aux = true := by rw [het_sh, shiftFlatEntry] at het_aux; exact het_aux
    have hci_ind_eq : ci'.ind = grpNames.getD c default := by
      rw [hci_ind, ← hkey, het_sh]; rfl
    have hus_len_ci : ci'.lvls.length = us.length := by
      rw [hci_lvls]; simpa [het_sh, shiftFlatEntry] using hus_len.symm
    have hus_ev_ci : ∀ φ : LevelParam → Nat, ci'.lvls.map (Level.eval φ) = us.map (Level.eval φ) := by
      intro φ
      rw [hci_lvls]
      apply List.ext_getElem
      · simp [hci_lvls] at hus_len_ci; simp [hus_len_ci]
      · intro r h1 h2
        simp only [List.length_map] at h1 h2
        simp only [List.getElem_map]
        apply eval_eq_of_shiftLevel ctxL.off
        intro ψ
        have hev := (hus_ev ψ).symm
        rw [het_sh, shiftFlatEntry] at hev
        have hget := congrArg (fun l => l[r]?) hev
        simp only [List.getElem?_map, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] at hget
        exact hget
    have hds_eq_map := (hauxT heF_aux).2.2
    have hds_len : ci'.ds.length = pArgs.length := by
      rw [hds_eq_map, List.length_map]
      simpa [het_sh, shiftFlatEntry] using hpArgs_len.symm
    refine ⟨ctxL.hg_cls_len.symm ▸ hlt, ci', hci', hci_ind_eq,
      hus_len_ci, hus_ev_ci, by simp [hds_len], fun p hp => ?_⟩
    have hp_eF : p < eF.params.length := by rw [hds_eq_map, List.length_map] at hp; exact hp
    have hp_p : p < pArgs.length := hds_len ▸ hp
    have hp_et : p < et.params.length := by simpa [het_sh, shiftFlatEntry] using hp_eF
    refine ⟨substBVars ctxL.g.params 0 (eF.params[p]'hp_eF),
      uReplaceFVars (recNfBackMap ctxL.spec.nP ctxBase.hi fvarTargetsBase []) (pArgs[p]'hp_p),
      by rw [hds_eq_map, List.getElem?_map, List.getElem?_eq_getElem hp_eF]; rfl,
      by rw [List.getElem?_map, List.getElem?_eq_getElem hp_p]; rfl,
      Or.inl ?_⟩
    have h1 := hparams_eq p hp_et
    have hget_et : et.params.getD p default = shiftExpr ctxL.off (eF.params[p]'hp_eF) := by
      rw [het_sh, shiftFlatEntry, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hp_eF]; rfl
    have hget_p : pArgs.getD p default = pArgs[p]'hp_p := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_p]; rfl
    rw [hget_et, hget_p] at h1
    have h2 := exprEqPW_of_shiftExpr ctxL.off h1
    have h3 := exprEqPW_substBVars_congr (vs₁ := ctxL.g.params) (vs₂ := ctxL.g.params)
      (list_forall₂_iff_getElem.mpr ⟨rfl, fun _ _ _ => ExprEqPW.refl _⟩) 0 h2
    have hd_ok := hpArgs_ok (pArgs[p]'hp_p) (List.getElem_mem hp_p)
    have h4 := exprEqPW_uReplaceFVars_recNfBackMap_certSubstHoles (loc := 0) (dfvs := [])
      hA_base.nP_le_hi ctxL.hg_params_len ctxL.hg_params_fvar (Nat.le_refl _)
      (by rw [hA_base.concTargets_len, hA_base.hi_eq]; omega)
      (by rw [hA_base.fvarTargets_len, hA_base.hi_eq]; omega)
      (fun q hq => by
        have hq' : q < ctxBase.totalHoles := by rw [hA_base.hi_eq] at hq; omega
        have htok := hA_base.targets_ok q hq'
        exact ⟨htok.2.1, htok.2.2.2⟩)
      0 (pArgs[p]'hp_p) hd_ok.1 (by simpa using hd_ok.2.1)
    exact exprEqPW_trans h3.symm (by simpa using h4.symm)
termination_by structural hcm

/-- Lift a per-constructor container witness `CertPosContCtor` to `RecPosContCtor`. -/
theorem certPosContCtor_to_recPos {J : JudgementsW .anon} (ctxL : CertRecLiftCtx J)
    {rootTargets : List KExpr}
    (hroot : rootTargets = certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP)
    {ctxBase : PosCtx .anon} {baseTargets fvarTargetsBase : List KExpr}
    {holeClsBase : Nat → Nat → Prop}
    {nPc : Nat} {us : List Level} {pArgs : List KExpr}
    {grpNames : List KKey} {cIdxs : List Nat} {instTys : List KExpr} {c j : Nat}
    {cvCm : ConstantVal .anon} {capsCm : IndCaps .anon}
    {ctorName : KKey} {cvCj : ConstantVal .anon} {nFj : Nat}
    (hA_base : CertFrameAligned ctxL ctxBase baseTargets fvarTargetsBase holeClsBase)
    (hcLen : cIdxs.length = grpNames.length)
    (hgrp_not_mem : ∀ c' < grpNames.length, ctxL.spec.memberNames.contains (grpNames.getD c' default) = false)
    (hgrp_dims : ∀ c' < grpNames.length, ∀ t < ctxL.flat.length, ∀ et,
      ctxL.flat[t]? = some et → ctxL.V.key et.addr = grpNames.getD c' default →
      pArgs.length = (ctxL.g.cls.getD t default).nPc ∧
      cIdxs.getD c' 0 = (ctxL.g.cls.getD t default).nIdx)
    (hpArgs_ok : ∀ d ∈ pArgs, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow ctxBase.hi ∧
      exprMemberFree ctxL.spec.memberNames d = true)
    (hf_cm : ctxL.env.find? (grpNames.getD c default) = some (.indInfo cvCm capsCm))
    (hctorName : ctorName = capsCm.ctors.getD j default)
    (hcc : CertPosContCtor J ctxL.WsGoal ctxL.env rootTargets ctxBase baseTargets nPc us pArgs
      grpNames cIdxs instTys c ctorName cvCj nFj) :
    RecPosContCtor rulesJW ctxL.env ctxL.spec ctxL.g ctxL.memberSynTys
      ctxBase fvarTargetsBase holeClsBase nPc us pArgs grpNames cIdxs instTys
      (mkGrpClsRel ctxL ctxBase.hi baseTargets grpNames us pArgs) c j
      (capsCm.ctors.getD j default) cvCj nFj := by
  match hcc with
  | .mk (instCur := instCur) (ty_cj := ty_cj) (s_cj := s_cj) (ords := ords)
      (nfs := nfs) (resArgs := resArgs) hf_cj hcrest hinf hsort htele =>
    rw [hctorName] at hf_cj
    have hA_push0 := CertFrameAligned.pushCont (us := us) hA_base hcLen hgrp_not_mem hgrp_dims hpArgs_ok
    have hA_push : CertFrameAligned ctxL (ctxBase.pushCont cIdxs)
        (baseTargets ++ certContHoleTargets ctxBase.nP ctxBase.hi baseTargets grpNames us pArgs)
        (recContTargets ctxL.spec.nP ctxBase.hi fvarTargetsBase us pArgs grpNames)
        (pushHoleCls ctxBase.totalHoles holeClsBase (mkGrpClsRel ctxL ctxBase.hi baseTargets grpNames us pArgs)) := by
      rw [hA_base.nP_eq]; exact hA_push0
    have hhi_push : (ctxBase.pushCont cIdxs).hi = ctxBase.hi + grpNames.length := by
      simp [PosCtx.pushCont, PosCtx.hi, PosCtx.totalHoles, PosCtx.k, hcLen, Nat.add_assoc]
    have hcv_closed := ctxL.henv_ctor_closed _ cvCj nPc nFj hf_cj
    have hcur_sc : instCur.looseBVarsBounded 0 = true ∧ instCur.fvarsBelow (ctxBase.hi + grpNames.length) :=
      uNestCrest_scoping (by simp) (by omega)
        (fun d hd => ⟨(hpArgs_ok d hd).1, Expr.fvarsBelow_mono (Nat.le_add_right _ _) (hpArgs_ok d hd).2.1⟩)
        (fun h hh => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hh
          exact ⟨rfl, by show ctxBase.hi + r < ctxBase.hi + grpNames.length; have := List.mem_range.mp hr; omega⟩)
        (by rw [Expr.hasFvar_instantiateLevelParams]; exact hcv_closed.1)
        (by rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact hcv_closed.2)
        hcrest
    obtain ⟨domNfs', fieldCalls, hpost⟩ := certPosTeleD_to_recPos ctxL hroot hA_push
      (base := ctxBase.hi + grpNames.length) (j := 0) (by rw [hhi_push])
      (by simpa only [Nat.add_zero] using hcur_sc) htele
    have hmem_nfs' : ∀ d ∈ domNfs', exprMemberFree ctxBase.names d = true := by
      intro d hd
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
      obtain ⟨_, _, _, _, _, hmf, _⟩ := hpost.field_post k (hpost.len_nfs' ▸ hk)
      rw [hA_base.names_eq]
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hmf
    refine .mk hf_cj hcrest (ctxL.hJ_hom.infer hinf) (ctxL.hJ_hom.sort hsort)
      hpost.recTele hmem_nfs' (fun r hr => hA_base.names_eq.symm ▸ hpost.res_mf r hr) ?_
    -- K.53′ and `fieldCalls` alignment for every `c_cls` with `mkGrpClsRel ... c c_cls`
    intro c_cls ci' xs' x' dfvs' dres' ws' hrel hci' hxs' hxj' hopen hws' i t tl hki
    obtain ⟨hlt, et, het, het_aux, hkey, hus_len, hus_ev, hpArgs_len, hparams_eq⟩ := hrel
    obtain ⟨eF, ci_e, indD, heF, hci_e, hind_e, hci_ind, hci_nPc, hci_nIdx, hci_lvls, _, _, hauxT⟩ :=
      ctxL.hflat_entry c_cls hlt
    have hci_eq : ci' = ci_e := Option.some.inj (hci'.symm.trans hci_e); subst hci_eq
    have het_sh : et = shiftFlatEntry ctxL.off eF := by
      have h := ctxL.flat_getElem? heF; rw [het, Option.some.injEq] at h; exact h
    have heF_aux : eF.aux = true := by rw [het_sh, shiftFlatEntry] at het_aux; exact het_aux
    have hci_ind_c : ci'.ind = grpNames.getD c default := by rw [hci_ind, ← hkey, het_sh]; rfl
    obtain ⟨cty, np, after, pfDoms, ri, rm, pfRet, pfNorm,
      hctor, hnp, hcty_fv, hcty_lb, hcty_lpd, hlvl_nl, hcty_shift, hcty_keys, hcv_eq, hcv_lps,
      hpeel, hfc, hpfDoms_cr, hpfNorm_cr, hxnF, hxkinds, hws_nd0⟩ := ctxL.hflat_ctor c_cls hlt eF ci' indD xs' j x' heF hci' hind_e hxs' hxj'
    have hfind_x' : ctxL.env.find? (capsCm.ctors.getD j default) = some (.ctorInfo x'.cv indD.np x'.nF) := by
      have hj_lt : j < indD.nctors := by
        rw [← ctxL.hflat_ctor_len c_cls hlt eF indD xs' heF hind_e hxs']
        exact (List.getElem?_eq_some_iff.mp hxj').1
      exact ((ctxL.henv_ctor_eq c_cls hlt eF ci' indD cvCm capsCm heF hci' hind_e (hci_ind_c.symm ▸ hf_cm)).2 j hj_lt).2
        xs' x' hxs' hxj'
    rw [hfind_x'] at hf_cj
    injection Option.some.inj hf_cj with hcv_x' hnPc_x' hnFj_x'
    subst hcv_x' hnPc_x' hnFj_x'
    -- Apply `certPos_crest_after_eq`
    let targets' := baseTargets ++ certContHoleTargets ctxL.spec.nP ctxBase.hi baseTargets grpNames us pArgs
    let concArgs := pArgs.map (certSubstHoles ctxL.spec.nP ctxBase.hi baseTargets 0 0)
    have hcur_after : ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP (ctxBase.pushCont cIdxs).hi targets' 0 0 instCur)) after := by
      rw [hhi_push]
      refine certPos_crest_after_eq (baseHi := ctxBase.hi) (hi := ctxBase.hi + grpNames.length)
        (targets := targets') (names := grpNames) (us := us) (ds := pArgs)
        (holes := (List.range grpNames.length).map fun c' => .fvar (ctxBase.hi + c') (instTys.getD c' default))
        (concArgs := concArgs) (eF := eF) (indD := indD) (cvCj := x'.cv)
        hA_base.nP_le_hi rfl hnp (by simp [concArgs])
        (by rw [hnp]; simpa [het_sh, shiftFlatEntry, (hauxT heF_aux).1] using hpArgs_len)
        (fun m hm => ⟨instTys.getD m default, by rw [List.getElem?_map, List.getElem?_range hm]; rfl⟩)
        (fun m hm => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hA_base.concTargets_len, hA_base.hi_eq]; omega),
            hA_base.concTargets_len, show ctxBase.hi - ctxL.spec.nP + m - ctxBase.totalHoles = m by rw [hA_base.hi_eq]; omega,
            certContHoleTargets, List.getElem?_map, List.getElem?_range hm]; rfl)
        (fun k r d hrd => by
          have hr_lt : r < pArgs.length := (List.getElem?_eq_some_iff.mp hrd).1
          have hd_eq : pArgs[r]'hr_lt = d := Option.some.inj ((List.getElem?_eq_getElem hr_lt).symm.trans hrd)
          have hd_ok := hpArgs_ok d (hd_eq ▸ List.getElem_mem hr_lt)
          have hget_c : concArgs.getD r (.sort .zero) = certSubstHoles ctxL.spec.nP ctxBase.hi baseTargets 0 0 d := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, hrd]; rfl
          rw [hget_c]
          simpa using certSubstHoles_of_fvarsBelow_base (nP := ctxL.spec.nP) (baseHi := ctxBase.hi)
            (hi := ctxBase.hi + grpNames.length) (loc := 0) (k := k)
            (Nat.le_add_right _ _)
            (fun m hm => by
              have hm_b : m < baseTargets.length := by rw [hA_base.concTargets_len, hA_base.hi_eq] at *; omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hm_b, ← List.getD_eq_getElem?_getD])
            0 d hd_ok.1 hd_ok.2.1)
        hcty_fv hcty_lpd hcv_eq hcv_lps
        (by rw [← hlvl_nl]; simpa [het_sh, shiftFlatEntry] using hus_len)
        (by simpa [het_sh, shiftFlatEntry] using hus_ev)
        (fun p hp => by
          have hp_et : p < et.params.length := by rw [het_sh, shiftFlatEntry, List.length_map, (hauxT heF_aux).1, ← hnp]; exact hp
          have hp_p : p < pArgs.length := hpArgs_len.symm ▸ hp_et
          have hget_c : concArgs.getD p (.sort .zero) =
              certSubstHoles ctxL.spec.nP ctxBase.hi baseTargets 0 0 (pArgs.getD p default) := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hp_p]; rfl
          have hget_sp : substParamFor (0 + p) ctxL.spec.nP eF.aux (eF.params.map (shiftExpr ctxL.off)) =
              et.params.getD p default := by
            simp only [substParamFor, heF_aux, Nat.zero_add, het_sh, shiftFlatEntry]
            have hp_eF : p < eF.params.length := by rw [(hauxT heF_aux).1, ← hnp]; exact hp
            simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp_eF]
          rw [hget_c, hget_sp]
          exact hparams_eq p hp_et)
        hcrest hpeel
    have hafter_keys := certPos_extract_after_keys hnp hcty_fv hcty_shift hcty_keys
      (fun hbad => by rw [heF_aux] at hbad; cases hbad)
      (fun _ => ⟨(hauxT heF_aux).1, fun s hs =>
        ⟨((hauxT heF_aux).2.1 s hs).1, ((hauxT heF_aux).2.1 s hs).2.2.2.1, ((hauxT heF_aux).2.1 s hs).2.2.2.2⟩⟩)
      hpeel hfc hpfDoms_cr
    have hc_lt_grp : c < grpNames.length := by
      have hm_tot := hpost.m_lt
      simp only [PosCtx.pushCont, PosCtx.totalHoles, PosCtx.k, List.length_append, hcLen] at hm_tot
      omega
    have hret_target : ∃ us_r concArgs_r,
        targets'.getD (ctxBase.totalHoles + c) (.sort .zero) = Expr.mkAppN (.const ci'.ind us_r) concArgs_r ∧
        concArgs_r.length = ci'.nPc ∧
        (ctxBase.pushCont cIdxs).holeAr (ctxBase.totalHoles + c) = ci'.nIdx ∧
        (c_cls < ctxL.spec.members.length → concArgs_r = certBvarsDesc ctxL.spec.nP ctxL.spec.nP) := by
      have hc_ge : ¬ (c_cls < ctxL.spec.members.length) := by
        intro hbad
        have hf := (ctxL.hflat_nonaux_lt c_cls hlt et het).mpr hbad
        rw [het_aux] at hf; cases hf
      have hdims := hgrp_dims c hc_lt_grp c_cls hlt et het hkey
      rw [List.getD_eq_getElem?_getD, hci', Option.getD_some] at hdims
      refine ⟨us, concArgs, ?_, by simpa [concArgs] using hdims.1, ?_, fun h => absurd h hc_ge⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hA_base.concTargets_len]; exact Nat.le_add_right _ _),
          hA_base.concTargets_len, Nat.add_sub_cancel_left, certContHoleTargets, List.getElem?_map,
          List.getElem?_range hc_lt_grp, Option.map_some, Option.getD_some, hci_ind_c]
      · have hnot_k : ¬ (ctxBase.totalHoles + c < ctxBase.names.length) := by
          simp [PosCtx.totalHoles, PosCtx.k]; omega
        have hge_ex : ctxBase.extraArs.length ≤ ctxBase.totalHoles + c - ctxBase.names.length := by
          simp [PosCtx.totalHoles, PosCtx.k]; omega
        have hsub : ctxBase.totalHoles + c - ctxBase.names.length - ctxBase.extraArs.length = c := by
          simp [PosCtx.totalHoles, PosCtx.k]; omega
        simp only [PosCtx.holeAr, PosCtx.pushCont, PosCtx.k, hnot_k, ↓reduceIte,
          List.getD_eq_getElem?_getD, List.getElem?_append_right hge_ex, hsub]
        simpa [List.getD_eq_getElem?_getD] using hdims.2
    have hpost' : CertTelePost ctxL (ctxBase.pushCont cIdxs) targets'
        (recContTargets ctxL.spec.nP ctxBase.hi fvarTargetsBase us pArgs grpNames)
        (pushHoleCls ctxBase.totalHoles holeClsBase (mkGrpClsRel ctxL ctxBase.hi baseTargets grpNames us pArgs))
        (ctxBase.pushCont cIdxs).hi x'.nF 0 (ctxBase.totalHoles + c) instCur ords nfs resArgs
        domNfs' fieldCalls := by
      rw [hhi_push]; simpa only [targets', hA_base.nP_eq] using hpost
    have hextract := certTelePost_extract_fields hA_push0 hpost' hlt hci' hcur_after hfc hpfNorm_cr hafter_keys hret_target
    -- Unpack `x'.kinds[i]? = some (.recursive t tl)`
    have hi_norm : i < pfNorm.length := by
      have := (List.getElem?_eq_some_iff.mp hki).1
      rw [hxkinds, kindsOfFields_length] at this; exact this
    set nd := pfNorm[i]'hi_norm
    have hnd_get : pfNorm[i]? = some nd := List.getElem?_eq_getElem hi_norm
    rw [hxkinds, kindsOfFields_getElem? ctxL.V ctxL.flat 0 pfNorm hnd_get] at hki
    simp only [Nat.zero_add, Option.some.injEq] at hki
    cases hir : isRecField ctxL.V ctxL.flat i nd with
    | none => rw [hir] at hki; cases hki
    | some t' =>
      rw [hir] at hki
      injection hki with ht_eq htl_eq; subst htl_eq; subst ht_eq
      obtain ⟨_, ht_lt, hcall_ok, _, _, _, _, _, hk53⟩ := hextract.2.2.2.2.2 i nd t' hnd_get hir
      obtain ⟨nd0, hnd_sh, hws_eq⟩ := hws_nd0 dfvs' dres' ws' hopen hws' i nd hnd_get (by rw [hir]; rfl)
      have hdfvs_len : dfvs'.length = x'.nF := openPisAtFvars_len hopen
      have hi_le : i ≤ dfvs'.length := by
        have hnorm_len := (fieldsClassify_spec 0 hfc).2.2.1
        omega
      refine ⟨hcall_ok, ?_⟩
      have hk53' := hk53 dfvs' (ws'.getD i default) nd0 hi_le hnd_sh hws_eq
      simpa only [hhi_push] using hk53'
termination_by structural hcc

/-- Lift a certified positivity telescope `CertPosTeleD` to `RecPosTeleD` with `CertTelePost`. -/
theorem certPosTeleD_to_recPos {J : JudgementsW .anon} (ctxL : CertRecLiftCtx J)
    {rootTargets : List KExpr}
    (hroot : rootTargets = certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP)
    {ctx : PosCtx .anon} {concTargets fvarTargets : List KExpr} {holeCls : Nat → Nat → Prop}
    {base nF j m : Nat} {cur : KExpr} {ords : List Bool} {domNfs resArgs : List KExpr}
    (hA : CertFrameAligned ctxL ctx concTargets fvarTargets holeCls)
    (hbase : ctx.hi ≤ base)
    (hcur_sc : cur.looseBVarsBounded 0 = true ∧ cur.fvarsBelow (base + j))
    (htele : CertPosTeleD J ctxL.WsGoal ctxL.env rootTargets ctx concTargets base nF j cur ords domNfs m resArgs) :
    ∃ domNfs' fieldCalls,
      CertTelePost ctxL ctx concTargets fvarTargets holeCls base nF j m cur ords domNfs resArgs domNfs' fieldCalls := by
  match htele with
  | .nil (hty := hty) hm har hargs =>
    refine ⟨[], [], ⟨.nil hm har hargs, rfl, rfl,
      (fun r hr => hA.names_eq ▸ (hargs r hr).1),
      (fun r hr => hA.nP_eq ▸ (hargs r hr).2), har, hm,
      (fun _ _ _ _ _ h => nomatch h),
      (fun _ hk => nomatch hk), ?_⟩⟩
    intro after hafter
    have hmk_sh : shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets (base + j - ctx.hi) 0
        (Expr.mkAppN (.fvar (ctx.nP + m) hty) resArgs)) =
        shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets (base + j + 0 - ctx.hi) 0
          (Expr.mkAppN (.fvar (ctxL.spec.nP + m) (.sort .zero)) resArgs)) := by
      rw [Nat.add_zero, certSubstHoles_mkAppN, certSubstHoles_mkAppN, hA.nP_eq]
      have hhi_m : ctxL.spec.nP + m < ctx.hi := by rw [hA.hi_eq]; omega
      simp only [certSubstHoles, show ¬ (ctxL.spec.nP + m < ctxL.spec.nP) by omega, hhi_m, ↓reduceIte]
    have hnot_pi : ∀ d b bm,
        shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets (base + j - ctx.hi) 0
          (Expr.mkAppN (.fvar (ctx.nP + m) hty) resArgs)) ≠ .forallE d b bm := by
      rw [certSubstHoles_mkAppN, hA.nP_eq]
      have hhi_m : ctxL.spec.nP + m < ctx.hi := by rw [hA.hi_eq]; omega
      simp only [certSubstHoles, show ¬ (ctxL.spec.nP + m < ctxL.spec.nP) by omega, hhi_m, ↓reduceIte,
        Nat.add_sub_cancel_left]
      have hct_shape : ∃ k us args0, concTargets.getD m (.sort .zero) = Expr.mkAppN (.const k us) args0 := by
        rcases hA.hole_shape m hm with ⟨_, hct, _, _⟩ | ⟨_, cKey, us_c, concArgs_c, _, hct, _, _, _⟩
        · exact ⟨_, _, _, hct⟩
        · exact ⟨_, _, _, hct⟩
      obtain ⟨k, us, args0, hct⟩ := hct_shape
      rw [hct, liftLooseBVars_mkAppN, Expr.liftLooseBVars, ← mkAppN_append]
      have hsh_mk : ∀ (f : KExpr) (xs : List KExpr),
          shiftExpr ctxL.off (Expr.mkAppN f xs) = Expr.mkAppN (shiftExpr ctxL.off f) (xs.map (shiftExpr ctxL.off)) := by
        intro f xs
        induction xs generalizing f with
        | nil => rfl
        | cons a rest ih => simp [Expr.mkAppN, ih (.app f a), shiftExpr]
      rw [hsh_mk]
      exact mkAppN_ne_forallE _ _ _
    have hafter_not_pi : ∀ d b bm, after ≠ .forallE d b bm := by
      intro d b bm h
      rw [h] at hafter
      cases hsh : shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets (base + j - ctx.hi) 0
          (Expr.mkAppN (.fvar (ctx.nP + m) hty) resArgs)) with
      | forallE d' b' bm' => exact hnot_pi d' b' bm' hsh
      | _ => rw [hsh] at hafter; exact False.elim hafter
    have hpeel_a : (peelAll after).1 = [] ∧ (peelAll after).2 = after := by
      cases after with
      | forallE d b bm => exact False.elim (hafter_not_pi d b bm rfl)
      | _ => simp [peelAll]
    refine ⟨by simp [hpeel_a.1], by rw [hpeel_a.2, ← hmk_sh]; exact hafter, fun _ hk => nomatch hk⟩
  | .cons (nF := nF') (dom := dom) (body := body) (domNf := domNf) (mb := mb)
      (ord := ord) (ords := ords') (restNfs := restNfs) hfd hord hnu hws hrest =>
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hcur_sc
    have hbi_lb : (body.instantiate1 (.fvar (base + j) dom)).looseBVarsBounded 0 = true :=
      looseBVarsBounded_instantiate1_of_zero rfl 0 body hcur_sc.1.2
    have hbi_fv : (body.instantiate1 (.fvar (base + j) dom)).fvarsBelow (base + (j + 1)) :=
      Expr.fvarsBelow_instantiate1_gen
        (show Expr.fvarsBelow (base + (j + 1)) (.fvar (base + j) dom) by show base + j < base + (j + 1); omega)
        0 (Expr.fvarsBelow_mono (by omega) hcur_sc.2.2)
    obtain ⟨restNfs', restCalls, hpost_rest⟩ :=
      certPosTeleD_to_recPos ctxL hroot hA hbase ⟨hbi_lb, hbi_fv⟩ hrest
    -- Lockstep tail helper shared by Arm 1 and Arm 2
    have hlock_tail : ∀ d_a b_a mb_a,
        ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets (base + j - ctx.hi) 0
          (.forallE dom body mb))) (.forallE d_a b_a mb_a) →
        ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets (base + j - ctx.hi) 0 dom)) d_a ∧
        ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctx.hi concTargets (base + (j + 1) - ctx.hi) 0
          (body.instantiate1 (.fvar (base + j) dom)))) b_a := by
      intro d_a b_a mb_a hfa
      simp only [certSubstHoles, shiftExpr] at hfa
      refine ⟨hfa.1, ?_⟩
      have hloc_s : base + (j + 1) - ctx.hi = (base + j - ctx.hi) + 1 := by omega
      have hhi_add : ctx.hi + (base + j - ctx.hi) = base + j := by omega
      have hci := certSubstHoles_instantiate1 hA.nP_le_hi concTargets dom 0 body hcur_sc.1.2
        (by rw [hhi_add]; exact hcur_sc.2.2)
      have hfa' := hfa.2.1
      rw [← hci] at hfa'
      simpa only [hloc_s, hhi_add] using hfa'
    rcases hws with ⟨hord_t, hdom_mf, hdom_nf⟩ | ⟨dom_conc, ws_c, hdom_c, hws_g, hnf_ws⟩
    · -- Arm 1: replace `domNf` with `dom` using `RecPosFieldD.constSelf`!
      have hfd_self : RecPosFieldD rulesJW ctxL.env ctxL.spec ctxL.g ctxL.memberSynTys
          ctx fvarTargets holeCls (base + j) (fun _ => False) 0 dom dom :=
        .constSelf hdom_mf hdom_nf (fun _ h => h)
      have hpost_dom : CertFieldPost ctxL ctx concTargets (base + j) (fun _ => False) 0 dom :=
        ⟨hcur_sc.1.1, hcur_sc.2.1, hA.names_eq ▸ hdom_mf, [], _, rfl, (fun _ hm => nomatch hm),
          Or.inl (certSubstHoles_memberFree_of_noFvarIn 0 dom (hA.names_eq ▸ hdom_mf) (hA.nP_eq ▸ hdom_nf))⟩
      refine ⟨dom :: restNfs', (fun _ => False, 0) :: restCalls,
        ⟨.cons hfd_self (fun _ => hdom_nf) (fun hbad => by rw [hord_t] at hbad; cases hbad) hpost_rest.recTele,
        by simp [hpost_rest.len_nfs'], by simp [hpost_rest.len_calls],
        hpost_rest.res_mf, hpost_rest.res_noFvar, hpost_rest.res_len, hpost_rest.m_lt, ?_, ?_, ?_⟩⟩
      · intro lo hi hhi hcur_nf nf' hnf'
        simp only [exprNoFvarIn, Bool.and_eq_true] at hcur_nf
        rcases List.mem_cons.mp hnf' with rfl | hnf'
        · exact Or.inr hcur_nf.1
        · have hbi_nf : exprNoFvarIn lo hi (body.instantiate1 (.fvar (base + j) dom)) = true :=
            Ix.Kernel.Model.Uniform.exprNoFvarIn_instantiate1 body (.fvar (base + j) dom) 0 hcur_nf.2
              (by simp [exprNoFvarIn, show ¬ (base + j < hi) by omega])
          rcases hpost_rest.noFvar_pres lo hi (by omega) hbi_nf nf' hnf' with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h2
      · intro k hk
        cases k with
        | zero => exact ⟨fun _ => False, 0, rfl, by simpa using hpost_dom⟩
        | succ k' =>
          have h := hpost_rest.field_post k' (Nat.lt_of_succ_lt_succ hk)
          simpa only [List.getElem?_cons_succ, List.getD_cons_succ, show j + (k' + 1) = (j + 1) + k' by omega] using h
      · intro after hafter
        cases after with
        | forallE d_a b_a mb_a =>
          obtain ⟨hd_eq, hb_eq⟩ := hlock_tail d_a b_a mb_a hafter
          obtain ⟨hlen_b, hret_b, hstep_b⟩ := hpost_rest.lockstep b_a hb_eq
          refine ⟨by simp [peelAll, hlen_b],
            by simp only [peelAll]; simpa only [show base + j + (nF' + 1) = base + (j + 1) + nF' by omega] using hret_b,
            fun k hk => ?_⟩
          cases k with
          | zero =>
            simp only [peelAll, List.getD_cons_zero, Nat.add_zero]
            refine Or.inl ⟨?_, hd_eq⟩
            rw [← exprEqPW_exprMemberFree ctxL.spec.memberNames hd_eq, exprMemberFree_shiftExpr]
            exact certSubstHoles_memberFree_of_noFvarIn 0 dom (hA.names_eq ▸ hdom_mf) (hA.nP_eq ▸ hdom_nf)
          | succ k' =>
            simp only [peelAll, List.getD_cons_succ]
            simpa only [show base + j + (k' + 1) = base + (j + 1) + k' by omega] using
              hstep_b k' (Nat.lt_of_succ_lt_succ hk)
        | _ => simp only [certSubstHoles, shiftExpr] at hafter; exact False.elim hafter
    · -- Arm 2: lift `hfd` directly via `certPosFieldD_to_recPos`, keeping `domNf`!
      obtain ⟨calleeCls, tl, hrec_fd, hpost_fd⟩ :=
        certPosFieldD_to_recPos ctxL hroot hA (by omega) ⟨hcur_sc.1.1, hcur_sc.2.1⟩ hfd
      have hnu_rec : ord = false → ∀ nf' ∈ restNfs', exprNoFvarIn (base + j) (base + j + 1) nf' = true := by
        intro hof nf' hnf'
        obtain ⟨hbody_lb0, hrest_nf⟩ := hnu hof
        have hbi_eq : body.instantiate1 (.fvar (base + j) dom) = body :=
          instantiate1_of_looseBVarsBounded _ 0 body hbody_lb0
        have hbi_nf : exprNoFvarIn (base + j) (base + j + 1) (body.instantiate1 (.fvar (base + j) dom)) = true := by
          rw [hbi_eq]; exact exprNoFvarIn_of_fvarsBelow body hcur_sc.2.2
        rcases hpost_rest.noFvar_pres (base + j) (base + j + 1) (by omega) hbi_nf nf' hnf' with h1 | h2
        · exact hrest_nf nf' h1
        · exact h2
      refine ⟨domNf :: restNfs', (calleeCls, tl) :: restCalls,
        ⟨.cons hrec_fd hord hnu_rec hpost_rest.recTele,
        by simp [hpost_rest.len_nfs'], by simp [hpost_rest.len_calls],
        hpost_rest.res_mf, hpost_rest.res_noFvar, hpost_rest.res_len, hpost_rest.m_lt, ?_, ?_, ?_⟩⟩
      · intro lo hi hhi hcur_nf nf' hnf'
        simp only [exprNoFvarIn, Bool.and_eq_true] at hcur_nf
        rcases List.mem_cons.mp hnf' with rfl | hnf'
        · exact Or.inl (List.mem_cons_self ..)
        · have hbi_nf : exprNoFvarIn lo hi (body.instantiate1 (.fvar (base + j) dom)) = true :=
            Ix.Kernel.Model.Uniform.exprNoFvarIn_instantiate1 body (.fvar (base + j) dom) 0 hcur_nf.2
              (by simp [exprNoFvarIn, show ¬ (base + j < hi) by omega])
          rcases hpost_rest.noFvar_pres lo hi (by omega) hbi_nf nf' hnf' with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h2
      · intro k hk
        cases k with
        | zero => exact ⟨calleeCls, tl, rfl, by simpa using hpost_fd⟩
        | succ k' =>
          have h := hpost_rest.field_post k' (Nat.lt_of_succ_lt_succ hk)
          simpa only [List.getElem?_cons_succ, List.getD_cons_succ, show j + (k' + 1) = (j + 1) + k' by omega] using h
      · intro after hafter
        cases after with
        | forallE d_a b_a mb_a =>
          obtain ⟨hd_eq, hb_eq⟩ := hlock_tail d_a b_a mb_a hafter
          obtain ⟨hlen_b, hret_b, hstep_b⟩ := hpost_rest.lockstep b_a hb_eq
          refine ⟨by simp [peelAll, hlen_b],
            by simp only [peelAll]; simpa only [show base + j + (nF' + 1) = base + (j + 1) + nF' by omega] using hret_b,
            fun k hk => ?_⟩
          cases k with
          | zero =>
            simp only [peelAll, List.getD_cons_zero, Nat.add_zero]
            refine Or.inr ⟨dom_conc, ws_c,
              exprEqPW_trans (exprEqPW_shiftExpr ctxL.off (hA.nP_eq ▸ hdom_c).symm) hd_eq,
              hws_g, exprEqPW_shiftExpr ctxL.off (hA.nP_eq ▸ hnf_ws)⟩
          | succ k' =>
            simp only [peelAll, List.getD_cons_succ]
            simpa only [show base + j + (k' + 1) = base + (j + 1) + k' by omega] using
              hstep_b k' (Nat.lt_of_succ_lt_succ hk)
        | _ => simp only [certSubstHoles, shiftExpr] at hafter; exact False.elim hafter
termination_by structural htele

end

/-- Top-level root-constructor bridge: lifts a root constructor's `CertPosTeleD` derivation into
BOTH `RecRootCtorWalkJ` (with explicit `effNorm` matching `pfDoms` on Arm 1 and `pfNorm` on Arm 2)
AND all `fieldsClassify_recCtorChecked` field/return properties! -/
theorem recRootCtorWalkJ_of_cert {J : JudgementsW .anon} (ctxL : CertRecLiftCtx J)
    {m j : Nat} {eF : FlatEntry} {ci : TargetMajor .anon} {indD : IndData}
    {xs : List (ClassCtor .anon)} {x : ClassCtor .anon}
    {holes0 : List KExpr} {openedCur tyC : KExpr} {sC : Level}
    {ords : List Bool} {domNfs resArgs : List KExpr}
    {cty after pfRet : KExpr} {pfDoms pfNorm : List KExpr} {ri rm : List Nat} {np : Nat}
    (hm : m < ctxL.spec.members.length)
    (heF : ctxL.derivedF[m]? = some eF)
    (hci : ctxL.g.cls[m]? = some ci)
    (hind : ctxL.V.ind eF.addr = some (some indD))
    (hxs : ctxL.g.ctors[m]? = some xs)
    (hx : xs[j]? = some x)
    (hholes_len : holes0.length = ctxL.spec.members.length)
    (hholes_ok : ∀ m' < ctxL.spec.members.length, ∃ synM instM,
      ctxL.memberSynTys[m']? = some synM ∧
      uInstPisWith ctxL.g.params synM = some instM ∧
      holes0[m']? = some (.fvar (ctxL.spec.nP + m') instM))
    (hcrest : uNestCrest ctxL.spec.memberNames (ctxL.spec.lps.map .param) ctxL.g.params holes0
      (x.cv.type.instantiateLevelParams x.cv.levelParams (ctxL.spec.lps.map .param)) = some openedCur)
    (hopen_lpd : openedCur.allLevelParamsDefined ctxL.spec.lps = true)
    (hopen_ws : Expr.WScoped ctxL.spec.posCtx.hi openedCur)
    (hopen_res : openedCur.constsResolve ctxL.env = true)
    (hinf : J.infer ctxL.env ctxL.spec.posCtx.hi openedCur tyC)
    (hsort : J.sort ctxL.env ctxL.spec.posCtx.hi tyC sC)
    (htele : CertPosTeleD J ctxL.WsGoal ctxL.env
      (certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP)
      ctxL.spec.posCtx
      (certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP)
      ctxL.spec.posCtx.hi x.nF 0 openedCur ords domNfs m resArgs)
    (hctor : ctxL.V.ctor indD.blk indD.idx j = some (cty, np))
    (hnp : np = indD.np)
    (hcty_fv : cty.hasFvar = false)
    (hcty_lb : cty.looseBVarsBounded 0 = true)
    (hcty_lpd : cty.allLevelParamsDefined (List.range indD.nl) = true)
    (hlvl_nl : eF.levels.length = indD.nl)
    (hcty_shift : RKeysAt ctxL.V ctxL.S_shift cty)
    (hcty_keys : ∀ k, Binding.KeyIn k cty → k ∉ ctxL.spec.memberNames →
      ∀ a, ctxL.V.addr k = some a → ctxL.S_before a)
    (hcv_eq : ExprEqPW x.cv.type cty)
    (hcv_lps : x.cv.levelParams = List.range indD.nl)
    (hpeel : peelMotiveParams ctxL.spec.nP eF.aux (eF.params.map (shiftExpr ctxL.off)) np 0
      (exprInstLevels (eF.levels.map (shiftLevel ctxL.off)) cty) = some after)
    (hfc : fieldsClassify ctxL.V ctxL.f ctxL.flat 0 0 after = some (pfDoms, ri, rm, pfRet, pfNorm))
    (hpfDoms_cr : ∀ d ∈ pfDoms, d.constsResolve ctxL.env = true)
    (hpfNorm_cr : ∀ nd ∈ pfNorm, nd.constsResolve ctxL.env = true)
    (hxnF : x.nF = pfDoms.length)
    (hxkinds : x.kinds = kindsOfFields ctxL.V ctxL.flat 0 pfNorm)
    (htyD_eq : ExprEqPW (uReplaceFVars (recNfBackMap ctxL.spec.nP ctxL.spec.posCtx.hi
      (rootMemberTargets ctxL.spec ctxL.g) []) openedCur) x.tyD) :
    ∃ (domNfs' : List KExpr) (fieldCalls : List ((Nat → Prop) × Nat)),
      domNfs'.length = x.nF ∧
      (∀ i < x.nF,
        (isRecField ctxL.V ctxL.flat i (pfNorm.getD i default) = none ∧
          ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctxL.spec.posCtx.hi
            (certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP)
            i 0 (domNfs'.getD i default))) (pfDoms.getD i default)) ∨
        ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctxL.spec.posCtx.hi
          (certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP)
          i 0 (domNfs'.getD i default))) (pfNorm.getD i default)) ∧
      pfRet.getAppArgs.length = ci.nPc + ci.nIdx ∧
      (∀ a ∈ pfRet.getAppArgs.drop ci.nPc, exprMemberFree ctxL.spec.memberNames a = true) ∧
      pfRet.getAppArgs.take ctxL.spec.nP =
        ((List.range ctxL.spec.nP).map fun p => (Expr.bvar (ctxL.spec.nP + pfDoms.length - 1 - p) : KExpr)) ∧
      (∀ i nd t, pfNorm[i]? = some nd → isRecField ctxL.V ctxL.flat i nd = some t →
        ∃ hlt : t < ctxL.flat.length,
          let et := ctxL.flat[t]'hlt
          let ct := ctxL.g.cls.getD t default
          let leafR := (peelAll nd).2
          let tele := (peelAll nd).1.length
          (∀ d ∈ (peelAll nd).1, exprMemberFree ctxL.spec.memberNames d = true) ∧
          leafR.getAppArgs.length = ct.nPc + ct.nIdx ∧
          (∀ a ∈ leafR.getAppArgs.drop ct.nPc, exprMemberFree ctxL.spec.memberNames a = true) ∧
          (et.aux = false →
            (∀ k_fn us_fn, leafR.getAppFn = .const k_fn us_fn →
              us_fn.length = et.levels.length ∧
              ∀ φ : LevelParam → Nat,
                (us_fn.map (invPosLevel (recLevelParams ctxL.bnl ctxL.off))).map (Level.eval φ) =
                  ct.lvls.map (Level.eval φ)) ∧
            leafR.getAppArgs.take ct.nPc =
              (List.range ct.nPc).map fun p => .bvar (ctxL.spec.nP + i + tele - 1 - p)) ∧
          (et.aux = true → tele = 0 ∨ ∀ s ∈ et.params, s.looseBVarsBounded 0 = true)) ∧
      (∀ dfvs ws,
        dfvs.length = x.nF →
        (∀ i < x.nF, ∃ e0,
          ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctxL.spec.posCtx.hi
            (certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP)
            i 0 (domNfs'.getD i default))) (shiftExpr ctxL.off e0) ∧
          ExprEqPW (substBVars (ctxL.g.params ++ dfvs.take i) 0 e0) (ws.getD i default)) →
        RecRootCtorWalkJ rulesJW ctxL.env ctxL.spec ctxL.g ctxL.memberSynTys m x dfvs ws) := by
  have hm_fl : m < ctxL.flat.length := by have := ctxL.hspec_k_le; omega
  have hA_root := CertFrameAligned.rootFrame ctxL
  have hhi_root : ctxL.spec.posCtx.hi = ctxL.spec.nP + ctxL.spec.members.length := by
    simp [UniformBlockSpec.posCtx, PosCtx.hi, PosCtx.totalHoles, PosCtx.k, ctxL.hspec_k_len]
  have hcur_sc : openedCur.looseBVarsBounded 0 = true ∧ openedCur.fvarsBelow ctxL.spec.posCtx.hi := by
    refine uNestCrest_scoping (by rw [hholes_len, ctxL.hspec_k_len])
      (by rw [hhi_root, ctxL.hspec_k_len]; omega)
      (fun d hd => by
        obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hd
        obtain ⟨ty, hty⟩ := ctxL.hg_params_fvar p (ctxL.hg_params_len ▸ hp)
        have heq : ctxL.g.params[p]'hp = .fvar p ty := Option.some.inj ((List.getElem?_eq_getElem hp).symm.trans hty)
        rw [heq]; exact ⟨rfl, by rw [hhi_root]; show p < ctxL.spec.nP + ctxL.spec.members.length; have := ctxL.hg_params_len; omega⟩)
      (fun h hh => by
        obtain ⟨m', hm', rfl⟩ := List.mem_iff_getElem.mp hh
        obtain ⟨_, _, _, _, hget⟩ := hholes_ok m' (hholes_len ▸ hm')
        have heq : holes0[m']'hm' = .fvar (ctxL.spec.nP + m') _ :=
          Option.some.inj ((List.getElem?_eq_getElem hm').symm.trans hget)
        rw [heq]; exact ⟨rfl, by rw [hhi_root]; show ctxL.spec.nP + m' < ctxL.spec.nP + ctxL.spec.members.length; omega⟩)
      (by rw [Expr.hasFvar_instantiateLevelParams, exprEqPW_hasFvar hcv_eq]; exact hcty_fv)
      (by rw [Expr.looseBVarsBounded_instantiateLevelParams, exprEqPW_looseBVarsBounded hcv_eq]; exact hcty_lb)
      hcrest
  obtain ⟨domNfs', fieldCalls, hpost⟩ := certPosTeleD_to_recPos ctxL rfl hA_root (Nat.le_refl _)
    (by simpa using hcur_sc) htele
  obtain ⟨eF_m, heF_m, heFm_aux, _, heFm_lvls, heFm_key, _⟩ := ctxL.hflat_member m hm
  have heF_eq : eF_m = eF := Option.some.inj (heF_m.symm.trans heF); subst eF_m
  obtain ⟨eF', ci', indD', heF', hci', hind', hci_ind, hci_nPc, hci_nIdx, _, _, hauxF, _⟩ :=
    ctxL.hflat_entry m hm_fl
  have heF_eq2 : eF' = eF := Option.some.inj (heF'.symm.trans heF); subst eF'
  have hci_eq2 : ci' = ci := Option.some.inj (hci'.symm.trans hci); subst ci'
  have hind_eq2 : indD' = indD := Option.some.inj (Option.some.inj (hind'.symm.trans hind)); subst indD'
  have hnp_nP : indD.np = ctxL.spec.nP := hci_nPc.symm.trans (hauxF heFm_aux).1
  let rootTargets := certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP
  have hcur_after : ExprEqPW (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP ctxL.spec.posCtx.hi rootTargets 0 0 openedCur)) after := by
    rw [hhi_root]
    refine certPos_crest_after_eq (baseHi := ctxL.spec.nP) (hi := ctxL.spec.nP + ctxL.spec.members.length)
      (targets := rootTargets) (names := ctxL.spec.memberNames) (us := (List.range ctxL.bnl).map .param)
      (ds := ctxL.g.params) (holes := holes0) (concArgs := certBvarsDesc ctxL.spec.nP ctxL.spec.nP)
      (eF := eF) (indD := indD) (cvCj := x.cv)
      (Nat.le_refl _) (by rw [ctxL.hspec_k_len]) hnp
      (by rw [certBvarsDesc_length, ctxL.hg_params_len])
      (by rw [ctxL.hg_params_len, hnp, hnp_nP])
      (fun m' hm' => by
        obtain ⟨_, instM, _, _, hget⟩ := hholes_ok m' (ctxL.hspec_k_len ▸ hm')
        exact ⟨instM, hget⟩)
      (fun m' hm' => by
        simp only [Nat.sub_self, Nat.zero_add, rootTargets, certRootHoleTargets,
          List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm', Option.map_some, Option.getD_some])
      (fun k p d hpd => by
        have hp_nP : p < ctxL.spec.nP := by rw [← ctxL.hg_params_len]; exact (List.getElem?_eq_some_iff.mp hpd).1
        obtain ⟨ty, hty⟩ := ctxL.hg_params_fvar p hp_nP
        have hd_eq : d = .fvar p ty := Option.some.inj (hpd.symm.trans hty)
        rw [hd_eq, certSubstHoles]
        simp only [hp_nP, ↓reduceIte, Nat.add_zero, List.getD_eq_getElem?_getD,
          certBvarsDesc_getElem? ctxL.spec.nP ctxL.spec.nP p hp_nP, Option.getD_some,
          Expr.liftLooseBVars, Nat.zero_le]
        congr 1; omega)
      hcty_fv hcty_lpd hcv_eq hcv_lps
      (by rw [← hlvl_nl, heFm_lvls]) (fun _ => by rw [heFm_lvls])
      (fun p hp => by
        have hp_nP : p < ctxL.spec.nP := by omega
        simp only [substParamFor, heFm_aux, Nat.zero_add, List.getD_eq_getElem?_getD,
          certBvarsDesc_getElem? ctxL.spec.nP ctxL.spec.nP p hp_nP, Option.getD_some, shiftExpr]
        exact ExprEqPW.refl _)
      (by simpa only [ctxL.hspec_lps] using hcrest) hpeel
  have hafter_keys := certPos_extract_after_keys hnp hcty_fv hcty_shift hcty_keys
    (fun _ => hnp_nP) (fun hbad => by rw [heFm_aux] at hbad; cases hbad) hpeel hfc hpfDoms_cr
  have hret_target : ∃ us_r concArgs_r,
      rootTargets.getD m (.sort .zero) = Expr.mkAppN (.const ci.ind us_r) concArgs_r ∧
      concArgs_r.length = ci.nPc ∧
      ctxL.spec.posCtx.holeAr m = ci.nIdx ∧
      (m < ctxL.spec.members.length → concArgs_r = certBvarsDesc ctxL.spec.nP ctxL.spec.nP) := by
    have hm_mn : m < ctxL.spec.memberNames.length := ctxL.hspec_k_len.symm ▸ hm
    refine ⟨(List.range ctxL.bnl).map .param, certBvarsDesc ctxL.spec.nP ctxL.spec.nP, ?_,
      by rw [certBvarsDesc_length, (hauxF heFm_aux).1],
      by simp [UniformBlockSpec.posCtx, PosCtx.holeAr, PosCtx.k, ctxL.hspec_k_len, hm,
          hci_nIdx, (hauxF heFm_aux).2.2, List.getD_eq_getElem?_getD],
      fun _ => rfl⟩
    simp only [rootTargets, certRootHoleTargets, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hm_mn, Option.map_some, Option.getD_some, hci_ind, heFm_key]
  have hextract := certTelePost_extract_fields hA_root hpost hm_fl hci hcur_after hfc hpfNorm_cr hafter_keys hret_target
  refine ⟨domNfs', fieldCalls, hpost.len_nfs', hextract.2.1, hextract.2.2.1, hextract.2.2.2.1,
    hextract.2.2.2.2.1 hm, ?_, ?_⟩
  · intro i nd t hnd_get hir
    obtain ⟨_, ht_lt, _, htele_mf, hleaf_alen, hleaf_idxmf, hauxF_ok, hauxT_ok, _⟩ :=
      hextract.2.2.2.2.2 i nd t hnd_get hir
    exact ⟨ht_lt, htele_mf, hleaf_alen, hleaf_idxmf, hauxF_ok, hauxT_ok⟩
  · intro dfvs ws hdfvs_len hws_match
    refine ⟨holes0, openedCur, tyC, sC, ords, domNfs', resArgs, fieldCalls,
      hholes_len, hholes_ok, hcrest, hcur_sc.1, hopen_ws, hopen_lpd, hopen_res,
      ctxL.hJ_hom.infer hinf, ctxL.hJ_hom.sort hsort, hpost.recTele, ?_, hpost.res_mf, ?_, htyD_eq, ?_⟩
    · intro d hd
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
      obtain ⟨_, _, _, _, _, hmf, _⟩ := hpost.field_post k (hpost.len_nfs' ▸ hk)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hmf
    · intro i t tl hki
      have hi_norm : i < pfNorm.length := by
        have := (List.getElem?_eq_some_iff.mp hki).1
        rw [hxkinds, kindsOfFields_length] at this; exact this
      set nd := pfNorm[i]'hi_norm
      have hnd_get : pfNorm[i]? = some nd := List.getElem?_eq_getElem hi_norm
      rw [hxkinds, kindsOfFields_getElem? ctxL.V ctxL.flat 0 pfNorm hnd_get] at hki
      simp only [Nat.zero_add, Option.some.injEq] at hki
      cases hir : isRecField ctxL.V ctxL.flat i nd with
      | none => rw [hir] at hki; cases hki
      | some t' =>
        rw [hir] at hki; injection hki with ht_eq htl_eq; subst htl_eq; subst ht_eq
        exact (hextract.2.2.2.2.2 i nd t' hnd_get hir).2.2.1
    · intro i hi
      obtain ⟨e0, he0_sh, he0_ws⟩ := hws_match i hi
      obtain ⟨_, _, _, hnf_lb, hnf_fv, _⟩ := hpost.field_post i hi
      have hback := exprEqPW_uReplaceFVars_recNfBackMap_certSubstHoles (loc := i) (dfvs := dfvs)
        hA_root.nP_le_hi ctxL.hg_params_len ctxL.hg_params_fvar (by omega)
        (by rw [hA_root.concTargets_len, hA_root.hi_eq]; omega)
        (by rw [hA_root.fvarTargets_len, hA_root.hi_eq]; omega)
        (fun q hq => by
          have hq' : q < ctxL.spec.posCtx.totalHoles := by rw [hA_root.hi_eq] at hq; omega
          have htok := hA_root.targets_ok q hq'
          exact ⟨htok.2.1, htok.2.2.2⟩)
        0 (domNfs'.getD i default) hnf_lb (by simpa [Nat.add_comm] using hnf_fv)
      have he0_eq := exprEqPW_of_shiftExpr ctxL.off he0_sh
      exact exprEqPW_trans hback
        (exprEqPW_trans
          (exprEqPW_substBVars_congr (list_forall₂_iff_getElem.mpr ⟨rfl, fun _ _ _ => ExprEqPW.refl _⟩) 0 he0_eq)
          he0_ws)

/-- Top-level auxiliary-class bridge: lifts a group-head `CertPosContMem` family (from
`ModeledBlockCertData.aux_pos`) into BOTH `UniformRecsProof.aux_seeds` for any member `cLoc` of the
container group AND all `fieldsClassify_recCtorChecked` field/return properties for every
constructor of class `c`. -/
theorem auxSeed_of_cert {J : JudgementsW .anon} (ctxL : CertRecLiftCtx J)
    {c cLoc : Nat} {eF : FlatEntry} {ci : TargetMajor .anon} {indD : IndData}
    {cvC : ConstantVal .anon} {capsC : IndCaps .anon}
    {holes0 pArgs : List KExpr} {grpNames : List KKey} {cIdxs : List Nat} {instTys : List KExpr}
    (hc_ge : ctxL.spec.members.length ≤ c)
    (hc_lt : c < ctxL.flat.length)
    (heF : ctxL.derivedF[c]? = some eF)
    (hci : ctxL.g.cls[c]? = some ci)
    (hind : ctxL.V.ind eF.addr = some (some indD))
    (hfC : ctxL.env.find? ci.ind = some (.indInfo cvC capsC))
    (hnqC : ci.ind ≠ Ix.Kernel.quotName)
    (hnmC : ctxL.spec.memberNames.contains ci.ind = false)
    (hall_ne : capsC.all ≠ [])
    (hholes_len : holes0.length = ctxL.spec.members.length)
    (hholes_ok : ∀ m < ctxL.spec.members.length, ∃ synM instM,
      ctxL.memberSynTys[m]? = some synM ∧
      uInstPisWith ctxL.g.params synM = some instM ∧
      holes0[m]? = some (.fvar (ctxL.spec.nP + m) instM))
    (hpArgs_len : pArgs.length = capsC.nparams)
    (hpArgs_ok : ∀ d ∈ pArgs, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow ctxL.spec.posCtx.hi ∧
      FvarLeavesMatch (ctxL.g.params ++ holes0) d ∧ exprMemberFree ctxL.spec.memberNames d = true)
    (hpArgs_align : ∀ p < eF.params.length,
      ExprEqPW
        (certSubstHoles ctxL.spec.nP ctxL.spec.posCtx.hi
          (certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP)
          0 0 (pArgs.getD p default))
        (eF.params.getD p default))
    (hnd : grpNames.Nodup)
    (hiff : ∀ x, x ∈ grpNames ↔ x ∈ capsC.all)
    (hcLen : cIdxs.length = grpNames.length)
    (hiLen : instTys.length = grpNames.length)
    (hcLoc_lt : cLoc < grpNames.length)
    (hcLoc_ind : grpNames.getD cLoc default = ci.ind)
    (hinf0 : ∃ tyF, J.infer ctxL.env ctxL.spec.posCtx.hi
      (Expr.mkAppN (.const (grpNames.getD 0 default) ci.lvls) pArgs) tyF)
    (hmem_all : ∀ cL < grpNames.length,
      CertPosContMem J ctxL.WsGoal ctxL.env
        (certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP)
        ctxL.spec.posCtx ctxL.spec.posCtx
        (certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP)
        cvC.levelParams capsC.nparams ci.lvls pArgs ctxL.spec.resSort grpNames cIdxs instTys cL) :
    let grpClsRel := mkGrpClsRel ctxL ctxL.spec.posCtx.hi
      (certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP)
      grpNames ci.lvls pArgs
    (pArgs.length = ci.ds.length ∧
     (∀ p < ci.ds.length,
       ExprEqPW (uReplaceFVars (recNfBackMap ctxL.spec.nP ctxL.spec.posCtx.hi
         (rootMemberTargets ctxL.spec ctxL.g) []) (pArgs.getD p default))
         (ci.ds.getD p default)) ∧
     grpClsRel cLoc c ∧
     (∃ tyF, rulesJW.infer ctxL.env ctxL.spec.posCtx.hi
       (Expr.mkAppN (.const (grpNames.getD 0 default) ci.lvls) pArgs) tyF) ∧
     ∀ cL < grpNames.length,
       RecPosContMem rulesJW ctxL.env ctxL.spec ctxL.g ctxL.memberSynTys
         ctxL.spec.posCtx ctxL.spec.posCtx (rootMemberTargets ctxL.spec ctxL.g)
         (rootHoleCls ctxL.spec.members.length)
         cvC.levelParams capsC.nparams ci.lvls pArgs ctxL.spec.resSort
         grpNames cIdxs instTys grpClsRel cL) ∧
    (∀ (j : Nat) (xs : List (ClassCtor .anon)) (x : ClassCtor .anon)
        (cty after pfRet : KExpr) (pfDoms pfNorm : List KExpr) (ri rm : List Nat) (np : Nat),
      ctxL.g.ctors[c]? = some xs → xs[j]? = some x →
      j < capsC.ctors.length →
      ctxL.V.ctor indD.blk indD.idx j = some (cty, np) →
      np = indD.np →
      cty.hasFvar = false →
      cty.looseBVarsBounded 0 = true →
      cty.allLevelParamsDefined (List.range indD.nl) = true →
      eF.levels.length = indD.nl →
      RKeysAt ctxL.V ctxL.S_shift cty →
      (∀ k, Binding.KeyIn k cty → k ∉ ctxL.spec.memberNames →
        ∀ a, ctxL.V.addr k = some a → ctxL.S_before a) →
      ExprEqPW x.cv.type cty →
      x.cv.levelParams = List.range indD.nl →
      peelMotiveParams ctxL.spec.nP eF.aux (eF.params.map (shiftExpr ctxL.off)) np 0
        (exprInstLevels (eF.levels.map (shiftLevel ctxL.off)) cty) = some after →
      fieldsClassify ctxL.V ctxL.f ctxL.flat 0 0 after = some (pfDoms, ri, rm, pfRet, pfNorm) →
      (∀ d ∈ pfDoms, d.constsResolve ctxL.env = true) →
      (∀ nd ∈ pfNorm, nd.constsResolve ctxL.env = true) →
      x.nF = pfDoms.length →
      x.kinds = kindsOfFields ctxL.V ctxL.flat 0 pfNorm →
      pfRet.getAppArgs.length = ci.nPc + ci.nIdx ∧
      (∀ a ∈ pfRet.getAppArgs.drop ci.nPc, exprMemberFree ctxL.spec.memberNames a = true) ∧
      (∀ i nd t, pfNorm[i]? = some nd → isRecField ctxL.V ctxL.flat i nd = some t →
        ∃ hlt : t < ctxL.flat.length,
          let et := ctxL.flat[t]'hlt
          let ct := ctxL.g.cls.getD t default
          let leafR := (peelAll nd).2
          let tele := (peelAll nd).1.length
          (∀ d ∈ (peelAll nd).1, exprMemberFree ctxL.spec.memberNames d = true) ∧
          leafR.getAppArgs.length = ct.nPc + ct.nIdx ∧
          (∀ a ∈ leafR.getAppArgs.drop ct.nPc, exprMemberFree ctxL.spec.memberNames a = true) ∧
          (et.aux = false →
            (∀ k_fn us_fn, leafR.getAppFn = .const k_fn us_fn →
              us_fn.length = et.levels.length ∧
              ∀ φ : LevelParam → Nat,
                (us_fn.map (invPosLevel (recLevelParams ctxL.bnl ctxL.off))).map (Level.eval φ) =
                  ct.lvls.map (Level.eval φ)) ∧
            leafR.getAppArgs.take ct.nPc =
              (List.range ct.nPc).map fun p => .bvar (ctxL.spec.nP + i + tele - 1 - p)) ∧
          (et.aux = true → tele = 0 ∨ ∀ s ∈ et.params, s.looseBVarsBounded 0 = true))) := by
  have hA_root := CertFrameAligned.rootFrame ctxL
  let rootTargets := certRootHoleTargets ctxL.spec.memberNames ((List.range ctxL.bnl).map .param) ctxL.spec.nP
  obtain ⟨eF', ci', indD', heF', hci', hind', hci_ind, hci_nPc, hci_nIdx, hci_lvls, _, _, hauxT⟩ :=
    ctxL.hflat_entry c hc_lt
  have heF_eq : eF' = eF := Option.some.inj (heF'.symm.trans heF); subst eF'
  have hci_eq : ci' = ci := Option.some.inj (hci'.symm.trans hci); subst ci'
  have hind_eq : indD' = indD := Option.some.inj (Option.some.inj (hind'.symm.trans hind)); subst indD'
  have hfl_c := ctxL.flat_getElem? heF
  have heF_aux : eF.aux = true := by
    cases hax : eF.aux with
    | true => rfl
    | false =>
      have hbad := (ctxL.hflat_nonaux_lt c hc_lt _ hfl_c).mp (by simp [shiftFlatEntry, hax])
      omega
  have hind_eq_c := ctxL.henv_ind_eq c hc_lt eF ci indD cvC capsC heF hci hind hfC
  have hgrp_not_mem : ∀ c' < grpNames.length,
      ctxL.spec.memberNames.contains (grpNames.getD c' default) = false := by
    intro c' hc'
    have hmem_g : grpNames.getD c' default ∈ grpNames := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some]
      exact List.getElem_mem hc'
    exact (ctxL.henv_ind_block_disj ci.ind cvC capsC hfC hnmC _ ((hiff _).mp hmem_g)).1
  have hgrp_dims : ∀ c' < grpNames.length, ∀ t < ctxL.flat.length, ∀ et,
      ctxL.flat[t]? = some et → ctxL.V.key et.addr = grpNames.getD c' default →
      pArgs.length = (ctxL.g.cls.getD t default).nPc ∧
      cIdxs.getD c' 0 = (ctxL.g.cls.getD t default).nIdx := by
    intro c' hc' t ht et het hkey
    cases hmc : hmem_all c' hc' with
    | mk hf_cm hlps_cm hinst_cm hstrip_cm _ _ _ _ =>
      obtain ⟨eF_t, ci_t, indD_t, heF_t, hci_t, hind_t, hci_t_ind, hci_t_nPc, hci_t_nIdx, _⟩ :=
        ctxL.hflat_entry t ht
      have hfl_t := ctxL.flat_getElem? heF_t
      rw [het, Option.some.injEq] at hfl_t
      have hci_eq_c' : ci_t.ind = grpNames.getD c' default := by
        rw [hci_t_ind, ← hkey, hfl_t]; rfl
      have hmem_g : grpNames.getD c' default ∈ grpNames := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some]
        exact List.getElem_mem hc'
      have hnparams_eq := (ctxL.henv_ind_block_disj ci.ind cvC capsC hfC hnmC _ ((hiff _).mp hmem_g)).2 _ _ hf_cm
      have hind_eq_t := ctxL.henv_ind_eq t ht eF_t ci_t indD_t _ _ heF_t hci_t hind_t (hci_eq_c'.symm ▸ hf_cm)
      have hct_get : ctxL.g.cls.getD t default = ci_t := by
        rw [List.getD_eq_getElem?_getD, hci_t]; rfl
      rw [hct_get, hci_t_nPc, hci_t_nIdx]
      refine ⟨by omega, ?_⟩
      exact hind_eq_t.2 ci.lvls pArgs (instTys.getD c' default) (cIdxs.getD c' 0) _ _
        (hlps_cm ▸ hinst_cm) hstrip_cm (by omega)
  have hpArgs_simple : ∀ d ∈ pArgs, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow ctxL.spec.posCtx.hi ∧
      exprMemberFree ctxL.spec.memberNames d = true :=
    fun d hd => ⟨(hpArgs_ok d hd).1, (hpArgs_ok d hd).2.1, (hpArgs_ok d hd).2.2.2⟩
  have hds_len : pArgs.length = ci.ds.length := by
    rw [(hauxT heF_aux).2.2, List.length_map, (hauxT heF_aux).1, ← hind_eq_c.1, hpArgs_len]
  have hrel_c : mkGrpClsRel ctxL ctxL.spec.posCtx.hi rootTargets grpNames ci.lvls pArgs cLoc c := by
    refine ⟨hc_lt, shiftFlatEntry ctxL.off eF, hfl_c, by simp [shiftFlatEntry, heF_aux],
      by rw [shiftFlatEntry, ← hci_ind, hcLoc_ind],
      by simp [shiftFlatEntry, hci_lvls],
      fun _ => by simp [shiftFlatEntry, hci_lvls],
      by simp [shiftFlatEntry, (hauxT heF_aux).1, ← hind_eq_c.1, hpArgs_len],
      fun p hp => ?_⟩
    have hp_eF : p < eF.params.length := by simpa [shiftFlatEntry] using hp
    have hget_sh : (shiftFlatEntry ctxL.off eF).params.getD p default =
        shiftExpr ctxL.off (eF.params.getD p default) := by
      rw [shiftFlatEntry, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hp_eF]; rfl
    rw [hget_sh]
    exact exprEqPW_shiftExpr ctxL.off (hpArgs_align p hp_eF)
  refine ⟨⟨hds_len, ?_, hrel_c, (let ⟨tyF, h⟩ := hinf0; ⟨tyF, ctxL.hJ_hom.infer h⟩), fun cL hcL =>
    certPosContMem_to_recPos ctxL rfl hA_root hA_root hcLen hgrp_not_mem hgrp_dims hpArgs_simple
      (hmem_all cL hcL)⟩, ?_⟩
  · intro p hp
    have hp_eF : p < eF.params.length := by rw [(hauxT heF_aux).2.2, List.length_map] at hp; exact hp
    have hp_p : p < pArgs.length := hds_len.symm ▸ hp
    have hd_ok := hpArgs_simple (pArgs[p]'hp_p) (List.getElem_mem hp_p)
    have hback := exprEqPW_uReplaceFVars_recNfBackMap_certSubstHoles (loc := 0) (dfvs := [])
      hA_root.nP_le_hi ctxL.hg_params_len ctxL.hg_params_fvar (Nat.le_refl _)
      (by rw [hA_root.concTargets_len, hA_root.hi_eq]; omega)
      (by rw [hA_root.fvarTargets_len, hA_root.hi_eq]; omega)
      (fun q hq => by
        have hq' : q < ctxL.spec.posCtx.totalHoles := by rw [hA_root.hi_eq] at hq; omega
        have htok := hA_root.targets_ok q hq'
        exact ⟨htok.2.1, htok.2.2.2⟩)
      0 (pArgs[p]'hp_p) hd_ok.1 (by simpa using hd_ok.2.1)
    have hget_p : pArgs.getD p default = pArgs[p]'hp_p := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_p]; rfl
    have hget_ds : ci.ds.getD p default = substBVars ctxL.g.params 0 (eF.params.getD p default) := by
      rw [(hauxT heF_aux).2.2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hp_eF]; rfl
    rw [hget_p, hget_ds]
    exact exprEqPW_trans (by simpa using hback)
      (exprEqPW_substBVars_congr (list_forall₂_iff_getElem.mpr ⟨rfl, fun _ _ _ => ExprEqPW.refl _⟩) 0
        (hget_p ▸ hpArgs_align p hp_eF))
  · -- Per-constructor `pfRet` & `isRecField = some t` extraction for aux class `c`
    intro j xs x cty after pfRet pfDoms pfNorm ri rm np hxs hx hj_caps hctor hnp hcty_fv hcty_lb
      hcty_lpd hlvl_nl hcty_shift hcty_keys hcv_eq hcv_lps hpeel hfc hpfDoms_cr hpfNorm_cr hxnF hxkinds
    match hmem_all cLoc hcLoc_lt with
    | .mk hf_cm hlps_cm _ _ _ _ hclen hctors =>
      rw [hcLoc_ind, hfC] at hf_cm
      obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf_cm)
      have hj_ct : j < _ := hclen.symm ▸ hj_caps
      match hctors j hj_ct with
      | .mk (instCur := instCur) (ords := ords) (nfs := nfs) (resArgs := resArgs) hf_cj hcrest _ _ htele =>
        have hA_push := CertFrameAligned.pushCont (us := ci.lvls) hA_root hcLen hgrp_not_mem hgrp_dims hpArgs_simple
        have hhi_push : (ctxL.spec.posCtx.pushCont cIdxs).hi = ctxL.spec.posCtx.hi + grpNames.length := by
          simp [PosCtx.pushCont, PosCtx.hi, PosCtx.totalHoles, PosCtx.k, hcLen, Nat.add_assoc]
        have hcv_closed := ctxL.henv_ctor_closed _ _ _ _ hf_cj
        have hcur_sc : instCur.looseBVarsBounded 0 = true ∧
            instCur.fvarsBelow (ctxL.spec.posCtx.hi + grpNames.length) :=
          uNestCrest_scoping (by simp) (by omega)
            (fun d hd => ⟨(hpArgs_simple d hd).1, Expr.fvarsBelow_mono (Nat.le_add_right _ _) (hpArgs_simple d hd).2.1⟩)
            (fun h hh => by
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hh
              exact ⟨rfl, by show ctxL.spec.posCtx.hi + r < ctxL.spec.posCtx.hi + grpNames.length; have := List.mem_range.mp hr; omega⟩)
            (by rw [Expr.hasFvar_instantiateLevelParams]; exact hcv_closed.1)
            (by rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact hcv_closed.2)
            hcrest
        obtain ⟨domNfs', fieldCalls, hpost⟩ := certPosTeleD_to_recPos ctxL rfl hA_push
          (by rw [hhi_push]) (by simpa using hcur_sc) htele
        have hfind_x : ctxL.env.find? (capsC.ctors.getD j default) = some (.ctorInfo x.cv indD.np x.nF) := by
          have hce := ctxL.henv_ctor_eq c hc_lt eF ci indD cvC capsC heF hci hind hfC
          exact (hce.2 j (hce.1 ▸ hj_caps)).2 xs x hxs hx
        rw [hfind_x] at hf_cj
        injection Option.some.inj hf_cj with hcv_x hnPc_x hnFj_x
        rw [← hcv_x] at hcrest
        rw [← hnFj_x] at hpost
        let targets' := rootTargets ++ certContHoleTargets ctxL.spec.nP ctxL.spec.posCtx.hi rootTargets grpNames ci.lvls pArgs
        let concArgs := pArgs.map (certSubstHoles ctxL.spec.nP ctxL.spec.posCtx.hi rootTargets 0 0)
        have hcur_after : ExprEqPW
            (shiftExpr ctxL.off (certSubstHoles ctxL.spec.nP (ctxL.spec.posCtx.pushCont cIdxs).hi targets' 0 0 instCur)) after := by
          rw [hhi_push]
          refine certPos_crest_after_eq (baseHi := ctxL.spec.posCtx.hi) (hi := ctxL.spec.posCtx.hi + grpNames.length)
            (targets := targets') (names := grpNames) (us := ci.lvls) (ds := pArgs)
            (holes := (List.range grpNames.length).map fun c' => .fvar (ctxL.spec.posCtx.hi + c') (instTys.getD c' default))
            (concArgs := concArgs) (eF := eF) (indD := indD) (cvCj := x.cv)
            hA_root.nP_le_hi rfl hnp (by simp [concArgs])
            (by rw [hpArgs_len, hind_eq_c.1, hnp])
            (fun m hm => ⟨instTys.getD m default, by rw [List.getElem?_map, List.getElem?_range hm]; rfl⟩)
            (fun m hm => by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hA_root.concTargets_len, hA_root.hi_eq]; omega),
                hA_root.concTargets_len, show ctxL.spec.posCtx.hi - ctxL.spec.nP + m - ctxL.spec.posCtx.totalHoles = m by rw [hA_root.hi_eq]; omega,
                certContHoleTargets, List.getElem?_map, List.getElem?_range hm]; rfl)
            (fun k r d hrd => by
              have hr_lt : r < pArgs.length := (List.getElem?_eq_some_iff.mp hrd).1
              have hd_eq : pArgs[r]'hr_lt = d := Option.some.inj ((List.getElem?_eq_getElem hr_lt).symm.trans hrd)
              have hd_ok := hpArgs_simple d (hd_eq ▸ List.getElem_mem hr_lt)
              have hget_c : concArgs.getD r (.sort .zero) = certSubstHoles ctxL.spec.nP ctxL.spec.posCtx.hi rootTargets 0 0 d := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_map, hrd]; rfl
              rw [hget_c]
              simpa using certSubstHoles_of_fvarsBelow_base (nP := ctxL.spec.nP) (baseHi := ctxL.spec.posCtx.hi)
                (hi := ctxL.spec.posCtx.hi + grpNames.length) (loc := 0) (k := k)
                (Nat.le_add_right _ _)
                (fun m hm => by
                  have hm_b : m < rootTargets.length := by rw [hA_root.concTargets_len, hA_root.hi_eq] at *; omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hm_b, ← List.getD_eq_getElem?_getD])
                0 d hd_ok.1 hd_ok.2.1)
            hcty_fv hcty_lpd hcv_eq hcv_lps (by rw [hci_lvls, hlvl_nl]) (fun _ => by rw [hci_lvls])
            (fun p hp => by
              have hp_eF : p < eF.params.length := by rw [(hauxT heF_aux).1, ← hnp]; exact hp
              have hp_p : p < pArgs.length := by rw [hpArgs_len, hind_eq_c.1, ← hnp]; exact hp
              have hget_c : concArgs.getD p (.sort .zero) =
                  certSubstHoles ctxL.spec.nP ctxL.spec.posCtx.hi rootTargets 0 0 (pArgs.getD p default) := by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem hp_p]; rfl
              have hget_sp : substParamFor (0 + p) ctxL.spec.nP eF.aux (eF.params.map (shiftExpr ctxL.off)) =
                  shiftExpr ctxL.off (eF.params.getD p default) := by
                simp only [substParamFor, heF_aux, Nat.zero_add, List.getD_eq_getElem?_getD,
                  List.getElem?_map, List.getElem?_eq_getElem hp_eF]; rfl
              rw [hget_c, hget_sp]
              exact exprEqPW_shiftExpr ctxL.off (hpArgs_align p hp_eF))
            hcrest hpeel
        have hafter_keys := certPos_extract_after_keys hnp hcty_fv hcty_shift hcty_keys
          (fun hbad => by rw [heF_aux] at hbad; cases hbad)
          (fun _ => ⟨(hauxT heF_aux).1, fun s hs =>
            ⟨((hauxT heF_aux).2.1 s hs).1, ((hauxT heF_aux).2.1 s hs).2.2.2.1, ((hauxT heF_aux).2.1 s hs).2.2.2.2⟩⟩)
          hpeel hfc hpfDoms_cr
        have hret_target : ∃ us_r concArgs_r,
            targets'.getD (ctxL.spec.posCtx.totalHoles + cLoc) (.sort .zero) = Expr.mkAppN (.const ci.ind us_r) concArgs_r ∧
            concArgs_r.length = ci.nPc ∧
            (ctxL.spec.posCtx.pushCont cIdxs).holeAr (ctxL.spec.posCtx.totalHoles + cLoc) = ci.nIdx ∧
            (c < ctxL.spec.members.length → concArgs_r = certBvarsDesc ctxL.spec.nP ctxL.spec.nP) := by
          have hdims := hgrp_dims cLoc hcLoc_lt c hc_lt (shiftFlatEntry ctxL.off eF) hfl_c (by rw [shiftFlatEntry, ← hci_ind, hcLoc_ind])
          rw [List.getD_eq_getElem?_getD, hci, Option.getD_some] at hdims
          refine ⟨ci.lvls, concArgs, ?_, by simpa [concArgs] using hdims.1, ?_, fun h => by omega⟩
          · rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by rw [hA_root.concTargets_len]; exact Nat.le_add_right _ _),
              hA_root.concTargets_len, Nat.add_sub_cancel_left, certContHoleTargets, List.getElem?_map,
              List.getElem?_range hcLoc_lt, Option.map_some, Option.getD_some, hcLoc_ind]
          · have hnot_k : ¬ (ctxL.spec.posCtx.totalHoles + cLoc < ctxL.spec.posCtx.names.length) := by
              simp [PosCtx.totalHoles, PosCtx.k]; omega
            have hge_ex : ctxL.spec.posCtx.extraArs.length ≤ ctxL.spec.posCtx.totalHoles + cLoc - ctxL.spec.posCtx.names.length := by
              simp [PosCtx.totalHoles, PosCtx.k]; omega
            have hsub : ctxL.spec.posCtx.totalHoles + cLoc - ctxL.spec.posCtx.names.length - ctxL.spec.posCtx.extraArs.length = cLoc := by
              simp [PosCtx.totalHoles, PosCtx.k]; omega
            simp only [PosCtx.holeAr, PosCtx.pushCont, PosCtx.k, hnot_k, ↓reduceIte,
              List.getD_eq_getElem?_getD, List.getElem?_append_right hge_ex, hsub]
            simpa [List.getD_eq_getElem?_getD] using hdims.2
        have hextract := certTelePost_extract_fields hA_push (hhi_push ▸ hpost) hc_lt hci hcur_after hfc hpfNorm_cr hafter_keys hret_target
        refine ⟨hextract.2.2.1, hextract.2.2.2.1, fun i nd t hnd_get hir => ?_⟩
        obtain ⟨_, ht_lt, _, htele_mf, hleaf_alen, hleaf_idxmf, hauxF_ok, hauxT_ok, _⟩ :=
          hextract.2.2.2.2.2 i nd t hnd_get hir
        exact ⟨ht_lt, htele_mf, hleaf_alen, hleaf_idxmf, hauxF_ok, hauxT_ok⟩

end CertPosAlgebra

end IxVM.Refinement.Assembly

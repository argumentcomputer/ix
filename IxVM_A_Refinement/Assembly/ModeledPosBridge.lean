import IxVM_A_Refinement.Decl.ModeledBlockObs
import IxVM_A_Refinement.Decl.ModeledBlockPos
import IxVM_A_Refinement.Assembly.NestedWalkBridge
import IxVM_A_Refinement.Assembly.IndBlockFacts
import IxCK.Kernel.Model.Inductives.Uniform.BlockRecord
import IxCK.Kernel.Model.Inductives.Uniform.BlockChecked

/-! # Syntactic and rules-tier bridges from `Decl.Modeled*` to `Ix.Kernel.Model.Uniform.*`

Connects the local mirrors in `Decl/ModeledBlockObs.lean`, `Decl/ModeledBlockPos.lean`, and
`Assembly/NestedWalkBridge.lean` to the `IxCK` uniform-inductive definitions in
`IxCK/Kernel/Model/Inductives/Uniform/{LfpClause,PosDerivJ,BlockRecord,BlockChecked}.lean`:

1. **Syntactic mirrors**: `uInstPisWith`, `uNestPhs`, `uPhApp?`, `uAppHole?`, `uReplaceApps`,
   `uReplaceFVars`, `uNestCanonSub`, `uNestCanonCrest`, `uNestKeyMap`, `uNestCrest`, `uNestOcc`,
   `BlockFieldSortsJ`, `substBVarsNb`, `ExprLvEq → ExprEqPW`.
2. **Positivity derivations**: `toUniformPosCtx`, `ModeledPos{FieldD,ContMem,ContCtor,TeleD}.toUniform`,
   and member-freeness of carried normal forms and result arguments (`PosTeleD.memberFree`).
3. **Pure syntactic constructor sort bound** (`ctor_opened_sort_bound`): given `ModeledCtorPosOut`
   and member `mIdx`'s sort-ending former telescope, derives `rulesJW.infer` / `rulesJW.sort` on
   `openedCur` at a sort `sC'` satisfying `isProp = false → ∀ φ, Level.eval φ sC' ≤ Level.eval φ resSort`.
4. **Resolution & member-freeness helpers**: `openPisAtFvars_constsResolve`,
   `constsResolve_drop_members`, `instantiateLevelParams_self_lps`.
-/

set_option linter.unusedVariables false

namespace IxVM.Refinement.Typing

open IxVM.Refinement.Core (KExpr KLevel KKey LvEq LvEqList ExprLvEq)
open Ix.Kernel (Mode Env Expr Key Level LevelParam BinderMeta ConstantInfo ConstantVal
  IndCaps EnvExt openPisAtFvars)
open Ix.Kernel.Rules (Red DefEq Infer)
open Ix.Kernel.Model (rulesJ)
open Ix.Kernel.Model.Uniform (JudgementsW rulesJW PosCtx PosFieldD PosContMem PosContCtor PosTeleD
  exprMemberFree exprNoFvarIn ExprEqPW UniformBlockSpec envAfterFormers)

/-! ## Section 1: Syntactic mirror equalities -/

theorem uInstPisWith_eq {md : Mode} :
    ∀ (as : List (Expr md)) (e : Expr md),
      Decl.uInstPisWith as e = Ix.Kernel.Model.Uniform.uInstPisWith as e
  | [], _ => rfl
  | a :: as, .forallE _ body _ => uInstPisWith_eq as (body.instantiate1 a)
  | _ :: _, .bvar _ | _ :: _, .fvar _ _ | _ :: _, .sort _ | _ :: _, .const _ _
  | _ :: _, .app _ _ | _ :: _, .lam _ _ _ | _ :: _, .letE _ _ _ _
  | _ :: _, .lit _ | _ :: _, .proj _ _ _ => rfl

theorem uNestPhs_eq {md : Mode} (n : Nat) :
    Decl.uNestPhs (md := md) n = Ix.Kernel.Model.Uniform.uNestPhs n := rfl

theorem uPhApp?_eq {md : Mode} (b : Nat) :
    ∀ (e : Expr md) (n : Nat),
      Decl.uPhApp? b e n = Ix.Kernel.Model.Uniform.uPhApp? b e n
  | .const _ _, 0 => rfl
  | .app f (.fvar j _), n + 1 => by
    simp only [Decl.uPhApp?, Ix.Kernel.Model.Uniform.uPhApp?]
    split <;> [exact uPhApp?_eq b f n; rfl]
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ + 1
  | .app _ (.bvar _), _ + 1 | .app _ (.sort _), _ + 1 | .app _ (.const _ _), _ + 1
  | .app _ (.app _ _), _ + 1 | .app _ (.lam _ _ _), _ + 1 | .app _ (.forallE _ _ _), _ + 1
  | .app _ (.letE _ _ _ _), _ + 1 | .app _ (.lit _), _ + 1 | .app _ (.proj _ _ _), _ + 1
  | .app _ _, 0 | .lam _ _ _, _ | .forallE _ _ _, _ | .letE _ _ _ _, _
  | .lit _, _ | .proj _ _ _, _ => by
    simp [Decl.uPhApp?, Ix.Kernel.Model.Uniform.uPhApp?]

theorem uAppHole?_eq {md : Mode} (f : Key md → List Level → Option (Expr md))
    (b n : Nat) (e : Expr md) :
    Decl.uAppHole? f b n e = Ix.Kernel.Model.Uniform.uAppHole? f b n e := by
  simp only [Decl.uAppHole?, Ix.Kernel.Model.Uniform.uAppHole?, uPhApp?_eq]

theorem uReplaceApps_eq {md : Mode} (f : Key md → List Level → Option (Expr md))
    (b n : Nat) :
    ∀ (e : Expr md),
      Decl.uReplaceApps f b n e = Ix.Kernel.Model.Uniform.uReplaceApps f b n e
  | .app a x => by
    simp only [Decl.uReplaceApps, Ix.Kernel.Model.Uniform.uReplaceApps,
      uAppHole?_eq, uReplaceApps_eq f b n a, uReplaceApps_eq f b n x]
  | .const c us => by
    simp only [Decl.uReplaceApps, Ix.Kernel.Model.Uniform.uReplaceApps, uAppHole?_eq]
  | .lam t body m => by
    simp only [Decl.uReplaceApps, Ix.Kernel.Model.Uniform.uReplaceApps,
      uReplaceApps_eq f b n t, uReplaceApps_eq f b n body]
  | .forallE t body m => by
    simp only [Decl.uReplaceApps, Ix.Kernel.Model.Uniform.uReplaceApps,
      uReplaceApps_eq f b n t, uReplaceApps_eq f b n body]
  | .letE t v body lm => by
    simp only [Decl.uReplaceApps, Ix.Kernel.Model.Uniform.uReplaceApps,
      uReplaceApps_eq f b n t, uReplaceApps_eq f b n v, uReplaceApps_eq f b n body]
  | .proj s i x => by
    simp only [Decl.uReplaceApps, Ix.Kernel.Model.Uniform.uReplaceApps, uReplaceApps_eq f b n x]
  | .bvar _ | .fvar _ _ | .sort _ | .lit _ => rfl

theorem uReplaceFVars_eq {md : Mode} (f : Nat → Option (Expr md)) :
    ∀ (e : Expr md),
      Decl.uReplaceFVars f e = Ix.Kernel.Model.Uniform.uReplaceFVars f e
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app a b => by
    simp only [Decl.uReplaceFVars, Ix.Kernel.Model.Uniform.uReplaceFVars,
      uReplaceFVars_eq f a, uReplaceFVars_eq f b]
  | .lam t b m => by
    simp only [Decl.uReplaceFVars, Ix.Kernel.Model.Uniform.uReplaceFVars,
      uReplaceFVars_eq f t, uReplaceFVars_eq f b]
  | .forallE t b m => by
    simp only [Decl.uReplaceFVars, Ix.Kernel.Model.Uniform.uReplaceFVars,
      uReplaceFVars_eq f t, uReplaceFVars_eq f b]
  | .letE t v b lm => by
    simp only [Decl.uReplaceFVars, Ix.Kernel.Model.Uniform.uReplaceFVars,
      uReplaceFVars_eq f t, uReplaceFVars_eq f v, uReplaceFVars_eq f b]
  | .proj s i e => by
    simp only [Decl.uReplaceFVars, Ix.Kernel.Model.Uniform.uReplaceFVars, uReplaceFVars_eq f e]

theorem uNestCanonSub_eq {md : Mode} (names : List (Key md)) (us : List Level) (n : Nat) :
    Decl.uNestCanonSub names us n = Ix.Kernel.Model.Uniform.uNestCanonSub names us n := rfl

theorem uNestCanonCrest_eq {md : Mode} (names : List (Key md)) (us : List Level) (n : Nat)
    (cty : Expr md) :
    Decl.uNestCanonCrest names us n cty =
      Ix.Kernel.Model.Uniform.uNestCanonCrest names us n cty := by
  simp only [Decl.uNestCanonCrest, Ix.Kernel.Model.Uniform.uNestCanonCrest,
    uNestPhs_eq, uInstPisWith_eq, uNestCanonSub_eq]
  cases Ix.Kernel.Model.Uniform.uInstPisWith (Ix.Kernel.Model.Uniform.uNestPhs n) cty with
  | none => rfl
  | some e => simp only [Option.map_some, uReplaceApps_eq]

theorem uNestKeyMap_eq {md : Mode} (ds holes : List (Expr md)) :
    Decl.uNestKeyMap ds holes = Ix.Kernel.Model.Uniform.uNestKeyMap ds holes := rfl

theorem uNestCrest_eq {md : Mode} (names : List (Key md)) (us : List Level)
    (ds holes : List (Expr md)) (cty : Expr md) :
    Decl.uNestCrest names us ds holes cty =
      Ix.Kernel.Model.Uniform.uNestCrest names us ds holes cty := by
  simp only [Decl.uNestCrest, Ix.Kernel.Model.Uniform.uNestCrest,
    uNestCanonCrest_eq, uNestKeyMap_eq]
  cases Ix.Kernel.Model.Uniform.uNestCanonCrest names us ds.length cty with
  | none => rfl
  | some e => simp only [Option.map_some, uReplaceFVars_eq]

theorem uNestOcc_eq {md : Mode} (names : List (Key md)) (lo hi : Nat) :
    ∀ (e : Expr md),
      Decl.uNestOcc names lo hi e = Ix.Kernel.Model.Uniform.uNestOcc names lo hi e
  | .bvar _ | .sort _ | .lit _ | .const _ _ | .fvar _ _ => rfl
  | .app f a => by
    simp only [Decl.uNestOcc, Ix.Kernel.Model.Uniform.uNestOcc,
      uNestOcc_eq names lo hi f, uNestOcc_eq names lo hi a]
  | .lam t b _ | .forallE t b _ => by
    simp only [Decl.uNestOcc, Ix.Kernel.Model.Uniform.uNestOcc,
      uNestOcc_eq names lo hi t, uNestOcc_eq names lo hi b]
  | .letE t v b _ => by
    simp only [Decl.uNestOcc, Ix.Kernel.Model.Uniform.uNestOcc,
      uNestOcc_eq names lo hi t, uNestOcc_eq names lo hi v, uNestOcc_eq names lo hi b]
  | .proj s _ e => by
    simp only [Decl.uNestOcc, Ix.Kernel.Model.Uniform.uNestOcc, uNestOcc_eq names lo hi e]

theorem blockFieldSortsJ_toUniform {md : Mode} {J : Ix.Kernel.Semantics.Judgements md}
    {env : Env md} {isProp : Bool} {s : Level} {nP : Nat}
    {fvs idxArgs : List (Expr md)} {n : Nat} {sorts : List Level} {sub : Bool}
    (h : Decl.BlockFieldSortsJ J env isProp s nP fvs idxArgs n sorts sub) :
    Ix.Kernel.Semantics.BlockFieldSortsJ J env isProp s nP fvs idxArgs n sorts sub :=
  h

theorem substBVarsNb_uNestPhs_eq (nP : Nat) :
    ∀ (c : Nat) (e : KExpr),
      Decl.substBVarsNb (Decl.uNestPhs nP) c e = substBVarsPh nP c e
  | c, .bvar j => by
    simp only [Decl.substBVarsNb, substBVarsPh, Decl.uNestPhs, List.length_map, List.length_range]
    split
    · rename_i h
      have hlt : c + nP - 1 - j < nP := by omega
      simp [List.getD_eq_getElem?_getD, hlt]
    · rfl
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | c, .app f a => by
    simp only [Decl.substBVarsNb, substBVarsPh, substBVarsNb_uNestPhs_eq nP c f,
      substBVarsNb_uNestPhs_eq nP c a]
  | c, .lam ty b m => by
    simp only [Decl.substBVarsNb, substBVarsPh, substBVarsNb_uNestPhs_eq nP c ty,
      substBVarsNb_uNestPhs_eq nP (c + 1) b]
  | c, .forallE ty b m => by
    simp only [Decl.substBVarsNb, substBVarsPh, substBVarsNb_uNestPhs_eq nP c ty,
      substBVarsNb_uNestPhs_eq nP (c + 1) b]
  | c, .letE ty v b l => by
    simp only [Decl.substBVarsNb, substBVarsPh, substBVarsNb_uNestPhs_eq nP c ty,
      substBVarsNb_uNestPhs_eq nP c v, substBVarsNb_uNestPhs_eq nP (c + 1) b]
  | c, .proj s i e => by
    simp only [Decl.substBVarsNb, substBVarsPh, substBVarsNb_uNestPhs_eq nP c e]

private theorem evalEqList_len_and_map {xs ys : List KLevel} (φ : LevelParam → Nat) :
    Level.EvalEqList φ xs ys → xs.length = ys.length ∧ xs.map (Level.eval φ) = ys.map (Level.eval φ)
  | h => by
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ => exact False.elim h
    | cons x xs ih =>
      cases ys with
      | nil => exact False.elim h
      | cons y ys =>
        obtain ⟨hl, hm⟩ := ih h.2
        exact ⟨congrArg Nat.succ hl, by simp [h.1, hm]⟩

private theorem lvEqList_len_and_map {us vs : List KLevel} (h : LvEqList us vs) :
    us.length = vs.length ∧ ∀ φ : LevelParam → Nat, us.map (Level.eval φ) = vs.map (Level.eval φ) :=
  ⟨(evalEqList_len_and_map (fun _ => 0) (h (fun _ => 0))).1,
   fun φ => (evalEqList_len_and_map φ (h φ)).2⟩

theorem exprLvEq_to_exprEqPW {e₁ e₂ : KExpr} (h : ExprLvEq e₁ e₂) : ExprEqPW e₁ e₂ := by
  induction h with
  | bvar => rfl
  | fvar _ => rfl
  | sort hlv => exact hlv
  | const hlv =>
    obtain ⟨hl, hm⟩ := lvEqList_len_and_map hlv
    exact ⟨rfl, hl, hm⟩
  | app _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | lam _ _ ih1 ih2 => exact ⟨ih1, ih2, fun _ => rfl⟩
  | forallE _ _ ih1 ih2 => exact ⟨ih1, ih2, fun _ => rfl⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩
  | lit => rfl
  | proj _ ih => exact ⟨rfl, rfl, ih⟩

private theorem level_subst_self_go :
    ∀ (lps : List LevelParam) (n : LevelParam),
      Level.subst.go lps (lps.map .param) n = .param n
  | [], _ => rfl
  | k :: ks, n => by
    simp only [List.map_cons, Level.subst.go]
    by_cases h : k = n
    · subst h; simp
    · simp [h, level_subst_self_go ks n]

private theorem level_subst_self (lps : List LevelParam) :
    ∀ (l : Level), l.subst lps (lps.map .param) = l
  | .zero => rfl
  | .succ l => congrArg Level.succ (level_subst_self lps l)
  | .max a b => congrArg₂ Level.max (level_subst_self lps a) (level_subst_self lps b)
  | .imax a b => congrArg₂ Level.imax (level_subst_self lps a) (level_subst_self lps b)
  | .param n => level_subst_self_go lps n

private theorem substPW_self (lps : List LevelParam) (pw : Ix.Kernel.PropWhen) :
    Level.substPW lps (lps.map .param) pw = pw := by
  have hfn : (fun n => Level.zeronessOf (Level.subst.go lps (lps.map .param) n)) =
      (fun n => .ifAllZero [n]) := by
    funext n
    rw [level_subst_self_go lps n]
    rfl
  unfold Level.substPW
  rw [hfn]
  exact Ix.Kernel.PropWhen.bindZ_unit pw

theorem instantiateLevelParams_self {md : Mode} (lps : List LevelParam) :
    ∀ (e : Expr md), e.instantiateLevelParams lps (lps.map .param) = e
  | .bvar _ | .lit _ => rfl
  | .fvar i ty => congrArg (Expr.fvar i) (instantiateLevelParams_self lps ty)
  | .sort u => congrArg Expr.sort (level_subst_self lps u)
  | .const n us => by
    simp only [Expr.instantiateLevelParams]
    congr 1
    induction us with
    | nil => rfl
    | cons u us ih => simp [level_subst_self lps u, ih]
  | .app f a =>
    congrArg₂ Expr.app (instantiateLevelParams_self lps f) (instantiateLevelParams_self lps a)
  | .lam t b m => by
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_self lps t,
      instantiateLevelParams_self lps b, substPW_self lps m.pw]
  | .forallE t b m => by
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_self lps t,
      instantiateLevelParams_self lps b, substPW_self lps m.pw]
  | .letE t v b lm => by
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_self lps t,
      instantiateLevelParams_self lps v, instantiateLevelParams_self lps b]
  | .proj s i e => congrArg (Expr.proj s i) (instantiateLevelParams_self lps e)

/-! ## Section 2: `ModeledPosCtx` / `ModeledPos*` → `Uniform.PosCtx` / `Uniform.Pos*` -/

def toUniformPosCtx {md : Mode} (ctx : Decl.ModeledPosCtx md) : PosCtx md where
  names := ctx.names
  nP := ctx.nP
  nIdxs := ctx.nIdxs
  extraArs := ctx.extraArs
  sort := ctx.sort

@[simp] theorem toUniformPosCtx_k {md : Mode} (ctx : Decl.ModeledPosCtx md) :
    (toUniformPosCtx ctx).k = ctx.k := rfl
@[simp] theorem toUniformPosCtx_rootHi {md : Mode} (ctx : Decl.ModeledPosCtx md) :
    (toUniformPosCtx ctx).rootHi = ctx.rootHi := rfl
@[simp] theorem toUniformPosCtx_totalHoles {md : Mode} (ctx : Decl.ModeledPosCtx md) :
    (toUniformPosCtx ctx).totalHoles = ctx.totalHoles := rfl
@[simp] theorem toUniformPosCtx_hi {md : Mode} (ctx : Decl.ModeledPosCtx md) :
    (toUniformPosCtx ctx).hi = ctx.hi := rfl
@[simp] theorem toUniformPosCtx_holeAr {md : Mode} (ctx : Decl.ModeledPosCtx md) (m : Nat) :
    (toUniformPosCtx ctx).holeAr m = ctx.holeAr m := rfl
@[simp] theorem toUniformPosCtx_pushCont {md : Mode} (ctx : Decl.ModeledPosCtx md) (cIdxs : List Nat) :
    toUniformPosCtx (ctx.pushCont cIdxs) = (toUniformPosCtx ctx).pushCont cIdxs := rfl
@[simp] theorem toUniformPosCtx_resetCont {md : Mode} (ctx : Decl.ModeledPosCtx md) :
    toUniformPosCtx ctx.resetCont = (toUniformPosCtx ctx).resetCont := rfl

mutual

theorem modeledPosFieldD_toUniform {md : Mode} {J : JudgementsW md}
    {WsGoal : Expr md → Expr md → Prop} {env : Env md} {rootTargets targets : List (Expr md)}
    {ctx : Decl.ModeledPosCtx md} {dep : Nat} {e nf : Expr md}
    (h : Decl.ModeledPosFieldD J WsGoal env rootTargets ctx targets dep e nf) :
    PosFieldD J env (toUniformPosCtx ctx) dep e nf :=
  match h with
  | .constSelf hmf hnf => .constSelf hmf hnf
  | .const hw hmf hnf => .const hw hmf hnf
  | .pi hw hmf hnf hb => .pi hw hmf hnf (modeledPosFieldD_toUniform hb)
  | .hole hw hm hlen hargs => .hole hw hm hlen hargs
  | .cont hbase hw hf hnq hnm hne hlu hlp hp hi hsort hnd hiff hcl hil hiAr hinfF hrec =>
    .cont (hbase.imp (fun h => congrArg toUniformPosCtx h.1) (fun h => congrArg toUniformPosCtx h.1))
      hw hf hnq hnm hne hlu hlp hp hi hsort hnd hiff hcl hil hiAr hinfF
      fun c hc => modeledPosContMem_toUniform (hrec c hc)

theorem modeledPosContMem_toUniform {md : Mode} {J : JudgementsW md}
    {WsGoal : Expr md → Expr md → Prop} {env : Env md} {rootTargets baseTargets : List (Expr md)}
    {ctx ctxBase : Decl.ModeledPosCtx md} {lpsC : List LevelParam} {nPc : Nat}
    {us : List Level} {pArgs : List (Expr md)} {bs : Level}
    {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)} {c : Nat}
    (h : Decl.ModeledPosContMem J WsGoal env rootTargets ctx ctxBase baseTargets lpsC nPc us pArgs bs grpNames cIdxs instTys c) :
    PosContMem J env (toUniformPosCtx ctx) (toUniformPosCtx ctxBase)
      lpsC nPc us pArgs bs grpNames cIdxs instTys c :=
  match h with
  | .mk hf hlps hinst hst hev hno hclen hctors =>
    .mk hf hlps (by rwa [← uInstPisWith_eq]) hst hev hno hclen
      fun j hj => modeledPosContCtor_toUniform (hctors j hj)

theorem modeledPosContCtor_toUniform {md : Mode} {J : JudgementsW md}
    {WsGoal : Expr md → Expr md → Prop} {env : Env md} {rootTargets baseTargets : List (Expr md)}
    {ctxBase : Decl.ModeledPosCtx md} {nPc : Nat} {us : List Level} {pArgs : List (Expr md)}
    {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
    {c : Nat} {ctorKey : Key md} {cvCj : ConstantVal md} {nFj : Nat}
    (h : Decl.ModeledPosContCtor J WsGoal env rootTargets ctxBase baseTargets nPc us pArgs grpNames cIdxs instTys c ctorKey cvCj nFj) :
    PosContCtor J env (toUniformPosCtx ctxBase) nPc us pArgs grpNames cIdxs instTys c ctorKey cvCj nFj :=
  match h with
  | .mk hf hcr hinf hsort htele =>
    .mk hf (by rwa [← uNestCrest_eq]) hinf hsort (modeledPosTeleD_toUniform htele)

theorem modeledPosTeleD_toUniform {md : Mode} {J : JudgementsW md}
    {WsGoal : Expr md → Expr md → Prop} {env : Env md} {rootTargets targets : List (Expr md)}
    {ctx : Decl.ModeledPosCtx md} {base nF j m : Nat} {cur : Expr md}
    {ords : List Bool} {domNfs resArgs : List (Expr md)}
    (h : Decl.ModeledPosTeleD J WsGoal env rootTargets ctx targets base nF j cur ords domNfs m resArgs) :
    PosTeleD J env (toUniformPosCtx ctx) base nF j cur ords domNfs m resArgs :=
  match h with
  | .nil hm hlen hargs => .nil hm hlen hargs
  | .cons hfd hord hnu _ hrest =>
    .cons (modeledPosFieldD_toUniform hfd) hord (fun h => (hnu h).2)
      (modeledPosTeleD_toUniform hrest)

end

theorem certBvarsDesc_eq {md : Mode} : ∀ (top n : Nat),
    certBvarsDesc (md := md) top n = Decl.bvarsDesc top n
  | _, 0 => rfl
  | top, n + 1 => by simp [certBvarsDesc, Decl.bvarsDesc, certBvarsDesc_eq (top - 1) n]

theorem certSubstHoles_eq {md : Mode} (nP hi : Nat) (targets : List (Expr md)) (loc : Nat) :
    ∀ (k : Nat) (e : Expr md),
      certSubstHoles nP hi targets loc k e = Decl.substHolesConcrete nP hi targets loc k e
  | _, .bvar _ | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | k, .app f a => by
    simp [certSubstHoles, Decl.substHolesConcrete, certSubstHoles_eq nP hi targets loc k f,
      certSubstHoles_eq nP hi targets loc k a]
  | k, .lam t b _ | k, .forallE t b _ => by
    simp [certSubstHoles, Decl.substHolesConcrete, certSubstHoles_eq nP hi targets loc k t,
      certSubstHoles_eq nP hi targets loc (k + 1) b]
  | k, .letE t v b _ => by
    simp [certSubstHoles, Decl.substHolesConcrete, certSubstHoles_eq nP hi targets loc k t,
      certSubstHoles_eq nP hi targets loc k v, certSubstHoles_eq nP hi targets loc (k + 1) b]
  | k, .proj _ _ e => by
    simp [certSubstHoles, Decl.substHolesConcrete, certSubstHoles_eq nP hi targets loc k e]

theorem certRootHoleTargets_eq {md : Mode} (memberNames : List (Key md)) (us : List Level) (nP : Nat) :
    certRootHoleTargets memberNames us nP = Decl.rootHoleTargets memberNames us nP := by
  simp [certRootHoleTargets, Decl.rootHoleTargets, certBvarsDesc_eq]

theorem certContHoleTargets_eq {md : Mode} (nP baseHi : Nat) (baseTargets : List (Expr md))
    (grpNames : List (Key md)) (us : List Level) (pArgs : List (Expr md)) :
    certContHoleTargets nP baseHi baseTargets grpNames us pArgs =
      Decl.contHoleTargets nP baseHi baseTargets grpNames us pArgs := by
  have hfun : certSubstHoles nP baseHi baseTargets 0 0 =
      Decl.substHolesConcrete nP baseHi baseTargets 0 0 :=
    funext (certSubstHoles_eq nP baseHi baseTargets 0 0)
  simp [certContHoleTargets, Decl.contHoleTargets, hfun]

mutual

theorem modeledPosFieldD_toCertPos {md : Mode} {J : JudgementsW md}
    {WsGoal : Expr md → Expr md → Prop} {env : Env md} {rootTargets targets : List (Expr md)}
    {ctx : Decl.ModeledPosCtx md} {dep : Nat} {e nf : Expr md}
    (h : Decl.ModeledPosFieldD J WsGoal env rootTargets ctx targets dep e nf) :
    CertPosFieldD J WsGoal env rootTargets (toUniformPosCtx ctx) targets dep e nf :=
  match h with
  | .constSelf hmf hnf => .constSelf hmf hnf
  | .const hw hmf hnf => .const hw hmf hnf
  | .pi hw hmf hnf hb => .pi hw hmf hnf (modeledPosFieldD_toCertPos hb)
  | .hole hw hm hlen hargs => .hole hw hm hlen hargs
  | .cont hbase hw hf hnq hnm hne hlu hlp hp hi hsort hnd hiff hcl hil hiAr hinfF hrec =>
    .cont (hbase.imp (fun h => ⟨congrArg toUniformPosCtx h.1, h.2⟩)
        (fun h => ⟨congrArg toUniformPosCtx h.1, h.2⟩))
      hw hf hnq hnm hne hlu hlp hp hi hsort hnd hiff hcl hil hiAr hinfF
      fun c hc => modeledPosContMem_toCertPos (hrec c hc)

theorem modeledPosContMem_toCertPos {md : Mode} {J : JudgementsW md}
    {WsGoal : Expr md → Expr md → Prop} {env : Env md} {rootTargets baseTargets : List (Expr md)}
    {ctx ctxBase : Decl.ModeledPosCtx md} {lpsC : List LevelParam} {nPc : Nat}
    {us : List Level} {pArgs : List (Expr md)} {bs : Level}
    {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)} {c : Nat}
    (h : Decl.ModeledPosContMem J WsGoal env rootTargets ctx ctxBase baseTargets lpsC nPc us pArgs bs grpNames cIdxs instTys c) :
    CertPosContMem J WsGoal env rootTargets (toUniformPosCtx ctx) (toUniformPosCtx ctxBase)
      baseTargets lpsC nPc us pArgs bs grpNames cIdxs instTys c :=
  match h with
  | .mk hf hlps hinst hst hev hno hclen hctors =>
    .mk hf hlps (by rwa [← uInstPisWith_eq]) hst hev hno hclen
      fun j hj => modeledPosContCtor_toCertPos (hctors j hj)

theorem modeledPosContCtor_toCertPos {md : Mode} {J : JudgementsW md}
    {WsGoal : Expr md → Expr md → Prop} {env : Env md} {rootTargets baseTargets : List (Expr md)}
    {ctxBase : Decl.ModeledPosCtx md} {nPc : Nat} {us : List Level} {pArgs : List (Expr md)}
    {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
    {c : Nat} {ctorKey : Key md} {cvCj : ConstantVal md} {nFj : Nat}
    (h : Decl.ModeledPosContCtor J WsGoal env rootTargets ctxBase baseTargets nPc us pArgs grpNames cIdxs instTys c ctorKey cvCj nFj) :
    CertPosContCtor J WsGoal env rootTargets (toUniformPosCtx ctxBase) baseTargets nPc us pArgs
      grpNames cIdxs instTys c ctorKey cvCj nFj :=
  match h with
  | .mk hf hcr hinf hsort htele =>
    .mk hf (by rwa [← uNestCrest_eq]) hinf hsort
      (by
        have h1 := modeledPosTeleD_toCertPos htele
        rwa [← certContHoleTargets_eq] at h1)

theorem modeledPosTeleD_toCertPos {md : Mode} {J : JudgementsW md}
    {WsGoal : Expr md → Expr md → Prop} {env : Env md} {rootTargets targets : List (Expr md)}
    {ctx : Decl.ModeledPosCtx md} {base nF j m : Nat} {cur : Expr md}
    {ords : List Bool} {domNfs resArgs : List (Expr md)}
    (h : Decl.ModeledPosTeleD J WsGoal env rootTargets ctx targets base nF j cur ords domNfs m resArgs) :
    CertPosTeleD J WsGoal env rootTargets (toUniformPosCtx ctx) targets base nF j cur ords domNfs m resArgs :=
  match h with
  | .nil hm hlen hargs => .nil hm hlen hargs
  | .cons hfd hord hnu hws hrest =>
    .cons (modeledPosFieldD_toCertPos hfd) hord hnu
      (hws.imp id fun ⟨dc, ws, h1, h2, h3⟩ =>
        ⟨dc, ws, by rwa [certSubstHoles_eq], h2, by rwa [certSubstHoles_eq]⟩)
      (modeledPosTeleD_toCertPos hrest)

end

/-! ## Section 3: Member-freeness of carried normal forms and result arguments -/

private theorem exprMemberFree_mkAppN {md : Mode} {names : List (Key md)} :
    ∀ (hd : Expr md) (args : List (Expr md)),
      exprMemberFree names hd = true →
      (∀ a ∈ args, exprMemberFree names a = true) →
      exprMemberFree names (Expr.mkAppN hd args) = true
  | hd, [], hfn, _ => hfn
  | hd, a :: args, hfn, hargs =>
    exprMemberFree_mkAppN (.app hd a) args
      (by simp [exprMemberFree, hfn, hargs a (.head _)])
      (fun x hx => hargs x (.tail _ hx))

private theorem exprMemberFree_abstract1 {md : Mode} {names : List (Key md)} (idx : Nat) :
    ∀ (e : Expr md) (k : Nat),
      exprMemberFree names e = true → exprMemberFree names (e.abstract1 idx k) = true
  | .bvar _, _, h => h
  | .fvar j ty, _, _ => by
    simp only [Expr.abstract1]
    split <;> rfl
  | .sort _, _, h | .lit _, _, h => h
  | .const n us, _, h => h
  | .app f a, k, h => by
    simp only [exprMemberFree, Expr.abstract1, Bool.and_eq_true] at h ⊢
    exact ⟨exprMemberFree_abstract1 idx f k h.1, exprMemberFree_abstract1 idx a k h.2⟩
  | .lam t b m, k, h | .forallE t b m, k, h => by
    simp only [exprMemberFree, Expr.abstract1, Bool.and_eq_true] at h ⊢
    exact ⟨exprMemberFree_abstract1 idx t k h.1, exprMemberFree_abstract1 idx b (k + 1) h.2⟩
  | .letE t v b lm, k, h => by
    simp only [exprMemberFree, Expr.abstract1, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprMemberFree_abstract1 idx t k h.1.1, exprMemberFree_abstract1 idx v k h.1.2⟩,
      exprMemberFree_abstract1 idx b (k + 1) h.2⟩
  | .proj s i e, k, h => by
    simp only [exprMemberFree, Expr.abstract1, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, exprMemberFree_abstract1 idx e k h.2⟩

theorem posFieldD_memberFree {md : Mode} {J : JudgementsW md} {env : Env md}
    {ctx : PosCtx md} {dep : Nat} {e nf : Expr md}
    (h : PosFieldD J env ctx dep e nf) :
    exprMemberFree ctx.names nf = true :=
  match h with
  | .constSelf hmf _ => hmf
  | .const _ hmf _ => hmf
  | .pi _ hmf _ hb => by
    simp only [exprMemberFree, Bool.and_eq_true]
    exact ⟨hmf, exprMemberFree_abstract1 _ _ 0 (posFieldD_memberFree hb)⟩
  | .hole _ _ _ hargs =>
    exprMemberFree_mkAppN (.fvar _ _) _ rfl (fun a ha => (hargs a ha).1)
  | .cont _ _ _ _ hnm _ _ _ hpArgs hiArgs _ _ _ _ _ _ _ _ =>
    exprMemberFree_mkAppN (.const _ _) (_ ++ _)
      (by simp only [exprMemberFree, hnm]; rfl) fun a ha => by
      rcases List.mem_append.mp ha with h1 | h2
      · exact (hpArgs a h1).2.2
      · exact (hiArgs a h2).1

theorem posTeleD_memberFree {md : Mode} {J : JudgementsW md} {env : Env md}
    {ctx : PosCtx md} {base nF j m : Nat} {cur : Expr md}
    {ords : List Bool} {domNfs resArgs : List (Expr md)}
    (h : PosTeleD J env ctx base nF j cur ords domNfs m resArgs) :
    (domNfs.all (exprMemberFree ctx.names) && resArgs.all (exprMemberFree ctx.names)) = true :=
  match h with
  | .nil _ _ hargs => by
    simp only [List.all_nil, Bool.true_and, List.all_eq_true]
    exact fun a ha => (hargs a ha).1
  | .cons hfd _ _ hrest => by
    have ih := posTeleD_memberFree hrest
    simp only [Bool.and_eq_true, List.all_cons] at ih ⊢
    exact ⟨⟨posFieldD_memberFree hfd, ih.1⟩, ih.2⟩

/-! ## Section 4: Pure syntactic constructor sort bound (`ctor_opened_sort_bound`) -/

private theorem stripPis_instantiate1_sort {md : Mode} :
    ∀ {n k : Nat} {e a : Expr md} {bs : List (Expr md × BinderMeta)} {s : Level},
      e.stripPis n = some (bs, .sort s) →
      ∃ bs', (e.instantiate1 a k).stripPis n = some (bs', .sort s)
  | 0, k, .sort s, a, bs, s', h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    have hs := Expr.sort.inj h.2
    subst hs
    exact ⟨[], rfl⟩
  | 0, _, .bvar _, _, _, _, h | 0, _, .fvar _ _, _, _, _, h | 0, _, .const _ _, _, _, _, h
  | 0, _, .app _ _, _, _, _, h | 0, _, .lam _ _ _, _, _, _, h | 0, _, .forallE _ _ _, _, _, _, h
  | 0, _, .letE _ _ _ _, _, _, _, h | 0, _, .lit _, _, _, _, h | 0, _, .proj _ _ _, _, _, _, h => by
    simp [Expr.stripPis] at h
  | n + 1, k, .forallE dom body bm, a, bs, s', h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs₁, body₁⟩, hst₁, hpair⟩ := h
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    obtain ⟨bs', hst'⟩ := stripPis_instantiate1_sort (k := k + 1) (a := a) hst₁
    exact ⟨(dom.instantiate1 a k, bm) :: bs', by simp [Expr.instantiate1, Expr.stripPis, hst']⟩
  | n + 1, _, .bvar _, _, _, _, h | n + 1, _, .fvar _ _, _, _, _, h | n + 1, _, .sort _, _, _, _, h
  | n + 1, _, .const _ _, _, _, _, h | n + 1, _, .app _ _, _, _, _, h | n + 1, _, .lam _ _ _, _, _, _, h
  | n + 1, _, .letE _ _ _ _, _, _, _, h | n + 1, _, .lit _, _, _, _, h | n + 1, _, .proj _ _ _, _, _, _, h => by
    simp [Expr.stripPis] at h

private theorem infer_mkAppN_stripPis_sort {md : Mode} {env : Env md} {d : Nat}
    {f : Expr md} {args : List (Expr md)} {tf ty : Expr md}
    {bs : List (Expr md × BinderMeta)} {s : Level}
    (hf : ∀ {t}, Infer env .full d f t → t = tf)
    (hst : tf.stripPis args.length = some (bs, .sort s))
    (hinf : Infer env .full d (Expr.mkAppN f args) ty) :
    ty = .sort s := by
  induction args generalizing f tf bs ty with
  | nil =>
    simp only [List.length_nil, Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    rcases hst with ⟨rfl, rfl⟩
    exact hf hinf
  | cons a rest ih =>
    cases tf with
    | forallE dom body bm =>
      simp only [List.length_cons, Expr.stripPis, Option.map_eq_some_iff] at hst
      obtain ⟨⟨bs', body'⟩, hst', hpair⟩ := hst
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      obtain ⟨bs'', hst''⟩ := stripPis_instantiate1_sort (a := a) hst'
      refine ih (f := .app f a) (tf := body.instantiate1 a) (bs := bs'') ?_ hst'' hinf
      intro t ht
      cases ht with
      | app hfn hred _ _ =>
        rw [hf hfn] at hred
        have heq := Red.rigid hred rfl
        cases heq
        rfl
    | _ => simp [Expr.stripPis] at hst

private theorem infer_fvar_mkAppN_sort {md : Mode} {env : Env md} {d idx : Nat}
    {instM ty : Expr md} {args : List (Expr md)}
    {bs : List (Expr md × BinderMeta)} {sM : Level}
    (hst : instM.stripPis args.length = some (bs, .sort sM))
    (hinf : Infer env .full d (Expr.mkAppN (.fvar idx instM) args) ty) :
    ty = .sort sM :=
  infer_mkAppN_stripPis_sort
    (fun h => by cases h; rfl) hst hinf

private theorem openPisAtFvars_of_posTeleD_result {md : Mode} {J : JudgementsW md}
    {env : Env md} {ctx : PosCtx md} {base m : Nat} :
    ∀ {nF j : Nat} {cur : Expr md} {ords : List Bool} {domNfs resArgs : List (Expr md)}
      {fvs : List (Expr md)} {rest : Expr md},
      PosTeleD J env ctx base nF j cur ords domNfs m resArgs →
      openPisAtFvars nF cur (base + j) = some (fvs, rest) →
      ∃ hty, rest = Expr.mkAppN (.fvar (ctx.nP + m) hty) resArgs
  | 0, j, _, _, _, _, fvs, rest, .nil _ _ _, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    exact ⟨_, hop.2.symm⟩
  | nF + 1, j, .forallE dom body bm, _, _, _, fvs, rest, .cons _ _ _ hrest, hop => by
    simp only [openPisAtFvars] at hop
    cases hop' : openPisAtFvars nF (body.instantiate1 (.fvar (base + j) dom)) (base + j + 1) with
    | none => rw [hop'] at hop; cases hop
    | some p =>
      rw [hop'] at hop
      simp only [Option.some.injEq, Prod.mk.injEq] at hop
      rw [← hop.2]
      exact openPisAtFvars_of_posTeleD_result hrest (by simpa [Nat.add_assoc] using hop')

private theorem infer_forallE_inv {md : Mode} {env : Env md} {d : Nat}
    {dom body ty : Expr md} {bm : BinderMeta}
    (h : Infer env .full d (.forallE dom body bm) ty) :
    ∃ (s : Expr md) (u : Level) (bs : Expr md) (v : Level),
      Infer env .full d dom s ∧ Red env d s (.sort u) ∧
      Infer env .full (d + 1) (body.instantiate1 (.fvar d dom)) bs ∧
      Red env (d + 1) bs (.sort v) ∧
      Level.zeronessOf v = bm.pw ∧ ty = .sort (.imax u v) := by
  cases h with
  | forallE h1 h2 h3 h4 h5 => exact ⟨_, _, _, _, h1, h2, h3, h4, h5, rfl⟩

private theorem zeronessOf_imax (u v : Level) :
    Level.zeronessOf (.imax u v) = Level.zeronessOf v := rfl

private theorem ctor_opened_sort_bound_go {env : Env .anon} {resSort sM : Level}
    (hsM : ∀ φ : LevelParam → Nat, Level.eval φ sM = Level.eval φ resSort) :
    ∀ (n : Nat) (d : Nat) (cur tyC : KExpr) (sC : Level)
      (fvsAbs : List KExpr) (restAbs : KExpr) (absSorts : List Level),
      openPisAtFvars n cur d = some (fvsAbs, restAbs) →
      absSorts.length = n →
      (∀ i < n, ∃ fv ty u,
        fvsAbs[i]? = some fv ∧ absSorts[i]? = some u ∧
        Infer env .full (d + i) fv.fvarTypeD ty ∧
        Red env (d + i) ty (.sort u) ∧
        ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ resSort) →
      Infer env .full d cur tyC →
      Red env d tyC (.sort sC) →
      (∀ t, Infer env .full (d + n) restAbs t → t = .sort sM) →
      ∃ sC' : Level,
        Infer env .full d cur (.sort sC') ∧
        Level.zeronessOf sC' = Level.zeronessOf sM ∧
        Level.zeronessOf sC = Level.zeronessOf sM ∧
        ∀ φ : LevelParam → Nat, Level.eval φ sC' ≤ Level.eval φ resSort
  | 0, d, cur, tyC, sC, fvsAbs, restAbs, absSorts, hop, _, _, hinf, hred, hrest => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    rcases hop with ⟨_, rfl⟩
    have hty : tyC = .sort sM := hrest tyC (by simpa using hinf)
    subst hty
    have hs : sC = sM := Expr.sort.inj (Red.rigid hred rfl)
    rcases hs with rfl
    exact ⟨sC, hinf, rfl, rfl, fun φ => by rw [hsM φ]⟩
  | n + 1, d, cur, tyC, sC, fvsAbs, restAbs, absSorts, hop, hlen, hfs, hinf, hred, hrest => by
    cases cur with
    | forallE dom body bm =>
      simp only [openPisAtFvars] at hop
      cases hop' : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
      | none => rw [hop'] at hop; cases hop
      | some p =>
        rw [hop'] at hop
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        obtain ⟨s0, u0, bs, v, _, _, hinf_b, hred_b, hpw, rfl⟩ := infer_forallE_inv hinf
        have hsC_eq : sC = .imax u0 v := Expr.sort.inj (Red.rigid hred rfl)
        subst hsC_eq
        obtain ⟨fv0, ty0, u0', hfv0, hu0, hinf0, hred0, hle0⟩ := hfs 0 (Nat.zero_lt_succ n)
        simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hfv0 hinf0 hred0
        rcases hfv0.symm with rfl
        cases absSorts with
        | nil => simp at hlen
        | cons uHead uTail =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hu0
          rcases hu0 with rfl
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have hfs_tail : ∀ i < n, ∃ fv ty u,
              p.1[i]? = some fv ∧ uTail[i]? = some u ∧
              Infer env .full (d + 1 + i) fv.fvarTypeD ty ∧
              Red env (d + 1 + i) ty (.sort u) ∧
              ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ resSort := by
            intro i hi
            obtain ⟨fv, ty, u, hfv, hu, h1, h2, h3⟩ := hfs (i + 1) (Nat.succ_lt_succ hi)
            simp only [List.getElem?_cons_succ] at hfv hu
            refine ⟨fv, ty, u, hfv, hu, ?_, ?_, h3⟩
            · simpa [Nat.add_assoc, Nat.add_comm 1 i] using h1
            · simpa [Nat.add_assoc, Nat.add_comm 1 i] using h2
          obtain ⟨sB', hinfB', hzB', hzV, hleB'⟩ :=
            ctor_opened_sort_bound_go hsM n (d + 1) (body.instantiate1 (.fvar d dom)) bs v
              p.1 p.2 uTail hop' hlen hfs_tail hinf_b hred_b
              (by simpa [Nat.add_assoc, Nat.add_comm 1 n] using hrest)
          refine ⟨.imax uHead sB', ?_, hzB', hzV, fun φ => ?_⟩
          · exact .forallE hinf0 hred0 hinfB' .refl (by rw [hzB', ← hzV, hpw])
          · simp only [Level.eval]
            split
            · exact Nat.zero_le _
            · exact Nat.max_le.mpr ⟨hle0 φ, hleB' φ⟩
    | _ => simp [openPisAtFvars] at hop

private theorem posTeleD_resArgs_len {md : Mode} {J : JudgementsW md} {env : Env md}
    {ctx : PosCtx md} {base m : Nat} {resArgs : List (Expr md)} :
    ∀ {nF j : Nat} {cur : Expr md} {ords' : List Bool} {nfs' : List (Expr md)},
      PosTeleD J env ctx base nF j cur ords' nfs' m resArgs →
      resArgs.length = ctx.holeAr m
  | _, _, _, _, _, .nil _ har _ => har
  | _, _, _, _, _, .cons _ _ _ hrest => posTeleD_resArgs_len hrest

/-- Pure syntactic constructor sort bound for `UniformBlockProof.ctors_ok`'s `Or.inr` arm:
from `ModeledCtorPosOut` and member `mIdx`'s sort-ending former telescope, produces
`tyC', sC'` with `rulesJW.infer env₀ hi openedCur tyC'`, `rulesJW.sort env₀ hi tyC' sC'`,
and `isProp = false → ∀ φ, Level.eval φ sC' ≤ Level.eval φ resSort`. -/
theorem ctor_opened_sort_bound {env₀ : Env .anon} {memberNames : List KKey}
    {lps : List LevelParam} {nP : Nat} {nIdxs : List Nat} {resSort : Level}
    {fvsP holes0 : List KExpr} {mIdx : Nat} {c cA : ConstantVal .anon × Nat}
    {openedCur tyC : KExpr} {sC : Level} {ords : List Bool} {domNfs resArgs : List KExpr}
    {fvsAbs : List KExpr} {restAbs : KExpr} {absSorts : List Level}
    {instM : KExpr} {ibs : List (KExpr × BinderMeta)} {sM : Level}
    (hinf : rulesJW.infer env₀ (nP + memberNames.length) openedCur tyC)
    (hsort : rulesJW.sort env₀ (nP + memberNames.length) tyC sC)
    (hop : openPisAtFvars c.2 openedCur (nP + memberNames.length) = some (fvsAbs, restAbs))
    (hlen : absSorts.length = c.2)
    (hfs : ∀ i < c.2, ∃ fv ty u,
      fvsAbs[i]? = some fv ∧ absSorts[i]? = some u ∧
      rulesJ.infer env₀ (nP + memberNames.length + i) fv.fvarTypeD ty ∧
      rulesJ.sort env₀ (nP + memberNames.length + i) ty u ∧
      ((∃ φ : LevelParam → Nat, Level.eval φ resSort ≠ 0) →
        ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ resSort))
    (hpos : PosTeleD rulesJW env₀ ⟨memberNames, nP, nIdxs, [], some resSort⟩
      (nP + memberNames.length) c.2 0 openedCur ords domNfs mIdx resArgs)
    (hm_lt : mIdx < memberNames.length)
    (hinstM_strip : instM.stripPis (nIdxs.getD mIdx 0) = some (ibs, .sort sM))
    (hsM_eq : ∀ φ : LevelParam → Nat, Level.eval φ sM = Level.eval φ resSort)
    (hhole_eq : holes0[mIdx]? = some (.fvar (nP + mIdx) instM))
    (hrest_hty : ∀ hty, restAbs = Expr.mkAppN (.fvar (nP + mIdx) hty) resArgs → hty = instM)
    {isProp : Bool} (hisProp : isProp = false → ∃ φ : LevelParam → Nat, Level.eval φ resSort ≠ 0) :
    ∃ (tyC' : KExpr) (sC' : Level),
      rulesJW.infer env₀ (nP + memberNames.length) openedCur tyC' ∧
      rulesJW.sort env₀ (nP + memberNames.length) tyC' sC' ∧
      (isProp = false → ∀ φ : LevelParam → Nat, Level.eval φ sC' ≤ Level.eval φ resSort) := by
  cases isProp with
  | true =>
    exact ⟨tyC, sC, hinf, hsort, fun h => nomatch h⟩
  | false =>
    have hne : ∃ φ : LevelParam → Nat, Level.eval φ resSort ≠ 0 := hisProp rfl
    obtain ⟨hty, hrest_eq⟩ := openPisAtFvars_of_posTeleD_result hpos (by simpa using hop)
    have hty_eq : hty = instM := hrest_hty hty hrest_eq
    subst hty_eq
    have hres_len : resArgs.length = nIdxs.getD mIdx 0 := by
      simpa [PosCtx.holeAr, PosCtx.k, hm_lt] using posTeleD_resArgs_len hpos
    have hrest_inf : ∀ t, Infer env₀ .full (nP + memberNames.length + c.2) restAbs t → t = .sort sM := by
      intro t ht
      rw [hrest_eq] at ht
      exact infer_fvar_mkAppN_sort (hres_len ▸ hinstM_strip) ht
    obtain ⟨sC', hinf', _, _, hle'⟩ := ctor_opened_sort_bound_go hsM_eq c.2
      (nP + memberNames.length) openedCur tyC sC fvsAbs restAbs absSorts hop hlen
      (fun i hi => by
        obtain ⟨fv, ty, u, hfv, hu, h1, h2, h3⟩ := hfs i hi
        exact ⟨fv, ty, u, hfv, hu, h1, h2, h3 hne⟩)
      hinf hsort hrest_inf
    exact ⟨.sort sC', sC', hinf', .refl, fun _ => hle'⟩

/-! ## Section 5: Resolution & member-freeness helpers -/

private theorem constsResolve_instantiate1 {md : Mode} {env : Env md} {v : Expr md}
    (hv : v.constsResolve env = true) :
    ∀ (e : Expr md) (k : Nat),
      e.constsResolve env = true → (e.instantiate1 v k).constsResolve env = true
  | .bvar i, k, _ => by
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, k, h => by
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨constsResolve_instantiate1 hv f k h.1, constsResolve_instantiate1 hv a k h.2⟩
  | .lam t b m, k, h | .forallE t b m, k, h => by
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨constsResolve_instantiate1 hv t k h.1, constsResolve_instantiate1 hv b (k + 1) h.2⟩
  | .letE t val b lm, k, h => by
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨⟨constsResolve_instantiate1 hv t k h.1.1, constsResolve_instantiate1 hv val k h.1.2⟩,
      constsResolve_instantiate1 hv b (k + 1) h.2⟩
  | .proj s i e, k, h => by
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, constsResolve_instantiate1 hv e k h.2⟩

theorem openPisAtFvars_constsResolve {md : Mode} {env : Env md} :
    ∀ {n d : Nat} {e : Expr md} {fvs : List (Expr md)} {rest : Expr md},
      e.constsResolve env = true →
      openPisAtFvars n e d = some (fvs, rest) →
      (∀ fv ∈ fvs, fv.fvarTypeD.constsResolve env = true) ∧ rest.constsResolve env = true
  | 0, _, _, fvs, rest, hcr, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    rcases hop with ⟨rfl, rfl⟩
    exact ⟨(fun _ h => nomatch h), hcr⟩
  | n + 1, d, .forallE dom body bm, fvs, rest, hcr, hop => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    simp only [openPisAtFvars] at hop
    cases hop' : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hop'] at hop; cases hop
    | some p =>
      rw [hop'] at hop
      simp only [Option.some.injEq, Prod.mk.injEq] at hop
      rcases hop with ⟨rfl, rfl⟩
      have hcr_b : (body.instantiate1 (.fvar d dom)).constsResolve env = true :=
        constsResolve_instantiate1 (by simp [Expr.constsResolve, hcr.1]) body 0 hcr.2
      obtain ⟨hfvs, hrest⟩ := openPisAtFvars_constsResolve hcr_b hop'
      refine ⟨fun fv hfv => ?_, hrest⟩
      rcases List.mem_cons.mp hfv with rfl | hmem
      · exact hcr.1
      · exact hfvs fv hmem
  | n + 1, _, .bvar _, _, _, _, hop | n + 1, _, .fvar _ _, _, _, _, hop
  | n + 1, _, .sort _, _, _, _, hop | n + 1, _, .const _ _, _, _, _, hop
  | n + 1, _, .app _ _, _, _, _, hop | n + 1, _, .lam _ _ _, _, _, _, hop
  | n + 1, _, .letE _ _ _ _, _, _, _, hop | n + 1, _, .lit _, _, _, _, hop
  | n + 1, _, .proj _ _ _, _, _, _, hop => by
    simp [openPisAtFvars] at hop

theorem constsResolve_getAppArgs {md : Mode} {env : Env md} :
    ∀ {e : Expr md}, e.constsResolve env = true →
      ∀ a ∈ e.getAppArgs, a.constsResolve env = true
  | .app f a, h, x, hx => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hf | rfl
    · exact constsResolve_getAppArgs h.1 x hf
    · exact h.2
  | .bvar _, _, _, hx | .fvar _ _, _, _, hx | .sort _, _, _, hx
  | .const _ _, _, _, hx | .lam _ _ _, _, _, hx | .forallE _ _ _, _, _, hx
  | .letE _ _ _ _, _, _, hx | .lit _, _, _, hx | .proj _ _ _, _, _, hx => by
    simp [Expr.getAppArgs] at hx

theorem exprMemberFree_instantiate1Lift {md : Mode} {names : List (Key md)} {v : Expr md}
    (hv : exprMemberFree names v = true) :
    ∀ (e : Expr md) (k : Nat),
      exprMemberFree names e = true → exprMemberFree names (e.instantiate1Lift v k) = true
  | .bvar i, k, _ => by
    simp only [Expr.instantiate1Lift]
    split
    · have go : ∀ (n c : Nat) (x : Expr md), exprMemberFree names x = true →
          exprMemberFree names (x.liftLooseBVars n c) = true := by
        intro n c x
        induction x generalizing c with
        | bvar _ => intro _; simp [Expr.liftLooseBVars]; split <;> rfl
        | fvar _ _ | sort _ | const _ _ | lit _ => exact id
        | app f a ihf iha =>
          intro h; simp only [Expr.liftLooseBVars, exprMemberFree, Bool.and_eq_true] at h ⊢
          exact ⟨ihf c h.1, iha c h.2⟩
        | lam t b _ iht ihb | forallE t b _ iht ihb =>
          intro h; simp only [Expr.liftLooseBVars, exprMemberFree, Bool.and_eq_true] at h ⊢
          exact ⟨iht c h.1, ihb (c + 1) h.2⟩
        | letE t val b _ iht ihv ihb =>
          intro h; simp only [Expr.liftLooseBVars, exprMemberFree, Bool.and_eq_true] at h ⊢
          exact ⟨⟨iht c h.1.1, ihv c h.1.2⟩, ihb (c + 1) h.2⟩
        | proj s i x ihx =>
          intro h; simp only [Expr.liftLooseBVars, exprMemberFree, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, ihx c h.2⟩
      exact go k 0 v hv
    · split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, k, h => by
    simp only [Expr.instantiate1Lift, exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨exprMemberFree_instantiate1Lift hv f k h.1, exprMemberFree_instantiate1Lift hv a k h.2⟩
  | .lam t b m, k, h | .forallE t b m, k, h => by
    simp only [Expr.instantiate1Lift, exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨exprMemberFree_instantiate1Lift hv t k h.1, exprMemberFree_instantiate1Lift hv b (k + 1) h.2⟩
  | .letE t val b lm, k, h => by
    simp only [Expr.instantiate1Lift, exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprMemberFree_instantiate1Lift hv t k h.1.1, exprMemberFree_instantiate1Lift hv val k h.1.2⟩,
      exprMemberFree_instantiate1Lift hv b (k + 1) h.2⟩
  | .proj s i e, k, h => by
    simp only [Expr.instantiate1Lift, exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, exprMemberFree_instantiate1Lift hv e k h.2⟩

end IxVM.Refinement.Typing

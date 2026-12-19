import IxVM_A_Refinement.Assembly.ModeledRecsSupport
import IxVM_A_Refinement.Assembly.ModeledRecsCertLift
import IxVM_A_Refinement.Assembly.InstalledContBridge
import IxVM_A_Refinement.Assembly.ModeledStoreStep

/-! # Modeled recursor assembly bridge lemmas

Provides the four bridge blocks consumed by `ModeledRecsHelpers`:

1. **Arity (`Expr.arOk` & `ArRes`)**: `arOk_of_exprEqPW`, `arOk_of_annotates_pair`,
   `arOk_of_wrapRel`, `arRes_of_stripPis_major_pins`, and arity preservation through
   `unfoldAt`/`hnfSpine`/`whnfTele`/`collectDoms`/`fieldsClassify`/`recTypeAt`/`ruleBody`/`ruleGenPos`.
2. **Constructor return head & `ctorTeleOk`**: `ctorTeleOk_and_piResult_of_uNestCrest`,
   uniformly proving `cvC.type.stripPis (nPc + nFj) = some (bs, body)` with
   `body.getAppFn = .const (names.getD mLoc default) tus` for both root members and auxiliary
   containers from `uNestCrest` + `CertPosTeleD`.
3. **Auxiliary-container `FvarLeavesMatch` and index-telescope sort transport**:
   `fvarLeavesMatch_uReplaceFVars_uNestKeyMap` and `aux_class_instTy_of_certPosContMem`.
4. **Observation & store lookup bridges**: `derivedFlatAt_eq_map_shift`, `tmC_rekey_to_keyOf`,
   `env_find_ind_of_paddr_load_obs`, `env_find_ctor_of_rules_ctor_load`, and
   `stored_ind_block_meta`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 1200000

namespace IxVM.Refinement.Assembly

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM_A (F)
open IxVM.Consistency
open IxVM.Refinement.Core
open IxVM.Refinement.Binding (StoreLevelsParams KeyIn)
open IxVM.Refinement.Binding.FamilyFlat
open IxVM.Refinement.Binding.FamilyRecon
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl (recLevelParams recLevelParams_length recLevelParams_perm
  ModeledRecsObsData ModeledRecEntryObs ruleGenPos)
open Ix.Kernel (Mode Env EnvExt Expr Key Level LevelParam BinderMeta ConstantInfo ConstantVal
  IndCaps RecRule BasisKind openPisAtFvars ClassGen classGenRecTy classGenRule)
open IxVM.Refinement.KernelLevels (levelMaxOffsets levelMaxGo levelMax levelIMax levelMaxSubsumes
  levelExplicitVal substLevel substLevelList)
open Ix.Kernel.Semantics (NativeFam WrapRel WrapDom letFree consumeWrapper)
open Ix.Kernel.Model (ArRes StoreArR)
open Ix.Kernel.Model.Uniform (JudgementsW ExprEqPW FvarLeavesMatch
  uInstPisWith uNestPhs uPhApp? uAppHole? uReplaceApps uReplaceFVars uNestCanonSub
  uNestCanonCrest uNestKeyMap uNestCrest UniformBlockSpec UniformRecSpec consRecs)

/-! ## Section 1: `Expr.arOk` and `ArRes` preservation -/

theorem arOk_of_exprEqPW {env : Env .anon} :
    ∀ {e₁ e₂ : KExpr}, e₁.hasFvar = false → ExprEqPW e₁ e₂ →
      Expr.arOk env e₁ = true → Expr.arOk env e₂ = true
  | .bvar _, .bvar _, _, _, _ => rfl
  | .fvar _ _, .fvar _ _, hfv, _, _ => by simp [Expr.hasFvar] at hfv
  | .sort _, .sort _, _, _, _ => rfl
  | .const k₁ us₁, .const k₂ us₂, _, h, ha => by
    obtain ⟨rfl, hlen, -⟩ := h
    simp only [Expr.arOk] at ha ⊢
    cases hf : env.find? k₁ with
    | none => rfl
    | some ci => rw [hf] at ha; simpa [hlen] using ha
  | .lit _, .lit _, _, _, _ => rfl
  | .app f₁ a₁, .app f₂ a₂, hfv, h, ha => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.arOk, Bool.and_eq_true] at ha ⊢
    exact ⟨arOk_of_exprEqPW hfv.1 h.1 ha.1, arOk_of_exprEqPW hfv.2 h.2 ha.2⟩
  | .lam t₁ b₁ _, .lam t₂ b₂ _, hfv, h, ha => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.arOk, Bool.and_eq_true] at ha ⊢
    exact ⟨arOk_of_exprEqPW hfv.1 h.1 ha.1, arOk_of_exprEqPW hfv.2 h.2.1 ha.2⟩
  | .forallE t₁ b₁ _, .forallE t₂ b₂ _, hfv, h, ha => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.arOk, Bool.and_eq_true] at ha ⊢
    exact ⟨arOk_of_exprEqPW hfv.1 h.1 ha.1, arOk_of_exprEqPW hfv.2 h.2.1 ha.2⟩
  | .letE t₁ v₁ b₁ _, .letE t₂ v₂ b₂ _, hfv, h, ha => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.arOk, Bool.and_eq_true] at ha ⊢
    exact ⟨⟨arOk_of_exprEqPW hfv.1.1 h.1 ha.1.1, arOk_of_exprEqPW hfv.1.2 h.2.1 ha.1.2⟩,
      arOk_of_exprEqPW hfv.2 h.2.2 ha.2⟩
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂, hfv, h, ha =>
    arOk_of_exprEqPW (e₁ := e₁) (e₂ := e₂) hfv h.2.2 ha
  | .bvar _, .fvar _ _, _, h, _ | .bvar _, .sort _, _, h, _ | .bvar _, .const _ _, _, h, _
  | .bvar _, .app _ _, _, h, _ | .bvar _, .lam _ _ _, _, h, _ | .bvar _, .forallE _ _ _, _, h, _
  | .bvar _, .letE _ _ _ _, _, h, _ | .bvar _, .lit _, _, h, _ | .bvar _, .proj _ _ _, _, h, _
  | .fvar _ _, .bvar _, _, h, _ | .fvar _ _, .sort _, _, h, _ | .fvar _ _, .const _ _, _, h, _
  | .fvar _ _, .app _ _, _, h, _ | .fvar _ _, .lam _ _ _, _, h, _ | .fvar _ _, .forallE _ _ _, _, h, _
  | .fvar _ _, .letE _ _ _ _, _, h, _ | .fvar _ _, .lit _, _, h, _ | .fvar _ _, .proj _ _ _, _, h, _
  | .sort _, .bvar _, _, h, _ | .sort _, .fvar _ _, _, h, _ | .sort _, .const _ _, _, h, _
  | .sort _, .app _ _, _, h, _ | .sort _, .lam _ _ _, _, h, _ | .sort _, .forallE _ _ _, _, h, _
  | .sort _, .letE _ _ _ _, _, h, _ | .sort _, .lit _, _, h, _ | .sort _, .proj _ _ _, _, h, _
  | .const _ _, .bvar _, _, h, _ | .const _ _, .fvar _ _, _, h, _ | .const _ _, .sort _, _, h, _
  | .const _ _, .app _ _, _, h, _ | .const _ _, .lam _ _ _, _, h, _ | .const _ _, .forallE _ _ _, _, h, _
  | .const _ _, .letE _ _ _ _, _, h, _ | .const _ _, .lit _, _, h, _ | .const _ _, .proj _ _ _, _, h, _
  | .app _ _, .bvar _, _, h, _ | .app _ _, .fvar _ _, _, h, _ | .app _ _, .sort _, _, h, _
  | .app _ _, .const _ _, _, h, _ | .app _ _, .lam _ _ _, _, h, _ | .app _ _, .forallE _ _ _, _, h, _
  | .app _ _, .letE _ _ _ _, _, h, _ | .app _ _, .lit _, _, h, _ | .app _ _, .proj _ _ _, _, h, _
  | .lam _ _ _, .bvar _, _, h, _ | .lam _ _ _, .fvar _ _, _, h, _ | .lam _ _ _, .sort _, _, h, _
  | .lam _ _ _, .const _ _, _, h, _ | .lam _ _ _, .app _ _, _, h, _ | .lam _ _ _, .forallE _ _ _, _, h, _
  | .lam _ _ _, .letE _ _ _ _, _, h, _ | .lam _ _ _, .lit _, _, h, _ | .lam _ _ _, .proj _ _ _, _, h, _
  | .forallE _ _ _, .bvar _, _, h, _ | .forallE _ _ _, .fvar _ _, _, h, _ | .forallE _ _ _, .sort _, _, h, _
  | .forallE _ _ _, .const _ _, _, h, _ | .forallE _ _ _, .app _ _, _, h, _ | .forallE _ _ _, .lam _ _ _, _, h, _
  | .forallE _ _ _, .letE _ _ _ _, _, h, _ | .forallE _ _ _, .lit _, _, h, _ | .forallE _ _ _, .proj _ _ _, _, h, _
  | .letE _ _ _ _, .bvar _, _, h, _ | .letE _ _ _ _, .fvar _ _, _, h, _ | .letE _ _ _ _, .sort _, _, h, _
  | .letE _ _ _ _, .const _ _, _, h, _ | .letE _ _ _ _, .app _ _, _, h, _ | .letE _ _ _ _, .lam _ _ _, _, h, _
  | .letE _ _ _ _, .forallE _ _ _, _, h, _ | .letE _ _ _ _, .lit _, _, h, _ | .letE _ _ _ _, .proj _ _ _, _, h, _
  | .lit _, .bvar _, _, h, _ | .lit _, .fvar _ _, _, h, _ | .lit _, .sort _, _, h, _
  | .lit _, .const _ _, _, h, _ | .lit _, .app _ _, _, h, _ | .lit _, .lam _ _ _, _, h, _
  | .lit _, .forallE _ _ _, _, h, _ | .lit _, .letE _ _ _ _, _, h, _ | .lit _, .proj _ _ _, _, h, _
  | .proj _ _ _, .bvar _, _, h, _ | .proj _ _ _, .fvar _ _, _, h, _ | .proj _ _ _, .sort _, _, h, _
  | .proj _ _ _, .const _ _, _, h, _ | .proj _ _ _, .app _ _, _, h, _ | .proj _ _ _, .lam _ _ _, _, h, _
  | .proj _ _ _, .forallE _ _ _, _, h, _ | .proj _ _ _, .letE _ _ _ _, _, h, _ | .proj _ _ _, .lit _, _, h, _ =>
    False.elim h

theorem arOk_liftLooseBVars {env : Env .anon} (s c : Nat) :
    ∀ e : KExpr, Expr.arOk env (e.liftLooseBVars s c) = Expr.arOk env e
  | .bvar _ => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by simp [Expr.liftLooseBVars, Expr.arOk, arOk_liftLooseBVars s c f, arOk_liftLooseBVars s c a]
  | .lam t b _ => by simp [Expr.liftLooseBVars, Expr.arOk, arOk_liftLooseBVars s c t, arOk_liftLooseBVars s (c + 1) b]
  | .forallE t b _ => by simp [Expr.liftLooseBVars, Expr.arOk, arOk_liftLooseBVars s c t, arOk_liftLooseBVars s (c + 1) b]
  | .letE t v b _ => by
    simp [Expr.liftLooseBVars, Expr.arOk, arOk_liftLooseBVars s c t, arOk_liftLooseBVars s c v, arOk_liftLooseBVars s (c + 1) b]
  | .proj _ _ e => arOk_liftLooseBVars s c e

theorem arOk_lowerBVars {env : Env .anon} (s c : Nat) :
    ∀ e : KExpr, Expr.arOk env (e.lowerBVars s c) = Expr.arOk env e
  | .bvar _ => by simp only [Expr.lowerBVars]; split <;> rfl
  | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by simp [Expr.lowerBVars, Expr.arOk, arOk_lowerBVars s c f, arOk_lowerBVars s c a]
  | .lam t b _ => by simp [Expr.lowerBVars, Expr.arOk, arOk_lowerBVars s c t, arOk_lowerBVars s (c + 1) b]
  | .forallE t b _ => by simp [Expr.lowerBVars, Expr.arOk, arOk_lowerBVars s c t, arOk_lowerBVars s (c + 1) b]
  | .letE t v b _ => by
    simp [Expr.lowerBVars, Expr.arOk, arOk_lowerBVars s c t, arOk_lowerBVars s c v, arOk_lowerBVars s (c + 1) b]
  | .proj _ _ e => arOk_lowerBVars s c e

theorem arOk_instantiate1Lift {env : Env .anon} {v : KExpr} (hv : Expr.arOk env v = true) :
    ∀ (e : KExpr) (d : Nat), Expr.arOk env e = true → Expr.arOk env (e.instantiate1Lift v d) = true
  | .bvar i, d, _ => by
    simp only [Expr.instantiate1Lift]
    split
    · rw [arOk_liftLooseBVars]; exact hv
    · split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, d, h => by
    simp only [Expr.arOk, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, Expr.arOk, Bool.and_eq_true]
    exact ⟨arOk_instantiate1Lift hv f d h.1, arOk_instantiate1Lift hv a d h.2⟩
  | .lam t b _, d, h | .forallE t b _, d, h => by
    simp only [Expr.arOk, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, Expr.arOk, Bool.and_eq_true]
    exact ⟨arOk_instantiate1Lift hv t d h.1, arOk_instantiate1Lift hv b (d + 1) h.2⟩
  | .letE t w b _, d, h => by
    simp only [Expr.arOk, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, Expr.arOk, Bool.and_eq_true]
    exact ⟨⟨arOk_instantiate1Lift hv t d h.1.1, arOk_instantiate1Lift hv w d h.1.2⟩,
      arOk_instantiate1Lift hv b (d + 1) h.2⟩
  | .proj _ _ e, d, h => arOk_instantiate1Lift hv e d h

theorem arOk_of_instantiate1Lift {env : Env .anon} {v : KExpr} {e : KExpr} {d : Nat}
    (h : Expr.arOk env (e.instantiate1Lift v d) = true) :
    Expr.arOk env e = true := by
  induction e generalizing d with
  | bvar _ => rfl
  | fvar _ _ _ | sort _ | const _ _ | lit _ => exact h
  | app f a ihf iha =>
    simp only [Expr.instantiate1Lift, Expr.arOk, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, iha h.2⟩
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    simp only [Expr.instantiate1Lift, Expr.arOk, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE t w b _ iht ihw ihb =>
    simp only [Expr.instantiate1Lift, Expr.arOk, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihw h.1.2⟩, ihb h.2⟩
  | proj _ _ e ih => exact ih h

theorem arOk_instantiateLevelParams {env : Env .anon} (ks : List LevelParam) (us : List Level) :
    ∀ e : KExpr, Expr.arOk env (e.instantiateLevelParams ks us) = Expr.arOk env e
  | .bvar _ | .sort _ | .lit _ => rfl
  | .fvar _ ty => arOk_instantiateLevelParams ks us ty
  | .const c vs => by simp [Expr.instantiateLevelParams, Expr.arOk]
  | .app f a => by
    simp [Expr.instantiateLevelParams, Expr.arOk, arOk_instantiateLevelParams ks us f,
      arOk_instantiateLevelParams ks us a]
  | .lam t b _ | .forallE t b _ => by
    simp [Expr.instantiateLevelParams, Expr.arOk, arOk_instantiateLevelParams ks us t,
      arOk_instantiateLevelParams ks us b]
  | .letE t v b _ => by
    simp [Expr.instantiateLevelParams, Expr.arOk, arOk_instantiateLevelParams ks us t,
      arOk_instantiateLevelParams ks us v, arOk_instantiateLevelParams ks us b]
  | .proj _ _ e => arOk_instantiateLevelParams ks us e

private theorem substLevelList_length (ls us : List Level) :
    (IxVM.Refinement.KernelLevels.substLevelList ls us).length = ls.length := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => simp [IxVM.Refinement.KernelLevels.substLevelList, ih]

theorem arOk_exprInstLevels {env : Env .anon} (us : List Level) (e : KExpr) :
    Expr.arOk env (exprInstLevels us e) = Expr.arOk env e := by
  unfold exprInstLevels
  split
  · rfl
  · induction e with
    | bvar _ | sort _ | lit _ => rfl
    | fvar _ _ ih => exact ih
    | const c vs => simp [exprInstLevelsWalk, Expr.arOk, substLevelList_length]
    | app f a ihf iha => simp [exprInstLevelsWalk, Expr.arOk, ihf, iha]
    | lam t b _ iht ihb | forallE t b _ iht ihb => simp [exprInstLevelsWalk, Expr.arOk, iht, ihb]
    | letE t v b _ iht ihv ihb => simp [exprInstLevelsWalk, Expr.arOk, iht, ihv, ihb]
    | proj _ _ e ih => exact ih

theorem arOk_of_annotates_pair {env : Env .anon} :
    ∀ {e₁ e₂ e₀ : KExpr}, Annotates e₁ e₀ → Annotates e₂ e₀ →
      Expr.arOk env e₂ = true → Expr.arOk env e₁ = true := by
  intro e₁ e₂ e₀ h1 h2
  induction h1 generalizing e₂ with
  | bvar => intro _; rfl
  | sort => intro _; rfl
  | lit => intro _; rfl
  | const => cases h2; intro h; exact h
  | fvar _ ih => cases h2 with | fvar h2' => intro h; exact ih h2' h
  | app _ _ ihf iha =>
    cases h2 with
    | app hf ha =>
      intro h; simp only [Expr.arOk, Bool.and_eq_true] at h ⊢
      exact ⟨ihf hf h.1, iha ha h.2⟩
  | lam _ _ iht ihb =>
    cases h2 with
    | lam ht hb =>
      intro h; simp only [Expr.arOk, Bool.and_eq_true] at h ⊢
      exact ⟨iht ht h.1, ihb hb h.2⟩
  | forallE _ _ iht ihb =>
    cases h2 with
    | forallE ht hb =>
      intro h; simp only [Expr.arOk, Bool.and_eq_true] at h ⊢
      exact ⟨iht ht h.1, ihb hb h.2⟩
  | proj _ ih => cases h2 with | proj he => intro h; exact ih he h
  | letE _ ih => cases h2 with | letE hb => exact ih hb

theorem arOk_getAppFn {env : Env .anon} :
    ∀ {e : KExpr}, Expr.arOk env e = true → Expr.arOk env e.getAppFn = true
  | .app f _, h => by simp only [Expr.arOk, Bool.and_eq_true] at h; exact arOk_getAppFn (e := f) h.1
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .lam _ _ _, h
  | .forallE _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => h

theorem arOk_getAppArgs {env : Env .anon} :
    ∀ {e : KExpr}, Expr.arOk env e = true → ∀ a ∈ e.getAppArgs, Expr.arOk env a = true
  | .app f x, h => by
    simp only [Expr.arOk, Bool.and_eq_true] at h
    intro a ha
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at ha
    rcases ha with hf | rfl
    · exact arOk_getAppArgs h.1 a hf
    · exact h.2
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lam _ _ _, _
  | .forallE _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ =>
    fun _ ha => by simp [Expr.getAppArgs] at ha

theorem arOk_mkAppN {env : Env .anon} :
    ∀ {f : KExpr} {args : List KExpr},
      Expr.arOk env f = true → (∀ a ∈ args, Expr.arOk env a = true) →
      Expr.arOk env (Expr.mkAppN f args) = true
  | f, [], hf, _ => hf
  | f, a :: rest, hf, hargs =>
    arOk_mkAppN (f := .app f a) (by simp [Expr.arOk, hf, hargs a (List.mem_cons_self ..)])
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

theorem arOk_appSpine {env : Env .anon} {f : KExpr} {args : List KExpr}
    (hf : Expr.arOk env f = true) (hargs : ∀ a ∈ args, Expr.arOk env a = true) :
    Expr.arOk env (appSpine f args) = true := by
  rw [Decl.appSpine_eq_mkAppN]; exact arOk_mkAppN hf hargs

theorem arOk_wrapForalls {env : Env .anon} {body : KExpr} {ds : List KExpr} {l : Level}
    (hb : Expr.arOk env body = true) (hds : ∀ d ∈ ds, Expr.arOk env d = true) :
    Expr.arOk env (wrapForalls body ds l) = true := by
  induction ds with
  | nil => exact hb
  | cons d rest ih =>
    simp only [wrapForalls, List.foldr_cons, Expr.arOk, Bool.and_eq_true]
    exact ⟨hds d (List.mem_cons_self ..), ih (fun x hx => hds x (List.mem_cons_of_mem _ hx))⟩

theorem arOk_wrapLams {env : Env .anon} {body : KExpr} {ds : List KExpr} {l : Level}
    (hb : Expr.arOk env body = true) (hds : ∀ d ∈ ds, Expr.arOk env d = true) :
    Expr.arOk env (wrapLams body ds l) = true := by
  induction ds with
  | nil => exact hb
  | cons d rest ih =>
    simp only [wrapLams, List.foldr_cons, Expr.arOk, Bool.and_eq_true]
    exact ⟨hds d (List.mem_cons_self ..), ih (fun x hx => hds x (List.mem_cons_of_mem _ hx))⟩

theorem arOk_consumeWrapper {find? : KKey → Option (ConstantInfo .anon)} {env₂ : Env .anon}
    {t a : KExpr} (hc : consumeWrapper find? t = some a) (ht : Expr.arOk env₂ t = true) :
    Expr.arOk env₂ a = true := by
  unfold consumeWrapper at hc
  cases hfn : t.getAppFn with
  | const w ws =>
    rw [hfn] at hc
    cases hargs : t.getAppArgs with
    | nil => rw [hargs] at hc; cases hc
    | cons hd tl =>
      rw [hargs] at hc; dsimp only at hc
      split at hc
      · injection hc with ha; subst ha
        exact arOk_getAppArgs ht hd (by rw [hargs]; exact List.mem_cons_self ..)
      · cases hc
  | _ => rw [hfn] at hc; cases hc

mutual

/-- `WrapRel find? g d` preserves `Expr.arOk env₂` from left (`g`) to right (`d`) whenever
`d` is let-free and fvar-free. -/
theorem arOk_of_wrapRel {find? : KKey → Option (ConstantInfo .anon)} {env₂ : Env .anon} :
    ∀ {g d : KExpr}, WrapRel find? g d → letFree d = true → d.hasFvar = false →
      Expr.arOk env₂ g = true → Expr.arOk env₂ d = true
  | _, _, .bvar _, _, _, _ => rfl
  | _, _, .fvar _, _, hfv, _ => by cases hfv
  | _, _, .sort _, _, _, _ => rfl
  | _, _, .const hus, _, _, ha => by
    have hlen : ∀ {xs ys : List Level},
        Ix.Kernel.Semantics.Forall₂ (fun u v => ∀ φ, u.eval φ = v.eval φ) xs ys →
        xs.length = ys.length := by
      intro xs ys h; induction h with | nil => rfl | cons _ _ ih => simp [ih]
    simp only [Expr.arOk] at ha ⊢
    cases hf : env₂.find? _ with
    | none => rfl
    | some ci => rw [hf] at ha; simpa [hlen hus] using ha
  | _, _, .lit _, _, _, _ => rfl
  | _, _, .app hf ha', hlf, hfv, har => by
    simp only [letFree, Bool.and_eq_true] at hlf
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.arOk, Bool.and_eq_true] at har ⊢
    exact ⟨arOk_of_wrapRel hf hlf.1 hfv.1 har.1, arOk_of_wrapRel ha' hlf.2 hfv.2 har.2⟩
  | _, _, .lam _ hd hb, hlf, hfv, har => by
    simp only [letFree, Bool.and_eq_true] at hlf
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.arOk, Bool.and_eq_true] at har ⊢
    exact ⟨arOk_of_wrapDom hd hlf.1 hfv.1 har.1, arOk_of_wrapRel hb hlf.2 hfv.2 har.2⟩
  | _, _, .forallE _ hd hb, hlf, hfv, har => by
    simp only [letFree, Bool.and_eq_true] at hlf
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.arOk, Bool.and_eq_true] at har ⊢
    exact ⟨arOk_of_wrapDom hd hlf.1 hfv.1 har.1, arOk_of_wrapRel hb hlf.2 hfv.2 har.2⟩
  | _, _, .letE _ _ _, hlf, _, _ => by simp [letFree] at hlf
  | .proj _ _ e, .proj _ _ e', .proj he, hlf, hfv, har =>
    arOk_of_wrapRel (g := e) (d := e') he (by simpa [letFree] using hlf)
      (by simpa [Expr.hasFvar] using hfv) har
  | _, _, .zeta _, hlf, _, _ => by simp [letFree] at hlf

theorem arOk_of_wrapDom {find? : KKey → Option (ConstantInfo .anon)} {env₂ : Env .anon} :
    ∀ {g d : KExpr}, WrapDom find? g d → letFree d = true → d.hasFvar = false →
      Expr.arOk env₂ g = true → Expr.arOk env₂ d = true
  | _, _, .keep hr, hlf, hfv, har => arOk_of_wrapRel hr hlf hfv har
  | _, _, .consume hc hd, hlf, hfv, har => arOk_of_wrapDom hd hlf hfv (arOk_consumeWrapper hc har)

end

/-- Every nested pin lifted into a recursor's major-premise domain inherits `ArRes env` from the
recursor's type. -/
theorem arRes_of_stripPis_major_pins {env : Env .anon} {ty dom body : KExpr}
    {pre : List (KExpr × BinderMeta)} {bm : BinderMeta} {mI k : Nat}
    {pins rest : List KExpr}
    (hty : ArRes env ty)
    (hst : ty.stripPis mI = some (pre, .forallE dom body bm))
    (hargs : dom.getAppArgs = pins.map (Expr.liftLooseBVars k 0) ++ rest) :
    ∀ p ∈ pins, ArRes env p := by
  have hstrip_ar : ∀ (n : Nat) {e r : KExpr} {bs : List (KExpr × BinderMeta)},
      ArRes env e → e.stripPis n = some (bs, r) → ArRes env r := by
    intro n
    induction n with
    | zero =>
      intro e r bs he hs
      simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
      exact hs.2 ▸ he
    | succ n ih =>
      intro e r bs he hs
      cases e with
      | forallE t b m =>
        simp only [Expr.stripPis, Option.map_eq_some_iff] at hs
        obtain ⟨⟨bs', r'⟩, hs', hp⟩ := hs
        injection hp with _ hr; subst hr
        have hb : ArRes env b :=
          ⟨(Bool.and_eq_true _ _ |>.mp he.ar).2, (Bool.and_eq_true _ _ |>.mp he.res).2⟩
        exact ih hb hs'
      | _ => simp [Expr.stripPis] at hs
  have hdom_all := hstrip_ar mI hty hst
  have hdom : ArRes env dom :=
    ⟨(Bool.and_eq_true _ _ |>.mp hdom_all.ar).1, (Bool.and_eq_true _ _ |>.mp hdom_all.res).1⟩
  intro p hp
  have hmem : p.liftLooseBVars k 0 ∈ dom.getAppArgs := by
    rw [hargs]; exact List.mem_append_left _ (List.mem_map_of_mem hp)
  have hcr : ∀ {e : KExpr}, e.constsResolve env = true → ∀ a ∈ e.getAppArgs, a.constsResolve env = true := by
    intro e; induction e with
    | app f x ihf _ =>
      intro h a ha; simp only [Expr.constsResolve, Bool.and_eq_true] at h
      simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at ha
      rcases ha with hf | rfl
      · exact ihf h.1 a hf
      · exact h.2
    | _ => intro _ _ ha; simp [Expr.getAppArgs] at ha
  have hcr_lift : ∀ {e : KExpr}, (e.liftLooseBVars k 0).constsResolve env = e.constsResolve env := by
    intro e
    have go : ∀ (c : Nat) (x : KExpr), (x.liftLooseBVars k c).constsResolve env = x.constsResolve env := by
      intro c x
      induction x generalizing c with
      | bvar _ => simp only [Expr.liftLooseBVars]; split <;> rfl
      | fvar _ _ _ | sort _ | const _ _ | lit _ => rfl
      | app f a ihf iha => simp [Expr.liftLooseBVars, Expr.constsResolve, ihf c, iha c]
      | lam t b _ iht ihb | forallE t b _ iht ihb =>
        simp [Expr.liftLooseBVars, Expr.constsResolve, iht c, ihb (c + 1)]
      | letE t v b _ iht ihv ihb =>
        simp [Expr.liftLooseBVars, Expr.constsResolve, iht c, ihv c, ihb (c + 1)]
      | proj _ _ e ih => simp [Expr.liftLooseBVars, Expr.constsResolve, ih c]
    exact go 0 e
  refine ⟨?_, ?_⟩
  · have := arOk_getAppArgs hdom.ar _ hmem; rwa [arOk_liftLooseBVars] at this
  · have := hcr hdom.res _ hmem; rwa [hcr_lift] at this

private theorem pinnedBasis_role_mb {ci : ConstantInfo .anon} (h : PinnedBasis ci) :
    ∃ r : Ix.Kernel.Role, ci.name = .role r ∧ r ∈ TableInhabit.basisRoleOrder := by
  let allKinds : List BasisKind := [.eqK, .natK, .punitK, .emptyK, .falseK, .quotK]
  have hdec : allKinds.all (fun kind =>
      (kind.declsA : List (ConstantInfo .anon)).all fun c => match c.name with
        | .role r => TableInhabit.basisRoleOrder.contains r
        | _ => false) = true := by decide +kernel
  obtain ⟨kind, hmem⟩ := h
  have hk_all : kind ∈ allKinds := by cases kind <;> decide
  have hok := List.all_eq_true.mp (List.all_eq_true.mp hdec kind hk_all) ci hmem
  cases hn : ci.name with
  | role r => rw [hn] at hok; exact ⟨r, rfl, List.mem_of_elem_eq_true hok⟩
  | id _ | aux _ _ => rw [hn] at hok; cases hok

/-- Every definition unfolded by `(ReconView.ofStore t E₀).unfold k us` at a key `k` stored in
`env` satisfies `Expr.arOk env v = true`. -/
theorem unfold_arOk_of_prov_mr {t : Ix.Kernel.RoleTable} {E₀ R_use : Ixon.Env}
    {env : Env .anon} (htwf : t.wf = true) (hpin : PreludePinned t)
    (hAr : StoreArR env)
    (hR_agree : ∀ y c₁ c₂, recordOf R_use y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hR_blob : ∀ y b, E₀.blobs.get? y = some b → R_use.blobs.get? y = some b)
    (hR_bas : ∀ a c', recordOf StoreInhabit.basisStore a = some c' → recordOf R_use a = some c')
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a ci) :
    ∀ k us v, (env.find? k).isSome = true →
      (ReconView.ofStore t E₀).unfold k us = some (some v) → Expr.arOk env v = true := by
  intro k us v hfk hunf
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hfk
  have hname : ci.name = k := Ix.Kernel.Semantics.Env.find?_name hci
  unfold ReconView.ofStore unfoldAt at hunf
  dsimp only at hunf
  cases ha : keyAddr t k with
  | none => rw [ha] at hunf; cases hunf
  | some a =>
    rw [ha] at hunf; dsimp only at hunf
    cases hdef : defnAt t E₀ a with
    | none => rw [hdef] at hunf; cases hunf
    | some opt_d =>
      rw [hdef] at hunf
      cases opt_d with
      | none => cases hunf
      | some pd =>
        rcases pd with ⟨n_d, w_d⟩
        dsimp only at hunf
        split at hunf
        · injection hunf with h1; injection h1 with hv_eq
          have hnot_aux : isModelAux ci = false := by
            unfold isModelAux; rw [hname]
            cases hk : k with | role _ | id _ => rfl | aux _ _ => simp [hk, keyAddr] at ha
          have hmem_cl : ci ∈ (claimedEnv env).consts := by
            rw [claimedEnv, List.mem_filter]
            exact ⟨Ix.Kernel.Semantics.Env.find?_mem hci, by simp [hnot_aux]⟩
          have hka : Core.keyOf t a = k := by
            cases hk : k with
            | role r => simp only [hk, keyAddr] at ha; exact Core.keyOf_of_addressOf htwf ha
            | id x =>
              simp only [hk, keyAddr, Option.some.injEq] at ha; subst ha
              rcases hprov ci hmem_cl with ⟨tbl, rfl⟩ | hpb | ⟨a', -, ci₀, hr₀, hst⟩
              · simp [ConstantInfo.name, ConstantInfo.toConstantVal, Ix.Kernel.projTableName] at hname
                rw [hk] at hname; cases hname
              · obtain ⟨r, hr, -⟩ := pinnedBasis_role_mb hpb; rw [hname, hk] at hr; cases hr
              · have hkn := readsIn_name hr₀
                rw [hst.name_eq.symm, hname, hk] at hkn
                change Consistency.keyOf t x = .id x
                unfold Consistency.keyOf at hkn ⊢
                cases hr? : t.bound.find? (·.2 == a') with
                | none => rw [hr?] at hkn; cases hkn; rw [hr?]
                | some p => rw [hr?] at hkn; cases hkn
            | aux _ _ => simp [hk, keyAddr] at ha
          have hfinish : ∀ {w w₀ val : KExpr} {blob : _root_.Address → Option ByteArray}
              {src : Ixon.Constant} {self : Nat → Option (Ix.Kernel.Reader.ReadM KKey)}
              {nl : Nat} {root : F} {e_ix : Ixon.Expr},
              loadedAt t blob src self nl root e_ix = some w →
              (exprReader t blob src id self).read e_ix = .ok w₀ →
              Annotates val w₀ → Expr.arOk env val = true → v = exprInstLevels us w →
              Expr.arOk env v = true := by
            intro w w₀ val blob src self nl root e_ix hld hr hann_val har_val hv_eq'
            have hann_w : Annotates w w₀ := by
              unfold loadedAt at hld; rw [hr] at hld; exact canonAnn_annotates hld
            rw [hv_eq', arOk_exprInstLevels]
            exact arOk_of_annotates_pair hann_w hann_val har_val
          rcases hprov ci hmem_cl with ⟨tbl, rfl⟩ | hpb | ⟨a', -, ci₀, hr₀, hst⟩
          · simp [ConstantInfo.name, ConstantInfo.toConstantVal, Ix.Kernel.projTableName] at hname
            rw [← hname] at ha; cases ha
          · obtain ⟨r, hr_name, hr_ord⟩ := pinnedBasis_role_mb hpb
            rw [hname] at hr_name; subst hr_name
            obtain ⟨a_b, c_b, _, hkb, hcb_st⟩ := basisRole_in_basisStore_mr htwf hpin hr_ord
            have ha_eq : a = a_b := Core.keyOf_inj htwf (hka.trans hkb.symm)
            subst ha_eq
            have hno_def : StoreInhabit.basisRows.all (fun e => match e.2.info with
                | .defn _ | .dPrj _ => false | _ => true) = true := by decide +kernel
            have hok := List.all_eq_true.mp hno_def (a, c_b) (StoreInhabit.store_record_inv hcb_st)
            unfold defnAt at hdef
            cases hca : recordOf E₀ a with
            | none => rw [hca] at hdef; cases hdef
            | some ca =>
              have hceq : ca = c_b := (hR_agree a c_b ca (hR_bas a c_b hcb_st) hca).symm
              subst ca; rw [hca] at hdef; dsimp only at hdef
              cases hinfo : c_b.info with
              | defn _ | dPrj _ => rw [hinfo] at hok; cases hok
              | _ => rw [hinfo] at hdef; cases hdef
          · have hkn : ci₀.name = Core.keyOf t a' := readsIn_name hr₀
            have ha_eq : a = a' := Core.keyOf_inj htwf (hka.trans (hname.symm.trans (hst.name_eq.trans hkn)))
            subst ha_eq
            obtain ⟨ca', hcaR, hbody⟩ := hr₀
            unfold defnAt at hdef
            cases hca : recordOf E₀ a with
            | none => rw [hca] at hdef; cases hdef
            | some ca =>
              have hceq : ca' = ca := hR_agree a ca' ca hcaR hca
              subst ca'; rw [hca] at hdef; dsimp only at hdef
              cases hinfo : ca.info with
              | defn d =>
                rw [hinfo] at hdef hbody; dsimp only [ReadsRecord] at hdef hbody
                obtain ⟨-, ty₀, val₀, -, hvalR, hshape⟩ := hbody
                cases hdk : d.kind with
                | defn =>
                  rw [hdk] at hdef hshape; dsimp only [DefnShape] at hdef hshape
                  obtain ⟨hint₀, rfl⟩ := hshape
                  cases hld : loadedAt t (fun x => E₀.blobs.get? x) ca (soloSelf t a) d.lvls.toNat 1 d.value with
                  | none => rw [hld] at hdef; cases hdef
                  | some w =>
                    rw [hld] at hdef; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdef
                    obtain ⟨-, rfl⟩ := hdef
                    cases ci with
                    | defnInfo cv val hint =>
                      have har := ((hAr.const hci).defn cv val hint rfl).ar
                      have hld_r := hld; unfold loadedAt at hld_r
                      cases hrE : (exprReader t (fun x => E₀.blobs.get? x) ca id (soloSelf t a)).read d.value with
                      | error _ => rw [hrE] at hld_r; cases hld_r
                      | ok w₀ =>
                        have hrR := ReaderReads.exprReader_mono hR_blob hrE
                        have hw₀ : w₀ = val₀ := Except.ok.inj (hrR.symm.trans hvalR)
                        subst hw₀
                        exact hfinish hld hrE hst.2.1 har hv_eq.symm
                    | _ => cases hst.2
                | thm | opaq => rw [hdk] at hdef; cases hdef
              | dPrj p =>
                rw [hinfo] at hdef hbody; dsimp only [ReadsRecord] at hdef hbody
                cases hcb : recordOf E₀ p.block with
                | none => rw [hcb] at hdef; cases hdef
                | some cb =>
                  rw [hcb] at hdef; dsimp only at hdef
                  obtain ⟨cb', ms', d', ⟨hcbR, hms', hd', -, -, -⟩, ty₀, val₀, -, hvalR, hshape⟩ := hbody
                  have hcb_eq : cb' = cb := hR_agree p.block cb' cb hcbR hcb
                  subst cb'; rw [hms'] at hdef; dsimp only at hdef
                  cases hd_get : ms'[p.idx.toNat]? with
                  | none => rw [hd_get] at hd'; cases hd'
                  | some m =>
                    rw [hd_get] at hdef hd'; cases hd'; dsimp only at hdef
                    cases hdk : d'.kind with
                    | defn =>
                      rw [hdk] at hdef hshape; dsimp only [DefnShape] at hdef hshape
                      obtain ⟨hint₀, rfl⟩ := hshape
                      cases hld : loadedAt t (fun x => E₀.blobs.get? x) cb (blockSelf t p.block ms')
                          d'.lvls.toNat (mutsRoot ms' p.idx.toNat + 1) d'.value with
                      | none => rw [hld] at hdef; cases hdef
                      | some w =>
                        rw [hld] at hdef; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdef
                        obtain ⟨-, rfl⟩ := hdef
                        cases ci with
                        | defnInfo cv val hint =>
                          have har := ((hAr.const hci).defn cv val hint rfl).ar
                          have hld_r := hld; unfold loadedAt at hld_r
                          cases hrE : (exprReader t (fun x => E₀.blobs.get? x) cb id
                              (blockSelf t p.block ms')).read d'.value with
                          | error _ => rw [hrE] at hld_r; cases hld_r
                          | ok w₀ =>
                            have hrR := ReaderReads.exprReader_mono hR_blob hrE
                            have hw₀ : w₀ = val₀ := Except.ok.inj (hrR.symm.trans hvalR)
                            subst hw₀
                            exact hfinish hld hrE hst.2.1 har hv_eq.symm
                        | _ => cases hst.2
                    | thm | opaq => rw [hdk] at hdef; cases hdef
              | axio _ | quot _ | muts _ | recr _ | cPrj _ | rPrj _ | iPrj _ =>
                rw [hinfo] at hdef; cases hdef
        · cases hunf

private theorem hnfSpine_arRes {V : ReconView} {env : Env .anon}
    (hUnf : ∀ k us v, (env.find? k).isSome = true → V.unfold k us = some (some v) → ArRes env v) :
    ∀ {f : Nat} {e : KExpr} {sp : List KExpr} {r : KExpr},
      ArRes env e → (∀ a ∈ sp, ArRes env a) →
      hnfSpine V f e sp = some r → ArRes env r
  | 0, _, _, _, _, _, h => by simp [hnfSpine] at h
  | n + 1, e, sp, r, he, hsp, h => by
    have hcr_r : r.constsResolve env = true :=
      hnfSpine_constsResolve (fun k us v' h1 h2 => (hUnf k us v' h1 h2).res)
        he.res (fun a ha => (hsp a ha).res) h
    cases e with
    | app f a =>
      simp only [hnfSpine] at h
      have hf : ArRes env f := ⟨(Bool.and_eq_true _ _ |>.mp he.ar).1, (Bool.and_eq_true _ _ |>.mp he.res).1⟩
      have ha : ArRes env a := ⟨(Bool.and_eq_true _ _ |>.mp he.ar).2, (Bool.and_eq_true _ _ |>.mp he.res).2⟩
      exact hnfSpine_arRes hUnf hf
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | h'; exact ha; exact hsp x h') h
    | lam t b _ =>
      cases sp with
      | nil => simp only [hnfSpine, Option.some.injEq] at h; subst h; exact he
      | cons a rest =>
        simp only [hnfSpine] at h
        have hb : ArRes env b := ⟨(Bool.and_eq_true _ _ |>.mp he.ar).2, (Bool.and_eq_true _ _ |>.mp he.res).2⟩
        have ha := hsp a (List.mem_cons_self ..)
        have hinst_res : (b.instantiate1Lift a 0).constsResolve env = true := by
          have hl : ∀ (d c : Nat) (y : KExpr), (y.liftLooseBVars d c).constsResolve env = y.constsResolve env := by
            intro d c y; induction y generalizing c with
            | bvar _ => simp only [Expr.liftLooseBVars]; split <;> rfl
            | fvar _ _ _ | sort _ | const _ _ | lit _ => rfl
            | app f' a' ihf iha => simp [Expr.liftLooseBVars, Expr.constsResolve, ihf c, iha c]
            | lam t' b' _ iht ihb | forallE t' b' _ iht ihb =>
              simp [Expr.liftLooseBVars, Expr.constsResolve, iht c, ihb (c + 1)]
            | letE t' v' b' _ iht ihv ihb =>
              simp [Expr.liftLooseBVars, Expr.constsResolve, iht c, ihv c, ihb (c + 1)]
            | proj _ _ e' ih => simp [Expr.liftLooseBVars, Expr.constsResolve, ih c]
          have go : ∀ (x : KExpr) (d : Nat), x.constsResolve env = true →
              (x.instantiate1Lift a d).constsResolve env = true := by
            intro x; induction x with
            | bvar _ =>
              intro d _; simp only [Expr.instantiate1Lift]; split
              · rw [hl]; exact ha.res
              · split <;> rfl
            | fvar _ _ _ | sort _ | const _ _ | lit _ => intro _ h'; exact h'
            | app f' a' ihf iha =>
              intro d h'; simp only [Expr.constsResolve, Bool.and_eq_true] at h'
              simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
              exact ⟨ihf d h'.1, iha d h'.2⟩
            | lam t' b' _ iht ihb | forallE t' b' _ iht ihb =>
              intro d h'; simp only [Expr.constsResolve, Bool.and_eq_true] at h'
              simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
              exact ⟨iht d h'.1, ihb (d + 1) h'.2⟩
            | letE t' v' b' _ iht ihv ihb =>
              intro d h'; simp only [Expr.constsResolve, Bool.and_eq_true] at h'
              simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
              exact ⟨⟨iht d h'.1.1, ihv d h'.1.2⟩, ihb (d + 1) h'.2⟩
            | proj _ _ e' ih =>
              intro d h'; simp only [Expr.constsResolve, Bool.and_eq_true] at h'
              simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
              exact ⟨h'.1, ih d h'.2⟩
          exact go b 0 hb.res
        exact hnfSpine_arRes hUnf ⟨arOk_instantiate1Lift ha.ar b 0 hb.ar, hinst_res⟩
          (fun x hx => hsp x (List.mem_cons_of_mem _ hx)) h
    | const k us =>
      simp only [hnfSpine] at h
      cases hu : V.unfold k us with
      | none => rw [hu] at h; cases h
      | some opt =>
        rw [hu] at h
        cases opt with
        | none =>
          simp only [Option.some.injEq] at h; subst h
          exact ⟨arOk_mkAppN he.ar (fun a ha => (hsp a ha).ar), hcr_r⟩
        | some v =>
          exact hnfSpine_arRes hUnf (hUnf k us v he.res hu) hsp h
    | proj s i e₀ =>
      simp only [hnfSpine] at h
      have he₀ : ArRes env e₀ := ⟨he.ar, (Bool.and_eq_true _ _ |>.mp he.res).2⟩
      cases hinner : hnfSpine V n e₀ [] with
      | none => rw [hinner] at h; cases h
      | some e' =>
        rw [hinner] at h; dsimp only at h
        have he' := hnfSpine_arRes hUnf he₀ (fun _ hm => by cases hm) hinner
        cases hp : projStep V s i e' with
        | none => rw [hp] at h; cases h
        | some opt =>
          rw [hp] at h
          cases opt with
          | none =>
            simp only [Option.some.injEq] at h; subst h
            exact ⟨arOk_mkAppN (f := .proj s i e') he'.ar (fun a ha => (hsp a ha).ar), hcr_r⟩
          | some val =>
            have hval : ArRes env val := by
              unfold projStep at hp
              cases hfn : e'.getAppFn with
              | const k cus =>
                rw [hfn] at hp; dsimp only at hp
                cases ha : V.addr k with
                | none => rw [ha] at hp; cases hp
                | some ca =>
                  rw [ha] at hp; dsimp only at hp
                  cases hco : V.ctorOf ca with
                  | none => rw [hco] at hp; cases hp
                  | some optc =>
                    rw [hco] at hp
                    cases optc with
                    | none => cases hp
                    | some cd =>
                      cases hsa : V.addr s with
                      | none => rw [hsa] at hp; cases hp
                      | some sa =>
                        rw [hsa] at hp; dsimp only at hp
                        cases hsi : V.ind sa with
                        | none => rw [hsi] at hp; cases hp
                        | some opts =>
                          rw [hsi] at hp
                          cases opts with
                          | none => cases hp
                          | some sd =>
                            dsimp only at hp
                            split at hp
                            · cases hmd : V.modeled sd.blk with
                              | none => rw [hmd] at hp; cases hp
                              | some bm =>
                                rw [hmd] at hp
                                cases bm with
                                | true => cases hp
                                | false =>
                                  dsimp only at hp
                                  split at hp
                                  · injection hp with hget
                                    have hmem_a := List.mem_of_getElem? hget
                                    have hcr_a : ∀ {x : KExpr}, x.constsResolve env = true →
                                        ∀ a ∈ x.getAppArgs, a.constsResolve env = true := by
                                      intro x; induction x with
                                      | app f' a' ihf _ =>
                                        intro h' a ha'; simp only [Expr.constsResolve, Bool.and_eq_true] at h'
                                        simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at ha'
                                        rcases ha' with hf' | rfl; exact ihf h'.1 a hf'; exact h'.2
                                      | _ => intro _ _ ha'; simp [Expr.getAppArgs] at ha'
                                    exact ⟨arOk_getAppArgs he'.ar val hmem_a, hcr_a he'.res val hmem_a⟩
                                  · cases hp
                            · cases hp
              | _ => rw [hfn] at hp; cases hp
            exact hnfSpine_arRes hUnf hval hsp h
    | bvar _ | fvar _ _ | sort _ | forallE _ _ _ | letE _ _ _ _ | lit _ =>
      simp only [hnfSpine, Option.some.injEq] at h; subst h
      exact ⟨arOk_mkAppN he.ar (fun a ha => (hsp a ha).ar), hcr_r⟩

theorem whnfTele_arRes {V : ReconView} {env : Env .anon}
    (hUnf : ∀ k us v, (env.find? k).isSome = true → V.unfold k us = some (some v) → ArRes env v) :
    ∀ {f d : Nat} {e r : KExpr},
      ArRes env e → whnfTele V f d e = some r → ArRes env r
  | _, 0, _, _, _, h => by simp [whnfTele] at h
  | f, d + 1, e, r, he, h => by
    unfold whnfTele at h
    cases hh : hnf V f e with
    | none => rw [hh] at h; cases h
    | some e' =>
      rw [hh] at h; dsimp only at h
      have he' := hnfSpine_arRes hUnf he (fun _ hm => by cases hm) hh
      cases e' with
      | forallE dom body m =>
        simp only [isForall] at h
        cases hr : whnfTele V f d body with
        | none => rw [hr] at h; cases h
        | some b' =>
          rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hb' := whnfTele_arRes hUnf
            ⟨(Bool.and_eq_true _ _ |>.mp he'.ar).2, (Bool.and_eq_true _ _ |>.mp he'.res).2⟩ hr
          exact ⟨by simp [Expr.arOk, (Bool.and_eq_true _ _ |>.mp he'.ar).1, hb'.ar],
            by simp [Expr.constsResolve, (Bool.and_eq_true _ _ |>.mp he'.res).1, hb'.res]⟩
      | _ => simp only [isForall, Option.some.injEq] at h; subst h; exact he'

theorem collectDoms_arRes {V : ReconView} {env : Env .anon}
    (hUnf : ∀ k us v, (env.find? k).isSome = true → V.unfold k us = some (some v) → ArRes env v) :
    ∀ {f n : Nat} {e rest : KExpr} {ds : List KExpr},
      ArRes env e → collectDoms V f n e = some (ds, rest) →
      (∀ d ∈ ds, ArRes env d) ∧ ArRes env rest
  | _, 0, _, _, _, he, h => by
    simp only [collectDoms, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨fun _ hm => (by rw [← h.1] at hm; cases hm), h.2 ▸ he⟩
  | f, n + 1, e, rest, ds, he, h => by
    unfold collectDoms at h
    cases hb : binderOf V f e with
    | none => rw [hb] at h; cases h
    | some opt =>
      rw [hb] at h
      cases opt with
      | none =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨fun _ hm => (by rw [← h.1] at hm; cases hm), h.2 ▸ he⟩
      | some triple =>
        rcases triple with ⟨d, b, m⟩
        dsimp only at h
        have hdb : ArRes env d ∧ ArRes env b := by
          unfold binderOf at hb
          cases hi : isForall e with
          | some t =>
            rw [hi] at hb; simp only [Option.some.injEq] at hb; subst hb
            cases e with
            | forallE d0 b0 m0 =>
              simp only [isForall, Option.some.injEq, Prod.mk.injEq] at hi
              rcases hi with ⟨rfl, rfl, rfl⟩
              exact ⟨⟨(Bool.and_eq_true _ _ |>.mp he.ar).1, (Bool.and_eq_true _ _ |>.mp he.res).1⟩,
                ⟨(Bool.and_eq_true _ _ |>.mp he.ar).2, (Bool.and_eq_true _ _ |>.mp he.res).2⟩⟩
            | _ => simp [isForall] at hi
          | none =>
            rw [hi] at hb; dsimp only at hb
            cases hh : hnf V f e with
            | none => rw [hh] at hb; cases hb
            | some w =>
              rw [hh] at hb; simp only [Option.map_some, Option.some.injEq] at hb
              have hw := hnfSpine_arRes hUnf he (fun _ hm => by cases hm) hh
              cases w with
              | forallE d0 b0 m0 =>
                simp only [isForall, Option.some.injEq, Prod.mk.injEq] at hb
                rcases hb with ⟨rfl, rfl, rfl⟩
                exact ⟨⟨(Bool.and_eq_true _ _ |>.mp hw.ar).1, (Bool.and_eq_true _ _ |>.mp hw.res).1⟩,
                  ⟨(Bool.and_eq_true _ _ |>.mp hw.ar).2, (Bool.and_eq_true _ _ |>.mp hw.res).2⟩⟩
              | _ => simp [isForall] at hb
        cases hrec : collectDoms V f n b with
        | none => rw [hrec] at h; cases h
        | some p =>
          rw [hrec] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hds', hr⟩ := collectDoms_arRes hUnf hdb.2 hrec
          refine ⟨fun x hx => ?_, h.2 ▸ hr⟩
          rw [← h.1] at hx
          rcases List.mem_cons.mp hx with rfl | h'; exact hdb.1; exact hds' x h'

theorem fieldsClassify_arRes {V : ReconView} {env : Env .anon}
    (hUnf : ∀ k us v, (env.find? k).isSome = true → V.unfold k us = some (some v) → ArRes env v) :
    ∀ {f : Nat} {es : List FlatEntry} {liftBy fidx : Nat} {e ret : KExpr}
      {doms norm : List KExpr} {ri rm : List Nat},
      ArRes env e →
      fieldsClassify V f es liftBy fidx e = some (doms, ri, rm, ret, norm) →
      (∀ d ∈ doms, ArRes env d) ∧ ArRes env ret ∧ (∀ nd ∈ norm, ArRes env nd) := by
  intro f es liftBy fidx e
  induction e generalizing fidx with
  | forallE dom body m _ ihb =>
    intro ret doms norm ri rm he h
    unfold fieldsClassify at h
    cases hw : whnfTele V f f dom with
    | none => rw [hw] at h; cases h
    | some nd =>
      rw [hw] at h; dsimp only at h
      have hdom : ArRes env dom := ⟨(Bool.and_eq_true _ _ |>.mp he.ar).1, (Bool.and_eq_true _ _ |>.mp he.res).1⟩
      have hbody : ArRes env body := ⟨(Bool.and_eq_true _ _ |>.mp he.ar).2, (Bool.and_eq_true _ _ |>.mp he.res).2⟩
      have hnd := whnfTele_arRes hUnf hdom hw
      cases hr : fieldsClassify V f es liftBy (fidx + 1) body with
      | none => rw [hr] at h; cases h
      | some res =>
        rcases res with ⟨ds, ri', rm', ret', nms⟩
        rw [hr] at h; dsimp only at h
        obtain ⟨hds, hret, hnms⟩ := ihb hbody hr
        split at h <;>
          (simp only [Option.some.injEq, Prod.mk.injEq] at h
           obtain ⟨hd_eq, _, _, hr_eq, hn_eq⟩ := h
           refine ⟨fun x hx => ?_, hr_eq ▸ hret, fun x hx => ?_⟩
           · rw [← hd_eq] at hx
             rcases List.mem_cons.mp hx with rfl | hx'; exact hdom; exact hds x hx'
           · rw [← hn_eq] at hx
             rcases List.mem_cons.mp hx with rfl | hx'; exact hnd; exact hnms x hx')
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _
  | proj _ _ _ =>
    intro ret doms norm ri rm he h
    simp only [fieldsClassify, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hd_eq, _, _, hr_eq, hn_eq⟩ := h
    exact ⟨fun _ hm => (by rw [← hd_eq] at hm; cases hm), hr_eq ▸ he,
      fun _ hm => (by rw [← hn_eq] at hm; cases hm)⟩

private theorem arRes_peelMotiveParams {env : Env .anon} :
    ∀ {nP : Nat} {aux : Bool} {sp : List KExpr} {np cur : Nat} {e r : KExpr},
      ArRes env e → (∀ s ∈ sp, ArRes env s) →
      peelMotiveParams nP aux sp np cur e = some r → ArRes env r := by
  intro nP aux sp np
  induction np with
  | zero =>
    intro cur e r he _ h
    simp only [peelMotiveParams, Option.some.injEq] at h; exact h ▸ he
  | succ np ih =>
    intro cur e r he hsp h
    cases e with
    | forallE _ b _ =>
      simp only [peelMotiveParams] at h
      have hb : ArRes env b := ⟨(Bool.and_eq_true _ _ |>.mp he.ar).2, (Bool.and_eq_true _ _ |>.mp he.res).2⟩
      have hsub : ArRes env (substParamFor cur nP aux sp) := by
        unfold substParamFor
        cases aux with
        | false => exact ⟨rfl, rfl⟩
        | true =>
          cases hget : sp[cur]? with
          | none => simp [List.getD_eq_getElem?_getD, hget]; exact ⟨rfl, rfl⟩
          | some s =>
            simp only [List.getD_eq_getElem?_getD, hget, Option.getD_some]
            exact hsp s (List.mem_of_getElem? hget)
      have hinst_res : (b.instantiate1Lift (substParamFor cur nP aux sp) 0).constsResolve env = true := by
        have go : ∀ (x : KExpr) (d : Nat), x.constsResolve env = true →
            (x.instantiate1Lift (substParamFor cur nP aux sp) d).constsResolve env = true := by
          intro x; induction x with
          | bvar _ =>
            intro d _; simp only [Expr.instantiate1Lift]; split
            · have hl : ∀ (c : Nat) (y : KExpr), (y.liftLooseBVars d c).constsResolve env = y.constsResolve env := by
                intro c y; induction y generalizing c with
                | bvar _ => simp only [Expr.liftLooseBVars]; split <;> rfl
                | fvar _ _ _ | sort _ | const _ _ | lit _ => rfl
                | app f' a' ihf iha => simp [Expr.liftLooseBVars, Expr.constsResolve, ihf c, iha c]
                | lam t' b' _ iht ihb | forallE t' b' _ iht ihb =>
                  simp [Expr.liftLooseBVars, Expr.constsResolve, iht c, ihb (c + 1)]
                | letE t' v' b' _ iht ihv ihb =>
                  simp [Expr.liftLooseBVars, Expr.constsResolve, iht c, ihv c, ihb (c + 1)]
                | proj _ _ e' ih => simp [Expr.liftLooseBVars, Expr.constsResolve, ih c]
              rw [hl]; exact hsub.res
            · split <;> rfl
          | fvar _ _ _ | sort _ | const _ _ | lit _ => intro _ h'; exact h'
          | app f' a' ihf iha =>
            intro d h'; simp only [Expr.constsResolve, Bool.and_eq_true] at h'
            simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
            exact ⟨ihf d h'.1, iha d h'.2⟩
          | lam t' b' _ iht ihb | forallE t' b' _ iht ihb =>
            intro d h'; simp only [Expr.constsResolve, Bool.and_eq_true] at h'
            simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
            exact ⟨iht d h'.1, ihb (d + 1) h'.2⟩
          | letE t' v' b' _ iht ihv ihb =>
            intro d h'; simp only [Expr.constsResolve, Bool.and_eq_true] at h'
            simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
            exact ⟨⟨iht d h'.1.1, ihv d h'.1.2⟩, ihb (d + 1) h'.2⟩
          | proj _ _ e' ih =>
            intro d h'; simp only [Expr.constsResolve, Bool.and_eq_true] at h'
            simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
            exact ⟨h'.1, ih d h'.2⟩
        exact go b 0 hb.res
      exact ih ⟨arOk_instantiate1Lift hsub.ar b 0 hb.ar, hinst_res⟩ hsp h
    | _ => simp [peelMotiveParams, isForall] at h

/-- `ruleBody` produces an `Expr.arOk env₂` body when `cty`, `sp`, and `V.unfold` have `ArRes env`
and every peer recursor is stored in `env₂` with `recLvls.length` level parameters. -/
theorem ruleBody_arOk {V : ReconView} {env env₂ : Env .anon}
    (hext : EnvExt env env₂)
    (hUnf : ∀ k us v, (env.find? k).isSome = true → V.unfold k us = some (some v) → ArRes env v)
    {f : Nat} {es : List FlatEntry} {fop : List Nat} {peers : List _root_.Address}
    {cty : KExpr} {minorPos nP nMot nMin np : Nat} {us recLvls : List Level}
    {aux : Bool} {sp : List KExpr} {elim : Level} {cb_r : KExpr}
    (hcty : ArRes env cty) (hsp : ∀ s ∈ sp, ArRes env s)
    (hpeers : ∀ p ∈ peers, ∃ ci, env₂.find? (V.key p) = some ci ∧
      ci.toConstantVal.levelParams.length = recLvls.length)
    (h : ruleBody V f es fop peers cty minorPos nP nMot nMin np us recLvls aux sp elim = some cb_r) :
    Expr.arOk env₂ cb_r = true := by
  have hcr_inst : ∀ e : KExpr, (exprInstLevels us e).constsResolve env = e.constsResolve env := by
    intro e; unfold exprInstLevels; split
    · rfl
    · induction e with
      | bvar _ | sort _ | const _ _ | lit _ => rfl
      | fvar _ _ ih => exact ih
      | app f' a' ihf iha => simp [exprInstLevelsWalk, Expr.constsResolve, ihf, iha]
      | lam t' b' _ iht ihb | forallE t' b' _ iht ihb =>
        simp [exprInstLevelsWalk, Expr.constsResolve, iht, ihb]
      | letE t' v' b' _ iht ihv ihb =>
        simp [exprInstLevelsWalk, Expr.constsResolve, iht, ihv, ihb]
      | proj _ _ e' ih => simp [exprInstLevelsWalk, Expr.constsResolve, ih]
  unfold ruleBody at h; dsimp only at h
  cases hraw : peelForalls np (exprInstLevels us cty) with
  | none => rw [hraw] at h; cases h
  | some raw =>
    rw [hraw] at h; dsimp only at h
    cases hp : peelCtorParams V f np 0 aux sp np 0 (exprInstLevels us cty) with
    | none => rw [hp] at h; cases h
    | some after =>
      rw [hp] at h; dsimp only at h
      have hcty_i : ArRes env (exprInstLevels us cty) :=
        ⟨by rw [arOk_exprInstLevels]; exact hcty.ar, by rw [hcr_inst]; exact hcty.res⟩
      have hafter : ArRes env after := by
        have hpeel : ∀ (k cur : Nat) (e r : KExpr), ArRes env e →
            peelCtorParams V f np 0 aux sp k cur e = some r → ArRes env r := by
          intro k; induction k with
          | zero => intro _ _ _ he h1; cases h1; exact he
          | succ k ihk =>
            intro cur e r he h1
            unfold peelCtorParams at h1
            cases hb : binderOf V f e with
            | none => rw [hb] at h1; cases h1
            | some opt =>
              rw [hb] at h1
              cases opt with
              | none => cases h1
              | some triple =>
                rcases triple with ⟨d0, b0, m0⟩
                dsimp only at h1
                have hcol : collectDoms V f 1 e = some ([d0], b0) := by
                  simp [collectDoms, hb]
                have hb0 : ArRes env b0 := (collectDoms_arRes hUnf he hcol).2
                have hsub : ArRes env (ctorSubstParamFor cur np 0 aux sp) := by
                  unfold ctorSubstParamFor
                  cases aux with
                  | false => exact ⟨rfl, rfl⟩
                  | true =>
                    cases hg : sp[cur]? with
                    | none => exact ⟨rfl, rfl⟩
                    | some s =>
                      have hs := hsp s (List.mem_of_getElem? hg)
                      refine ⟨by rw [arOk_liftLooseBVars]; exact hs.ar, ?_⟩
                      have hl : ∀ (c : Nat) (y : KExpr), (y.liftLooseBVars 0 c).constsResolve env = y.constsResolve env := by
                        intro c y; induction y generalizing c with
                        | bvar _ => simp only [Expr.liftLooseBVars]; split <;> rfl
                        | fvar _ _ _ | sort _ | const _ _ | lit _ => rfl
                        | app f' a' ihf iha => simp [Expr.liftLooseBVars, Expr.constsResolve, ihf c, iha c]
                        | lam t' b' _ iht ihb | forallE t' b' _ iht ihb =>
                          simp [Expr.liftLooseBVars, Expr.constsResolve, iht c, ihb (c + 1)]
                        | letE t' v' b' _ iht ihv ihb =>
                          simp [Expr.liftLooseBVars, Expr.constsResolve, iht c, ihv c, ihb (c + 1)]
                        | proj _ _ e' ih => simp [Expr.liftLooseBVars, Expr.constsResolve, ih c]
                      rw [hl]; exact hs.res
                have hinst_res : (b0.instantiate1Lift (ctorSubstParamFor cur np 0 aux sp) 0).constsResolve env = true := by
                  have hl : ∀ (d c : Nat) (y : KExpr), (y.liftLooseBVars d c).constsResolve env = y.constsResolve env := by
                    intro d c y; induction y generalizing c with
                    | bvar _ => simp only [Expr.liftLooseBVars]; split <;> rfl
                    | fvar _ _ _ | sort _ | const _ _ | lit _ => rfl
                    | app f' a' ihf iha => simp [Expr.liftLooseBVars, Expr.constsResolve, ihf c, iha c]
                    | lam t' b' _ iht ihb | forallE t' b' _ iht ihb =>
                      simp [Expr.liftLooseBVars, Expr.constsResolve, iht c, ihb (c + 1)]
                    | letE t' v' b' _ iht ihv ihb =>
                      simp [Expr.liftLooseBVars, Expr.constsResolve, iht c, ihv c, ihb (c + 1)]
                    | proj _ _ e' ih => simp [Expr.liftLooseBVars, Expr.constsResolve, ih c]
                  have go : ∀ (x : KExpr) (d : Nat), x.constsResolve env = true →
                      (x.instantiate1Lift (ctorSubstParamFor cur np 0 aux sp) d).constsResolve env = true := by
                    intro x; induction x with
                    | bvar _ =>
                      intro d _; simp only [Expr.instantiate1Lift]; split
                      · rw [hl]; exact hsub.res
                      · split <;> rfl
                    | fvar _ _ _ | sort _ | const _ _ | lit _ => intro _ h'; exact h'
                    | app f' a' ihf iha =>
                      intro d h'; simp only [Expr.constsResolve, Bool.and_eq_true] at h'
                      simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
                      exact ⟨ihf d h'.1, iha d h'.2⟩
                    | lam t' b' _ iht ihb | forallE t' b' _ iht ihb =>
                      intro d h'; simp only [Expr.constsResolve, Bool.and_eq_true] at h'
                      simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
                      exact ⟨iht d h'.1, ihb (d + 1) h'.2⟩
                    | letE t' v' b' _ iht ihv ihb =>
                      intro d h'; simp only [Expr.constsResolve, Bool.and_eq_true] at h'
                      simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
                      exact ⟨⟨iht d h'.1.1, ihv d h'.1.2⟩, ihb (d + 1) h'.2⟩
                    | proj _ _ e' ih =>
                      intro d h'; simp only [Expr.constsResolve, Bool.and_eq_true] at h'
                      simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
                      exact ⟨h'.1, ih d h'.2⟩
                  exact go b0 0 hb0.res
                exact ihk (cur + 1) _ r ⟨arOk_instantiate1Lift hsub.ar b0 0 hb0.ar, hinst_res⟩ h1
        exact hpeel np 0 _ after hcty_i hp
      cases hfc : fieldsClassify V f es 0 0 after with
      | none => rw [hfc] at h; cases h
      | some fc =>
        rcases fc with ⟨doms, ri, rm, ret, norm⟩
        rw [hfc] at h; dsimp only at h
        split at h
        · obtain ⟨_, _, hnorm⟩ := fieldsClassify_arRes hUnf hafter hfc
          have hih_go : ∀ (k : Nat) (ri' : List Nat) (hd res : KExpr),
              Expr.arOk env₂ hd = true →
              applyIhs V rm norm peers fop nP nMot nMin (peelAll raw).1.length recLvls elim hd k ri' = some res →
              Expr.arOk env₂ res = true := by
            intro k ri'
            induction ri' generalizing k with
            | nil => intro hd res hhd h1; simp only [applyIhs, Option.some.injEq] at h1; exact h1 ▸ hhd
            | cons fidx rest ih =>
              intro hd res hhd h1
              simp only [applyIhs] at h1
              cases hpt : peers[(rm[k]?).getD 0]? with
              | none => rw [hpt] at h1; cases h1
              | some target =>
                cases hdt : norm[fidx]? with
                | none => rw [hpt, hdt] at h1; cases h1
                | some dom =>
                  rw [hpt, hdt] at h1; dsimp only at h1
                  have hdom_ar₂ : Expr.arOk env₂ dom = true :=
                    (hnorm dom (List.mem_of_getElem? hdt)).mono hext.find |>.ar
                  have hdomL_ar : Expr.arOk env₂
                      ((dom.liftLooseBVars ((peelAll raw).1.length - fidx) 0).liftLooseBVars (nMot + nMin) (peelAll raw).1.length) = true := by
                    rw [arOk_liftLooseBVars, arOk_liftLooseBVars]; exact hdom_ar₂
                  have hpeel_ar : ∀ (x : KExpr), Expr.arOk env₂ x = true →
                      (∀ d ∈ (peelAll x).1, Expr.arOk env₂ d = true) ∧ Expr.arOk env₂ (peelAll x).2 = true := by
                    intro x; induction x with
                    | forallE d0 b0 _ _ ihb =>
                      intro hx; simp only [Expr.arOk, Bool.and_eq_true] at hx
                      obtain ⟨h1', h2'⟩ := ihb hx.2
                      exact ⟨fun y hy => by
                        simp only [peelAll, List.mem_cons] at hy
                        rcases hy with rfl | hy'; exact hx.1; exact h1' y hy', h2'⟩
                    | _ => intro hx; exact ⟨fun _ hm => by simp [peelAll] at hm, hx⟩
                  obtain ⟨hfds_ar, hinner_ar⟩ := hpeel_ar _ hdomL_ar
                  have hdec_ar : ∀ (n d : Nat) (e : KExpr), Expr.arOk env₂ e = true →
                      Expr.arOk env₂ (appBVarsDec e n d) = true := fun n d e he =>
                    arOk_appSpine he (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; rfl)
                  have hdown_ar : ∀ (n : Nat) (e : KExpr), Expr.arOk env₂ e = true →
                      Expr.arOk env₂ (appBVarsDown e n) = true := fun n e he =>
                    arOk_appSpine he (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; rfl)
                  apply ih (k + 1) _ res _ h1
                  simp only [Expr.arOk, Bool.and_eq_true]
                  refine ⟨hhd, arOk_wrapLams ?_ hfds_ar⟩
                  simp only [Expr.arOk, Bool.and_eq_true]
                  refine ⟨arOk_appSpine ?_ ?_, hdown_ar _ (.bvar _) rfl⟩
                  · apply hdec_ar; apply hdec_ar; apply hdec_ar
                    obtain ⟨ci, hci, hlen⟩ := hpeers target (List.mem_of_getElem? hpt)
                    simp [Expr.arOk, hci, hlen]
                  · intro a ha
                    exact arOk_getAppArgs hinner_ar a (List.mem_of_mem_drop ha)
          exact hih_go 0 ri _ cb_r
            (arOk_appSpine rfl (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; rfl)) h
        · cases h

/-- `ruleGenPos` produces an `Expr.arOk env₂` rule RHS whenever `Rty` and `cb_r` satisfy
`Expr.arOk env₂`. -/
theorem ruleGenPos_arOk {env₂ : Env .anon} {Rty cb_r gen : KExpr}
    {nP nMot nMin minor nf : Nat} {elim : Level}
    (hRty : Expr.arOk env₂ Rty = true) (hcb : Expr.arOk env₂ cb_r = true)
    (h : ruleGenPos Rty nP nMot nMin minor nf elim cb_r = some gen) :
    Expr.arOk env₂ gen = true := by
  have hpeel_ar : ∀ (n : Nat) {e r : KExpr}, Expr.arOk env₂ e = true →
      peelForalls n e = some r → Expr.arOk env₂ r = true := by
    intro n; induction n with
    | zero => intro _ _ he hp; cases hp; exact he
    | succ n ih =>
      intro e r he hp
      cases e with
      | forallE _ b _ =>
        simp only [Expr.arOk, Bool.and_eq_true] at he
        exact ih he.2 hp
      | _ => cases hp
  have hwrap_ar : ∀ (k : Nat) {ty body res : KExpr},
      Expr.arOk env₂ ty = true → Expr.arOk env₂ body = true →
      Decl.wrapLamsAlong elim k ty body = some res → Expr.arOk env₂ res = true := by
    intro k
    induction k with
    | zero => intro _ body res _ hb h'; simp only [Decl.wrapLamsAlong, Option.some.injEq] at h'; exact h' ▸ hb
    | succ k ih =>
      intro ty body res hty hb h'
      cases ty with
      | forallE d b _ =>
        simp only [Expr.arOk, Bool.and_eq_true] at hty
        simp only [Decl.wrapLamsAlong, Option.map_eq_some_iff] at h'
        obtain ⟨inner, hi, rfl⟩ := h'
        simp only [Expr.arOk, Bool.and_eq_true]
        exact ⟨hty.1, ih hty.2 hb hi⟩
      | _ => simp [Decl.wrapLamsAlong] at h'
  unfold ruleGenPos at h
  simp only [Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨rest, hp, h2⟩ := h
  have hrest := hpeel_ar _ hRty hp
  cases rest with
  | forallE mdom _ _ =>
    simp only [Expr.arOk, Bool.and_eq_true] at hrest
    simp only [Option.bind_eq_some_iff] at h2
    obtain ⟨inner, hi, h3⟩ := h2
    have hinner := hwrap_ar nf (by rw [arOk_liftLooseBVars]; exact hrest.1) hcb hi
    exact hwrap_ar (nP + nMot + nMin) hRty hinner h3
  | _ => cases h2

/-- `recTypeAt` produces an `Expr.arOk env` recursor type whenever all block/aux types,
constructor types, aux params, and `V.unfold` have `ArRes env`. -/
theorem recTypeAt_arOk {V : ReconView} {env : Env .anon}
    (hUnf : ∀ k us v, (env.find? k).isSome = true → V.unfold k us = some (some v) → ArRes env v)
    {f off nP k : Nat} {es : List FlatEntry} {Rty : KExpr}
    (hInd : ∀ e ∈ es, ∀ info, V.ind e.addr = some (some info) → ArRes env info.ty ∧
      (∀ s ∈ e.params, ArRes env s) ∧
      (∀ ci, env.find? (V.key e.addr) = some ci → ci.toConstantVal.levelParams.length = e.levels.length))
    (hCtor : ∀ e ∈ es, ∀ info, V.ind e.addr = some (some info) →
      ∀ c < info.nctors, ∀ cty np, V.ctor info.blk info.idx c = some (cty, np) →
        ArRes env cty ∧
        (∀ ci, env.find? (V.key (V.ctorAddr info.blk info.idx c)) = some ci →
          ci.toConstantVal.levelParams.length = e.levels.length))
    (h : recTypeAt V f es off nP k = some Rty) :
    Expr.arOk env Rty = true := by
  have hinst_arRes : ∀ (us : List Level) {e : KExpr}, ArRes env e → ArRes env (exprInstLevels us e) := by
    intro us e he
    refine ⟨by rw [arOk_exprInstLevels]; exact he.ar, ?_⟩
    have go : ∀ x : KExpr, (exprInstLevels us x).constsResolve env = x.constsResolve env := by
      intro x; unfold exprInstLevels; split
      · rfl
      · induction x with
        | bvar _ | sort _ | const _ _ | lit _ => rfl
        | fvar _ _ ih => exact ih
        | app f' a' ihf iha => simp [exprInstLevelsWalk, Expr.constsResolve, ihf, iha]
        | lam t' b' _ iht ihb | forallE t' b' _ iht ihb =>
          simp [exprInstLevelsWalk, Expr.constsResolve, iht, ihb]
        | letE t' v' b' _ iht ihv ihb =>
          simp [exprInstLevelsWalk, Expr.constsResolve, iht, ihv, ihb]
        | proj _ _ e' ih => simp [exprInstLevelsWalk, Expr.constsResolve, ih]
    rw [go]; exact he.res
  have hdec_ar : ∀ (n d : Nat) (e : KExpr), Expr.arOk env e = true →
      Expr.arOk env (appBVarsDec e n d) = true := fun n d e he =>
    arOk_appSpine he (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; rfl)
  have hdown_ar : ∀ (n : Nat) (e : KExpr), Expr.arOk env e = true →
      Expr.arOk env (appBVarsDown e n) = true := fun n e he =>
    arOk_appSpine he (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; rfl)
  have hmaj_ar : ∀ (n d : Nat) (e : KExpr), Expr.arOk env e = true →
      Expr.arOk env (majorParams e n d) = true := fun n d e he =>
    arOk_appSpine he (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; rfl)
  have hfield_ar : ∀ (nf nb : Nat) (e : KExpr), Expr.arOk env e = true →
      Expr.arOk env (fieldBVars e nf nb) = true := fun nf nb e he =>
    arOk_appSpine he (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; rfl)
  have hspec_ar : ∀ (head : KExpr) (sp : List KExpr) (lift : Nat),
      Expr.arOk env head = true → (∀ s ∈ sp, Expr.arOk env s = true) →
      Expr.arOk env (specParamsLifted head sp lift) = true := fun head sp lift hh hsp =>
    arOk_appSpine hh (fun a ha => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      rw [arOk_liftLooseBVars]; exact hsp s hs)
  have hlift_ar : ∀ (ds : List KExpr) (shift : Nat),
      (∀ d ∈ ds, Expr.arOk env d = true) → ∀ d ∈ liftIndices ds shift, Expr.arOk env d = true := by
    intro ds shift hds d hd
    unfold liftIndices at hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    rw [arOk_liftLooseBVars]
    have hmem : p.1 ∈ ds := by
      have go : ∀ (k : Nat) (l : List KExpr) (q : KExpr × Nat), q ∈ l.zipIdx k → q.1 ∈ l := by
        intro k l; induction l generalizing k with
        | nil => intro _ h'; cases h'
        | cons x xs ih =>
          intro q h'; simp only [List.zipIdx_cons, List.mem_cons] at h'
          rcases h' with rfl | h''; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (ih (k + 1) q h'')
      exact go 0 ds p hp
    exact hds p.1 hmem
  have hconst_ar : ∀ (k0 : KKey) (us0 : List Level),
      (∀ ci, env.find? k0 = some ci → ci.toConstantVal.levelParams.length = us0.length) →
      Expr.arOk env (.const k0 us0) = true := by
    intro k0 us0 hlen
    simp only [Expr.arOk]
    cases hf : env.find? k0 with
    | none => rfl
    | some ci => simp [hlen ci hf]
  have hmot_ar : ∀ {es' : List FlatEntry} {mIdx : Nat} {ds : List KExpr},
      (∀ e ∈ es', e ∈ es) →
      allMotives V f (elimLevel off) nP es' mIdx = some ds →
      ∀ d ∈ ds, Expr.arOk env d = true := by
    intro es'
    induction es' with
    | nil => intro _ _ _ h'; cases h'; intro _ hm; cases hm
    | cons e rest ih =>
      intro mIdx ds hsub h'
      simp only [allMotives] at h'
      cases hi : V.ind e.addr with
      | none => rw [hi] at h'; cases h'
      | some opt =>
        rw [hi] at h'
        cases opt with
        | none => cases h'
        | some ind =>
          dsimp only at h'
          cases hm : motiveType V f e.addr ind.ty ind.np ind.ni e.levels (elimLevel off) nP e.aux e.params with
          | none => rw [hm] at h'; cases h'
          | some m0 =>
            rw [hm] at h'; simp only [Option.map_eq_some_iff] at h'
            obtain ⟨ds', hrest, rfl⟩ := h'
            intro d hd
            rcases List.mem_cons.mp hd with rfl | hd'
            · rw [arOk_liftLooseBVars]
              unfold motiveType at hm
              obtain ⟨hty, hsp, hlvl⟩ := hInd e (hsub e (List.mem_cons_self ..)) ind hi
              cases hp : peelMotiveParams nP e.aux e.params ind.np 0 (exprInstLevels e.levels ind.ty) with
              | none => rw [hp] at hm; cases hm
              | some after =>
                rw [hp] at hm; dsimp only at hm
                have hafter := arRes_peelMotiveParams (hinst_arRes e.levels hty) hsp hp
                cases hc : collectDoms V f ind.ni after with
                | none => rw [hc] at hm; cases hm
                | some p =>
                  rw [hc] at hm; simp only [Option.some.injEq] at hm; subst hm
                  obtain ⟨hds, _⟩ := collectDoms_arRes hUnf hafter hc
                  apply arOk_wrapForalls _ (fun x hx => (hds x hx).ar)
                  simp only [Expr.arOk, Bool.and_eq_true, and_true]
                  apply hdown_ar
                  cases e.aux with
                  | false => exact hmaj_ar _ _ _ (hconst_ar _ _ hlvl)
                  | true =>
                    exact hspec_ar _ _ _ (hconst_ar _ _ hlvl) (fun s hs => (hsp s hs).ar)
            · exact ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest d hd'
  have hih_ar : ∀ {rm : List Nat} {norm : List KExpr} {fop : List Nat} {motiveBase nFields baseDepth : Nat}
      {elim : Level} {idx : Nat} {ri : List Nat} {ds : List KExpr},
      (∀ nd ∈ norm, Expr.arOk env nd = true) →
      ihDoms rm norm fop motiveBase nFields baseDepth elim idx ri = some ds →
      ∀ d ∈ ds, Expr.arOk env d = true := by
    intro rm norm fop motiveBase nFields baseDepth elim idx ri
    induction ri generalizing idx with
    | nil => intro _ _ h'; cases h'; intro _ hm; cases hm
    | cons fi rest ih =>
      intro ds hnorm h'
      simp only [ihDoms] at h'
      cases hd : norm[fi]? with
      | none => rw [hd] at h'; cases h'
      | some nd =>
        rw [hd] at h'; simp only [Option.map_eq_some_iff] at h'
        obtain ⟨ds', hrest, rfl⟩ := h'
        intro d hdm
        rcases List.mem_cons.mp hdm with rfl | hdm'
        · have hnd_ar : Expr.arOk env (nd.liftLooseBVars (nFields - fi + idx) 0) = true := by
            rw [arOk_liftLooseBVars]; exact hnorm nd (List.mem_of_getElem? hd)
          have hpeel : ∀ x : KExpr, Expr.arOk env x = true →
              (∀ a ∈ (peelAll x).1, Expr.arOk env a = true) ∧ Expr.arOk env (peelAll x).2 = true := by
            intro x; induction x with
            | forallE d0 b0 _ _ ihb =>
              intro hx; simp only [Expr.arOk, Bool.and_eq_true] at hx
              obtain ⟨h1, h2⟩ := ihb hx.2
              exact ⟨fun y hy => by
                simp only [peelAll, List.mem_cons] at hy
                rcases hy with rfl | hy'; exact hx.1; exact h1 y hy', h2⟩
            | _ => intro hx; exact ⟨fun _ hm => by simp [peelAll] at hm, hx⟩
          obtain ⟨h1, h2⟩ := hpeel _ hnd_ar
          apply arOk_wrapForalls _ h1
          simp only [Expr.arOk, Bool.and_eq_true]
          exact ⟨arOk_appSpine rfl (fun a ha => arOk_getAppArgs h2 a (List.mem_of_mem_drop ha)),
            hdown_ar _ (.bvar _) rfl⟩
        · exact ih hnorm hrest d hdm'
  have hmin_ar : ∀ {fop : List Nat} {es' : List FlatEntry} {prev pos : Nat} {ds : List KExpr},
      (∀ e ∈ es', e ∈ es) →
      allMinors V f es fop nP es.length nP (elimLevel off) es' prev pos = some ds →
      ∀ d ∈ ds, Expr.arOk env d = true := by
    intro fop es'
    induction es' with
    | nil => intro _ _ _ _ h'; cases h'; intro _ hm; cases hm
    | cons e rest ih =>
      intro prev pos ds hsub h'
      simp only [allMinors] at h'
      cases hi : V.ind e.addr with
      | none => rw [hi] at h'; cases h'
      | some opt =>
        rw [hi] at h'
        cases opt with
        | none => cases h'
        | some ind =>
          dsimp only at h'
          have hmdoms : ∀ {cs : List Nat} {p0 : Nat} {ms1 : List KExpr},
              (∀ c ∈ cs, c < ind.nctors) →
              minorDoms V f es fop e.aux e.params e.levels nP es.length nP pos ind.blk ind.idx (elimLevel off) p0 cs = some ms1 →
              ∀ d ∈ ms1, Expr.arOk env d = true := by
            intro cs; induction cs with
            | nil => intro _ _ _ h1; cases h1; intro _ hm; cases hm
            | cons c cs' ihc =>
              intro p0 ms1 hcs h1
              simp only [minorDoms] at h1
              cases hct : V.ctor ind.blk ind.idx c with
              | none => rw [hct] at h1; cases h1
              | some pair =>
                rw [hct] at h1; dsimp only at h1
                cases hma : minorAt V f es fop (V.key (V.ctorAddr ind.blk ind.idx c)) pair.1 pair.2
                    e.aux e.params e.levels nP es.length p0 nP pos (elimLevel off) with
                | none => rw [hma] at h1; cases h1
                | some m0 =>
                  rw [hma] at h1; simp only [Option.map_eq_some_iff] at h1
                  obtain ⟨ms', hrest', rfl⟩ := h1
                  intro d hdm
                  rcases List.mem_cons.mp hdm with rfl | hdm'
                  · unfold minorAt at hma; dsimp only at hma
                    obtain ⟨_, hsp, _⟩ := hInd e (hsub e (List.mem_cons_self ..)) ind hi
                    obtain ⟨hcty, hclvl⟩ := hCtor e (hsub e (List.mem_cons_self ..)) ind hi
                      c (hcs c (List.mem_cons_self ..)) pair.1 pair.2 hct
                    cases hp : peelCtorParams V f nP 0 e.aux e.params pair.2 0 (exprInstLevels e.levels pair.1) with
                    | none => rw [hp] at hma; cases hma
                    | some after =>
                      rw [hp] at hma; dsimp only at hma
                      have hpeel_c : ∀ (k cur : Nat) (e0 r0 : KExpr), ArRes env e0 →
                          peelCtorParams V f nP 0 e.aux e.params k cur e0 = some r0 → ArRes env r0 := by
                        intro k; induction k with
                        | zero => intro _ _ _ he h1; cases h1; exact he
                        | succ k ihk =>
                          intro cur e0 r0 he h1
                          unfold peelCtorParams at h1
                          cases hb : binderOf V f e0 with
                          | none => rw [hb] at h1; cases h1
                          | some opt =>
                            rw [hb] at h1
                            cases opt with
                            | none => cases h1
                            | some triple =>
                              rcases triple with ⟨d0, b0, m0⟩; dsimp only at h1
                              have hcol : collectDoms V f 1 e0 = some ([d0], b0) := by
                                simp [collectDoms, hb]
                              have hb0 : ArRes env b0 := (collectDoms_arRes hUnf he hcol).2
                              have hsub : ArRes env (ctorSubstParamFor cur nP 0 e.aux e.params) := by
                                unfold ctorSubstParamFor
                                cases e.aux with
                                | false => exact ⟨rfl, rfl⟩
                                | true =>
                                  cases hg : e.params[cur]? with
                                  | none => exact ⟨rfl, rfl⟩
                                  | some s =>
                                    have hs := hsp s (List.mem_of_getElem? hg)
                                    refine ⟨by rw [arOk_liftLooseBVars]; exact hs.ar, ?_⟩
                                    have hl : ∀ (c : Nat) (y : KExpr), (y.liftLooseBVars 0 c).constsResolve env = y.constsResolve env := by
                                      intro c y; induction y generalizing c with
                                      | bvar _ => simp only [Expr.liftLooseBVars]; split <;> rfl
                                      | fvar _ _ _ | sort _ | const _ _ | lit _ => rfl
                                      | app f' a' ihf iha => simp [Expr.liftLooseBVars, Expr.constsResolve, ihf c, iha c]
                                      | lam t' b' _ iht ihb | forallE t' b' _ iht ihb =>
                                        simp [Expr.liftLooseBVars, Expr.constsResolve, iht c, ihb (c + 1)]
                                      | letE t' v' b' _ iht ihv ihb =>
                                        simp [Expr.liftLooseBVars, Expr.constsResolve, iht c, ihv c, ihb (c + 1)]
                                      | proj _ _ e' ih => simp [Expr.liftLooseBVars, Expr.constsResolve, ih c]
                                    rw [hl]; exact hs.res
                              have hinst_res : (b0.instantiate1Lift (ctorSubstParamFor cur nP 0 e.aux e.params) 0).constsResolve env = true := by
                                have hl : ∀ (d c : Nat) (y : KExpr), (y.liftLooseBVars d c).constsResolve env = y.constsResolve env := by
                                  intro d c y; induction y generalizing c with
                                  | bvar _ => simp only [Expr.liftLooseBVars]; split <;> rfl
                                  | fvar _ _ _ | sort _ | const _ _ | lit _ => rfl
                                  | app f' a' ihf iha => simp [Expr.liftLooseBVars, Expr.constsResolve, ihf c, iha c]
                                  | lam t' b' _ iht ihb | forallE t' b' _ iht ihb =>
                                    simp [Expr.liftLooseBVars, Expr.constsResolve, iht c, ihb (c + 1)]
                                  | letE t' v' b' _ iht ihv ihb =>
                                    simp [Expr.liftLooseBVars, Expr.constsResolve, iht c, ihv c, ihb (c + 1)]
                                  | proj _ _ e' ih => simp [Expr.liftLooseBVars, Expr.constsResolve, ih c]
                                have go : ∀ (x : KExpr) (d : Nat), x.constsResolve env = true →
                                    (x.instantiate1Lift (ctorSubstParamFor cur nP 0 e.aux e.params) d).constsResolve env = true := by
                                  intro x; induction x with
                                  | bvar _ =>
                                    intro d _; simp only [Expr.instantiate1Lift]; split
                                    · rw [hl]; exact hsub.res
                                    · split <;> rfl
                                  | fvar _ _ _ | sort _ | const _ _ | lit _ => intro _ h'; exact h'
                                  | app f' a' ihf iha =>
                                    intro d h'; simp only [Expr.constsResolve, Bool.and_eq_true] at h'
                                    simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
                                    exact ⟨ihf d h'.1, iha d h'.2⟩
                                  | lam t' b' _ iht ihb | forallE t' b' _ iht ihb =>
                                    intro d h'; simp only [Expr.constsResolve, Bool.and_eq_true] at h'
                                    simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
                                    exact ⟨iht d h'.1, ihb (d + 1) h'.2⟩
                                  | letE t' v' b' _ iht ihv ihb =>
                                    intro d h'; simp only [Expr.constsResolve, Bool.and_eq_true] at h'
                                    simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
                                    exact ⟨⟨iht d h'.1.1, ihv d h'.1.2⟩, ihb (d + 1) h'.2⟩
                                  | proj _ _ e' ih =>
                                    intro d h'; simp only [Expr.constsResolve, Bool.and_eq_true] at h'
                                    simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
                                    exact ⟨h'.1, ih d h'.2⟩
                                exact go b0 0 hb0.res
                              exact ihk (cur + 1) _ r0 ⟨arOk_instantiate1Lift hsub.ar b0 0 hb0.ar, hinst_res⟩ h1
                      have hafter := hpeel_c pair.2 0 _ after (hinst_arRes e.levels hcty) hp
                      cases hfc : fieldsClassify V f es 0 0 after with
                      | none => rw [hfc] at hma; cases hma
                      | some fc =>
                        rcases fc with ⟨fdoms, ri, rm, ret, norm⟩
                        rw [hfc] at hma; dsimp only at hma
                        obtain ⟨hfd, hret, hnm⟩ := fieldsClassify_arRes hUnf hafter hfc
                        cases hih : ihDoms rm (liftIndices norm (es.length + p0)) fop nP fdoms.length
                            (nP + es.length + p0) (elimLevel off) 0 ri with
                        | none => rw [hih] at hma; cases hma
                        | some ihDs =>
                          rw [hih] at hma; simp only [Option.some.injEq] at hma; subst hma
                          apply arOk_wrapForalls _ (hlift_ar fdoms _ (fun x hx => (hfd x hx).ar))
                          apply arOk_wrapForalls _ (hih_ar (hlift_ar norm _ (fun x hx => (hnm x hx).ar)) hih)
                          simp only [Expr.arOk, Bool.and_eq_true]
                          refine ⟨arOk_appSpine rfl ?_, ?_⟩
                          · intro a ha
                            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
                            rw [arOk_liftLooseBVars]
                            exact arOk_getAppArgs (by rw [arOk_liftLooseBVars]; exact hret.ar) u (List.mem_of_mem_drop hu)
                          · apply hfield_ar
                            unfold ctorAppParams
                            cases e.aux with
                            | false => exact hdec_ar _ _ _ (hconst_ar _ _ hclvl)
                            | true =>
                              exact hspec_ar _ _ _ (hconst_ar _ _ hclvl) (fun s hs => (hsp s hs).ar)
                  · exact ihc (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) hrest' d hdm'
          cases hm : minorDoms V f es fop e.aux e.params e.levels nP es.length nP pos ind.blk ind.idx
              (elimLevel off) prev (List.range ind.nctors) with
          | none => rw [hm] at h'; cases h'
          | some ms1 =>
            rw [hm] at h'; simp only [Option.map_eq_some_iff] at h'
            obtain ⟨ms2, hrest, rfl⟩ := h'
            intro d hd
            rcases List.mem_append.mp hd with h1 | h2
            · exact hmdoms (fun c hc => List.mem_range.mp hc) hm d h1
            · exact ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest d h2
  unfold recTypeAt at h
  cases he0 : es[0]? with
  | none => rw [he0] at h; cases h
  | some e0 =>
    cases hek : es[k]? with
    | none => rw [he0, hek] at h; cases h
    | some ek =>
      rw [he0, hek] at h; dsimp only at h
      cases hi0 : V.ind e0.addr with
      | none => rw [hi0] at h; cases h
      | some o0 =>
        cases o0 with
        | none => rw [hi0] at h; cases h
        | some prim =>
          cases hik : V.ind ek.addr with
          | none => rw [hi0, hik] at h; cases h
          | some ok =>
            cases ok with
            | none => rw [hi0, hik] at h; cases h
            | some self =>
              rw [hi0, hik] at h; dsimp only at h
              obtain ⟨hprim_ty, _, _⟩ := hInd e0 (List.mem_of_getElem? he0) prim hi0
              obtain ⟨hself_ty, hself_sp, hself_lvl⟩ := hInd ek (List.mem_of_getElem? hek) self hik
              cases hcd : collectDoms V f nP
                  (exprInstLevels ((List.range prim.nl).map fun i => Level.param (off + i)) prim.ty) with
              | none => rw [hcd] at h; cases h
              | some pP =>
                rw [hcd] at h; dsimp only at h
                obtain ⟨hP_ds, _⟩ := collectDoms_arRes hUnf (hinst_arRes _ hprim_ty) hcd
                cases hmot : allMotives V f (elimLevel off) nP es 0 with
                | none => rw [hmot] at h; cases h
                | some motDoms =>
                  rw [hmot] at h
                  cases hfop : flatOwnParams V es with
                  | none => rw [hfop] at h; cases h
                  | some fop =>
                    rw [hfop] at h; dsimp only at h
                    cases hmin : allMinors V f es fop nP es.length nP (elimLevel off) es 0 0 with
                    | none => rw [hmin] at h; cases h
                    | some minDoms =>
                      rw [hmin] at h; dsimp only at h
                      cases hpm : peelMotiveParams nP ek.aux ek.params self.np 0
                          (exprInstLevels ek.levels self.ty) with
                      | none => rw [hpm] at h; cases h
                      | some selfAfter =>
                        rw [hpm] at h; dsimp only at h
                        have hself_after := arRes_peelMotiveParams (hinst_arRes ek.levels hself_ty) hself_sp hpm
                        cases hci : collectDoms V f self.ni selfAfter with
                        | none => rw [hci] at h; cases h
                        | some pI =>
                          rw [hci] at h; simp only [Option.some.injEq] at h; subst h
                          obtain ⟨hI_ds, _⟩ := collectDoms_arRes hUnf hself_after hci
                          apply arOk_wrapForalls _ (fun d hd => (hP_ds d hd).ar)
                          apply arOk_wrapForalls _ (hmot_ar (fun _ hx => hx) hmot)
                          apply arOk_wrapForalls _ (hmin_ar (fun _ hx => hx) hmin)
                          apply arOk_wrapForalls _ (hlift_ar pI.1 _ (fun d hd => (hI_ds d hd).ar))
                          simp only [Expr.arOk, Bool.and_eq_true]
                          refine ⟨hdown_ar _ _ ?_, ?_⟩
                          · cases ek.aux with
                            | false => exact hdec_ar _ _ _ (hconst_ar _ _ hself_lvl)
                            | true =>
                              exact hspec_ar _ _ _ (hconst_ar _ _ hself_lvl) (fun s hs => (hself_sp s hs).ar)
                          · simp only [Expr.arOk, Bool.and_eq_true, conclIndices]
                            exact ⟨arOk_appSpine rfl (fun a ha => by
                              obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; rfl), trivial⟩

/-! ## Section 2: `ctorTeleOk` and `piResult` head from `uNestCrest` + `CertPosTeleD` -/

private theorem fvarsBelow_instantiate1_gt {e v : KExpr} {bound idx : Nat}
    (he : e.fvarsBelow bound) (hv : v.fvarsBelow idx) (hle : bound ≤ idx) :
    ∀ c, (e.instantiate1 v c).fvarsBelow idx := by
  induction e with
  | bvar j =>
    intro c; simp only [Expr.instantiate1]; split
    · exact hv
    · split <;> trivial
  | fvar i _ => intro _; exact Nat.lt_of_lt_of_le he hle
  | sort _ | const _ _ | lit _ => intro _; trivial
  | app f a ihf iha => intro c; exact ⟨ihf he.1 c, iha he.2 c⟩
  | lam t b _ iht ihb | forallE t b _ iht ihb => intro c; exact ⟨iht he.1 c, ihb he.2 (c + 1)⟩
  | letE t w b _ iht ihw ihb => intro c; exact ⟨iht he.1 c, ihw he.2.1 c, ihb he.2.2 (c + 1)⟩
  | proj _ _ e ih => intro c; exact ih he c

private theorem fvarsBelow_getAppFn {e : KExpr} {bound : Nat} (h : e.fvarsBelow bound) :
    e.getAppFn.fvarsBelow bound := by
  induction e with
  | app f _ ihf _ => exact ihf h.1
  | _ => exact h

private def avoidsFvar (bad : Nat) : KExpr → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar i _ => i ≠ bad
  | .app f a => avoidsFvar bad f ∧ avoidsFvar bad a
  | .lam t b _ | .forallE t b _ => avoidsFvar bad t ∧ avoidsFvar bad b
  | .letE t v b _ => avoidsFvar bad t ∧ avoidsFvar bad v ∧ avoidsFvar bad b
  | .proj _ _ e => avoidsFvar bad e

private theorem avoidsFvar_of_fvarsBelow {bad : Nat} :
    ∀ {e : KExpr}, e.fvarsBelow bad → avoidsFvar bad e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar _ _, h => Nat.ne_of_lt h
  | .app f a, h => ⟨avoidsFvar_of_fvarsBelow (e := f) h.1, avoidsFvar_of_fvarsBelow (e := a) h.2⟩
  | .lam t b _, h | .forallE t b _, h =>
    ⟨avoidsFvar_of_fvarsBelow (e := t) h.1, avoidsFvar_of_fvarsBelow (e := b) h.2⟩
  | .letE t v b _, h =>
    ⟨avoidsFvar_of_fvarsBelow (e := t) h.1, avoidsFvar_of_fvarsBelow (e := v) h.2.1,
      avoidsFvar_of_fvarsBelow (e := b) h.2.2⟩
  | .proj _ _ e, h => avoidsFvar_of_fvarsBelow (e := e) h

private theorem avoidsFvar_instantiate1 {bad : Nat} {v : KExpr} (hv : avoidsFvar bad v) :
    ∀ (e : KExpr) (c : Nat), avoidsFvar bad e → avoidsFvar bad (e.instantiate1 v c)
  | .bvar _, _, _ => by simp only [Expr.instantiate1]; split; exact hv; split <;> trivial
  | .fvar _ _, _, h => h
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => trivial
  | .app f a, c, h => ⟨avoidsFvar_instantiate1 hv f c h.1, avoidsFvar_instantiate1 hv a c h.2⟩
  | .lam t b _, c, h | .forallE t b _, c, h =>
    ⟨avoidsFvar_instantiate1 hv t c h.1, avoidsFvar_instantiate1 hv b (c + 1) h.2⟩
  | .letE t w b _, c, h =>
    ⟨avoidsFvar_instantiate1 hv t c h.1, avoidsFvar_instantiate1 hv w c h.2.1,
      avoidsFvar_instantiate1 hv b (c + 1) h.2.2⟩
  | .proj _ _ e, c, h => avoidsFvar_instantiate1 hv e c h

private theorem avoidsFvar_getAppFn {bad : Nat} :
    ∀ {e : KExpr}, avoidsFvar bad e → avoidsFvar bad e.getAppFn
  | .app f _, h => avoidsFvar_getAppFn (e := f) h.1
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .lam _ _ _, h
  | .forallE _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => h

private theorem not_certPosTeleD_of_avoidsFvar {J : JudgementsW .anon}
    {WsGoal : KExpr → KExpr → Prop} {env : Env .anon} {rootTargets targets : List KExpr}
    {ctx : Ix.Kernel.Model.Uniform.PosCtx .anon} {dep mHole : Nat} :
    ∀ {nF j : Nat} {cur : KExpr} {ords : List Bool} {nfs resArgs : List KExpr},
      CertPosTeleD J WsGoal env rootTargets ctx targets dep nF j cur ords nfs mHole resArgs →
      ctx.nP + mHole < dep →
      avoidsFvar (ctx.nP + mHole) cur → False
  | 0, _, _, _, _, _, htele, _, hav => by
    cases htele with
    | nil _ _ _ =>
      have hfn := avoidsFvar_getAppFn hav
      rw [Ix.Kernel.Expr.getAppFn_mkAppN] at hfn
      exact hfn rfl
  | _ + 1, _, _, _, _, _, @CertPosTeleD.cons _ _ _ _ _ _ _ _ _ _ _ dom body _ _ _ _ _ _ _ _ _ _ hrest, hlt, hav =>
    not_certPosTeleD_of_avoidsFvar hrest hlt
      (avoidsFvar_instantiate1 (v := .fvar (dep + _) dom) (show dep + _ ≠ ctx.nP + mHole by omega) body 0 hav.2)

private def instFvs (vs : List KExpr) (c : Nat) (e : KExpr) : KExpr :=
  vs.foldl (fun acc v => acc.instantiate1 v c) e

private theorem instFvs_snoc (vs : List KExpr) (v : KExpr) (c : Nat) (e : KExpr) :
    instFvs (vs ++ [v]) c e = (instFvs vs c e).instantiate1 v c := by
  simp [instFvs]

private theorem instFvs_forallE (vs : List KExpr) (c : Nat) (d b : KExpr) (m : BinderMeta) :
    instFvs vs c (.forallE d b m) = .forallE (instFvs vs c d) (instFvs vs (c + 1) b) m := by
  induction vs generalizing d b with
  | nil => rfl
  | cons v rest ih => simp only [instFvs, List.foldl_cons, Expr.instantiate1]; exact ih _ _

private theorem instFvs_app (vs : List KExpr) (c : Nat) (f a : KExpr) :
    instFvs vs c (.app f a) = .app (instFvs vs c f) (instFvs vs c a) := by
  induction vs generalizing f a with
  | nil => rfl
  | cons v rest ih => simp only [instFvs, List.foldl_cons, Expr.instantiate1]; exact ih _ _

private theorem instFvs_fvar (vs : List KExpr) (c i : Nat) (ty : KExpr) :
    instFvs vs c (.fvar i ty) = .fvar i ty := by
  induction vs with
  | nil => rfl
  | cons v rest ih => simp only [instFvs, List.foldl_cons, Expr.instantiate1]; exact ih

private theorem instFvs_const (vs : List KExpr) (c : Nat) (k : KKey) (us : List Level) :
    instFvs vs c (.const k us) = .const k us := by
  induction vs with
  | nil => rfl
  | cons v rest ih => simp only [instFvs, List.foldl_cons, Expr.instantiate1]; exact ih

private theorem instFvs_sort (vs : List KExpr) (c : Nat) (u : Level) :
    instFvs vs c (.sort u) = .sort u := by
  induction vs with
  | nil => rfl
  | cons v rest ih => simp only [instFvs, List.foldl_cons, Expr.instantiate1]; exact ih

private theorem instFvs_lit (vs : List KExpr) (c : Nat) (l : Ix.Kernel.Literal) :
    instFvs vs c (.lit l) = .lit l := by
  induction vs with
  | nil => rfl
  | cons v rest ih => simp only [instFvs, List.foldl_cons, Expr.instantiate1]; exact ih

private theorem instFvs_lam (vs : List KExpr) (c : Nat) (t b : KExpr) (m : BinderMeta) :
    instFvs vs c (.lam t b m) = .lam (instFvs vs c t) (instFvs vs (c + 1) b) m := by
  induction vs generalizing t b with
  | nil => rfl
  | cons v rest ih => simp only [instFvs, List.foldl_cons, Expr.instantiate1]; exact ih _ _

private theorem instFvs_letE (vs : List KExpr) (c : Nat) (t v b : KExpr) (l : Ix.Kernel.LetMeta) :
    instFvs vs c (.letE t v b l) =
      .letE (instFvs vs c t) (instFvs vs c v) (instFvs vs (c + 1) b) l := by
  induction vs generalizing t v b with
  | nil => rfl
  | cons w rest ih => simp only [instFvs, List.foldl_cons, Expr.instantiate1]; exact ih _ _ _

private theorem instFvs_proj (vs : List KExpr) (c : Nat) (s : KKey) (i : Nat) (e : KExpr) :
    instFvs vs c (.proj s i e) = .proj s i (instFvs vs c e) := by
  induction vs generalizing e with
  | nil => rfl
  | cons v rest ih => simp only [instFvs, List.foldl_cons, Expr.instantiate1]; exact ih _

private theorem instantiate1_of_lbb_zero {v : KExpr} :
    ∀ (e : KExpr) (c : Nat), e.looseBVarsBounded c = true → e.instantiate1 v c = e
  | .bvar j, c, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    have h1 : j ≠ c := by omega
    have h2 : ¬ c < j := by omega
    simp [Expr.instantiate1, h1, h2]
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, c, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, instantiate1_of_lbb_zero f c h.1, instantiate1_of_lbb_zero a c h.2]
  | .lam t b _, c, h | .forallE t b _, c, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, instantiate1_of_lbb_zero t c h.1, instantiate1_of_lbb_zero b (c + 1) h.2]
  | .letE t w b _, c, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, instantiate1_of_lbb_zero t c h.1.1,
      instantiate1_of_lbb_zero w c h.1.2, instantiate1_of_lbb_zero b (c + 1) h.2]
  | .proj _ _ e, c, h => by simp [Expr.instantiate1, instantiate1_of_lbb_zero e c h]

private theorem instFvs_of_lbb_zero (vs : List KExpr) (c : Nat) {e : KExpr}
    (h : e.looseBVarsBounded c = true) : instFvs vs c e = e := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [instFvs, List.foldl_cons, instantiate1_of_lbb_zero e c h]
    exact ih

private theorem instFvs_bvar_cases {vs : List KExpr} (hvs : ∀ v ∈ vs, ∃ i ty, v = .fvar i ty) :
    ∀ (c j : Nat), (∃ j', instFvs vs c (.bvar j) = .bvar j') ∨
      ∃ v ∈ vs, instFvs vs c (.bvar j) = v := by
  induction vs with
  | nil => intro _ j; exact Or.inl ⟨j, rfl⟩
  | cons v rest ih =>
    intro c j
    simp only [instFvs, List.foldl_cons, Expr.instantiate1]
    split
    · obtain ⟨iv, tyv, rfl⟩ := hvs v (List.mem_cons_self ..)
      refine Or.inr ⟨.fvar iv tyv, List.mem_cons_self .., ?_⟩
      exact instFvs_of_lbb_zero rest c rfl
    · split
      · rcases ih (fun u hu => hvs u (List.mem_cons_of_mem _ hu)) c (j - 1) with ⟨j', hj'⟩ | ⟨u, hu, heq⟩
        · exact Or.inl ⟨j', hj'⟩
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, heq⟩
      · rcases ih (fun u hu => hvs u (List.mem_cons_of_mem _ hu)) c j with ⟨j', hj'⟩ | ⟨u, hu, heq⟩
        · exact Or.inl ⟨j', hj'⟩
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, heq⟩

private theorem uPhApp_getAppFn {b : Nat} :
    ∀ {n : Nat} {e : KExpr} {c : KKey} {us : List Level},
      uPhApp? b e n = some (c, us) → e.getAppFn = .const c us
  | 0, .const _ _, _, _, h => by cases h; rfl
  | n + 1, .app f (.fvar _ _), _, _, h => by
    simp only [uPhApp?] at h
    split at h
    · exact uPhApp_getAppFn (e := f) h
    · cases h
  | 0, .bvar _, _, _, h | 0, .fvar _ _, _, _, h | 0, .sort _, _, _, h | 0, .app _ _, _, _, h
  | 0, .lam _ _ _, _, _, h | 0, .forallE _ _ _, _, _, h | 0, .letE _ _ _ _, _, _, h
  | 0, .lit _, _, _, h | 0, .proj _ _ _, _, _, h
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h | _ + 1, .forallE _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h
  | _ + 1, .app _ (.bvar _), _, _, h | _ + 1, .app _ (.sort _), _, _, h
  | _ + 1, .app _ (.const _ _), _, _, h | _ + 1, .app _ (.app _ _), _, _, h
  | _ + 1, .app _ (.lam _ _ _), _, _, h | _ + 1, .app _ (.forallE _ _ _), _, _, h
  | _ + 1, .app _ (.letE _ _ _ _), _, _, h | _ + 1, .app _ (.lit _), _, _, h
  | _ + 1, .app _ (.proj _ _ _), _, _, h => by simp [uPhApp?] at h

private theorem uPhApp_getAppArgs {b : Nat} :
    ∀ {n : Nat} {e : KExpr} {c : KKey} {us : List Level},
      uPhApp? b e n = some (c, us) →
      e.getAppArgs.length = n ∧ ∀ p < n, ∃ ty, e.getAppArgs[p]? = some (.fvar (b + p) ty)
  | 0, .const _ _, _, _, h => by
    cases h; exact ⟨rfl, fun _ hp => nomatch hp⟩
  | n + 1, .app f (.fvar j ty'), _, _, h => by
    simp only [uPhApp?] at h
    split at h
    · rename_i hj
      obtain ⟨hlen, hargs⟩ := uPhApp_getAppArgs (e := f) h
      refine ⟨by simp [Expr.getAppArgs, hlen], fun p hp => ?_⟩
      simp only [Expr.getAppArgs]
      by_cases hp' : p < n
      · rw [List.getElem?_append_left (by omega)]
        exact hargs p hp'
      · have hpn : p = n := by omega
        subst p
        rw [List.getElem?_append_right (by omega), show n - f.getAppArgs.length = 0 by omega]
        exact ⟨ty', by simp [hj]⟩
    · cases h
  | 0, .bvar _, _, _, h | 0, .fvar _ _, _, _, h | 0, .sort _, _, _, h | 0, .app _ _, _, _, h
  | 0, .lam _ _ _, _, _, h | 0, .forallE _ _ _, _, _, h | 0, .letE _ _ _ _, _, _, h
  | 0, .lit _, _, _, h | 0, .proj _ _ _, _, _, h
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h | _ + 1, .forallE _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h
  | _ + 1, .app _ (.bvar _), _, _, h | _ + 1, .app _ (.sort _), _, _, h
  | _ + 1, .app _ (.const _ _), _, _, h | _ + 1, .app _ (.app _ _), _, _, h
  | _ + 1, .app _ (.lam _ _ _), _, _, h | _ + 1, .app _ (.forallE _ _ _), _, _, h
  | _ + 1, .app _ (.letE _ _ _ _), _, _, h | _ + 1, .app _ (.lit _), _, _, h
  | _ + 1, .app _ (.proj _ _ _), _, _, h => by simp [uPhApp?] at h

private theorem uReplaceApps_fvar_head_inv {names : List KKey} {us : List Level} {n mLoc : Nat} :
    ∀ {e : KExpr}, e.fvarsBelow n →
      ∀ {ty : KExpr}, (uReplaceApps (uNestCanonSub names us n) 0 n e).getAppFn = .fvar (n + mLoc) ty →
      mLoc < names.length →
      e.getAppFn = .const (names.getD mLoc default) us ∧
        n ≤ e.getAppArgs.length ∧
        ∀ p < n, ∃ ty', e.getAppArgs[p]? = some (.fvar p ty') := by
  intro e he
  induction e with
  | bvar _ | sort _ | lit _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ =>
    intro _ hfn _; simp [uReplaceApps, Expr.getAppFn] at hfn
  | fvar i _ =>
    intro _ hfn _
    simp only [uReplaceApps, Expr.getAppFn, Expr.fvar.injEq] at hfn
    have : i < n := he
    omega
  | const c vs =>
    intro ty hfn hm
    simp only [uReplaceApps, uAppHole?] at hfn
    cases hph : uPhApp? 0 (.const c vs) n with
    | none => simp [hph, Expr.getAppFn] at hfn
    | some p =>
      rw [hph] at hfn; simp only [Option.bind_some] at hfn
      unfold uNestCanonSub at hfn
      split at hfn
      · rename_i hvs
        cases hfi : names.findIdx? (· == p.1) with
        | none => simp [hfi, Expr.getAppFn] at hfn
        | some m =>
          simp only [hfi, Option.map_some, Option.getD_some, Expr.getAppFn, Expr.fvar.injEq] at hfn
          have hm_eq : m = mLoc := by omega
          subst hm_eq
          have hget := List.findIdx?_eq_some_iff_getElem.mp hfi
          have hfn_p := uPhApp_getAppFn hph
          obtain ⟨hlen_p, hargs_p⟩ := uPhApp_getAppArgs hph
          simp only [Expr.getAppFn, Expr.const.injEq] at hfn_p
          have hc_eq : names[m]'hget.1 = c := (beq_iff_eq.mp hget.2.1).trans hfn_p.1.symm
          have hvs_eq : vs = us := hfn_p.2.trans (beq_iff_eq.mp hvs)
          refine ⟨?_, by omega, fun q hq => by simpa using hargs_p q hq⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some, hc_eq, hvs_eq]; rfl
      · simp [Expr.getAppFn] at hfn
  | app f a ihf _ =>
    intro ty hfn hm
    simp only [uReplaceApps, uAppHole?] at hfn
    cases hph : uPhApp? 0 (.app f a) n with
    | none =>
      simp only [hph, Option.bind_none, Option.getD_none, Expr.getAppFn] at hfn
      obtain ⟨hfn', hlen', hargs'⟩ := ihf he.1 hfn hm
      refine ⟨hfn', by simp [Expr.getAppArgs]; omega, fun q hq => ?_⟩
      simp only [Expr.getAppArgs]
      rw [List.getElem?_append_left (by omega)]
      exact hargs' q hq
    | some p =>
      rw [hph] at hfn; simp only [Option.bind_some] at hfn
      cases hsub : uNestCanonSub names us n p.1 p.2 with
      | none =>
        simp only [hsub, Option.getD_none, Expr.getAppFn] at hfn
        obtain ⟨hfn', hlen', hargs'⟩ := ihf he.1 hfn hm
        refine ⟨hfn', by simp [Expr.getAppArgs]; omega, fun q hq => ?_⟩
        simp only [Expr.getAppArgs]
        rw [List.getElem?_append_left (by omega)]
        exact hargs' q hq
      | some r =>
        simp only [hsub, Option.getD_some] at hfn
        unfold uNestCanonSub at hsub
        split at hsub
        · rename_i hvs
          cases hfi : names.findIdx? (· == p.1) with
          | none => rw [hfi] at hsub; cases hsub
          | some m =>
            rw [hfi] at hsub; simp only [Option.map_some, Option.some.injEq] at hsub
            subst r
            simp only [Expr.getAppFn, Expr.fvar.injEq] at hfn
            have hm_eq : m = mLoc := by omega
            subst hm_eq
            have hget := List.findIdx?_eq_some_iff_getElem.mp hfi
            have hfn_p := uPhApp_getAppFn hph
            obtain ⟨hlen_p, hargs_p⟩ := uPhApp_getAppArgs hph
            have hc_eq : names[m]'hget.1 = p.1 := beq_iff_eq.mp hget.2.1
            have hvs_eq : p.2 = us := beq_iff_eq.mp hvs
            refine ⟨?_, by omega, fun q hq => by simpa using hargs_p q hq⟩
            rw [hfn_p, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some, hc_eq, hvs_eq]
        · cases hsub

private theorem instFvs_uReplace_head_inv {names : List KKey} {us : List Level}
    {ds holes vs : List KExpr} {base dep mLoc : Nat}
    (hlen_h : holes.length = names.length)
    (hds : ∀ d ∈ ds, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow base)
    (hholes : ∀ m < holes.length, ∃ hty, holes[m]? = some (.fvar (base + m) hty))
    (hvs : ∀ v ∈ vs, ∃ i ty, v = .fvar i ty ∧ dep ≤ i)
    (hm_lt : mLoc < names.length) (hdep : base + mLoc < dep) :
    ∀ {e₀ : KExpr}, e₀.fvarsBelow ds.length →
      ∀ {hty : KExpr},
        (instFvs vs 0 (uReplaceFVars (uNestKeyMap ds holes)
          (uReplaceApps (uNestCanonSub names us ds.length) 0 ds.length e₀))).getAppFn =
          .fvar (base + mLoc) hty →
        e₀.getAppFn = .const (names.getD mLoc default) us ∧
          ds.length ≤ e₀.getAppArgs.length ∧
          ∀ p < ds.length, ∃ ty', e₀.getAppArgs[p]? = some (.fvar p ty') := by
  set n := ds.length
  have hrf_fvar : ∀ (e₁ : KExpr) (hty : KExpr),
      e₁.fvarsBelow (n + names.length) →
      (instFvs vs 0 (uReplaceFVars (uNestKeyMap ds holes) e₁)).getAppFn = .fvar (base + mLoc) hty →
      ∃ ty', e₁.getAppFn = .fvar (n + mLoc) ty' := by
    intro e₁
    induction e₁ with
    | bvar j =>
      intro hty _ hfn
      simp only [uReplaceFVars] at hfn
      rcases instFvs_bvar_cases (fun v hv => let ⟨i, ty, h1, _⟩ := hvs v hv; ⟨i, ty, h1⟩) 0 j with
        ⟨j', hj'⟩ | ⟨v, hv, heq⟩
      · rw [hj'] at hfn; simp [Expr.getAppFn] at hfn
      · rw [heq] at hfn
        obtain ⟨i, ty, rfl, hi⟩ := hvs v hv
        simp only [Expr.getAppFn, Expr.fvar.injEq] at hfn
        omega
    | fvar i ty =>
      intro hty hfb hfn
      simp only [uReplaceFVars, uNestKeyMap] at hfn
      by_cases hi : i < ds.length
      · simp only [hi, ↓reduceIte] at hfn
        rw [List.getElem?_eq_getElem hi, Option.getD_some] at hfn
        obtain ⟨hlb, hbd⟩ := hds (ds[i]'hi) (List.getElem_mem hi)
        rw [instFvs_of_lbb_zero vs 0 hlb] at hfn
        have hfb_fn := fvarsBelow_getAppFn hbd
        rw [hfn] at hfb_fn
        have hlt_b : base + mLoc < base := hfb_fn
        omega
      · simp only [hi, ↓reduceIte] at hfn
        have hm' : i - ds.length < holes.length := by rw [hlen_h]; have : i < n + names.length := hfb; omega
        obtain ⟨ht', hh'⟩ := hholes (i - ds.length) hm'
        rw [hh', Option.getD_some, instFvs_fvar] at hfn
        simp only [Expr.getAppFn, Expr.fvar.injEq] at hfn
        have hfn1 := hfn.1
        have hi_eq : i = n + mLoc := by have : n = ds.length := rfl; omega
        subst hi_eq
        exact ⟨ty, rfl⟩
    | app f a ihf _ =>
      intro hty hfb hfn
      simp only [uReplaceFVars, instFvs_app, Expr.getAppFn] at hfn ⊢
      exact ihf hty hfb.1 hfn
    | sort _ => intro _ _ hfn; simp [uReplaceFVars, instFvs_sort, Expr.getAppFn] at hfn
    | const _ _ => intro _ _ hfn; simp [uReplaceFVars, instFvs_const, Expr.getAppFn] at hfn
    | lit _ => intro _ _ hfn; simp [uReplaceFVars, instFvs_lit, Expr.getAppFn] at hfn
    | lam _ _ _ => intro _ _ hfn; simp [uReplaceFVars, instFvs_lam, Expr.getAppFn] at hfn
    | forallE _ _ _ => intro _ _ hfn; simp [uReplaceFVars, instFvs_forallE, Expr.getAppFn] at hfn
    | letE _ _ _ _ => intro _ _ hfn; simp [uReplaceFVars, instFvs_letE, Expr.getAppFn] at hfn
    | proj _ _ _ => intro _ _ hfn; simp [uReplaceFVars, instFvs_proj, Expr.getAppFn] at hfn
  have hra_fb : ∀ e₀ : KExpr, e₀.fvarsBelow n →
      (uReplaceApps (uNestCanonSub names us n) 0 n e₀).fvarsBelow (n + names.length) := by
    intro e₀
    induction e₀ with
    | bvar _ | sort _ | lit _ => intro _; trivial
    | fvar i _ => intro h; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
    | const c vs' =>
      intro _
      simp only [uReplaceApps, uAppHole?]
      cases hph : uPhApp? 0 (.const c vs') n with
      | none => trivial
      | some p =>
        simp only [Option.bind_some]; unfold uNestCanonSub; split
        · cases hfi : names.findIdx? (· == p.1) with
          | none => trivial
          | some m =>
            have hlt := (List.findIdx?_eq_some_iff_getElem.mp hfi).1
            simp only [Option.map_some, Option.getD_some, Expr.fvarsBelow]; omega
        · trivial
    | app f a ihf iha =>
      intro h
      simp only [uReplaceApps, uAppHole?]
      cases hph : uPhApp? 0 (.app f a) n with
      | none => exact ⟨ihf h.1, iha h.2⟩
      | some p =>
        simp only [Option.bind_some]; unfold uNestCanonSub; split
        · cases hfi : names.findIdx? (· == p.1) with
          | none => exact ⟨ihf h.1, iha h.2⟩
          | some m =>
            have hlt := (List.findIdx?_eq_some_iff_getElem.mp hfi).1
            simp only [Option.map_some, Option.getD_some, Expr.fvarsBelow]; omega
        · exact ⟨ihf h.1, iha h.2⟩
    | lam _ _ _ iht ihb | forallE _ _ _ iht ihb => intro h; exact ⟨iht h.1, ihb h.2⟩
    | letE _ _ _ _ iht ihv ihb => intro h; exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
    | proj _ _ _ ih => intro h; exact ih h
  intro e₀ hfb hty hfn
  obtain ⟨ty', hfn₁⟩ := hrf_fvar _ hty (hra_fb e₀ hfb) hfn
  exact uReplaceApps_fvar_head_inv hfb hfn₁ hm_lt

private theorem lbb_mono : ∀ {e : KExpr} {k m : Nat},
    e.looseBVarsBounded k = true → k ≤ m → e.looseBVarsBounded m = true
  | .bvar j, _, _, h, hkm => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h ⊢; omega
  | .fvar _ _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f a, _, _, h, hkm => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨lbb_mono h.1 hkm, lbb_mono h.2 hkm⟩
  | .lam t b _, _, _, h, hkm | .forallE t b _, _, _, h, hkm => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨lbb_mono h.1 hkm, lbb_mono h.2 (Nat.add_le_add_right hkm 1)⟩
  | .letE t v b _, _, _, h, hkm => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨⟨lbb_mono h.1.1 hkm, lbb_mono h.1.2 hkm⟩, lbb_mono h.2 (Nat.add_le_add_right hkm 1)⟩
  | .proj _ _ e, _, _, h, hkm => lbb_mono (e := e) h hkm

private theorem instantiate1_comm_closed {v w : KExpr}
    (hv : v.looseBVarsBounded 0 = true) (hw : w.looseBVarsBounded 0 = true) :
    ∀ (e : KExpr) (c : Nat),
      (e.instantiate1 v (c + 1)).instantiate1 w c = (e.instantiate1 w c).instantiate1 v c
  | .bvar j, c => by
    by_cases h1 : j = c + 1
    · subst h1
      have hne : c + 1 ≠ c := by omega
      have hlt : c < c + 1 := by omega
      simp only [Expr.instantiate1, ↓reduceIte, hne, hlt, Nat.add_sub_cancel]
      exact instantiate1_of_lbb_zero v c (lbb_mono hv (Nat.zero_le c))
    · by_cases h2 : c + 1 < j
      · have hne1 : j ≠ c := by omega
        have hlt1 : c < j := by omega
        have hne2 : j - 1 ≠ c := by omega
        have hlt2 : c < j - 1 := by omega
        simp only [Expr.instantiate1, h1, h2, hne1, hlt1, hne2, hlt2, ↓reduceIte]
      · by_cases h3 : j = c
        · subst h3
          simp only [Expr.instantiate1, h1, h2, ↓reduceIte]
          exact (instantiate1_of_lbb_zero w j (lbb_mono hw (Nat.zero_le j))).symm
        · have hlt3 : ¬ c < j := by omega
          simp only [Expr.instantiate1, h1, h2, h3, hlt3, ↓reduceIte]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp only [Expr.instantiate1, instantiate1_comm_closed hv hw f c,
      instantiate1_comm_closed hv hw a c]
  | .lam t b _, c | .forallE t b _, c => by
    simp only [Expr.instantiate1, instantiate1_comm_closed hv hw t c,
      instantiate1_comm_closed hv hw b (c + 1)]
  | .letE t u b _, c => by
    simp only [Expr.instantiate1, instantiate1_comm_closed hv hw t c,
      instantiate1_comm_closed hv hw u c, instantiate1_comm_closed hv hw b (c + 1)]
  | .proj _ _ e, c => by
    simp only [Expr.instantiate1, instantiate1_comm_closed hv hw e c]

private theorem instFvs_cons_shift {vs : List KExpr} {w : KExpr}
    (hvs : ∀ v ∈ vs, v.looseBVarsBounded 0 = true) (hw : w.looseBVarsBounded 0 = true) :
    ∀ (c : Nat) (e : KExpr),
      (instFvs vs (c + 1) e).instantiate1 w c = instFvs (w :: vs) c e := by
  induction vs with
  | nil => intro c e; rfl
  | cons v rest ih =>
    intro c e
    have hv := hvs v (List.mem_cons_self ..)
    have hrest : ∀ u ∈ rest, u.looseBVarsBounded 0 = true :=
      fun u hu => hvs u (List.mem_cons_of_mem _ hu)
    simp only [instFvs, List.foldl_cons] at ih ⊢
    rw [ih hrest c (e.instantiate1 v (c + 1)), instantiate1_comm_closed hv hw e c]

private theorem certPosTeleD_stripPis_mid {J : JudgementsW .anon}
    {WsGoal : KExpr → KExpr → Prop} {env : Env .anon} {rootTargets targets : List KExpr}
    {ctx : Ix.Kernel.Model.Uniform.PosCtx .anon} {names : List KKey} {us : List Level}
    {ds holes : List KExpr} {base dep mHole mLoc : Nat}
    (hlen_h : holes.length = names.length)
    (hds : ∀ d ∈ ds, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow base)
    (hholes : ∀ m < holes.length, ∃ hty, holes[m]? = some (.fvar (base + m) hty))
    (hm_lt : mLoc < names.length) (hidx : ctx.nP + mHole = base + mLoc) (hdep : base + mLoc < dep) :
    ∀ {nF j : Nat} {e₀ : KExpr} {vs : List KExpr} {ords : List Bool} {nfs resArgs : List KExpr},
      e₀.fvarsBelow ds.length →
      (∀ v ∈ vs, ∃ i ty, v = .fvar i ty ∧ dep ≤ i) →
      CertPosTeleD J WsGoal env rootTargets ctx targets dep nF j
        (instFvs vs 0 (uReplaceFVars (uNestKeyMap ds holes)
          (uReplaceApps (uNestCanonSub names us ds.length) 0 ds.length e₀)))
        ords nfs mHole resArgs →
      ∃ bs body, e₀.stripPis nF = some (bs, body) ∧
        body.getAppFn = .const (names.getD mLoc default) us ∧
        ds.length ≤ body.getAppArgs.length ∧
        ∀ p < ds.length, ∃ ty', body.getAppArgs[p]? = some (.fvar p ty') := by
  intro nF
  induction nF with
  | zero =>
    intro j e₀ vs ords nfs resArgs hfb hvs htele
    generalize hcur_eq : instFvs vs 0 (uReplaceFVars (uNestKeyMap ds holes)
      (uReplaceApps (uNestCanonSub names us ds.length) 0 ds.length e₀)) = cur at htele
    match htele with
    | @CertPosTeleD.nil _ _ _ _ _ _ _ _ _ _ hty _ _ _ _ =>
      have hfn : (instFvs vs 0 (uReplaceFVars (uNestKeyMap ds holes)
          (uReplaceApps (uNestCanonSub names us ds.length) 0 ds.length e₀))).getAppFn =
          .fvar (base + mLoc) hty := by
        rw [hcur_eq, Ix.Kernel.Expr.getAppFn_mkAppN, hidx]; rfl
      obtain ⟨h1, h2, h3⟩ := instFvs_uReplace_head_inv hlen_h hds hholes hvs hm_lt hdep hfb hfn
      exact ⟨[], e₀, rfl, h1, h2, h3⟩
  | succ nF' ih =>
    intro j e₀ vs ords nfs resArgs hfb hvs htele
    generalize hcur_eq : instFvs vs 0 (uReplaceFVars (uNestKeyMap ds holes)
      (uReplaceApps (uNestCanonSub names us ds.length) 0 ds.length e₀)) = cur at htele
    match htele with
    | @CertPosTeleD.cons _ _ _ _ _ _ _ _ _ _ _ dom body _ mb _ _ _ _ _ _ _ _ hrest =>
      cases e₀ with
      | forallE d₀ b₀ m₀ =>
        simp only [uReplaceApps, uReplaceFVars, instFvs_forallE, Expr.forallE.injEq] at hcur_eq
        obtain ⟨rfl, rfl, rfl⟩ := hcur_eq
        let d' := instFvs vs 0 (uReplaceFVars (uNestKeyMap ds holes)
          (uReplaceApps (uNestCanonSub names us ds.length) 0 ds.length d₀))
        have hvs_lbb : ∀ v ∈ vs, v.looseBVarsBounded 0 = true := fun v hv => by
          obtain ⟨_, _, rfl, _⟩ := hvs v hv; rfl
        have hsh := instFvs_cons_shift hvs_lbb
          (show (Expr.fvar (dep + j) d').looseBVarsBounded 0 = true from rfl) 0
          (uReplaceFVars (uNestKeyMap ds holes)
            (uReplaceApps (uNestCanonSub names us ds.length) 0 ds.length b₀))
        rw [hsh] at hrest
        have hvs' : ∀ v ∈ (.fvar (dep + j) d' :: vs), ∃ i ty, v = .fvar i ty ∧ dep ≤ i := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact ⟨dep + j, _, rfl, Nat.le_add_right _ _⟩
          · exact hvs v hv'
        obtain ⟨bs', body', hst', hfn', hlen', hargs'⟩ := ih hfb.2 hvs' hrest
        exact ⟨(d₀, m₀) :: bs', body', by simp [Expr.stripPis, hst'], hfn', hlen', hargs'⟩
      | fvar i _ =>
        simp only [uReplaceApps, uReplaceFVars, uNestKeyMap] at hcur_eq
        have hi : i < ds.length := hfb
        simp only [hi, ↓reduceIte, List.getElem?_eq_getElem hi, Option.getD_some] at hcur_eq
        obtain ⟨hlb, hbd⟩ := hds (ds[i]'hi) (List.getElem_mem hi)
        rw [instFvs_of_lbb_zero vs 0 hlb] at hcur_eq
        have hav : avoidsFvar (ctx.nP + mHole) (.forallE dom body mb) := by
          rw [← hcur_eq, hidx]
          exact avoidsFvar_of_fvarsBelow (Expr.fvarsBelow_mono (Nat.le_add_right base mLoc) hbd)
        exact False.elim (not_certPosTeleD_of_avoidsFvar hrest (by omega)
          (avoidsFvar_instantiate1 (v := .fvar (dep + j) dom) (show dep + j ≠ ctx.nP + mHole by omega) body 0 hav.2))
      | bvar j' =>
        simp only [uReplaceApps, uReplaceFVars] at hcur_eq
        rcases instFvs_bvar_cases (fun v hv => let ⟨i, ty, h1, _⟩ := hvs v hv; ⟨i, ty, h1⟩) 0 j' with
          ⟨k', hk'⟩ | ⟨v, hv, heq⟩
        · rw [hk'] at hcur_eq; cases hcur_eq
        · rw [heq] at hcur_eq; obtain ⟨_, _, rfl, _⟩ := hvs v hv; cases hcur_eq
      | sort _ => simp [uReplaceApps, uReplaceFVars, instFvs_sort] at hcur_eq
      | lit _ => simp [uReplaceApps, uReplaceFVars, instFvs_lit] at hcur_eq
      | lam _ _ _ => simp [uReplaceApps, uReplaceFVars, instFvs_lam] at hcur_eq
      | letE _ _ _ _ => simp [uReplaceApps, uReplaceFVars, instFvs_letE] at hcur_eq
      | proj _ _ _ => simp [uReplaceApps, uReplaceFVars, instFvs_proj] at hcur_eq
      | const c vs' =>
        simp only [uReplaceApps, uAppHole?] at hcur_eq
        cases hph : uPhApp? 0 (.const c vs') ds.length with
        | none => simp [hph, uReplaceFVars, instFvs_const] at hcur_eq
        | some p =>
          rw [hph] at hcur_eq; simp only [Option.bind_some] at hcur_eq
          unfold uNestCanonSub at hcur_eq
          split at hcur_eq
          · cases hfi : names.findIdx? (· == p.1) with
            | none => simp [hfi, uReplaceFVars, instFvs_const] at hcur_eq
            | some m =>
              have hlt := (List.findIdx?_eq_some_iff_getElem.mp hfi).1
              obtain ⟨ht', hh'⟩ := hholes m (hlen_h.symm ▸ hlt)
              simp [hfi, uReplaceFVars, uNestKeyMap, hh', instFvs_fvar] at hcur_eq
          · simp [uReplaceFVars, instFvs_const] at hcur_eq
      | app f a =>
        simp only [uReplaceApps, uAppHole?] at hcur_eq
        cases hph : uPhApp? 0 (.app f a) ds.length with
        | none => simp [hph, uReplaceFVars, instFvs_app] at hcur_eq
        | some p =>
          rw [hph] at hcur_eq; simp only [Option.bind_some] at hcur_eq
          unfold uNestCanonSub at hcur_eq
          split at hcur_eq
          · cases hfi : names.findIdx? (· == p.1) with
            | none => simp [hfi, uReplaceFVars, instFvs_app] at hcur_eq
            | some m =>
              have hlt := (List.findIdx?_eq_some_iff_getElem.mp hfi).1
              obtain ⟨ht', hh'⟩ := hholes m (hlen_h.symm ▸ hlt)
              simp [hfi, uReplaceFVars, uNestKeyMap, hh', instFvs_fvar] at hcur_eq
          · simp [uReplaceFVars, instFvs_app] at hcur_eq

private theorem stripPis_instantiate1_fvar {i : Nat} {ty : KExpr} :
    ∀ (n c : Nat) (e : KExpr) {bs' : List (KExpr × BinderMeta)} {body' : KExpr},
      (e.instantiate1 (.fvar i ty) c).stripPis n = some (bs', body') →
      ∃ bs₀ body₀, e.stripPis n = some (bs₀, body₀) ∧
        body' = body₀.instantiate1 (.fvar i ty) (c + n) := by
  intro n
  induction n with
  | zero =>
    intro c e bs' body' h
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], e, rfl, h.2.symm⟩
  | succ n' ih =>
    intro c e bs' body' h
    cases e with
    | forallE d b m =>
      simp only [Expr.instantiate1, Expr.stripPis] at h
      cases hs : (b.instantiate1 (.fvar i ty) (c + 1)).stripPis n' with
      | none => rw [hs] at h; cases h
      | some p =>
        rw [hs] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨bs₀, body₀, hst₀, hbody₀⟩ := ih (c + 1) b hs
        refine ⟨(d, m) :: bs₀, body₀, by simp [Expr.stripPis, hst₀], ?_⟩
        rw [← h.2, hbody₀, show c + 1 + n' = c + (n' + 1) by omega]
    | bvar j =>
      simp only [Expr.instantiate1] at h
      split at h
      · cases h
      · split at h <;> cases h
    | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      cases h

private theorem getAppFn_instantiate1_fvar_const {i : Nat} {ty : KExpr} {C : KKey} {us : List Level} :
    ∀ (c : Nat) (e : KExpr),
      (e.instantiate1 (.fvar i ty) c).getAppFn = .const C us → e.getAppFn = .const C us
  | c, .app f a, h => by
    simp only [Expr.instantiate1, Expr.getAppFn] at h ⊢
    exact getAppFn_instantiate1_fvar_const c f h
  | _, .const _ _, h => h
  | c, .bvar j, h => by
    simp only [Expr.instantiate1] at h
    split at h
    · cases h
    · split at h <;> cases h
  | _, .fvar _ _, h | _, .sort _, h | _, .lam _ _ _, h | _, .forallE _ _ _, h
  | _, .letE _ _ _ _, h | _, .lit _, h | _, .proj _ _ _, h => by
    simp [Expr.instantiate1, Expr.getAppFn] at h

private theorem uInstPisWith_fvars_stripPis_const {C : KKey} {us : List Level} :
    ∀ (vs : List KExpr) (e e₀ : KExpr) (nF : Nat) (bsF : List (KExpr × BinderMeta)) (bodyF : KExpr),
      (∀ v ∈ vs, ∃ i ty, v = .fvar i ty) →
      uInstPisWith vs e = some e₀ →
      e₀.stripPis nF = some (bsF, bodyF) →
      bodyF.getAppFn = .const C us →
      ∃ bs body, e.stripPis (vs.length + nF) = some (bs, body) ∧ body.getAppFn = .const C us := by
  intro vs
  induction vs with
  | nil =>
    intro e e₀ nF bsF bodyF _ hu hst hfn
    simp only [uInstPisWith, Option.some.injEq] at hu
    subst hu
    exact ⟨bsF, bodyF, by simpa using hst, hfn⟩
  | cons v rest ih =>
    intro e e₀ nF bsF bodyF hvs hu hst hfn
    obtain ⟨iv, tyv, rfl⟩ := hvs v (List.mem_cons_self ..)
    cases e with
    | forallE d b m =>
      simp only [uInstPisWith] at hu
      obtain ⟨bs', body', hst', hfn'⟩ :=
        ih (b.instantiate1 (.fvar iv tyv)) e₀ nF bsF bodyF
          (fun u hu' => hvs u (List.mem_cons_of_mem _ hu')) hu hst hfn
      obtain ⟨bs₀, body₀, hst₀, hbody₀⟩ := stripPis_instantiate1_fvar (rest.length + nF) 0 b hst'
      have hfn₀ : body₀.getAppFn = .const C us :=
        getAppFn_instantiate1_fvar_const (0 + (rest.length + nF)) body₀ (hbody₀ ▸ hfn')
      refine ⟨(d, m) :: bs₀, body₀, ?_, hfn₀⟩
      rw [show (Expr.fvar iv tyv :: rest).length + nF = (rest.length + nF) + 1 by simp; omega]
      simp [Expr.stripPis, hst₀]
    | _ => cases hu

private theorem uInstPisWith_fvarsBelow {n : Nat} :
    ∀ (vs : List KExpr) (e e₀ : KExpr),
      e.fvarsBelow n → (∀ v ∈ vs, v.fvarsBelow n) → uInstPisWith vs e = some e₀ → e₀.fvarsBelow n
  | [], e, e₀, he, _, hu => by cases hu; exact he
  | v :: rest, .forallE _ b _, e₀, he, hvs, hu =>
    uInstPisWith_fvarsBelow rest (b.instantiate1 v) e₀
      (fvarsBelow_instantiate1_gt he.2 (hvs v (List.mem_cons_self ..)) (Nat.le_refl n) 0)
      (fun u hu' => hvs u (List.mem_cons_of_mem _ hu')) hu
  | _ :: _, .bvar _, _, _, _, hu | _ :: _, .fvar _ _, _, _, _, hu
  | _ :: _, .sort _, _, _, _, hu | _ :: _, .const _ _, _, _, _, hu
  | _ :: _, .app _ _, _, _, _, hu | _ :: _, .lam _ _ _, _, _, _, hu
  | _ :: _, .letE _ _ _ _, _, _, _, hu | _ :: _, .lit _, _, _, _, hu
  | _ :: _, .proj _ _ _, _, _, _, hu => by cases hu

private theorem stripPis_instantiateLevelParams {lps : List LevelParam} {vs : List Level} :
    ∀ (n : Nat) (e : KExpr) {bs' : List (KExpr × BinderMeta)} {body' : KExpr},
      (e.instantiateLevelParams lps vs).stripPis n = some (bs', body') →
      ∃ bs body, e.stripPis n = some (bs, body) ∧ body' = body.instantiateLevelParams lps vs := by
  intro n
  induction n with
  | zero =>
    intro e bs' body' h
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], e, rfl, h.2.symm⟩
  | succ n' ih =>
    intro e bs' body' h
    cases e with
    | forallE d b m =>
      simp only [Expr.instantiateLevelParams, Expr.stripPis] at h
      cases hs : (b.instantiateLevelParams lps vs).stripPis n' with
      | none => rw [hs] at h; cases h
      | some p =>
        rw [hs] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨bs₀, body₀, hst₀, hbody₀⟩ := ih b hs
        exact ⟨(d, m) :: bs₀, body₀, by simp [Expr.stripPis, hst₀], h.2.symm.trans hbody₀⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      cases h

private theorem getAppFn_instantiateLevelParams_const {lps : List LevelParam} {vs : List Level}
    {C : KKey} {ws : List Level} :
    ∀ (e : KExpr), (e.instantiateLevelParams lps vs).getAppFn = .const C ws →
      ∃ ws₀, e.getAppFn = .const C ws₀
  | .app f a, h => getAppFn_instantiateLevelParams_const f h
  | .const c ws₀, h => by
    simp only [Expr.instantiateLevelParams, Expr.getAppFn, Expr.const.injEq] at h
    exact ⟨ws₀, by rw [h.1]; rfl⟩
  | .bvar _, h | .fvar _ _, h | .sort _, h | .lam _ _ _, h
  | .forallE _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => by
    simp [Expr.instantiateLevelParams, Expr.getAppFn] at h

private theorem piResult_of_stripPis_const {C : KKey} {vs : List Level} :
    ∀ (n : Nat) (e : KExpr) {bs : List (KExpr × BinderMeta)} {body : KExpr},
      e.stripPis n = some (bs, body) → body.getAppFn = .const C vs →
      e.piResult.getAppFn = .const C vs := by
  intro n
  induction n with
  | zero =>
    intro e bs body h hfn
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases e with
    | forallE _ _ _ => simp [Expr.getAppFn] at hfn
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => simpa [Expr.piResult] using hfn
  | succ n' ih =>
    intro e bs body h hfn
    cases e with
    | forallE d b m =>
      simp only [Expr.stripPis] at h
      cases hs : b.stripPis n' with
      | none => rw [hs] at h; cases h
      | some p =>
        rcases p with ⟨pbs, pbody⟩
        rw [hs] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        simpa [Expr.piResult] using ih b (h.2 ▸ hs) hfn
    | _ => cases h

/-- From `uNestCrest` + `CertPosTeleD` directly on `cty` (no level instantiation), recover
`Expr.ctorTeleOk cty (ds.length + nF) = true` and `(cty.piResult).getAppFn = .const (names.getD mLoc default) us`. -/
theorem ctorTeleOk_and_piResult_of_uNestCrest_raw {J : JudgementsW .anon}
    {WsGoal : KExpr → KExpr → Prop} {env : Env .anon} {rootTargets targets : List KExpr}
    {ctx : Ix.Kernel.Model.Uniform.PosCtx .anon} {names : List KKey} {us : List Level}
    {ds holes : List KExpr} {base dep nF mHole mLoc : Nat}
    {cty cur : KExpr} {ords : List Bool} {nfs resArgs : List KExpr}
    (hnoFv : cty.hasFvar = false)
    (hlen_h : holes.length = names.length)
    (hds : ∀ d ∈ ds, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow base)
    (hholes : ∀ m < holes.length, ∃ hty, holes[m]? = some (.fvar (base + m) hty))
    (hm_lt : mLoc < names.length) (hidx : ctx.nP + mHole = base + mLoc) (hdep : base + mLoc < dep)
    (hcr : uNestCrest names us ds holes cty = some cur)
    (htele : CertPosTeleD J WsGoal env rootTargets ctx targets dep nF 0 cur ords nfs mHole resArgs) :
    Expr.ctorTeleOk cty (ds.length + nF) = true ∧
      cty.piResult.getAppFn = .const (names.getD mLoc default) us := by
  unfold uNestCrest uNestCanonCrest at hcr
  simp only [Option.map_map, Option.map_eq_some_iff, Function.comp_def] at hcr
  obtain ⟨e₀, hu, hcur⟩ := hcr
  have hphs_fv : ∀ v ∈ uNestPhs (md := .anon) ds.length, ∃ i ty, v = .fvar i ty := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨i, .sort .zero, rfl⟩
  have hphs_fb : ∀ v ∈ uNestPhs (md := .anon) ds.length, v.fvarsBelow ds.length := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mp hi
  have he₀_fb : e₀.fvarsBelow ds.length :=
    uInstPisWith_fvarsBelow (uNestPhs ds.length) cty e₀
      (Decl.fvarsBelow_of_hasFvar_false cty hnoFv) hphs_fb hu
  have htele' : CertPosTeleD J WsGoal env rootTargets ctx targets dep nF 0
      (instFvs [] 0 (uReplaceFVars (uNestKeyMap ds holes)
        (uReplaceApps (uNestCanonSub names us ds.length) 0 ds.length e₀)))
      ords nfs mHole resArgs := by
    simpa [instFvs, hcur] using htele
  obtain ⟨bsF, bodyF, hstF, hfnF, _, _⟩ :=
    certPosTeleD_stripPis_mid hlen_h hds hholes hm_lt hidx hdep he₀_fb (fun _ h => by cases h) htele'
  obtain ⟨bs, body, hst, hfn⟩ :=
    uInstPisWith_fvars_stripPis_const (uNestPhs ds.length) cty e₀ nF bsF bodyF hphs_fv hu hstF hfnF
  have hlen_phs : (uNestPhs (md := .anon) ds.length).length = ds.length := by simp [uNestPhs]
  rw [hlen_phs] at hst
  refine ⟨?_, piResult_of_stripPis_const (ds.length + nF) cty hst hfn⟩
  simp [Expr.ctorTeleOk, hst, hfn]

/-- From `uNestCrest` + `CertPosTeleD` on `cty.instantiateLevelParams lps vs` (for auxiliary
containers), recover `Expr.ctorTeleOk cty (ds.length + nF) = true` and
`∃ tus, cty.piResult.getAppFn = .const (names.getD mLoc default) tus`. -/
theorem ctorTeleOk_and_piResult_of_uNestCrest_inst {J : JudgementsW .anon}
    {WsGoal : KExpr → KExpr → Prop} {env : Env .anon} {rootTargets targets : List KExpr}
    {ctx : Ix.Kernel.Model.Uniform.PosCtx .anon} {names : List KKey} {lps : List LevelParam}
    {us : List Level} {ds holes : List KExpr} {base dep nF mHole mLoc : Nat}
    {cty cur : KExpr} {ords : List Bool} {nfs resArgs : List KExpr}
    (hnoFv : cty.hasFvar = false)
    (hlen_h : holes.length = names.length)
    (hds : ∀ d ∈ ds, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow base)
    (hholes : ∀ m < holes.length, ∃ hty, holes[m]? = some (.fvar (base + m) hty))
    (hm_lt : mLoc < names.length) (hidx : ctx.nP + mHole = base + mLoc) (hdep : base + mLoc < dep)
    (hcr : uNestCrest names us ds holes (cty.instantiateLevelParams lps us) = some cur)
    (htele : CertPosTeleD J WsGoal env rootTargets ctx targets dep nF 0 cur ords nfs mHole resArgs) :
    Expr.ctorTeleOk cty (ds.length + nF) = true ∧
      ∃ tus, cty.piResult.getAppFn = .const (names.getD mLoc default) tus := by
  have hnoFv_inst : (cty.instantiateLevelParams lps us).hasFvar = false := by
    rw [Expr.hasFvar_instantiateLevelParams]; exact hnoFv
  unfold uNestCrest uNestCanonCrest at hcr
  simp only [Option.map_map, Option.map_eq_some_iff, Function.comp_def] at hcr
  obtain ⟨e₀, hu, hcur⟩ := hcr
  have hphs_fv : ∀ v ∈ uNestPhs (md := .anon) ds.length, ∃ i ty, v = .fvar i ty := fun v hv => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv; exact ⟨i, .sort .zero, rfl⟩
  have hphs_fb : ∀ v ∈ uNestPhs (md := .anon) ds.length, v.fvarsBelow ds.length := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv; exact List.mem_range.mp hi
  have he₀_fb : e₀.fvarsBelow ds.length :=
    uInstPisWith_fvarsBelow (uNestPhs ds.length) _ e₀
      (Decl.fvarsBelow_of_hasFvar_false _ hnoFv_inst) hphs_fb hu
  have htele' : CertPosTeleD J WsGoal env rootTargets ctx targets dep nF 0
      (instFvs [] 0 (uReplaceFVars (uNestKeyMap ds holes)
        (uReplaceApps (uNestCanonSub names us ds.length) 0 ds.length e₀)))
      ords nfs mHole resArgs := by
    simpa [instFvs, hcur] using htele
  obtain ⟨bsF, bodyF, hstF, hfnF, _, _⟩ :=
    certPosTeleD_stripPis_mid hlen_h hds hholes hm_lt hidx hdep he₀_fb (fun _ h => by cases h) htele'
  obtain ⟨bs', body', hst', hfn'⟩ :=
    uInstPisWith_fvars_stripPis_const (uNestPhs ds.length) _ e₀ nF bsF bodyF hphs_fv hu hstF hfnF
  have hlen_phs : (uNestPhs (md := .anon) ds.length).length = ds.length := by simp [uNestPhs]
  rw [hlen_phs] at hst'
  obtain ⟨bs, body, hst, hbody⟩ := stripPis_instantiateLevelParams (ds.length + nF) cty hst'
  obtain ⟨tus, hfn⟩ := getAppFn_instantiateLevelParams_const body (hbody ▸ hfn')
  exact ⟨by simp [Expr.ctorTeleOk, hst, hfn], tus, piResult_of_stripPis_const (ds.length + nF) cty hst hfn⟩

private def uNestPhsFrom (off : Nat) : Nat → List KExpr
  | 0 => []
  | n + 1 => .fvar off (.sort .zero) :: uNestPhsFrom (off + 1) n

private theorem uNestPhsFrom_eq (off : Nat) :
    ∀ n : Nat, uNestPhsFrom off n = (List.range n).map fun i => .fvar (off + i) (.sort .zero)
  | 0 => rfl
  | n + 1 => by
    rw [uNestPhsFrom, List.range_succ_eq_map, List.map_cons, List.map_map, uNestPhsFrom_eq (off + 1) n]
    simp only [Nat.add_zero, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

private theorem uReplaceFVars_of_hasFvar_false (f : Nat → Option KExpr) :
    ∀ {e : KExpr}, e.hasFvar = false → uReplaceFVars f e = e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar _ _, h => by cases h
  | .app a b, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [uReplaceFVars, uReplaceFVars_of_hasFvar_false f h.1, uReplaceFVars_of_hasFvar_false f h.2]
  | .lam t b _, h | .forallE t b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [uReplaceFVars, uReplaceFVars_of_hasFvar_false f h.1, uReplaceFVars_of_hasFvar_false f h.2]
  | .letE t v b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [uReplaceFVars, uReplaceFVars_of_hasFvar_false f h.1.1,
      uReplaceFVars_of_hasFvar_false f h.1.2, uReplaceFVars_of_hasFvar_false f h.2]
  | .proj _ _ e, h => by simp [uReplaceFVars, uReplaceFVars_of_hasFvar_false f (e := e) h]

private theorem uReplaceFVars_instantiate1_fvar {f : Nat → Option KExpr}
    (hf_lbb : ∀ i y, f i = some y → y.looseBVarsBounded 0 = true)
    {k : Nat} {ty a : KExpr} (hfk : f k = some a) :
    ∀ (e : KExpr) (c : Nat),
      uReplaceFVars f (e.instantiate1 (.fvar k ty) c) = (uReplaceFVars f e).instantiate1 a c
  | .bvar j, c => by
    simp only [Expr.instantiate1, uReplaceFVars]
    split
    · simp [uReplaceFVars, hfk]
    · split <;> rfl
  | .fvar i ty', c => by
    simp only [Expr.instantiate1, uReplaceFVars]
    cases hfi : f i with
    | none => rfl
    | some y =>
      simp only [Option.getD_some]
      exact (instantiate1_of_lbb_zero y c (lbb_mono (hf_lbb i y hfi) (Nat.zero_le c))).symm
  | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app u v, c => by
    simp only [Expr.instantiate1, uReplaceFVars,
      uReplaceFVars_instantiate1_fvar hf_lbb hfk u c,
      uReplaceFVars_instantiate1_fvar hf_lbb hfk v c]
  | .lam t b _, c | .forallE t b _, c => by
    simp only [Expr.instantiate1, uReplaceFVars,
      uReplaceFVars_instantiate1_fvar hf_lbb hfk t c,
      uReplaceFVars_instantiate1_fvar hf_lbb hfk b (c + 1)]
  | .letE t v b _, c => by
    simp only [Expr.instantiate1, uReplaceFVars,
      uReplaceFVars_instantiate1_fvar hf_lbb hfk t c,
      uReplaceFVars_instantiate1_fvar hf_lbb hfk v c,
      uReplaceFVars_instantiate1_fvar hf_lbb hfk b (c + 1)]
  | .proj _ _ e, c => by
    simp only [Expr.instantiate1, uReplaceFVars, uReplaceFVars_instantiate1_fvar hf_lbb hfk e c]

private theorem uReplaceFVars_uInstPisWith_go {f : Nat → Option KExpr}
    (hf_lbb : ∀ i y, f i = some y → y.looseBVarsBounded 0 = true) :
    ∀ (xs : List KExpr) (off : Nat) (e e₀ tyD : KExpr),
      (∀ (i : Nat) (hi : i < xs.length), f (off + i) = some (xs[i]'hi)) →
      uInstPisWith (uNestPhsFrom off xs.length) e = some e₀ →
      Ix.Kernel.instPisWith xs (uReplaceFVars f e) = some tyD →
      tyD = uReplaceFVars f e₀
  | [], _, e, e₀, tyD, _, hu, hi => by
    cases hu; cases hi; rfl
  | a :: rest, off, .forallE _ b _, e₀, tyD, hf, hu, hi => by
    simp only [List.length_cons, uNestPhsFrom, uInstPisWith] at hu
    simp only [uReplaceFVars, Ix.Kernel.instPisWith] at hi
    have hf0 : f off = some a := by simpa using hf 0 (Nat.zero_lt_succ _)
    rw [← uReplaceFVars_instantiate1_fvar hf_lbb hf0 b 0] at hi
    exact uReplaceFVars_uInstPisWith_go hf_lbb rest (off + 1) _ e₀ tyD
      (fun i hi' => by
        have := hf (i + 1) (Nat.succ_lt_succ hi')
        simpa [Nat.add_assoc, Nat.add_comm 1] using this) hu hi
  | _ :: _, _, .bvar _, _, _, _, hu, _ | _ :: _, _, .fvar _ _, _, _, _, hu, _
  | _ :: _, _, .sort _, _, _, _, hu, _ | _ :: _, _, .const _ _, _, _, _, hu, _
  | _ :: _, _, .app _ _, _, _, _, hu, _ | _ :: _, _, .lam _ _ _, _, _, _, hu, _
  | _ :: _, _, .letE _ _ _ _, _, _, _, hu, _ | _ :: _, _, .lit _, _, _, _, hu, _
  | _ :: _, _, .proj _ _ _, _, _, _, hu, _ => by cases hu

private theorem openPisAtFvars_instFvs_stripPis :
    ∀ {n start : Nat} {vs : List KExpr} {e : KExpr} {bs : List (KExpr × BinderMeta)} {body : KExpr}
      {dfvs : List KExpr} {dres : KExpr},
      (∀ v ∈ vs, v.looseBVarsBounded 0 = true) →
      e.stripPis n = some (bs, body) →
      Ix.Kernel.openPisAtFvars n (instFvs vs 0 e) start = some (dfvs, dres) →
      ∃ ws, (∀ w ∈ ws, w.looseBVarsBounded 0 = true) ∧ dres = instFvs ws 0 body
  | 0, _, vs, e, _, body, _, dres, hvs, hst, hop => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    simp only [Ix.Kernel.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    exact ⟨vs, hvs, hop.2.symm.trans (hst.2 ▸ rfl)⟩
  | n + 1, start, vs, .forallE d b m, bs, body, dfvs, dres, hvs, hst, hop => by
    simp only [Expr.stripPis] at hst
    cases hsb : b.stripPis n with
    | none => rw [hsb] at hst; cases hst
    | some p =>
      rcases p with ⟨pbs, pbody⟩
      rw [hsb] at hst; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
      simp only [instFvs_forallE, Ix.Kernel.openPisAtFvars] at hop
      rw [instFvs_cons_shift hvs rfl 0 b] at hop
      cases hop' : Ix.Kernel.openPisAtFvars n (instFvs (.fvar start (instFvs vs 0 d) :: vs) 0 b) (start + 1) with
      | none => rw [hop'] at hop; cases hop
      | some q =>
        rcases q with ⟨qfvs, qres⟩
        rw [hop'] at hop; simp only [Option.some.injEq, Prod.mk.injEq] at hop
        have hvs' : ∀ v ∈ (.fvar start (instFvs vs 0 d) :: vs), v.looseBVarsBounded 0 = true := by
          intro v hv; rcases List.mem_cons.mp hv with rfl | hv'; rfl; exact hvs v hv'
        exact openPisAtFvars_instFvs_stripPis hvs' (hst.2 ▸ hsb) (hop.2 ▸ hop')
  | _ + 1, _, _, .bvar _, _, _, _, _, _, hst, _ | _ + 1, _, _, .fvar _ _, _, _, _, _, _, hst, _
  | _ + 1, _, _, .sort _, _, _, _, _, _, hst, _ | _ + 1, _, _, .const _ _, _, _, _, _, _, hst, _
  | _ + 1, _, _, .app _ _, _, _, _, _, _, hst, _ | _ + 1, _, _, .lam _ _ _, _, _, _, _, _, hst, _
  | _ + 1, _, _, .letE _ _ _ _, _, _, _, _, _, hst, _ | _ + 1, _, _, .lit _, _, _, _, _, _, hst, _
  | _ + 1, _, _, .proj _ _ _, _, _, _, _, _, hst, _ => by cases hst

private theorem uReplaceFVars_stripPis (f : Nat → Option KExpr) :
    ∀ {n : Nat} {e : KExpr} {bs : List (KExpr × BinderMeta)} {body : KExpr},
      e.stripPis n = some (bs, body) →
      ∃ bs', (uReplaceFVars f e).stripPis n = some (bs', uReplaceFVars f body)
  | 0, _, _, _, h => by cases h; exact ⟨[], rfl⟩
  | n + 1, .forallE d b m, _, _, h => by
    simp only [Expr.stripPis] at h
    cases hb : b.stripPis n with
    | none => rw [hb] at h; cases h
    | some p =>
      rcases p with ⟨pbs, pbody⟩
      rw [hb] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨bs', hbs'⟩ := uReplaceFVars_stripPis f (h.2 ▸ hb)
      exact ⟨(uReplaceFVars f d, m) :: bs', by simp [uReplaceFVars, Expr.stripPis, hbs']⟩
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    cases h

private theorem getApp_uReplaceFVars_const {f : Nat → Option KExpr} {C : KKey} {us : List Level} :
    ∀ {e : KExpr}, e.getAppFn = .const C us →
      (uReplaceFVars f e).getAppFn = .const C us ∧
      (uReplaceFVars f e).getAppArgs = e.getAppArgs.map (uReplaceFVars f)
  | .const _ _, h => by cases h; exact ⟨rfl, rfl⟩
  | .app g a, h => by
    obtain ⟨hfn, hargs⟩ := getApp_uReplaceFVars_const (e := g) h
    exact ⟨hfn, by simp [uReplaceFVars, Expr.getAppArgs, hargs]⟩
  | .bvar _, h | .fvar _ _, h | .sort _, h | .lam _ _ _, h
  | .forallE _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => by
    simp [Expr.getAppFn] at h

private theorem getApp_instFvs_const {ws : List KExpr} {C : KKey} {us : List Level} :
    ∀ {e : KExpr}, e.getAppFn = .const C us →
      (instFvs ws 0 e).getAppFn = .const C us ∧
      (instFvs ws 0 e).getAppArgs = e.getAppArgs.map (instFvs ws 0)
  | .const _ _, h => by
    cases h; exact ⟨by rw [instFvs_const]; rfl, by rw [instFvs_const]; rfl⟩
  | .app g a, h => by
    obtain ⟨hfn, hargs⟩ := getApp_instFvs_const (e := g) h
    exact ⟨by rw [instFvs_app]; exact hfn, by rw [instFvs_app]; simp [Expr.getAppArgs, hargs]⟩
  | .bvar _, h | .fvar _ _, h | .sort _, h | .lam _ _ _, h
  | .forallE _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => by
    simp [Expr.getAppFn] at h

/-- From `uNestCrest` + `CertPosTeleD` on `cty` (for either a root constructor or a
level-instantiated auxiliary container constructor), together with `instPisWith ds cty = some tyD`
and `openPisAtFvars nF tyD start = some (dfvs, dres)`, recover literal head equality
`dres.getAppFn = .const (names.getD mLoc default) us` AND literal leading parameter spine
`dres.getAppArgs.take ds.length = ds`. -/
theorem uNestCrest_openPisAtFvars_head_and_params {J : JudgementsW .anon}
    {WsGoal : KExpr → KExpr → Prop} {env : Env .anon} {rootTargets targets : List KExpr}
    {ctx : Ix.Kernel.Model.Uniform.PosCtx .anon} {names : List KKey} {us : List Level}
    {ds holes : List KExpr} {base dep nF mHole mLoc start : Nat}
    {cty cur tyD dres : KExpr} {ords : List Bool} {nfs resArgs dfvs : List KExpr}
    (hnoFv : cty.hasFvar = false)
    (hlen_h : holes.length = names.length)
    (hds : ∀ d ∈ ds, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow base)
    (hholes : ∀ m < holes.length, ∃ hty, holes[m]? = some (.fvar (base + m) hty))
    (hm_lt : mLoc < names.length) (hidx : ctx.nP + mHole = base + mLoc) (hdep : base + mLoc < dep)
    (hcr : uNestCrest names us ds holes cty = some cur)
    (htele : CertPosTeleD J WsGoal env rootTargets ctx targets dep nF 0 cur ords nfs mHole resArgs)
    (hinst : Ix.Kernel.instPisWith ds cty = some tyD)
    (hop : Ix.Kernel.openPisAtFvars nF tyD start = some (dfvs, dres)) :
    dres.getAppFn = .const (names.getD mLoc default) us ∧
      dres.getAppArgs.take ds.length = ds := by
  unfold uNestCrest uNestCanonCrest at hcr
  simp only [Option.map_map, Option.map_eq_some_iff, Function.comp_def] at hcr
  obtain ⟨e₀, hu, hcur⟩ := hcr
  have hphs_fb : ∀ v ∈ uNestPhs (md := .anon) ds.length, v.fvarsBelow ds.length := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv; exact List.mem_range.mp hi
  have he₀_fb : e₀.fvarsBelow ds.length :=
    uInstPisWith_fvarsBelow (uNestPhs ds.length) cty e₀
      (Decl.fvarsBelow_of_hasFvar_false cty hnoFv) hphs_fb hu
  have htele' : CertPosTeleD J WsGoal env rootTargets ctx targets dep nF 0
      (instFvs [] 0 (uReplaceFVars (uNestKeyMap ds holes)
        (uReplaceApps (uNestCanonSub names us ds.length) 0 ds.length e₀)))
      ords nfs mHole resArgs := by
    simpa [instFvs, hcur] using htele
  obtain ⟨bsF, bodyF, hstF, hfnF, hlenF, hargsF⟩ :=
    certPosTeleD_stripPis_mid hlen_h hds hholes hm_lt hidx hdep he₀_fb (fun _ h => by cases h) htele'
  let f : Nat → Option KExpr := fun i => ds[i]?
  have hf_lbb : ∀ i y, f i = some y → y.looseBVarsBounded 0 = true :=
    fun _ y hy => (hds y (List.mem_of_getElem? hy)).1
  have hu' : uInstPisWith (uNestPhsFrom 0 ds.length) cty = some e₀ := by
    rw [uNestPhsFrom_eq 0 ds.length]
    simpa [uNestPhs] using hu
  have hi' : Ix.Kernel.instPisWith ds (uReplaceFVars f cty) = some tyD := by
    rw [uReplaceFVars_of_hasFvar_false f hnoFv]; exact hinst
  have htyD_eq : tyD = uReplaceFVars f e₀ :=
    uReplaceFVars_uInstPisWith_go hf_lbb ds 0 cty e₀ tyD
      (fun i hi => by simp [f, List.getElem?_eq_getElem hi]) hu' hi'
  obtain ⟨bs', hst'⟩ := uReplaceFVars_stripPis f hstF
  have hop' : Ix.Kernel.openPisAtFvars nF (instFvs [] 0 (uReplaceFVars f e₀)) start = some (dfvs, dres) := by
    simpa [instFvs, ← htyD_eq] using hop
  obtain ⟨ws, hws_lbb, hdres_eq⟩ :=
    openPisAtFvars_instFvs_stripPis (fun _ h => by cases h) hst' hop'
  obtain ⟨hfn1, hargs1⟩ := getApp_uReplaceFVars_const (f := f) hfnF
  obtain ⟨hfn2, hargs2⟩ := getApp_instFvs_const (ws := ws) hfn1
  refine ⟨hdres_eq ▸ hfn2, ?_⟩
  rw [hdres_eq, hargs2, hargs1]
  refine List.ext_getElem (by simp; omega) fun p hp1 hp2 => ?_
  have hp_lt : p < ds.length := hp2
  obtain ⟨ty', hget⟩ := hargsF p hp_lt
  have hget_el : bodyF.getAppArgs[p]'(by omega) = .fvar p ty' :=
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hget)
  simp only [List.getElem_take, List.getElem_map, hget_el, uReplaceFVars, f,
    List.getElem?_eq_getElem hp_lt, Option.getD_some]
  exact instFvs_of_lbb_zero ws 0 (hds (ds[p]'hp_lt) (List.getElem_mem hp_lt)).1

/-! ## Section 3: Auxiliary-container `FvarLeavesMatch` and index-telescope sort transport -/

/-- `FvarLeavesMatch` is preserved through `uInstPisWith` from a closed term with matching arguments. -/
theorem fvarLeavesMatch_uInstPisWith {fvs : List KExpr} :
    ∀ {args : List KExpr} {e res : KExpr},
      FvarLeavesMatch fvs e →
      (∀ a ∈ args, FvarLeavesMatch fvs a) →
      uInstPisWith args e = some res →
      FvarLeavesMatch fvs res
  | [], _, _, he, _, hu => by cases hu; exact he
  | a :: rest, .forallE _ b _, _, he, hargs, hu => by
    have hb : FvarLeavesMatch fvs b := fun l hl =>
      he l (by simp [Expr.fvarLeaves, hl])
    exact fvarLeavesMatch_uInstPisWith
      (Decl.fvarLeavesMatch_instantiate1 (hargs a (List.mem_cons_self ..)) 0 b hb)
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx)) hu
  | _ :: _, .bvar _, _, _, _, hu | _ :: _, .fvar _ _, _, _, _, hu
  | _ :: _, .sort _, _, _, _, hu | _ :: _, .const _ _, _, _, _, hu
  | _ :: _, .app _ _, _, _, _, hu | _ :: _, .lam _ _ _, _, _, _, hu
  | _ :: _, .letE _ _ _ _, _, _, _, hu | _ :: _, .lit _, _, _, _, hu
  | _ :: _, .proj _ _ _, _, _, _, hu => by cases hu

/-- Whole-fvar replacement `uReplaceFVars (uNestKeyMap ds holes)` on an expression whose fvars
are below `ds.length + holes.length` preserves `FvarLeavesMatch fvs` whenever every replacement
element in `ds ++ holes` satisfies `FvarLeavesMatch fvs`. -/
theorem fvarLeavesMatch_uReplaceFVars_uNestKeyMap {fvs ds holes : List KExpr}
    (hds : ∀ d ∈ ds, FvarLeavesMatch fvs d)
    (hholes : ∀ h ∈ holes, FvarLeavesMatch fvs h) :
    ∀ {e : KExpr}, e.fvarsBelow (ds.length + holes.length) →
      FvarLeavesMatch fvs (uReplaceFVars (uNestKeyMap ds holes) e) := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro _ l hl; simp [uReplaceFVars, Expr.fvarLeaves] at hl
  | fvar i _ =>
    intro hfb
    simp only [uReplaceFVars, uNestKeyMap]
    by_cases hi : i < ds.length
    · simp only [hi, ↓reduceIte, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hds (ds[i]'hi) (List.getElem_mem hi)
    · have hj : i - ds.length < holes.length := by have : i < ds.length + holes.length := hfb; omega
      simp only [hi, ↓reduceIte, List.getElem?_eq_getElem hj, Option.getD_some]
      exact hholes (holes[i - ds.length]'hj) (List.getElem_mem hj)
  | app f a ihf iha =>
    intro hfb l hl
    simp only [uReplaceFVars, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact ihf hfb.1 l hl
    · exact iha hfb.2 l hl
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro hfb l hl
    simp only [uReplaceFVars, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact iht hfb.1 l hl
    · exact ihb hfb.2 l hl
  | letE t v b _ iht ihv ihb =>
    intro hfb l hl
    simp only [uReplaceFVars, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact iht hfb.1 l hl
    · exact ihv hfb.2.1 l hl
    · exact ihb hfb.2.2 l hl
  | proj _ _ e ih =>
    intro hfb l hl
    simp only [uReplaceFVars, Expr.fvarLeaves] at hl
    exact ih hfb l hl

/-- `uReplaceApps (uNestCanonSub names us n) 0 n e` keeps all fvars below `n + names.length`
when `e.fvarsBelow n`. -/
theorem uReplaceApps_uNestCanonSub_fvarsBelow {names : List KKey} {us : List Level} {n : Nat} :
    ∀ {e : KExpr}, e.fvarsBelow n →
      (uReplaceApps (uNestCanonSub names us n) 0 n e).fvarsBelow (n + names.length) := by
  intro e
  induction e with
  | bvar _ | sort _ | lit _ => intro _; trivial
  | fvar i _ => intro h; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  | const c vs' =>
    intro _
    simp only [uReplaceApps, uAppHole?]
    cases hph : uPhApp? 0 (.const c vs') n with
    | none => trivial
    | some p =>
      simp only [Option.bind_some]; unfold uNestCanonSub; split
      · cases hfi : names.findIdx? (· == p.1) with
        | none => trivial
        | some m =>
          have hlt := (List.findIdx?_eq_some_iff_getElem.mp hfi).1
          simp only [Option.map_some, Option.getD_some, Expr.fvarsBelow]; omega
      · trivial
  | app f a ihf iha =>
    intro h
    simp only [uReplaceApps, uAppHole?]
    cases hph : uPhApp? 0 (.app f a) n with
    | none => exact ⟨ihf h.1, iha h.2⟩
    | some p =>
      simp only [Option.bind_some]; unfold uNestCanonSub; split
      · cases hfi : names.findIdx? (· == p.1) with
        | none => exact ⟨ihf h.1, iha h.2⟩
        | some m =>
          have hlt := (List.findIdx?_eq_some_iff_getElem.mp hfi).1
          simp only [Option.map_some, Option.getD_some, Expr.fvarsBelow]; omega
      · exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb => intro h; exact ⟨iht h.1, ihb h.2⟩
  | letE _ _ _ _ iht ihv ihb => intro h; exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ _ ih => intro h; exact ih h

private theorem exprEqPW_uReplaceFVars_instantiate1 {f : Nat → Option KExpr}
    (hf : ∀ i x, f i = some x → x.looseBVarsBounded 0 = true) :
    ∀ (e a : KExpr) (c : Nat),
      ExprEqPW (uReplaceFVars f (e.instantiate1 a c))
        ((uReplaceFVars f e).instantiate1 (uReplaceFVars f a) c)
  | .bvar j, a, c => by
    simp only [Expr.instantiate1, uReplaceFVars]
    split
    · exact ExprEqPW.refl _
    · split <;> exact ExprEqPW.refl _
  | .fvar i ty, a, c => by
    simp only [Expr.instantiate1, uReplaceFVars]
    cases hfi : f i with
    | none => exact rfl
    | some x =>
      simp only [Option.getD_some]
      rw [instantiate1_of_lbb_zero x c (lbb_mono (hf i x hfi) (Nat.zero_le c))]
      exact ExprEqPW.refl x
  | .sort _, _, _ => fun _ => rfl
  | .const _ _, _, _ => ⟨rfl, rfl, fun _ => rfl⟩
  | .lit _, _, _ => rfl
  | .app g b, a, c =>
    ⟨exprEqPW_uReplaceFVars_instantiate1 hf g a c,
     exprEqPW_uReplaceFVars_instantiate1 hf b a c⟩
  | .lam t b _, a, c | .forallE t b _, a, c =>
    ⟨exprEqPW_uReplaceFVars_instantiate1 hf t a c,
     exprEqPW_uReplaceFVars_instantiate1 hf b a (c + 1),
     fun _ => rfl⟩
  | .letE t v b _, a, c =>
    ⟨exprEqPW_uReplaceFVars_instantiate1 hf t a c,
     exprEqPW_uReplaceFVars_instantiate1 hf v a c,
     exprEqPW_uReplaceFVars_instantiate1 hf b a (c + 1)⟩
  | .proj _ _ e, a, c =>
    ⟨rfl, rfl, exprEqPW_uReplaceFVars_instantiate1 hf e a c⟩

private theorem uInstPisWith_uReplaceFVars_exprEqPW {f : Nat → Option KExpr}
    (hf : ∀ i x, f i = some x → x.looseBVarsBounded 0 = true) :
    ∀ {pArgs ds : List KExpr} {e₁ e₂ instAbs : KExpr},
      List.Forall₂ (fun a d => ExprEqPW (uReplaceFVars f a) d) pArgs ds →
      ExprEqPW (uReplaceFVars f e₁) e₂ →
      uInstPisWith pArgs e₁ = some instAbs →
      ∃ instConc, uInstPisWith ds e₂ = some instConc ∧ ExprEqPW (uReplaceFVars f instAbs) instConc := by
  intro pArgs
  induction pArgs with
  | nil =>
    intro ds e₁ e₂ instAbs hrel he hu
    cases hrel; cases hu
    exact ⟨e₂, rfl, he⟩
  | cons a rest ih =>
    intro ds e₁ e₂ instAbs hrel he hu
    cases hrel with
    | cons had hrest =>
      rename_i d ds'
      cases e₁ with
      | forallE d₁ b₁ m₁ =>
        simp only [uInstPisWith] at hu
        cases e₂ with
        | forallE d₂ b₂ m₂ =>
          have hbe : ExprEqPW (uReplaceFVars f b₁) b₂ := he.2.1
          have hstep : ExprEqPW (uReplaceFVars f (b₁.instantiate1 a 0)) (b₂.instantiate1 d 0) :=
            Ix.Kernel.Model.Uniform.ExprEqPW.trans
              (exprEqPW_uReplaceFVars_instantiate1 hf b₁ a 0)
              (exprEqPW_instantiate1 had 0 hbe)
          simp only [uInstPisWith]
          exact ih hrest hstep hu
        | _ => exact False.elim he
      | _ => cases hu

private theorem stripPis_sort_of_uReplaceFVars_exprEqPW {f : Nat → Option KExpr} :
    ∀ (n : Nat) {e₁ e₂ : KExpr} {ibs₁ : List (KExpr × BinderMeta)} {s₁ : Level},
      ExprEqPW (uReplaceFVars f e₁) e₂ →
      e₁.stripPis n = some (ibs₁, .sort s₁) →
      ∃ ibs₂ s₂, e₂.stripPis n = some (ibs₂, .sort s₂) ∧
        ∀ φ : LevelParam → Nat, Level.eval φ s₁ = Level.eval φ s₂ := by
  intro n
  induction n with
  | zero =>
    intro e₁ e₂ ibs₁ s₁ he hst
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨_, rfl⟩ := hst
    cases e₂ with
    | sort s₂ => exact ⟨[], s₂, rfl, he⟩
    | _ => exact False.elim he
  | succ n' ih =>
    intro e₁ e₂ ibs₁ s₁ he hst
    cases e₁ with
    | forallE d₁ b₁ m₁ =>
      simp only [Expr.stripPis] at hst
      cases hs : b₁.stripPis n' with
      | none => rw [hs] at hst; cases hst
      | some p =>
        rcases p with ⟨pbs, pbody⟩
        rw [hs] at hst; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
        cases e₂ with
        | forallE d₂ b₂ m₂ =>
          obtain ⟨ibs₂, s₂, hst₂, hev⟩ := ih he.2.1 (hst.2 ▸ hs)
          exact ⟨(d₂, m₂) :: ibs₂, s₂, by simp [Expr.stripPis, hst₂], hev⟩
        | _ => exact False.elim he
    | _ => cases hst

/-- Transport `CertPosContMem`'s instantiated container type & sort-ending index telescope from
abstracted `pArgs` back to concrete `ds` (via `f := recNfBackMap` or any closed fvar back-map). -/
theorem aux_class_instTy_of_certPosContMem {f : Nat → Option KExpr}
    (hf : ∀ i x, f i = some x → x.looseBVarsBounded 0 = true)
    {ty : KExpr} (hty_noFv : ty.hasFvar = false)
    {pArgs ds : List KExpr} {instAbs : KExpr} {nIdx : Nat}
    {ibsAbs : List (KExpr × BinderMeta)} {sM resSort : Level}
    (hrel : List.Forall₂ (fun a d => ExprEqPW (uReplaceFVars f a) d) pArgs ds)
    (huAbs : uInstPisWith pArgs ty = some instAbs)
    (hstAbs : instAbs.stripPis nIdx = some (ibsAbs, .sort sM))
    (hsM : ∀ φ : LevelParam → Nat, Level.eval φ sM = Level.eval φ resSort) :
    ∃ instConc ibsConc sC,
      uInstPisWith ds ty = some instConc ∧
      instConc.stripPis nIdx = some (ibsConc, .sort sC) ∧
      ∀ φ : LevelParam → Nat, Level.eval φ sC = Level.eval φ resSort := by
  have he : ExprEqPW (uReplaceFVars f ty) ty := by
    rw [uReplaceFVars_of_hasFvar_false f hty_noFv]; exact ExprEqPW.refl ty
  obtain ⟨instConc, huConc, hinstEq⟩ := uInstPisWith_uReplaceFVars_exprEqPW hf hrel he huAbs
  obtain ⟨ibsConc, sC, hstConc, hev⟩ := stripPis_sort_of_uReplaceFVars_exprEqPW nIdx hinstEq hstAbs
  exact ⟨instConc, ibsConc, sC, huConc, hstConc, fun φ => (hev φ).symm.trans (hsM φ)⟩

/-! ## Section 4: Observation & store lookup bridges -/

/-- Monotonicity of `FlatView.ofStore` under record + blob store extension. -/
theorem flatView_le_of_store_mono {t : Ix.Kernel.RoleTable} {E₁ E₂ : Ixon.Env}
    (hrec : ∀ y c, recordOf E₁ y = some c → recordOf E₂ y = some c)
    (hblob : ∀ y b, E₁.blobs.get? y = some b → E₂.blobs.get? y = some b) :
    FlatView.Le (FlatView.ofStore t E₁) (FlatView.ofStore t E₂) where
  ci := by
    intro a r h
    unfold FlatView.ofStore at h ⊢; dsimp only at h ⊢; unfold indInfoAt at h ⊢
    cases h1 : recordOf E₁ a with
    | none => rw [h1] at h; cases h
    | some c =>
      rw [h1] at h; rw [hrec a c h1]; dsimp only at h ⊢
      cases hc : c.info with
      | iPrj p =>
        rw [hc] at h; dsimp only at h ⊢
        cases h2 : recordOf E₁ p.block with
        | none => rw [h2] at h; cases h
        | some cb =>
          rw [h2] at h; rw [hrec p.block cb h2]; exact h
      | _ => rw [hc] at h; exact h
  ctorType := by
    intro b i c r h
    unfold FlatView.ofStore at h ⊢; dsimp only at h ⊢; unfold ctorTypeAt at h ⊢
    cases h1 : recordOf E₁ b with
    | none => rw [h1] at h; cases h
    | some cb =>
      rw [h1] at h; rw [hrec b cb h1]; dsimp only at h ⊢
      cases hc : cb.info with
      | muts ms =>
        rw [hc] at h; dsimp only at h ⊢
        cases hm : ms[i]? with
        | none => rw [hm] at h; cases h
        | some m =>
          rw [hm] at h
          cases m with
          | indc ind =>
            dsimp only at h ⊢
            cases hj : ind.ctors[c]? with
            | none => rw [hj] at h; cases h
            | some ct =>
              rw [hj] at h; dsimp only at h ⊢
              exact Binding.FamilyFlat.loadedAt_mono hblob h
          | _ => cases h
      | _ => rw [hc] at h; cases h
  members := by
    intro b r h
    unfold FlatView.ofStore at h ⊢; dsimp only at h ⊢; unfold membersAt at h ⊢
    cases h1 : recordOf E₁ b with
    | none => rw [h1] at h; cases h
    | some cb => rw [h1] at h; rw [hrec b cb h1]; exact h
  addr := fun _ _ h => h

/-- Equate the recursor-observation flattened family `flat` (at offset `off` in `E₀`) with
`derivedF.map (shiftFlatEntry off)` from the inductive block certificate (at offset `0` in `Ec`). -/
theorem derivedFlatAt_eq_map_shift {t : Ix.Kernel.RoleTable} {Ec E₀ : Ixon.Env}
    {B : _root_.Address} {off n₀ n₁ : Nat} {derivedF flat : List FlatEntry}
    (hrec : ∀ y c, recordOf Ec y = some c → recordOf E₀ y = some c)
    (hblob : ∀ y b, Ec.blobs.get? y = some b → E₀.blobs.get? y = some b)
    (hder0 : derivedFlatAt (FlatView.ofStore t Ec) B 0 n₀ = some derivedF)
    (hderOff : derivedFlatAt (FlatView.ofStore t E₀) B off n₁ = some flat)
    (hcty_lpd : ∀ e ∈ derivedF, ∀ info c cty,
      (FlatView.ofStore t Ec).ci e.addr = some (some info) →
      (FlatView.ofStore t Ec).ctorType info.blk info.idx c = some cty →
      cty.allLevelParamsDefined (List.range info.nl) = true)
    (hlev_len : ∀ e ∈ derivedF, ∀ info,
      (FlatView.ofStore t Ec).ci e.addr = some (some info) → e.levels.length = info.nl) :
    flat = derivedF.map (shiftFlatEntry off) := by
  have hsh : derivedFlatAt (FlatView.ofStore t Ec) B off n₀ = some (derivedF.map (shiftFlatEntry off)) :=
    derivedFlatAt_shift hder0 hcty_lpd hlev_len
  have hle : FlatView.Le (FlatView.ofStore t Ec) (FlatView.ofStore t E₀) :=
    flatView_le_of_store_mono hrec hblob
  exact derivedFlatAt_unique hderOff (derivedFlatAt_le hle hsh)

/-- Rekey `TmC c.stored.κ` to `TmC (Core.keyOf c.t)` in one step. -/
theorem tmC_rekey_to_keyOf {c : Core.Ctx} {h : Heap F} {E : KExpr} {p : SourceValue F}
    (rep : TmC c.stored.κ h E p) : TmC (Core.keyOf c.t) h E p :=
  rep.rekey_mono fun x hx => (c.stored.key_eq hx).symm

/-- Extract `ExprEqPW cvM.type e.pInfo.ty` from `e.paddr_load_obs` and `hC.loads.getCI`,
given `env.find? (Core.keyOf t e.paddr) = some (.indInfo cvM capsM)`. -/
theorem ind_exprEqPW_of_paddr_load_obs {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {Ec : Ixon.Env} {env : Env .anon} {lim : Option Nat}
    (hloads : ScopedLoadFacts (Core.Ctx.mk Ec env t lim).stored)
    (hgood : Core.Good ⟨Ec, env, t, lim⟩ calls)
    {paddr : _root_.Address} {pInfoTy : KExpr} {cvM : ConstantVal .anon} {capsM : IndCaps .anon}
    (hfind : env.find? (Core.keyOf t paddr) = some (.indInfo cvM capsM))
    (hlps : cvM.levelParams = List.range cvM.levelParams.length)
    (hobs : ∃ (h₁ h₂ : Heap F) (a_b : Bytes.Address) (ap ptr : SourceValue F)
      (cs₁ : List (Call F)) (nl ty_p np_v ni_v nc_v u_v blk_v idx_v : SourceValue F),
      (∀ cl ∈ cs₁, cl ∈ calls) ∧
      Bytes.RepAddressRef addrTy h₁ a_b ap ∧
      ixAddr a_b = paddr ∧
      ObsFn W "Ingress::get_ci" [ap] h₁ ptr h₂ cs₁ ∧
      loadValue h₂ ptr = .ok (.construct kciEnum "Induct"
        [nl, ty_p, np_v, ni_v, nc_v, u_v, blk_v, idx_v]) ∧
      TmOExact (Core.keyOf t) h₂ pInfoTy ty_p) :
    ExprEqPW cvM.type pInfoTy := by
  obtain ⟨h₁, h₂, a_b, ap, ptr, cs₁, nl, ty_p, np_v, ni_v, nc_v, u_v, blk_v, idx_v,
    hsub, ha_b, hax, hev, hld, htmO⟩ := hobs
  set c : Core.Ctx := ⟨Ec, env, t, lim⟩
  have hκ : c.stored.κ (ixAddr a_b) = Core.keyOf t paddr := by
    rw [hax]; exact Core.Ctx.stored_key_of_find (c := c) hfind
  have hne : c.stored.κ (ixAddr a_b) ≠ unresolvedKey := by
    rw [hκ]; exact Core.Resolved.ne
  have hcg : CoreGood c.stored cs₁ :=
    CoreGood.ofRaw (hgood.sub hsub) (fun _ _ => trivial)
  obtain ⟨ci, hfci, hrep⟩ := hloads.getCI ap ptr h₁ h₂ cs₁ a_b hev trivial hne hcg ha_b
  rw [hκ] at hfci
  have hci_eq : ci = .indInfo cvM capsM := Option.some.inj (hfci.symm.trans hfind)
  subst hci_eq
  obtain ⟨v, hv_ld, hv_rep⟩ := hrep
  rw [hld] at hv_ld
  injection hv_ld with hv_eq
  cases hv_rep with
  | induct hval _ _ =>
    injection hv_eq with _ _ hargs
    simp only [List.cons.injEq] at hargs
    obtain ⟨-, rfl, -⟩ := hargs
    have htm : TmC c.stored.κ h₂ cvM.type ty_p := by
      have h1 := hval.2.2.2
      rw [hlps, Decl.posOf_range] at h1
      exact h1
    exact tmC_tmOExact_exprEqPW (tmC_rekey_to_keyOf (c := c) htm) htmO
  | quot _ _ => simp at hv_eq

/-- Extract `ExprEqPW cvC.type cty` from `e.rules_ctor_load` and `hC.loads.getCprj`,
given `env.find? (Core.keyOf t (Core.iprjAddr blk idx)) = some (.indInfo cvM capsM)` and
`env.find? (Core.keyOf t (Core.cprjAddr blk idx j)) = some (.ctorInfo cvC nPc nFj)`. -/
theorem ctor_exprEqPW_of_rules_ctor_load {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {Ec : Ixon.Env} {env : Env .anon} {lim : Option Nat}
    (hloads : ScopedLoadFacts (Core.Ctx.mk Ec env t lim).stored)
    (hgood : Core.Good ⟨Ec, env, t, lim⟩ calls)
    {blk : _root_.Address} {idx j : Nat} {cty : KExpr}
    {cvM : ConstantVal .anon} {capsM : IndCaps .anon}
    {cvC : ConstantVal .anon} {nPc nFj : Nat}
    (hfindM : env.find? (Core.keyOf t (Core.iprjAddr blk idx)) = some (.indInfo cvM capsM))
    (hfindC : env.find? (Core.keyOf t (Core.cprjAddr blk idx j)) = some (.ctorInfo cvC nPc nFj))
    (hlps : cvC.levelParams = List.range cvC.levelParams.length)
    (hobs : ∃ (h₁ h₂ : Heap F) (b_b : Bytes.Address) (bp ptr : SourceValue F)
      (cs₁ : List (Call F)) (cnl cnp cnf : Nat)
      (xty xblk' xcidx xuns : SourceValue F),
      (∀ cl ∈ cs₁, cl ∈ calls) ∧
      Bytes.RepAddressRef addrTy h₁ b_b bp ∧
      ixAddr b_b = blk ∧
      idx < 18446744069414584321 ∧ j < 18446744069414584321 ∧
      ObsFn W "Ingress::get_ci_cprj" [bp, .field (idx : F), .field (j : F)] h₁ ptr h₂ cs₁ ∧
      loadValue h₂ ptr = .ok (.construct kciEnum "Ctor"
        [.field (cnl : F), xty, xblk', .field (idx : F), xcidx, .field (cnp : F),
          .field (cnf : F), xuns]) ∧
      TmOExact (Core.keyOf t) h₂ cty xty) :
    ExprEqPW cvC.type cty := by
  obtain ⟨h₁, h₂, b_b, bp, ptr, cs₁, cnl, cnp, cnf, xty, xblk', xcidx, xuns,
    hsub, hb_b, hbx, hidx_lt, hj_lt, hev, hld, htmO⟩ := hobs
  set c : Core.Ctx := ⟨Ec, env, t, lim⟩
  have hval_i : ZMod.val (idx : F) = idx := ZMod.val_natCast_of_lt hidx_lt
  have hval_j : ZMod.val (j : F) = j := ZMod.val_natCast_of_lt hj_lt
  have hfam : c.stored.FamAt (ixAddr b_b) (ZMod.val (idx : F)) := by
    left
    rw [hbx, hval_i, Core.Ctx.stored_key_of_find (c := c) hfindM]
    exact ⟨cvM, capsM, hfindM⟩
  have hcg : CoreGood c.stored cs₁ :=
    CoreGood.ofRaw (hgood.sub hsub) (fun _ _ => trivial)
  have ⟨_, hall⟩ := hloads.getCprj bp ptr (idx : F) (j : F) h₁ h₂ cs₁ b_b hev trivial hfam hcg hb_b
  have hfindC' : c.stored.env.find? (c.stored.κ (Core.cprjAddr (ixAddr b_b) (ZMod.val (idx : F))
      (ZMod.val (j : F)))) = some (.ctorInfo cvC nPc nFj) := by
    rw [hbx, hval_i, hval_j, Core.Ctx.stored_key_of_find (c := c) hfindC]
    exact hfindC
  obtain ⟨v, hv_ld, hv_rep⟩ := hall cvC nPc nFj hfindC'
  rw [hld] at hv_ld
  injection hv_ld with hv_eq
  cases hv_rep with
  | ctor hval _ _ _ _ =>
    injection hv_eq with _ _ hargs
    simp only [List.cons.injEq] at hargs
    obtain ⟨-, rfl, -⟩ := hargs
    have htm : TmC c.stored.κ h₂ cvC.type xty := by
      have h1 := hval.2.2.2
      rw [hlps, Decl.posOf_range] at h1
      exact h1
    exact tmC_tmOExact_exprEqPW (tmC_rekey_to_keyOf (c := c) htm) htmO
  | quot _ _ => simp at hv_eq

private theorem committedDefaultRoleTable_wf_mb :
    RoleVal.committedDefaultRoleTable.wf = true := by
  obtain ⟨b₀, t₀, hdef, hadm⟩ := IxVM.Refinement.Assembly.defaultAdmits
  have ht₀ : t₀ = RoleVal.committedDefaultRoleTable :=
    RoleVal.admitBinding_committedDefault hdef hadm
  have hchk : t₀.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t₀).mp hadm).wellFormed
  rw [← ht₀]; unfold Ix.Kernel.RoleTable.wf; rw [hchk]; rfl

private def basisRowAt (a : _root_.Address) : Option Ixon.Constant :=
  (StoreInhabit.basisRows.find? (·.1 == a)).map Prod.snd

private theorem basisStore_of_basisRowAt {a : _root_.Address} {c : Ixon.Constant}
    (h : basisRowAt a = some c) : recordOf StoreInhabit.basisStore a = some c := by
  unfold basisRowAt at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨k, c'⟩, hfind, rfl⟩ := h
  have hk : k = a := beq_iff_eq.mp (by simpa using List.find?_some hfind)
  exact StoreInhabit.store_record_of_mem (hk ▸ List.mem_of_find?_eq_some hfind)

private theorem basisInd_meta_check :
    let t := RoleVal.committedDefaultRoleTable
    IxVM.Refinement.TableInhabit.basisEnv.consts.all (fun ci =>
      match ci with
      | .indInfo cv caps =>
        match cv.name with
        | .role r =>
          match t.addressOf? r with
          | some a =>
            match basisRowAt a with
            | some cm =>
              match cm.info with
              | .iPrj ip =>
                match basisRowAt ip.block with
                | some cb =>
                  match cb.info with
                  | .muts ms =>
                    ip.idx.toNat == 0 && ms.size == 1 &&
                    (match Core.keyOf t (Core.iprjAddr ip.block 0) with
                     | .role r0 => TableInhabit.basisRoleOrder.contains r0 && (r0 == r)
                     | _ => false) &&
                    match (ms[0]? : Option Ixon.MutConst) with
                    | some (.indc ind) =>
                      caps.all == [.role r] &&
                      caps.nparams == ind.params.toNat &&
                      caps.ctors == ((List.range ind.ctors.size).map fun j =>
                        Core.keyOf t (Core.cprjAddr ip.block 0 j)) &&
                      (List.range ind.ctors.size).all (fun j =>
                        match Core.keyOf t (Core.cprjAddr ip.block 0 j) with
                        | .role rj =>
                          TableInhabit.basisRoleOrder.contains rj &&
                          match IxVM.Refinement.TableInhabit.basisEnv.find? (.role rj) with
                          | some (.ctorInfo _ nPc _) => nPc == ind.params.toNat
                          | _ => false
                        | _ => false)
                    | _ => false
                  | _ => false
                | none => false
              | _ => true
            | none => false
          | none => false
        | _ => false
      | _ => true) = true := by
  decide +kernel

private theorem basisRoleOrder_sub_prelude_mb :
    TableInhabit.basisRoleOrder.all (fun r => preludeRoles.contains r) = true := by
  decide +kernel

private theorem reservedBasisNames_role_mb :
    Ix.Kernel.reservedBasisNames.all (fun (k : Core.KKey) =>
      match k with
      | .role r => TableInhabit.basisRoleOrder.contains r
      | _ => false) = true := by
  decide +kernel

private theorem keyOf_eq_of_roleTable_eq {t tC : Ix.Kernel.RoleTable}
    (htwf : t.wf = true) (htCwf : tC.wf = true) {a : _root_.Address} {r : Ix.Kernel.Role}
    (haddr : t.addressOf? r = tC.addressOf? r)
    (h0 : Core.keyOf tC a = .role r) :
    Core.keyOf t a = .role r :=
  Core.keyOf_of_addressOf htwf (haddr.trans (Core.addressOf_of_keyOf htCwf h0))

private theorem keyOf_eq_committed_of_basisRole {t : Ix.Kernel.RoleTable}
    (htwf : t.wf = true) (hpin : PreludePinned t) {a : _root_.Address} {r : Ix.Kernel.Role}
    (hr : r ∈ TableInhabit.basisRoleOrder)
    (h0 : Core.keyOf RoleVal.committedDefaultRoleTable a = .role r) :
    Core.keyOf t a = .role r := by
  obtain ⟨b₀, t₀, hdef, hadm, hpre⟩ := hpin
  have ht₀ : t₀ = RoleVal.committedDefaultRoleTable :=
    RoleVal.admitBinding_committedDefault hdef hadm
  have hpre_r : r ∈ preludeRoles :=
    List.mem_of_elem_eq_true (List.all_eq_true.mp basisRoleOrder_sub_prelude_mb r hr)
  exact keyOf_eq_of_roleTable_eq htwf committedDefaultRoleTable_wf_mb
    (by rw [hpre r hpre_r, ht₀]) h0

private theorem env_find_eq_basisEnv_of_role {env : Env .anon}
    (hnd : (env.consts.map ConstantInfo.name).Nodup)
    (hpins : ∀ k : BasisKind, ∀ ci ∈ k.declsA, ci ∈ env.consts)
    {r : Ix.Kernel.Role} (hr : r ∈ TableInhabit.basisRoleOrder) :
    env.find? (.role r) = TableInhabit.basisEnv.find? (.role r) := by
  obtain ⟨ci, hf_b, ⟨kind, hmem_k⟩⟩ := StoreInhabit.basisEnv_find hr
  have hname : ci.name = .role r := Core.WhnfAux.name_of_find hf_b
  have hf_e : env.find? (.role r) = some ci := by
    rw [← hname]; exact Ix.Cert.AcceptedKeys.find?_name_of_nodup hnd ci (hpins kind ci hmem_k)
  rw [hf_e, hf_b]

/-- Uniform container-block metadata for ANY stored inductive (basis or non-basis) at an `iPrj`
record in `Ec`: returns its `.muts ms` block, inductive prefix size `ak`, aligned `caps.all`,
`caps.nparams`, `caps.ctors`, and stored `.indInfo`/`.ctorInfo` entries for every sibling member
and constructor. -/
theorem stored_ind_block_meta {t : Ix.Kernel.RoleTable} {Ec : Ixon.Env} {env : Env .anon}
    (htwf : t.wf = true) (hpin : PreludePinned t)
    (hdec : Ingress.EnvDecoded Ec)
    (hEc_bas : ∀ y c, recordOf StoreInhabit.basisStore y = some c → recordOf Ec y = some c)
    (hnd : (env.consts.map ConstantInfo.name).Nodup)
    (hpins : ∀ k : BasisKind, ∀ ci ∈ k.declsA, ci ∈ env.consts)
    (hInd : IndBlockFacts t Ec env)
    {a : _root_.Address} {cm : Ixon.Constant} {ip : Ixon.InductiveProj}
    {cv : ConstantVal .anon} {caps : IndCaps .anon}
    (hfind : env.find? (Core.keyOf t a) = some (.indInfo cv caps))
    (hcm : recordOf Ec a = some cm) (hinfo : cm.info = .iPrj ip)
    (hmem_ind : ∀ cb ms, recordOf Ec ip.block = some cb → cb.info = .muts ms →
      ∃ ind, ms[ip.idx.toNat]? = some (.indc ind)) :
    ∃ (cb : Ixon.Constant) (ms : Array Ixon.MutConst) (ak : Nat),
      recordOf Ec ip.block = some cb ∧
      cb.info = .muts ms ∧
      0 < ak ∧ ak ≤ ms.size ∧
      ip.idx.toNat < ak ∧
      (∀ i < ms.size, (∃ ind, ms[i]? = some (.indc ind)) ↔ i < ak) ∧
      ∀ i < ak, ∃ ind, ms[i]? = some (.indc ind) ∧
        (∃ cvM capsM,
          env.find? (Core.keyOf t (Core.iprjAddr ip.block i)) = some (.indInfo cvM capsM) ∧
          capsM.all = ((List.range ak).map fun m => Core.keyOf t (Core.iprjAddr ip.block m)) ∧
          capsM.nparams = ind.params.toNat ∧
          capsM.ctors = ((List.range ind.ctors.size).map fun j => Core.keyOf t (Core.cprjAddr ip.block i j))) ∧
        (∀ j < ind.ctors.size,
          ∃ cvC nPc nFj,
            env.find? (Core.keyOf t (Core.cprjAddr ip.block i j)) = some (.ctorInfo cvC nPc nFj)) := by
  cases hres : Ix.Kernel.reservedBasisNames.contains (Core.keyOf t a) with
  | false =>
    have hcmAt : Ix.Cert.recordAt Ec a = some cm :=
      (recordOf_eq_recordAt_of_decoded hdec a).symm.trans hcm
    obtain ⟨cb, ms, ak, hcbAt, hcb_i, hak_pos, hak_le, _, hpref, hmems, _⟩ :=
      hInd.nonBasisBlocks hfind hres hcmAt hinfo
    have hcb : recordOf Ec ip.block = some cb :=
      (recordOf_eq_recordAt_of_decoded hdec ip.block).trans hcbAt
    obtain ⟨ind_self, hms_self⟩ := hmem_ind cb ms hcb hcb_i
    have hip_lt_ms : ip.idx.toNat < ms.size := (Array.getElem?_eq_some_iff.mp hms_self).1
    have hip_lt : ip.idx.toNat < ak := (hpref ip.idx.toNat hip_lt_ms).mp ⟨ind_self, hms_self⟩
    refine ⟨cb, ms, ak, hcb, hcb_i, hak_pos, hak_le, hip_lt, hpref, fun i hi => ?_⟩
    obtain ⟨ind, hind⟩ := (hpref i (Nat.lt_of_lt_of_le hi hak_le)).mpr hi
    obtain ⟨hmeta, hctors⟩ := hmems i hi ind hind
    exact ⟨ind, hind, hmeta, fun j hj => let ⟨cvC, nPc, nFj, hf, _⟩ := hctors j hj; ⟨cvC, nPc, nFj, hf⟩⟩
  | true =>
    have hmem_res : Core.keyOf t a ∈ Ix.Kernel.reservedBasisNames := List.mem_of_elem_eq_true hres
    have hrole_b := List.all_eq_true.mp reservedBasisNames_role_mb _ hmem_res
    obtain ⟨r, hr_ord, hkey_r⟩ : ∃ r ∈ TableInhabit.basisRoleOrder, Core.keyOf t a = .role r := by
      cases hk : Core.keyOf t a with
      | role r => rw [hk] at hrole_b; exact ⟨r, List.mem_of_elem_eq_true hrole_b, rfl⟩
      | id _ => rw [hk] at hrole_b; cases hrole_b
      | aux _ _ => rw [hk] at hrole_b; cases hrole_b
    obtain ⟨a_b, c_b, had_t, hkb, hcb_st⟩ := basisRole_in_basisStore_mr htwf hpin hr_ord
    have ha_eq : a = a_b := Core.keyOf_inj htwf (hkey_r.trans hkb.symm)
    subst ha_eq
    have hcm_eq : cm = c_b := Option.some.inj (hcm.symm.trans (hEc_bas a c_b hcb_st))
    subst hcm_eq
    have hfind_b : TableInhabit.basisEnv.find? (.role r) = some (.indInfo cv caps) := by
      rw [← env_find_eq_basisEnv_of_role hnd hpins hr_ord, ← hkey_r]; exact hfind
    obtain ⟨hmem_b, hname_b⟩ := basisEnv_find_mem hfind_b
    have hchk := List.all_eq_true.mp basisInd_meta_check (.indInfo cv caps) hmem_b
    have hcv_name : cv.name = .role r := hname_b
    obtain ⟨b₀, t₀, hdef, hadm, hpre⟩ := hpin
    have ht₀ : t₀ = RoleVal.committedDefaultRoleTable :=
      RoleVal.admitBinding_committedDefault hdef hadm
    have hpre_r : r ∈ preludeRoles :=
      List.mem_of_elem_eq_true (List.all_eq_true.mp basisRoleOrder_sub_prelude_mb r hr_ord)
    have had_eq : t.addressOf? r = RoleVal.committedDefaultRoleTable.addressOf? r := by
      rw [hpre r hpre_r, ht₀]
    have had₀ : RoleVal.committedDefaultRoleTable.addressOf? r = some a :=
      had_eq.symm.trans had_t
    dsimp only at hchk
    rw [hcv_name] at hchk; dsimp only at hchk
    rw [had₀] at hchk; dsimp only at hchk
    cases hbr_a : basisRowAt a with
    | none => rw [hbr_a] at hchk; cases hchk
    | some cm_b =>
      rw [hbr_a] at hchk; dsimp only at hchk
      have hcm_b_eq : cm_b = cm := Option.some.inj ((basisStore_of_basisRowAt hbr_a).symm.trans hcb_st)
      subst hcm_b_eq
      rw [hinfo] at hchk; dsimp only at hchk
      cases hbr_blk : basisRowAt ip.block with
      | none => rw [hbr_blk] at hchk; cases hchk
      | some cb =>
        have hblk_st : recordOf StoreInhabit.basisStore ip.block = some cb :=
          basisStore_of_basisRowAt hbr_blk
        rw [hbr_blk] at hchk; dsimp only at hchk
        cases hcb_i : cb.info with
        | muts ms =>
          rw [hcb_i] at hchk
          simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          obtain ⟨⟨⟨hip0, hms1⟩, hk0⟩, hms0⟩ := hchk
          cases hm0 : (ms[0]? : Option Ixon.MutConst) with
          | none => rw [hm0] at hms0; cases hms0
          | some m0 =>
            rw [hm0] at hms0
            cases m0 with
            | indc ind =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hms0
              obtain ⟨⟨⟨hall, hnp⟩, hctors_eq⟩, hctors_all⟩ := hms0
              have hk0_t : Core.keyOf t (Core.iprjAddr ip.block 0) = .role r := by
                cases h0 : Core.keyOf RoleVal.committedDefaultRoleTable (Core.iprjAddr ip.block 0) with
                | role r0 =>
                  rw [h0] at hk0
                  simp only [Bool.and_eq_true, beq_iff_eq] at hk0
                  have hr0 : r0 = r := hk0.2
                  subst hr0
                  exact keyOf_eq_committed_of_basisRole htwf ⟨b₀, t₀, hdef, hadm, hpre⟩
                    (List.mem_of_elem_eq_true hk0.1) h0
                | id _ => rw [h0] at hk0; cases hk0
                | aux _ _ => rw [h0] at hk0; cases hk0
              refine ⟨cb, ms, 1, hEc_bas ip.block cb hblk_st, hcb_i, Nat.zero_lt_one, by omega,
                by omega, fun i hi => ?_, fun i hi => ?_⟩
              · have hi0 : i = 0 := by omega
                subst hi0; exact ⟨fun _ => Nat.zero_lt_one, fun _ => ⟨ind, hm0⟩⟩
              · have hi0 : i = 0 := by omega
                subst hi0
                have hctors_t : caps.ctors = (List.range ind.ctors.size).map
                    (fun j => Core.keyOf t (Core.cprjAddr ip.block 0 j)) := by
                  rw [hctors_eq]
                  apply List.map_congr_left
                  intro j hj
                  have hcj := List.all_eq_true.mp hctors_all j hj
                  cases hc0 : Core.keyOf RoleVal.committedDefaultRoleTable (Core.cprjAddr ip.block 0 j) with
                  | role rj =>
                    rw [hc0] at hcj
                    simp only [Bool.and_eq_true] at hcj
                    exact (keyOf_eq_committed_of_basisRole htwf ⟨b₀, t₀, hdef, hadm, hpre⟩
                      (List.mem_of_elem_eq_true hcj.1) hc0).symm
                  | id _ => rw [hc0] at hcj; cases hcj
                  | aux _ _ => rw [hc0] at hcj; cases hcj
                refine ⟨ind, hm0, ⟨cv, caps, ?_, ?_, hnp, hctors_t⟩, fun j hj => ?_⟩
                · rw [hk0_t, ← hkey_r]; exact hfind
                · simp [hall, hk0_t]
                · have hcj := List.all_eq_true.mp hctors_all j (List.mem_range.mpr hj)
                  cases hc0 : Core.keyOf RoleVal.committedDefaultRoleTable (Core.cprjAddr ip.block 0 j) with
                  | role rj =>
                    rw [hc0] at hcj
                    simp only [Bool.and_eq_true] at hcj
                    have hrj : rj ∈ TableInhabit.basisRoleOrder := List.mem_of_elem_eq_true hcj.1
                    have hkt : Core.keyOf t (Core.cprjAddr ip.block 0 j) = .role rj :=
                      keyOf_eq_committed_of_basisRole htwf ⟨b₀, t₀, hdef, hadm, hpre⟩ hrj hc0
                    have hfb_j := hcj.2
                    cases hfj : TableInhabit.basisEnv.find? (.role rj) with
                    | none => rw [hfj] at hfb_j; cases hfb_j
                    | some ci_j =>
                      rw [hfj] at hfb_j
                      cases ci_j with
                      | ctorInfo cvC nPc nFj =>
                        exact ⟨cvC, nPc, nFj, by rw [hkt, env_find_eq_basisEnv_of_role hnd hpins hrj, hfj]⟩
                      | _ => cases hfb_j
                  | id _ => rw [hc0] at hcj; cases hcj
                  | aux _ _ => rw [hc0] at hcj; cases hcj
            | _ => cases hms0
        | _ => rw [hcb_i] at hchk; cases hchk

/-! ## Section 5: `allLevelParamsDefined` and `stripLams` binder resolution on `ClassGen` -/

private theorem allLevelParamsDefined_instantiate1 {lps : List LevelParam} {v : KExpr}
    (hv : v.allLevelParamsDefined lps = true) :
    ∀ {e : KExpr} (c : Nat), e.allLevelParamsDefined lps = true →
      (e.instantiate1 v c).allLevelParamsDefined lps = true
  | .bvar _, _, _ => by simp only [Expr.instantiate1]; split; exact hv; split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨allLevelParamsDefined_instantiate1 hv (e := f) c h.1,
      allLevelParamsDefined_instantiate1 hv (e := a) c h.2⟩
  | .lam t b _, c, h | .forallE t b _, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLevelParamsDefined_instantiate1 hv (e := t) c h.1.1,
      allLevelParamsDefined_instantiate1 hv (e := b) (c + 1) h.1.2⟩, h.2⟩
  | .letE t u b _, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLevelParamsDefined_instantiate1 hv (e := t) c h.1.1,
      allLevelParamsDefined_instantiate1 hv (e := u) c h.1.2⟩,
      allLevelParamsDefined_instantiate1 hv (e := b) (c + 1) h.2⟩
  | .proj _ _ e, c, h => allLevelParamsDefined_instantiate1 hv (e := e) c h

private theorem allLevelParamsDefined_liftLooseBVars {lps : List LevelParam} (s : Nat) :
    ∀ {e : KExpr} (c : Nat), e.allLevelParamsDefined lps = true →
      (e.liftLooseBVars s c).allLevelParamsDefined lps = true
  | .bvar _, _, _ => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨allLevelParamsDefined_liftLooseBVars s (e := f) c h.1,
      allLevelParamsDefined_liftLooseBVars s (e := a) c h.2⟩
  | .lam t b _, c, h | .forallE t b _, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLevelParamsDefined_liftLooseBVars s (e := t) c h.1.1,
      allLevelParamsDefined_liftLooseBVars s (e := b) (c + 1) h.1.2⟩, h.2⟩
  | .letE t u b _, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLevelParamsDefined_liftLooseBVars s (e := t) c h.1.1,
      allLevelParamsDefined_liftLooseBVars s (e := u) c h.1.2⟩,
      allLevelParamsDefined_liftLooseBVars s (e := b) (c + 1) h.2⟩
  | .proj _ _ e, c, h => allLevelParamsDefined_liftLooseBVars s (e := e) c h

private theorem allLevelParamsDefined_instantiate1Lift {lps : List LevelParam} {v : KExpr}
    (hv : v.allLevelParamsDefined lps = true) :
    ∀ {e : KExpr} (c : Nat), e.allLevelParamsDefined lps = true →
      (e.instantiate1Lift v c).allLevelParamsDefined lps = true
  | .bvar _, c, _ => by
    simp only [Expr.instantiate1Lift]; split
    · exact allLevelParamsDefined_liftLooseBVars c 0 hv
    · split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨allLevelParamsDefined_instantiate1Lift hv (e := f) c h.1,
      allLevelParamsDefined_instantiate1Lift hv (e := a) c h.2⟩
  | .lam t b _, c, h | .forallE t b _, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLevelParamsDefined_instantiate1Lift hv (e := t) c h.1.1,
      allLevelParamsDefined_instantiate1Lift hv (e := b) (c + 1) h.1.2⟩, h.2⟩
  | .letE t u b _, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLevelParamsDefined_instantiate1Lift hv (e := t) c h.1.1,
      allLevelParamsDefined_instantiate1Lift hv (e := u) c h.1.2⟩,
      allLevelParamsDefined_instantiate1Lift hv (e := b) (c + 1) h.2⟩
  | .proj _ _ e, c, h => allLevelParamsDefined_instantiate1Lift hv (e := e) c h

private theorem allLevelParamsDefined_mkAppN {lps : List LevelParam} :
    ∀ {f : KExpr} {args : List KExpr},
      f.allLevelParamsDefined lps = true →
      (∀ a ∈ args, a.allLevelParamsDefined lps = true) →
      (Expr.mkAppN f args).allLevelParamsDefined lps = true
  | _, [], hf, _ => hf
  | f, a :: rest, hf, hargs =>
    allLevelParamsDefined_mkAppN (args := rest)
      (by simp [Expr.allLevelParamsDefined, hf, hargs a (List.mem_cons_self ..)])
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

private theorem allLevelParamsDefined_getAppArgs {lps : List LevelParam} :
    ∀ {e : KExpr}, e.allLevelParamsDefined lps = true →
      ∀ a ∈ e.getAppArgs, a.allLevelParamsDefined lps = true
  | .app f a, h, x, hx => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact allLevelParamsDefined_getAppArgs (e := f) h.1 x hx
    · rw [List.mem_singleton.mp hx]; exact h.2
  | .bvar _, _, _, hx | .fvar _ _, _, _, hx | .sort _, _, _, hx | .const _ _, _, _, hx
  | .lam _ _ _, _, _, hx | .forallE _ _ _, _, _, hx | .letE _ _ _ _, _, _, hx
  | .lit _, _, _, hx | .proj _ _ _, _, _, hx => by simp [Expr.getAppArgs] at hx

private theorem allLevelParamsDefined_openPisAtFvars {lps : List LevelParam} :
    ∀ (n d : Nat) {e rest : KExpr} {fvs : List KExpr},
      e.allLevelParamsDefined lps = true →
      openPisAtFvars n e d = some (fvs, rest) →
      (∀ fv ∈ fvs, fv.allLevelParamsDefined lps = true) ∧ rest.allLevelParamsDefined lps = true
  | 0, _, _, _, _, he, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ hm => (by cases hm), he⟩
  | n + 1, d, .forallE dom body _, _, _, he, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
    simp only [openPisAtFvars] at h
    cases hop : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hop] at h; cases h
    | some p =>
      rw [hop] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hinst : (body.instantiate1 (.fvar d dom)).allLevelParamsDefined lps = true :=
        allLevelParamsDefined_instantiate1 (v := .fvar d dom) he.1.1 0 he.1.2
      obtain ⟨hfvs, hrest⟩ := allLevelParamsDefined_openPisAtFvars n (d + 1) hinst hop
      refine ⟨fun fv hfv => ?_, hrest⟩
      rcases List.mem_cons.mp hfv with rfl | hfv'
      · exact he.1.1
      · exact hfvs fv hfv'
  | _ + 1, _, .bvar _, _, _, _, h | _ + 1, _, .fvar _ _, _, _, _, h
  | _ + 1, _, .sort _, _, _, _, h | _ + 1, _, .const _ _, _, _, _, h
  | _ + 1, _, .app _ _, _, _, _, h | _ + 1, _, .lam _ _ _, _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, _, h | _ + 1, _, .lit _, _, _, _, h
  | _ + 1, _, .proj _ _ _, _, _, _, h => by cases h

private theorem allLevelParamsDefined_instPisWith {lps : List LevelParam} :
    ∀ {args : List KExpr} {e r : KExpr},
      e.allLevelParamsDefined lps = true →
      (∀ a ∈ args, a.allLevelParamsDefined lps = true) →
      Ix.Kernel.instPisWith args e = some r →
      r.allLevelParamsDefined lps = true
  | [], _, _, he, _, h => by cases h; exact he
  | a :: rest, .forallE _ b _, _, he, hargs, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
    exact allLevelParamsDefined_instPisWith
      (allLevelParamsDefined_instantiate1 (hargs a (List.mem_cons_self ..)) 0 he.1.2)
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx)) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h
  | _ :: _, .sort _, _, _, _, h | _ :: _, .const _ _, _, _, _, h
  | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, h => by cases h

private theorem allLevelParamsDefined_targetPiDomsWith {lps : List LevelParam} :
    ∀ {fvs : List KExpr} {e : KExpr} {ws : List KExpr},
      e.allLevelParamsDefined lps = true →
      (∀ fv ∈ fvs, fv.allLevelParamsDefined lps = true) →
      Ix.Kernel.targetPiDomsWith fvs e = some ws →
      ∀ w ∈ ws, w.allLevelParamsDefined lps = true
  | [], _, _, _, _, h, _, hw => by cases h; cases hw
  | fv :: rest, .forallE dom body _, _, he, hfvs, h, w, hw => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
    simp only [Ix.Kernel.targetPiDomsWith] at h
    cases hrest : Ix.Kernel.targetPiDomsWith rest (body.instantiate1 fv) with
    | none => rw [hrest] at h; cases h
    | some ws' =>
      rw [hrest] at h; simp only [Functor.map, Option.map_some, Option.some.injEq] at h; subst h
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact he.1.1
      · exact allLevelParamsDefined_targetPiDomsWith
          (allLevelParamsDefined_instantiate1 (hfvs fv (List.mem_cons_self ..)) 0 he.1.2)
          (fun x hx => hfvs x (List.mem_cons_of_mem _ hx)) hrest w hw'
  | _ :: _, .bvar _, _, _, _, h, _, _ | _ :: _, .fvar _ _, _, _, _, h, _, _
  | _ :: _, .sort _, _, _, _, h, _, _ | _ :: _, .const _ _, _, _, _, h, _, _
  | _ :: _, .app _ _, _, _, _, h, _, _ | _ :: _, .lam _ _ _, _, _, _, h, _, _
  | _ :: _, .letE _ _ _ _, _, _, _, h, _, _ | _ :: _, .lit _, _, _, _, h, _, _
  | _ :: _, .proj _ _ _, _, _, _, h, _, _ => by cases h

private theorem constsResolve_mkAppN_mb {env : Env .anon} :
    ∀ {f : KExpr} {args : List KExpr},
      f.constsResolve env = true →
      (∀ a ∈ args, a.constsResolve env = true) →
      (Expr.mkAppN f args).constsResolve env = true
  | _, [], hf, _ => hf
  | f, a :: rest, hf, hargs =>
    constsResolve_mkAppN_mb (args := rest)
      (by simp [Expr.constsResolve, hf, hargs a (List.mem_cons_self ..)])
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

private theorem constsResolve_getAppArgs_mb {env : Env .anon} :
    ∀ {e : KExpr}, e.constsResolve env = true →
      ∀ a ∈ e.getAppArgs, a.constsResolve env = true
  | .app f a, h, x, hx => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact constsResolve_getAppArgs_mb (e := f) h.1 x hx
    · rw [List.mem_singleton.mp hx]; exact h.2
  | .bvar _, _, _, hx | .fvar _ _, _, _, hx | .sort _, _, _, hx | .const _ _, _, _, hx
  | .lam _ _ _, _, _, hx | .forallE _ _ _, _, _, hx | .letE _ _ _ _, _, _, hx
  | .lit _, _, _, hx | .proj _ _ _, _, _, hx => by simp [Expr.getAppArgs] at hx

private theorem constsResolve_liftLooseBVars_mb {env : Env .anon} (s : Nat) :
    ∀ {e : KExpr} (c : Nat), e.constsResolve env = true →
      (e.liftLooseBVars s c).constsResolve env = true
  | .bvar _, _, _ => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, c, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨constsResolve_liftLooseBVars_mb s (e := f) c h.1,
      constsResolve_liftLooseBVars_mb s (e := a) c h.2⟩
  | .lam t b _, c, h | .forallE t b _, c, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨constsResolve_liftLooseBVars_mb s (e := t) c h.1,
      constsResolve_liftLooseBVars_mb s (e := b) (c + 1) h.2⟩
  | .letE t u b _, c, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨⟨constsResolve_liftLooseBVars_mb s (e := t) c h.1.1,
      constsResolve_liftLooseBVars_mb s (e := u) c h.1.2⟩,
      constsResolve_liftLooseBVars_mb s (e := b) (c + 1) h.2⟩
  | .proj _ _ e, c, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨h.1, constsResolve_liftLooseBVars_mb s (e := e) c h.2⟩

private theorem constsResolve_instantiate1Lift_mb {env : Env .anon} {v : KExpr}
    (hv : v.constsResolve env = true) :
    ∀ {e : KExpr} (c : Nat), e.constsResolve env = true →
      (e.instantiate1Lift v c).constsResolve env = true
  | .bvar _, c, _ => by
    simp only [Expr.instantiate1Lift]; split
    · exact constsResolve_liftLooseBVars_mb c 0 hv
    · split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, c, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨constsResolve_instantiate1Lift_mb hv (e := f) c h.1,
      constsResolve_instantiate1Lift_mb hv (e := a) c h.2⟩
  | .lam t b _, c, h | .forallE t b _, c, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨constsResolve_instantiate1Lift_mb hv (e := t) c h.1,
      constsResolve_instantiate1Lift_mb hv (e := b) (c + 1) h.2⟩
  | .letE t u b _, c, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨⟨constsResolve_instantiate1Lift_mb hv (e := t) c h.1.1,
      constsResolve_instantiate1Lift_mb hv (e := u) c h.1.2⟩,
      constsResolve_instantiate1Lift_mb hv (e := b) (c + 1) h.2⟩
  | .proj _ _ e, c, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.instantiate1Lift, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨h.1, constsResolve_instantiate1Lift_mb hv (e := e) c h.2⟩

private theorem constsResolve_instantiate1_mb {env : Env .anon} {v : KExpr}
    (hv : v.constsResolve env = true) :
    ∀ {e : KExpr} (c : Nat), e.constsResolve env = true →
      (e.instantiate1 v c).constsResolve env = true
  | .bvar _, _, _ => by simp only [Expr.instantiate1]; split; exact hv; split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, c, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨constsResolve_instantiate1_mb hv (e := f) c h.1,
      constsResolve_instantiate1_mb hv (e := a) c h.2⟩
  | .lam t b _, c, h | .forallE t b _, c, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨constsResolve_instantiate1_mb hv (e := t) c h.1,
      constsResolve_instantiate1_mb hv (e := b) (c + 1) h.2⟩
  | .letE t u b _, c, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨⟨constsResolve_instantiate1_mb hv (e := t) c h.1.1,
      constsResolve_instantiate1_mb hv (e := u) c h.1.2⟩,
      constsResolve_instantiate1_mb hv (e := b) (c + 1) h.2⟩
  | .proj _ _ e, c, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨h.1, constsResolve_instantiate1_mb hv (e := e) c h.2⟩

private theorem constsResolve_openPisAtFvars_mb {env : Env .anon} :
    ∀ (n d : Nat) {e rest : KExpr} {fvs : List KExpr},
      e.constsResolve env = true →
      openPisAtFvars n e d = some (fvs, rest) →
      (∀ fv ∈ fvs, fv.fvarTypeD.constsResolve env = true) ∧ rest.constsResolve env = true
  | 0, _, _, _, _, he, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ hm => (by cases hm), he⟩
  | n + 1, d, .forallE dom body _, _, _, he, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at he
    simp only [openPisAtFvars] at h
    cases hop : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hop] at h; cases h
    | some p =>
      rw [hop] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hinst : (body.instantiate1 (.fvar d dom)).constsResolve env = true :=
        constsResolve_instantiate1_mb (v := .fvar d dom) he.1 0 he.2
      obtain ⟨hfvs, hrest⟩ := constsResolve_openPisAtFvars_mb n (d + 1) hinst hop
      refine ⟨fun fv hfv => ?_, hrest⟩
      rcases List.mem_cons.mp hfv with rfl | hfv'
      · exact he.1
      · exact hfvs fv hfv'
  | _ + 1, _, .bvar _, _, _, _, h | _ + 1, _, .fvar _ _, _, _, _, h
  | _ + 1, _, .sort _, _, _, _, h | _ + 1, _, .const _ _, _, _, _, h
  | _ + 1, _, .app _ _, _, _, _, h | _ + 1, _, .lam _ _ _, _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, _, h | _ + 1, _, .lit _, _, _, _, h
  | _ + 1, _, .proj _ _ _, _, _, _, h => by cases h

private theorem constsResolve_closeTelescope_zero_inv {env : Env .anon}
    (bs : List (KExpr × BinderMeta)) (body : KExpr)
    (h : (Ix.Kernel.closeTelescope bs 0 body).constsResolve env = true) :
    ∀ i (hi : i < bs.length), ((bs[i]'hi).1.abstractRange 0 i 0).constsResolve env = true := by
  rw [Decl.closeTelescope_zero_eq] at h
  have haux : ∀ (k : Nat) (l : List (KExpr × BinderMeta)) (acc : KExpr),
      ((l.zipIdx k).foldr (fun p acc => .forallE (p.1.1.abstractRange 0 p.2 0) acc p.1.2) acc).constsResolve env = true →
      ∀ j (hj : j < l.length), ((l[j]'hj).1.abstractRange 0 (k + j) 0).constsResolve env = true := by
    intro k l
    induction l generalizing k with
    | nil => intro _ _ j hj; cases hj
    | cons hd tl ih =>
      intro acc h' j hj
      simp only [List.zipIdx_cons, List.foldr_cons, Expr.constsResolve, Bool.and_eq_true] at h'
      cases j with
      | zero => simpa using h'.1
      | succ j' =>
        have hstep := ih (k + 1) acc h'.2 j' (Nat.lt_of_succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm 1] using hstep
  intro i hi
  simpa using haux 0 bs (body.abstractRange 0 bs.length 0) h i hi

private theorem levelMaxOffsets_allParamsDefined_mb {ps : List LevelParam} {a b : KLevel}
    (ha : a.allParamsDefined ps = true) (hb : b.allParamsDefined ps = true) :
    (levelMaxOffsets a b).allParamsDefined ps = true := by
  unfold levelMaxOffsets; dsimp only
  split
  · split <;> assumption
  · simp [Level.allParamsDefined, ha, hb]

private theorem levelMaxGo_allParamsDefined_mb {ps : List LevelParam} {a b : KLevel}
    (ha : a.allParamsDefined ps = true) (hb : b.allParamsDefined ps = true) :
    (levelMaxGo a b).allParamsDefined ps = true := by
  unfold levelMaxGo
  split
  · exact ha
  · have hrest : (if levelMaxSubsumes b a = true then b
        else if levelMaxSubsumes a b = true then a else levelMaxOffsets a b).allParamsDefined ps = true := by
      split_ifs
      · exact hb
      · exact ha
      · exact levelMaxOffsets_allParamsDefined_mb ha hb
    cases a <;> cases b <;> first | exact ha | exact hb | exact hrest

private theorem levelMax_allParamsDefined_mb {ps : List LevelParam} {a b : KLevel}
    (ha : a.allParamsDefined ps = true) (hb : b.allParamsDefined ps = true) :
    (levelMax a b).allParamsDefined ps = true := by
  unfold levelMax
  cases levelExplicitVal a <;> cases levelExplicitVal b
  · exact levelMaxGo_allParamsDefined_mb ha hb
  · exact levelMaxGo_allParamsDefined_mb ha hb
  · exact levelMaxGo_allParamsDefined_mb ha hb
  · dsimp only; split_ifs <;> assumption

private theorem levelIMax_allParamsDefined_mb {ps : List LevelParam} {a b : KLevel}
    (ha : a.allParamsDefined ps = true) (hb : b.allParamsDefined ps = true) :
    (levelIMax a b).allParamsDefined ps = true := by
  unfold levelIMax
  cases b with
  | zero => rfl
  | succ _ => exact levelMax_allParamsDefined_mb ha hb
  | max _ _ | imax _ _ | param _ =>
    dsimp only
    split
    · exact levelMax_allParamsDefined_mb ha hb
    · cases a with
      | zero => exact hb
      | succ _ | max _ _ | imax _ _ | param _ =>
        dsimp only; split
        · exact ha
        · change (Level.allParamsDefined ps _ && Level.allParamsDefined ps _) = true
          rw [ha, hb]; rfl

private theorem substLevel_allParamsDefined_mb {ps : List LevelParam} {us : List KLevel}
    (hus : ∀ u ∈ us, u.allParamsDefined ps = true) :
    ∀ {l : KLevel}, l.allParamsDefined (List.range us.length) = true →
      (substLevel l us).allParamsDefined ps = true
  | .zero, _ => rfl
  | .succ u, h => by
    simp only [Level.allParamsDefined] at h
    exact substLevel_allParamsDefined_mb hus (l := u) h
  | .max a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact levelMax_allParamsDefined_mb (substLevel_allParamsDefined_mb hus (l := a) h.1)
      (substLevel_allParamsDefined_mb hus (l := b) h.2)
  | .imax a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact levelIMax_allParamsDefined_mb (substLevel_allParamsDefined_mb hus (l := a) h.1)
      (substLevel_allParamsDefined_mb hus (l := b) h.2)
  | .param i, h => by
    simp only [Level.allParamsDefined] at h
    have hi : i < us.length := List.mem_range.mp (List.contains_iff_mem.mp h)
    simp only [substLevel, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hus (us[i]'hi) (List.getElem_mem hi)

private theorem allLevelParamsDefined_nil_mono {lps : List LevelParam} :
    ∀ {e : KExpr}, e.allLevelParamsDefined [] = true → e.allLevelParamsDefined lps = true := by
  have hl : ∀ l : Level, l.allParamsDefined [] = true → l.allParamsDefined lps = true := by
    intro l; induction l with
    | zero => intro _; rfl
    | succ a iha => intro h; exact iha h
    | max a b iha ihb | imax a b iha ihb =>
      intro h; simp only [Level.allParamsDefined, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
    | param p => intro h; simp [Level.allParamsDefined] at h
  have hpw : ∀ pw : Ix.Kernel.PropWhen, pw.paramsDefined [] = true → pw.paramsDefined lps = true := by
    intro pw h
    have hsub := Ix.Kernel.Level.substPW_paramsDefined (ks := []) (us := []) (ps' := lps)
      rfl (fun _ hm => by cases hm) h
    have hid : Ix.Kernel.Level.substPW [] [] pw = pw :=
      Ix.Kernel.PropWhen.eq_of_holds fun _ => by rw [Ix.Kernel.Level.holds_substPW]; rfl
    simpa [hid] using hsub
  intro e
  induction e with
  | bvar _ | lit _ => intro _; rfl
  | fvar _ _ ih => intro h; exact ih h
  | sort u => exact hl u
  | const _ vs =>
    intro h; simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h ⊢
    intro v hv; exact hl v (h v hv)
  | app _ _ ihf iha =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ m iht ihb | forallE _ _ m iht ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihb h.1.2⟩, hpw m.pw h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj _ _ _ ih => intro h; exact ih h

private theorem allLevelParamsDefined_exprInstLevels_mb {lps : List LevelParam} {us : List Level}
    (hus : ∀ u ∈ us, u.allParamsDefined lps = true) :
    ∀ {e : KExpr}, e.allLevelParamsDefined (List.range us.length) = true →
      (exprInstLevels us e).allLevelParamsDefined lps = true := by
  intro e he
  have hwalk : ∀ (e₀ : KExpr), e₀.allLevelParamsDefined (List.range us.length) = true →
      (exprInstLevelsWalk us e₀).allLevelParamsDefined lps = true := by
    intro e₀
    induction e₀ with
    | bvar _ | lit _ => intro _; rfl
    | fvar _ _ ih => intro h; exact ih h
    | sort u => intro h; exact substLevel_allParamsDefined_mb hus h
    | const _ vs =>
      intro h
      simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
      simp only [exprInstLevelsWalk, substLevelList, Expr.allLevelParamsDefined, List.all_eq_true, List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      exact substLevel_allParamsDefined_mb hus (h v hv)
    | app _ _ ihf iha =>
      intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp [exprInstLevelsWalk, Expr.allLevelParamsDefined, ihf h.1, iha h.2]
    | lam _ _ m iht ihb | forallE _ _ m iht ihb =>
      intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp only [exprInstLevelsWalk, Expr.allLevelParamsDefined, Bool.and_eq_true]
      exact ⟨⟨iht h.1.1, ihb h.1.2⟩, Ix.Kernel.Level.substPW_paramsDefined (by simp) hus h.2⟩
    | letE _ _ _ _ iht ihv ihb =>
      intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp [exprInstLevelsWalk, Expr.allLevelParamsDefined, iht h.1.1, ihv h.1.2, ihb h.2]
    | proj _ _ _ ih => intro h; exact ih h
  unfold exprInstLevels
  split
  · rename_i hemp
    have hnil : us = [] := List.isEmpty_iff.mp hemp
    rw [hnil] at he
    exact allLevelParamsDefined_nil_mono he
  · exact hwalk e he

/-- Joint `constsResolve` + `allLevelParamsDefined` preservation through `hnfSpine`. -/
theorem hnfSpine_constsResolve_allLevelParamsDefined {V : ReconView} {env : Env .anon}
    {lps : List LevelParam}
    (hUnf : ∀ k us v, (env.find? k).isSome = true →
      (∀ u ∈ us, u.allParamsDefined lps = true) →
      V.unfold k us = some (some v) →
      v.constsResolve env = true ∧ v.allLevelParamsDefined lps = true) :
    ∀ {n : Nat} {e : KExpr} {sp : List KExpr} {r : KExpr},
      e.constsResolve env = true → e.allLevelParamsDefined lps = true →
      (∀ a ∈ sp, a.constsResolve env = true ∧ a.allLevelParamsDefined lps = true) →
      hnfSpine V n e sp = some r →
      r.constsResolve env = true ∧ r.allLevelParamsDefined lps = true
  | 0, _, _, _, _, _, _, h => by simp [hnfSpine] at h
  | n + 1, e, sp, r, hKe, hLe, hsp, h => by
    cases e with
    | bvar _ | fvar _ _ | sort _ | lit _ | forallE _ _ _ | letE _ _ _ _ =>
      simp only [hnfSpine, Option.some.injEq] at h; subst h
      exact ⟨constsResolve_mkAppN_mb hKe (fun x hx => (hsp x hx).1),
        allLevelParamsDefined_mkAppN hLe (fun x hx => (hsp x hx).2)⟩
    | app f a =>
      simp only [Expr.constsResolve, Expr.allLevelParamsDefined, Bool.and_eq_true] at hKe hLe
      simp only [hnfSpine] at h
      exact hnfSpine_constsResolve_allLevelParamsDefined hUnf hKe.1 hLe.1
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hKe.2, hLe.2⟩
          · exact hsp x hx') h
    | const k us =>
      simp only [hnfSpine] at h
      cases hu : V.unfold k us with
      | none => rw [hu] at h; cases h
      | some opt =>
        rw [hu] at h
        cases opt with
        | none =>
          simp only [Option.some.injEq] at h; subst h
          exact ⟨constsResolve_mkAppN_mb hKe (fun x hx => (hsp x hx).1),
            allLevelParamsDefined_mkAppN hLe (fun x hx => (hsp x hx).2)⟩
        | some v =>
          have hus : ∀ u ∈ us, u.allParamsDefined lps = true := List.all_eq_true.mp hLe
          obtain ⟨hKv, hLv⟩ := hUnf k us v hKe hus hu
          exact hnfSpine_constsResolve_allLevelParamsDefined hUnf hKv hLv hsp h
    | lam _ body _ =>
      simp only [Expr.constsResolve, Expr.allLevelParamsDefined, Bool.and_eq_true] at hKe hLe
      cases sp with
      | nil =>
        simp only [hnfSpine, Option.some.injEq] at h; subst h
        exact ⟨by simp [Expr.constsResolve, hKe.1, hKe.2],
          by simp [Expr.allLevelParamsDefined, hLe.1.1, hLe.1.2, hLe.2]⟩
      | cons a rest =>
        simp only [hnfSpine] at h
        have ha := hsp a (List.mem_cons_self ..)
        exact hnfSpine_constsResolve_allLevelParamsDefined hUnf
          (constsResolve_instantiate1Lift_mb ha.1 0 hKe.2)
          (allLevelParamsDefined_instantiate1Lift ha.2 0 hLe.1.2)
          (fun x hx => hsp x (List.mem_cons_of_mem a hx)) h
    | proj s i e =>
      simp only [Expr.constsResolve, Bool.and_eq_true] at hKe
      simp only [hnfSpine] at h
      cases hinner : hnfSpine V n e [] with
      | none => rw [hinner] at h; cases h
      | some e' =>
        rw [hinner] at h; dsimp only at h
        obtain ⟨hKe', hLe'⟩ :=
          hnfSpine_constsResolve_allLevelParamsDefined hUnf hKe.2 hLe (fun _ hx => by cases hx) hinner
        cases hp : projStep V s i e' with
        | none => rw [hp] at h; cases h
        | some opt =>
          rw [hp] at h
          cases opt with
          | none =>
            simp only [Option.some.injEq] at h; subst h
            exact ⟨constsResolve_mkAppN_mb (by simp [Expr.constsResolve, hKe.1, hKe'])
                (fun x hx => (hsp x hx).1),
              allLevelParamsDefined_mkAppN hLe' (fun x hx => (hsp x hx).2)⟩
          | some val =>
            have hval : val ∈ e'.getAppArgs := by
              unfold projStep at hp
              cases hfn : e'.getAppFn with
              | const k cus =>
                rw [hfn] at hp; dsimp only at hp
                cases ha : V.addr k with
                | none => rw [ha] at hp; cases hp
                | some ca =>
                  rw [ha] at hp; dsimp only at hp
                  cases hco : V.ctorOf ca with
                  | none => rw [hco] at hp; cases hp
                  | some optc =>
                    rw [hco] at hp
                    cases optc with
                    | none => cases hp
                    | some cd =>
                      cases hsa : V.addr s with
                      | none => rw [hsa] at hp; cases hp
                      | some sa =>
                        rw [hsa] at hp; dsimp only at hp
                        cases hsi : V.ind sa with
                        | none => rw [hsi] at hp; cases hp
                        | some opts =>
                          rw [hsi] at hp
                          cases opts with
                          | none => cases hp
                          | some sd =>
                            dsimp only at hp
                            split at hp
                            · cases hmd : V.modeled sd.blk with
                              | none => rw [hmd] at hp; cases hp
                              | some bm =>
                                rw [hmd] at hp
                                cases bm with
                                | true => cases hp
                                | false =>
                                  dsimp only at hp
                                  split at hp
                                  · injection hp with hget
                                    exact List.mem_of_getElem? hget
                                  · cases hp
                            · cases hp
              | _ => rw [hfn] at hp; cases hp
            exact hnfSpine_constsResolve_allLevelParamsDefined hUnf
              (constsResolve_getAppArgs_mb hKe' val hval)
              (allLevelParamsDefined_getAppArgs hLe' val hval) hsp h

/-- Joint `constsResolve` + `allLevelParamsDefined` preservation through `whnfTele`. -/
theorem whnfTele_constsResolve_allLevelParamsDefined {V : ReconView} {env : Env .anon}
    {lps : List LevelParam}
    (hUnf : ∀ k us v, (env.find? k).isSome = true →
      (∀ u ∈ us, u.allParamsDefined lps = true) →
      V.unfold k us = some (some v) →
      v.constsResolve env = true ∧ v.allLevelParamsDefined lps = true) (f : Nat) :
    ∀ {n : Nat} {e r : KExpr},
      e.constsResolve env = true → e.allLevelParamsDefined lps = true →
      whnfTele V f n e = some r →
      r.constsResolve env = true ∧ r.allLevelParamsDefined lps = true
  | 0, _, _, _, _, h => by simp [whnfTele] at h
  | n + 1, e, r, hKe, hLe, h => by
    simp only [whnfTele] at h
    cases hh : hnf V f e with
    | none => rw [hh] at h; cases h
    | some w =>
      rw [hh] at h; dsimp only at h
      obtain ⟨hKw, hLw⟩ :=
        hnfSpine_constsResolve_allLevelParamsDefined hUnf hKe hLe (fun _ hx => by cases hx) hh
      cases hi : isForall w with
      | none => rw [hi] at h; injection h with h; subst h; exact ⟨hKw, hLw⟩
      | some p =>
        rw [hi] at h; dsimp only at h
        cases w with
        | forallE d b m =>
          simp only [isForall, Option.some.injEq] at hi; subst hi
          simp only [Expr.constsResolve, Expr.allLevelParamsDefined, Bool.and_eq_true] at hKw hLw
          cases hb : whnfTele V f n b with
          | none => rw [hb] at h; cases h
          | some b' =>
            rw [hb] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
            obtain ⟨hKb', hLb'⟩ :=
              whnfTele_constsResolve_allLevelParamsDefined hUnf f hKw.2 hLw.1.2 hb
            exact ⟨by simp [Expr.constsResolve, hKw.1, hKb'],
              by simp [Expr.allLevelParamsDefined, hLw.1.1, hLb', hLw.2]⟩
        | _ => simp [isForall] at hi

/-- Unfold `constsResolve` + `allLevelParamsDefined` directly from `StoreLevelsOk` (`defnValLoaded` /
`dPrjValLoaded`) and `unfold_constsResolve_of_prov_mr`. -/
theorem unfold_constsResolve_allLevelParamsDefined_of_prov_mr {t : Ix.Kernel.RoleTable}
    {E₀ R_use : Ixon.Env} {env : Env .anon} {lps : List LevelParam}
    (htwf : t.wf = true) (hpin : PreludePinned t)
    (hwf : Ix.Kernel.EnvWF env)
    (hR_agree : ∀ y c₁ c₂, recordOf R_use y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hR_blob : ∀ y b, E₀.blobs.get? y = some b → R_use.blobs.get? y = some b)
    (hR_bas : ∀ a c', recordOf StoreInhabit.basisStore a = some c' → recordOf R_use a = some c')
    (hR_env : ∀ x : _root_.Address, (env.find? (Core.keyOf t x)).isSome = true → Held R_use x)
    (hR_lv : StoreLevelsOk t E₀ (Held R_use))
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a ci) :
    ∀ k us v, (env.find? k).isSome = true →
      (∀ u ∈ us, u.allParamsDefined lps = true) →
      (ReconView.ofStore t E₀).unfold k us = some (some v) →
      v.constsResolve env = true ∧ v.allLevelParamsDefined lps = true := by
  intro k us v hfound hus hunf
  have hK := unfold_constsResolve_of_prov_mr htwf hpin hwf hR_agree hR_blob hR_bas hprov k us v hfound hunf
  refine ⟨hK, ?_⟩
  unfold ReconView.ofStore unfoldAt at hunf
  dsimp only at hunf
  cases hka : keyAddr t k with
  | none => rw [hka] at hunf; cases hunf
  | some a =>
    rw [hka] at hunf; dsimp only at hunf
    have ha_held : Held R_use a := by
      cases hk : k with
      | role r =>
        rw [hk] at hfound
        simp only [hk, keyAddr] at hka
        exact hR_env a (by rw [Core.keyOf_of_addressOf htwf hka]; exact hfound)
      | id x =>
        rw [hk] at hfound
        simp only [hk, keyAddr, Option.some.injEq] at hka; subst hka
        obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hfound
        have hname : ci.name = .id x := Ix.Kernel.Semantics.Env.find?_name hci
        have hmem_cl : ci ∈ (claimedEnv env).consts := by
          rw [claimedEnv, List.mem_filter]
          exact ⟨Ix.Kernel.Semantics.Env.find?_mem hci, by simp [isModelAux, hname]⟩
        rcases hprov ci hmem_cl with ⟨tbl, rfl⟩ | hpb | ⟨a', -, ci₀, hr₀, hst⟩
        · simp [ConstantInfo.name, ConstantInfo.toConstantVal, Ix.Kernel.projTableName] at hname
        · have hdec : ([Ix.Kernel.BasisKind.eqK, .natK, .punitK, .emptyK, .falseK, .quotK] :
              List BasisKind).all (fun kind =>
              (kind.declsA : List (ConstantInfo .anon)).all fun c => match c.name with
                | .role _ => true | _ => false) = true := by decide +kernel
          obtain ⟨kind, hm⟩ := hpb
          have hk_all : kind ∈ ([BasisKind.eqK, .natK, .punitK, .emptyK, .falseK, .quotK]) := by
            cases kind <;> decide
          have hok := List.all_eq_true.mp (List.all_eq_true.mp hdec kind hk_all) ci hm
          rw [hname] at hok; cases hok
        · have hkn : ci₀.name = Core.keyOf t a' := readsIn_name hr₀
          have hkey_eq : Core.keyOf t a' = .id x := hkn.symm.trans (hst.name_eq.symm.trans hname)
          have hkx : Core.keyOf t x = .id x := by
            change Consistency.keyOf t a' = .id x at hkey_eq
            change Consistency.keyOf t x = .id x
            unfold Consistency.keyOf at hkey_eq ⊢
            cases hf : t.bound.find? (·.2 == a') with
            | none => rw [hf] at hkey_eq; injection hkey_eq with ha'; subst ha'; rw [hf]
            | some _ => rw [hf] at hkey_eq; cases hkey_eq
          exact hR_env x (by rw [hkx]; exact hfound)
      | aux _ _ => simp [hk, keyAddr] at hka
    cases hdef : defnAt t E₀ a with
    | none => rw [hdef] at hunf; cases hunf
    | some opt =>
      rw [hdef] at hunf
      cases opt with
      | none => cases hunf
      | some pd =>
        rcases pd with ⟨n_d, w_d⟩
        dsimp only at hunf
        split at hunf
        · rename_i hlen
          injection hunf with h1; injection h1 with hv_eq; subst hv_eq
          have hw_lpd : w_d.allLevelParamsDefined (List.range n_d) = true := by
            unfold defnAt at hdef
            cases hca : recordOf E₀ a with
            | none => rw [hca] at hdef; cases hdef
            | some ca =>
              rw [hca] at hdef; dsimp only at hdef
              cases hinfo : ca.info with
              | defn d =>
                rw [hinfo] at hdef; dsimp only at hdef
                cases hdk : d.kind with
                | defn =>
                  rw [hdk] at hdef; dsimp only at hdef
                  cases hld : loadedAt t (fun x => E₀.blobs.get? x) ca (soloSelf t a) d.lvls.toNat 1 d.value with
                  | none => rw [hld] at hdef; cases hdef
                  | some w =>
                    rw [hld] at hdef
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdef
                    obtain ⟨rfl, rfl⟩ := hdef
                    exact hR_lv.defnValLoaded a ca d w ha_held hca hinfo hdk hld
                | _ => rw [hdk] at hdef; cases hdef
              | dPrj p =>
                rw [hinfo] at hdef; dsimp only at hdef
                cases hcb : recordOf E₀ p.block with
                | none => rw [hcb] at hdef; cases hdef
                | some cb =>
                  rw [hcb] at hdef; dsimp only at hdef
                  cases hmuts : cb.info with
                  | muts ms =>
                    rw [hmuts] at hdef; dsimp only at hdef
                    cases hm : ms[p.idx.toNat]? with
                    | none => rw [hm] at hdef; cases hdef
                    | some m =>
                      rw [hm] at hdef
                      cases m with
                      | defn d =>
                        dsimp only at hdef
                        cases hdk : d.kind with
                        | defn =>
                          rw [hdk] at hdef; dsimp only at hdef
                          cases hld : loadedAt t (fun x => E₀.blobs.get? x) cb
                              (blockSelf t p.block ms) d.lvls.toNat
                              (mutsRoot ms p.idx.toNat + 1) d.value with
                          | none => rw [hld] at hdef; cases hdef
                          | some w =>
                            rw [hld] at hdef
                            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdef
                            obtain ⟨rfl, rfl⟩ := hdef
                            exact hR_lv.dPrjValLoaded a ca p cb ms d w ha_held hca hinfo hcb hmuts hm hdk hld
                        | _ => rw [hdk] at hdef; cases hdef
                      | _ => cases hdef
                  | _ => rw [hmuts] at hdef; cases hdef
              | _ => rw [hinfo] at hdef; cases hdef
          rw [← hlen] at hw_lpd
          exact allLevelParamsDefined_exprInstLevels_mb hus hw_lpd
        · cases hunf

private theorem classGen_major_allLevelParamsDefined {g : ClassGen .anon} {lps : List LevelParam}
    {c d : Nat} {ifs : List KExpr} {maj : KExpr}
    (hft : (g.formerTys.getD c default).allLevelParamsDefined lps = true)
    (hlv : ∀ l ∈ (g.cls.getD c default).lvls, l.allParamsDefined lps = true)
    (hds : ∀ a ∈ (g.cls.getD c default).ds, a.allLevelParamsDefined lps = true)
    (hmaj : g.major c d = some (ifs, maj)) :
    (∀ f ∈ ifs, f.allLevelParamsDefined lps = true) ∧ maj.allLevelParamsDefined lps = true := by
  unfold ClassGen.major at hmaj
  simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at hmaj
  obtain ⟨ty, hty, ⟨ifs', rest⟩, hop, rfl, rfl⟩ := hmaj
  have hty_l := allLevelParamsDefined_instPisWith hft hds hty
  obtain ⟨hifs_l, -⟩ := allLevelParamsDefined_openPisAtFvars _ _ hty_l hop
  refine ⟨hifs_l, allLevelParamsDefined_mkAppN
    (by simpa [Expr.allLevelParamsDefined, List.all_eq_true, ← List.getD_eq_getElem?_getD] using hlv) fun a ha => ?_⟩
  rcases List.mem_append.mp ha with h1 | h2
  · exact hds a h1
  · exact hifs_l a h2

/-- `allLevelParamsDefined lps` for `g.prefixBinders`, `classGenRecTy g c`, and `classGenRule g`. -/
theorem classGen_allLevelParamsDefined {g : ClassGen .anon} {lps : List LevelParam}
    (helim : g.elim.allParamsDefined lps = true)
    (hparams : ∀ p ∈ g.params, p.allLevelParamsDefined lps = true)
    (hpre_eq : g.prefixBinders = some g.pre)
    (hcls : ∀ c < g.cls.length,
      (g.formerTys.getD c default).allLevelParamsDefined lps = true ∧
      (∀ l ∈ (g.cls.getD c default).lvls, l.allParamsDefined lps = true) ∧
      (∀ d ∈ (g.cls.getD c default).ds, d.allLevelParamsDefined lps = true))
    (hctors : ∀ c < g.cls.length, ∀ x ∈ g.ctors.getD c [],
      x.tyD.allLevelParamsDefined lps = true ∧ x.tyN.allLevelParamsDefined lps = true)
    (hslots : ∀ s < g.slots.length, match g.slots.getD s default with
      | .motive _ =>
        ((List.range s).filter fun s' => match g.slots.getD s' default with
          | .motive _ => true | _ => false).length < g.cls.length
      | .minor c _ _ => c < g.cls.length) :
    (∀ b ∈ g.pre, b.1.allLevelParamsDefined lps = true ∧ b.2.pw.paramsDefined lps = true) ∧
    (∀ c < g.cls.length, ∀ gty, classGenRecTy g c = some gty →
      gty.allLevelParamsDefined lps = true) ∧
    (∀ c < g.cls.length, ∀ x ∈ g.ctors.getD c [], ∀ (recOf : Nat → Option KKey)
      (rlvls : List Level) (gen : KExpr),
      (∀ l ∈ rlvls, l.allParamsDefined lps = true) →
      classGenRule g recOf rlvls c x = some gen →
      gen.allLevelParamsDefined lps = true) := by
  have hbm_pw : g.bm.pw.paramsDefined lps = true := Ix.Kernel.Level.zeronessOf_paramsDefined helim
  have hcb_pw : (default : BinderMeta).pw.paramsDefined lps = true := rfl
  have hfvarTy : ∀ e : KExpr, e.allLevelParamsDefined lps = true →
      e.fvarTypeD.allLevelParamsDefined lps = true := by
    intro e he; cases e with
    | fvar _ ty => exact he
    | _ => exact he
  have habs : ∀ (k c : Nat) (e : KExpr), e.allLevelParamsDefined lps = true →
      (e.abstract1 k c).allLevelParamsDefined lps = true := by
    intro k c e
    induction e generalizing c with
    | bvar _ | sort _ | const _ _ | lit _ => intro h; exact h
    | fvar _ _ _ => intro h; simp only [Expr.abstract1]; split; rfl; exact h
    | app _ _ ihf iha =>
      intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp [Expr.abstract1, Expr.allLevelParamsDefined, ihf c h.1, iha c h.2]
    | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
      intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp [Expr.abstract1, Expr.allLevelParamsDefined, iht c h.1.1, ihb (c + 1) h.1.2, h.2]
    | letE _ _ _ _ iht ihv ihb =>
      intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp [Expr.abstract1, Expr.allLevelParamsDefined, iht c h.1.1, ihv c h.1.2, ihb (c + 1) h.2]
    | proj _ _ _ ih => intro h; exact ih c h
  have hcloseTelescope_at : ∀ (d : Nat) (bs : List (KExpr × BinderMeta)) (body : KExpr),
      (∀ b ∈ bs, b.1.allLevelParamsDefined lps = true ∧ b.2.pw.paramsDefined lps = true) →
      body.allLevelParamsDefined lps = true →
      (Ix.Kernel.closeTelescope bs d body).allLevelParamsDefined lps = true := by
    intro d bs
    induction bs generalizing d with
    | nil => intro _ _ hb; exact hb
    | cons hd tl ih =>
      intro body hbs hbody
      obtain ⟨hd1, hd2⟩ := hbs hd (List.mem_cons_self ..)
      have hrest := ih (d + 1) body (fun b hb => hbs b (List.mem_cons_of_mem _ hb)) hbody
      simp [Ix.Kernel.closeTelescope, Expr.allLevelParamsDefined, hd1, hd2, habs d 0 _ hrest]
  have hcloseLams_at : ∀ (d : Nat) (bs : List (KExpr × BinderMeta)) (body : KExpr),
      (∀ b ∈ bs, b.1.allLevelParamsDefined lps = true ∧ b.2.pw.paramsDefined lps = true) →
      body.allLevelParamsDefined lps = true →
      (Ix.Kernel.closeLams bs d body).allLevelParamsDefined lps = true := by
    intro d bs
    induction bs generalizing d with
    | nil => intro _ _ hb; exact hb
    | cons hd tl ih =>
      intro body hbs hbody
      obtain ⟨hd1, hd2⟩ := hbs hd (List.mem_cons_self ..)
      have hrest := ih (d + 1) body (fun b hb => hbs b (List.mem_cons_of_mem _ hb)) hbody
      simp [Ix.Kernel.closeLams, Expr.allLevelParamsDefined, hd1, hd2, habs d 0 _ hrest]
  have hpre_ok : ∀ b ∈ g.pre, b.1.allLevelParamsDefined lps = true ∧ b.2.pw.paramsDefined lps = true := by
    unfold ClassGen.prefixBinders at hpre_eq
    simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hpre_eq
    obtain ⟨slotBs, hslotBs, hpre_is⟩ := hpre_eq
    intro b hb
    rw [← hpre_is] at hb
    rcases List.mem_append.mp hb with hp | hs
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
      exact ⟨hfvarTy p (hparams p hp'), hbm_pw⟩
    · have hgo : ∀ (xs : List Nat) (ys : List (KExpr × BinderMeta))
          (f' : Nat → Option (KExpr × BinderMeta)),
          xs.mapM f' = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f' x = some y := by
        intro xs
        induction xs with
        | nil => intro ys f' hm y hy; cases hm; cases hy
        | cons x rest ih =>
          intro ys f' hm y hy
          simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, Pure.pure, Option.pure_def,
            Option.some.injEq] at hm
          obtain ⟨y0, hy0, ys', hrest, rfl⟩ := hm
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨x, List.mem_cons_self .., hy0⟩
          · obtain ⟨x', hx', hfx'⟩ := ih ys' f' hrest y hy'
            exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩
      obtain ⟨s, hs_mem, hfn⟩ := hgo (List.range g.slots.length) slotBs _ hslotBs b hs
      have hs_lt : s < g.slots.length := List.mem_range.mp hs_mem
      have hslot_s := hslots s hs_lt
      cases hgs : g.slots.getD s default with
      | motive _ =>
        rw [hgs] at hfn hslot_s
        simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hfn
        obtain ⟨mty, hmty, rfl⟩ := hfn
        refine ⟨?_, hbm_pw⟩
        unfold ClassGen.motiveTy at hmty
        simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hmty
        obtain ⟨⟨ifs, maj⟩, hmaj, rfl⟩ := hmty
        dsimp only at hslot_s
        revert hmaj
        generalize hc_m : (List.filter _ (List.range s)).length = cm
        intro hmaj
        have hcm_lt : cm < g.cls.length := by
          rw [← hc_m]
          convert hslot_s using 2
          exact List.filter_congr (fun s' _ => by cases g.slots.getD s' default <;> rfl)
        obtain ⟨hft, hlv, hds⟩ := hcls cm hcm_lt
        obtain ⟨hifs, hmaj_l⟩ := classGen_major_allLevelParamsDefined hft hlv hds hmaj
        exact hcloseTelescope_at _ _ _
          (fun bm hbm => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hbm
            exact ⟨hfvarTy f (hifs f hf), hcb_pw⟩)
          (by simp [Expr.allLevelParamsDefined, hmaj_l, helim, hcb_pw])
      | minor c C _ =>
        rw [hgs] at hfn hslot_s
        simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hfn
        obtain ⟨x, hx_find, mty, hmty, rfl⟩ := hfn
        have hx_mem : x ∈ g.ctors.getD c [] := List.mem_of_find?_eq_some hx_find
        obtain ⟨htyD, htyN⟩ := hctors c hslot_s x hx_mem
        obtain ⟨_, hlv, hds⟩ := hcls c hslot_s
        refine ⟨?_, hbm_pw⟩
        unfold ClassGen.minorTy at hmty
        simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hmty
        obtain ⟨⟨fvs, res⟩, hop, ws, hws, ihs, hihs, rfl⟩ := hmty
        obtain ⟨hfvs, hres⟩ := allLevelParamsDefined_openPisAtFvars _ _ htyD hop
        have hws_l := allLevelParamsDefined_targetPiDomsWith htyN hfvs hws
        have hihs_l : ∀ bm ∈ ihs, bm.1.allLevelParamsDefined lps = true ∧ bm.2.pw.paramsDefined lps = true := by
          intro bm hbm
          obtain ⟨l, _, hl_eq⟩ := hgo _ ihs _ hihs bm hbm
          simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at hl_eq
          obtain ⟨⟨xs, idx⟩, hihp, rfl⟩ := hl_eq
          refine ⟨?_, hbm_pw⟩
          unfold ClassGen.ihParts at hihp
          simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq, Prod.mk.injEq] at hihp
          obtain ⟨⟨xs', leaf⟩, hop_w, rfl, rfl⟩ := hihp
          have hgetD : ∀ (es : List KExpr) (idx : Nat),
              (∀ e ∈ es, e.allLevelParamsDefined lps = true) →
              (es.getD idx default).allLevelParamsDefined lps = true := by
            intro es idx hes
            rw [List.getD_eq_getElem?_getD]
            cases hg : es[idx]? with
            | none => rfl
            | some e => exact hes e (List.mem_of_getElem? hg)
          obtain ⟨hxs_l, hleaf_l⟩ := allLevelParamsDefined_openPisAtFvars _ _ (hgetD ws _ hws_l) hop_w
          apply hcloseTelescope_at
          · intro b' hb'
            obtain ⟨xv, hxv, rfl⟩ := List.mem_map.mp hb'
            exact ⟨hfvarTy xv (hxs_l xv hxv), hbm_pw⟩
          · apply allLevelParamsDefined_mkAppN (by simp [ClassGen.motVar, ClassGen.slotVar, Expr.allLevelParamsDefined, Level.allParamsDefined])
            intro a ha
            rcases List.mem_append.mp ha with h1 | h2
            · exact allLevelParamsDefined_getAppArgs hleaf_l a (List.mem_of_mem_drop h1)
            · rw [List.mem_singleton.mp h2]
              exact allLevelParamsDefined_mkAppN (hgetD fvs _ hfvs) hxs_l
        apply hcloseTelescope_at
        · intro bm hbm
          rcases List.mem_append.mp hbm with h1 | h2
          · obtain ⟨fv, hfv, rfl⟩ := List.mem_map.mp h1
            exact ⟨hfvarTy fv (hfvs fv hfv), hbm_pw⟩
          · exact hihs_l bm h2
        · apply allLevelParamsDefined_mkAppN (by simp [ClassGen.motVar, ClassGen.slotVar, Expr.allLevelParamsDefined, Level.allParamsDefined])
          intro a ha
          rcases List.mem_append.mp ha with h1 | h2
          · exact allLevelParamsDefined_getAppArgs hres a (List.mem_of_mem_drop h1)
          · rw [List.mem_singleton.mp h2]
            apply allLevelParamsDefined_mkAppN
              (by simpa [Expr.allLevelParamsDefined, List.all_eq_true, ← List.getD_eq_getElem?_getD] using hlv)
            intro b' hb'
            rcases List.mem_append.mp hb' with h3 | h4
            · exact hds b' h3
            · exact hfvs b' h4
  refine ⟨hpre_ok, ?_, ?_⟩
  · intro c hc gty hgen
    unfold classGenRecTy at hgen
    simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hgen
    obtain ⟨⟨ifs, maj⟩, hmaj, rfl⟩ := hgen
    obtain ⟨hft, hlv, hds⟩ := hcls c hc
    obtain ⟨hifs, hmaj_l⟩ := classGen_major_allLevelParamsDefined hft hlv hds hmaj
    apply Decl.closeTelescope_allLevelParamsDefined
    · intro b hb
      rcases List.mem_append.mp hb with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hpre_ok b h1
        · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h2
          exact ⟨hfvarTy f (hifs f hf), hbm_pw⟩
      · rw [List.mem_singleton.mp h3]; exact ⟨hmaj_l, hbm_pw⟩
    · apply allLevelParamsDefined_mkAppN (by simp [ClassGen.motVar, ClassGen.slotVar, Expr.allLevelParamsDefined, Level.allParamsDefined])
      intro a ha
      rcases List.mem_append.mp ha with h1 | h2
      · exact hifs a h1
      · rw [List.mem_singleton.mp h2]; exact hmaj_l
  · intro c hc x hx recOf rlvls gen hrlvls hgen
    obtain ⟨htyD, htyN⟩ := hctors c hc x hx
    unfold classGenRule at hgen
    simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hgen
    obtain ⟨⟨s, sl⟩, _, ⟨fvs, res⟩, hop, ws, hws, ihs, hihs, rfl⟩ := hgen
    obtain ⟨hfvs, -⟩ := allLevelParamsDefined_openPisAtFvars _ _ htyD hop
    have hws_l := allLevelParamsDefined_targetPiDomsWith htyN hfvs hws
    have hpvars_l : ∀ a ∈ (List.range g.pre.length).map (fun i =>
        if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)),
        a.allLevelParamsDefined lps = true := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      split
      · rw [List.getD_eq_getElem?_getD]
        cases hgp : g.params[i]? with
        | none => rfl
        | some p => exact hparams p (List.mem_of_getElem? hgp)
      · rfl
    have hihs_l : ∀ a ∈ ihs, a.allLevelParamsDefined lps = true := by
      have hloop : ∀ (xs : List Nat) (acc ys : List KExpr) (f' : Nat → Option (Option KExpr)),
          List.filterMapM.loop f' xs acc = some ys →
          (∀ y ∈ acc, y.allLevelParamsDefined lps = true) →
          (∀ idx ∈ xs, ∀ y, f' idx = some (some y) → y.allLevelParamsDefined lps = true) →
          ∀ y ∈ ys, y.allLevelParamsDefined lps = true := by
        intro xs
        induction xs with
        | nil =>
          intro acc ys f' hm hacc _ y hy
          simp only [List.filterMapM.loop, Pure.pure, Option.pure_def, Option.some.injEq] at hm
          subst hm
          exact hacc y (List.mem_reverse.mp hy)
        | cons idx rest ih =>
          intro acc ys f' hm hacc hfn y hy
          simp only [List.filterMapM.loop, Bind.bind, Option.bind_eq_some_iff] at hm
          obtain ⟨opt, hopt, hrest⟩ := hm
          cases opt with
          | none =>
            exact ih acc ys f' hrest hacc (fun i hi => hfn i (List.mem_cons_of_mem _ hi)) y hy
          | some v =>
            exact ih (v :: acc) ys f' hrest
              (fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact hfn idx (List.mem_cons_self ..) z hopt
                · exact hacc z hz')
              (fun i hi => hfn i (List.mem_cons_of_mem _ hi)) y hy
      apply hloop (List.range x.nF) [] ihs _ hihs (fun _ h => by cases h)
      intro i _ y hy
      cases hk : x.kinds.getD i .ordinary with
      | ordinary => rw [hk] at hy; cases hy
      | recursive t tele =>
        rw [hk] at hy
        simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hy
        obtain ⟨⟨xs, idx⟩, hihp, r, _, rfl⟩ := hy
        unfold ClassGen.ihParts at hihp
        simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at hihp
        obtain ⟨⟨xs', leaf⟩, hop_w, rfl, rfl⟩ := hihp
        have hw_l : (ws.getD i default).allLevelParamsDefined lps = true := by
          rw [List.getD_eq_getElem?_getD]
          cases hgw : ws[i]? with
          | none => rfl
          | some w => exact hws_l w (List.mem_of_getElem? hgw)
        obtain ⟨hxs_l, hleaf_l⟩ := allLevelParamsDefined_openPisAtFvars _ _ hw_l hop_w
        apply hcloseLams_at
        · intro b hb
          obtain ⟨xv, hxv, rfl⟩ := List.mem_map.mp hb
          exact ⟨hfvarTy xv (hxs_l xv hxv), hbm_pw⟩
        · apply allLevelParamsDefined_mkAppN (by simpa [Expr.allLevelParamsDefined, List.all_eq_true] using hrlvls)
          intro a ha
          rcases List.mem_append.mp ha with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact hpvars_l a h1
            · exact allLevelParamsDefined_getAppArgs hleaf_l a (List.mem_of_mem_drop h2)
          · rw [List.mem_singleton.mp h3]
            have hfv_l : (fvs.getD i default).allLevelParamsDefined lps = true := by
              rw [List.getD_eq_getElem?_getD]
              cases hgf : fvs[i]? with
              | none => rfl
              | some fv => exact hfvs fv (List.mem_of_getElem? hgf)
            exact allLevelParamsDefined_mkAppN hfv_l hxs_l
    apply Decl.closeLams_allLevelParamsDefined
    · intro b hb
      rcases List.mem_append.mp hb with h1 | h2
      · exact hpre_ok b h1
      · obtain ⟨fv, hfv, rfl⟩ := List.mem_map.mp h2
        exact ⟨hfvarTy fv (hfvs fv hfv), hbm_pw⟩
    · apply allLevelParamsDefined_mkAppN (by simp [ClassGen.slotVar, Expr.allLevelParamsDefined, Level.allParamsDefined])
      intro a ha
      rcases List.mem_append.mp ha with h1 | h2
      · exact hfvs a h1
      · exact hihs_l a h2

/-- Leading `λ`-binders of `classGenRule g recOf rlvls c x = some gen` resolve in `env` and carry
`g.bm.pw = Level.zeronessOf g.elim`, given `classGenRecTy g c` resolves in `env` and `x.tyD`
resolves in `env`. -/
theorem classGenRule_stripLams_constsResolve_pw {g : ClassGen .anon} {env : Env .anon}
    {recOf : Nat → Option KKey} {rlvls : List Level} {c : Nat} {x : Ix.Kernel.ClassCtor .anon}
    {gty gen : KExpr}
    (hpre_bm : ∀ bm ∈ g.pre, bm.2 = g.bm)
    (hrecTy : classGenRecTy g c = some gty)
    (hgty_cr : gty.constsResolve env = true)
    (htyD_cr : x.tyD.constsResolve env = true)
    (hrule : classGenRule g recOf rlvls c x = some gen) :
    ∃ rbs rbody,
      gen.stripLams (g.pre.length + x.nF) = some (rbs, rbody) ∧
      ∀ b ∈ rbs, b.1.constsResolve env = true ∧ b.2.pw = Level.zeronessOf g.elim := by
  have hpre_cr : ∀ i (hi : i < g.pre.length),
      ((g.pre[i]'hi).1.abstractRange 0 i 0).constsResolve env = true := by
    unfold classGenRecTy at hrecTy
    simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrecTy
    obtain ⟨⟨ifs, maj⟩, _, rfl⟩ := hrecTy
    have hall := constsResolve_closeTelescope_zero_inv _ _ hgty_cr
    intro i hi
    have hi_all : i < ((g.pre ++ ifs.map g.binder) ++ [(maj, g.bm)]).length := by simp; omega
    have h1 := hall i hi_all
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi] at h1
    exact h1
  have hrule' := hrule
  unfold classGenRule at hrule
  simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrule
  obtain ⟨⟨s, sl⟩, _, ⟨fvs, res⟩, hop, ws, _, ihs, _, hgen_eq⟩ := hrule
  obtain ⟨hfvs_cr, -⟩ := constsResolve_openPisAtFvars_mb _ _ htyD_cr hop
  have hfvs_len : fvs.length = x.nF := by
    have hlen : ∀ (n d : Nat) (e r : KExpr) (fs : List KExpr),
        openPisAtFvars n e d = some (fs, r) → fs.length = n := by
      intro n
      induction n with
      | zero => intro _ _ _ _ h; simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
      | succ n' ih =>
        intro d e r fs h; cases e with
        | forallE dm bo _ =>
          simp only [openPisAtFvars] at h
          cases hop' : openPisAtFvars n' (bo.instantiate1 (.fvar d dm)) (d + 1) with
          | none => rw [hop'] at h; cases h
          | some q' =>
            rw [hop'] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.1]; simp [ih _ _ _ _ hop']
        | _ => cases h
    exact hlen _ _ _ _ _ hop
  set allBs := g.pre ++ fvs.map g.binder
  have hall_len : allBs.length = g.pre.length + x.nF := by simp [allBs, hfvs_len]
  rw [← hgen_eq, ← hall_len, Decl.stripLams_closeLams_zero]
  refine ⟨_, _, rfl, fun b hb => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
  rw [List.getElem?_zipIdx] at hi
  cases hget : allBs[i]? with
  | none => rw [hget] at hi; cases hi
  | some orig =>
    rw [hget] at hi; simp only [Option.map_some, Option.some.injEq] at hi
    rw [← hi]
    have hi_lt : i < allBs.length := (List.getElem?_eq_some_iff.mp hget).1
    have horig : allBs[i]'hi_lt = orig := Option.some.inj ((List.getElem?_eq_getElem hi_lt).symm.trans hget)
    by_cases hlt : i < g.pre.length
    · have heq : orig = g.pre[i]'hlt := by
        rw [← horig]; simp only [allBs, List.getElem_append_left hlt]
      rw [heq]
      exact ⟨by simpa only [Nat.zero_add] using hpre_cr i hlt, by rw [hpre_bm _ (List.getElem_mem hlt)]; rfl⟩
    · have hj : i - g.pre.length < fvs.length := by
        have : allBs.length = g.pre.length + fvs.length := by simp [allBs]
        omega
      have heq : orig = g.binder (fvs[i - g.pre.length]'hj) := by
        rw [← horig]; simp only [allBs, List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_map]
      rw [heq]
      exact ⟨Decl.abstractRange_constsResolve 0 _ (hfvs_cr _ (List.getElem_mem hj)), rfl⟩

end IxVM.Refinement.Assembly

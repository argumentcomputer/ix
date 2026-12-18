module

public import IxCK.Kernel.Verify.Inductives.BlockRun
public import IxCK.Kernel.Verify.Silent
public import IxCK.Kernel.Verify.Rules.Bridge
import IxCK.Kernel.Verify.Abstract
import IxCK.Kernel.Verify.Shift
import IxCK.Kernel.Verify.Level

@[expose] public section

/-!
# Fueled-checker soundness for the uniform inductive installer (`BlockRel/Sound`)

Instantiates `BlockRun.checkBlock_sound` (`Verify/Inductives/BlockRun.lean`) at the
pure fueled operations `fueledOps μ F` over `CheckM md` (`excObsCheck`, invariant `True`):
* `opsPackW_fueled_runJ` / `checkBlock_fueled_runJ`: at ANY `μ : CheckMode`, an accepted
  `checkBlock (fueledOps μ F)` run yields `DeclUniformRunJ (runJ μ F) (whnfRun μ F)`;
* `judgeWHom_runJ_rulesPack` / `checkBlock_fueled_rulesJ`: at `.verified`, any `RulesPack J`
  (in particular `Model.rulesJ`) transports `(runJ .verified F, whnfRun .verified F)` into
  `(J, Rules.Red)` via `DeclUniformRunJ.mapJW`;
* `checkShapeless_ne_ok`: `checkShapeless` never returns `.ok`.

Base-layer module (no `Model.*` imports).
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics
open Ix.Kernel.BlockRun

/-- Weak-head reduction relation of the pure fueled checker at mode `μ` and fuel `F`. -/
def whnfRun (μ : CheckMode) (F : Nat) (env : Env md) (d : Nat) (e w : Expr md) : Prop :=
  whnf μ env F d e = .ok w

/-- `annotateCore` at any mode derives `Rules.Annot`. -/
theorem annotateCore_rules (mode : CheckMode) (env : Env md) (F d : Nat) {e e' : Expr md}
    (h : annotateCore mode env F d e = .ok e') : Rules.Annot d e e' := by
  have hs : annotateSilent mode env false F d e = .ok e' := by
    rw [← toSilent_annotate_false, h]; rfl
  exact annotateSilent_rules mode env false F d hs

/-- `ensureSortCore` at `.verified` reduces to `.sort u` in `Rules.Red`. -/
theorem ensureSortCore_rules {env : Env md} {F d : Nat} {t : Expr md} {u : Level}
    (h : ensureSortCore .verified env F d t = .ok u) : Rules.Red env d t (.sort u) := by
  simp only [ensureSortCore, ensureSort, Bind.bind, Except.bind] at h
  rw [show (pureFns .verified env F).whnf d t = whnf .verified env F d t from rfl] at h
  cases hw : whnf .verified env F d t with
  | error _ => rw [hw] at h; exact nomatch h
  | ok w =>
    rw [hw] at h
    cases w with
    | sort v =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact Rules.whnf_bridge hw
    | _ => exact nomatch h

private theorem annot_wscoped_fueled {d : Nat} {e e' : Expr md} (h : Rules.Annot d e e') :
    Expr.WScoped d e → Expr.WScoped d e' := by
  induction h with
  | bvar | fvar _ | sort | const | lit => exact id
  | app _ _ ihf iha =>
    intro hw
    simp only [Expr.WScoped] at hw ⊢
    exact ⟨ihf hw.1, iha hw.2⟩
  | forallE _ _ ihty ihbody =>
    intro hw
    simp only [Expr.WScoped] at hw ⊢
    have hwty' := ihty hw.1
    exact ⟨hwty', WScoped.abstract1 0 (ihbody (hwty'.instantiate1 0 hw.2))⟩
  | lam _ _ ihty ihbody =>
    intro hw
    simp only [Expr.WScoped] at hw ⊢
    have hwty' := ihty hw.1
    exact ⟨hwty', WScoped.abstract1 0 (ihbody (hwty'.instantiate1 0 hw.2))⟩
  | proj _ ih =>
    intro hw
    simp only [Expr.WScoped] at hw ⊢
    exact ih hw
  | letE _ ih =>
    intro hw
    simp only [Expr.WScoped] at hw
    exact ih (Expr.WScoped.instantiate1_gen hw.2.1 0 hw.2.2)
  | letE' _ _ ihv ihb =>
    intro hw
    simp only [Expr.WScoped] at hw
    exact ihb (Expr.WScoped.instantiate1_gen (ihv hw.2.1) 0 hw.2.2)

/-- `Rules.Annot` at depth 0 preserves `hasFvar = false`. -/
theorem annot_hasFvar_false_fueled {e e' : Expr md} (h : Rules.Annot 0 e e')
    (hfv : e.hasFvar = false) : e'.hasFvar = false :=
  Expr.not_hasFvar_of_fvarsBelow_zero
    ((annot_wscoped_fueled h (Expr.WScoped.of_not_hasFvar hfv)).fvarsBelow)

/-- Reflexivity guard for `isDefEqCore`: never returns `.ok false` on identical terms. -/
theorem isDefEqCore_refl_ne_false (μ : CheckMode) (env : Env md) (F d : Nat) (e : Expr md) :
    isDefEqCore μ env F d e e ≠ .ok false := by
  cases F with
  | zero => intro h; exact nomatch h
  | succ f =>
    unfold isDefEqCore pureFns coreKnot
    dsimp only [id]
    unfold defeqBody
    cases hfl : defeqLoopFuel with
    | zero => intro h; exact nomatch h
    | succ fl =>
      unfold defeqLoop defeqStep
      simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure]
      intro h; exact nomatch h

/-- `fueledOps μ F` satisfies `OpsPackW` over `(runJ μ F, whnfRun μ F)` at any mode `μ`. -/
theorem opsPackW_fueled_runJ (μ : CheckMode) (F : Nat) :
    OpsPackW excObsCheck (fueledOps (md := md) μ F) (runJ μ F) (whnfRun μ F) (fun _ => True) where
  pred := blockEnvPred_true
  annot := fun _ _ _ _ _ h => h
  annotClosed := fun env _ _ _ h hfv =>
    annot_hasFvar_false_fueled (annotateCore_rules μ env F 0 h) hfv
  infer := fun _ _ _ _ _ h => h
  defeq := fun _ _ _ _ _ h => h
  defeqRefl := fun env d e _ => isDefEqCore_refl_ne_false μ env F d e
  sort := fun _ _ _ _ _ h => h
  leq := fun l r h => by
    simp only [fueledOps, excObsCheck, liftFueled] at h
    cases hq : Level.leq l r with
    | none => rw [hq] at h; exact nomatch h
    | some b =>
      rw [hq] at h
      cases b with
      | false =>
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact nomatch h
      | true => exact Level.leq_sound hq
  whnf := fun _ _ _ _ _ h => h

/-- **Soundness of `checkBlock` at `fueledOps μ F`** into `(runJ μ F, whnfRun μ F)`. -/
theorem checkBlock_fueled_runJ {μ : CheckMode} {F : Nat} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} {p₀ : BlockParts md}
    (hparts : blockParts? nP block = some p₀)
    (h : checkBlock (fueledOps μ F) env block p₀ = .ok env₂) :
    DeclUniformRunJ (runJ μ F) (whnfRun μ F) env block nP env₂ :=
  (checkBlock_sound (opsPackW_fueled_runJ μ F) trivial hparts h).1

/-- Transport from `(runJ .verified F, whnfRun .verified F)` into any `(J, Rules.Red)` with
`RulesPack J`. -/
theorem judgeWHom_runJ_rulesPack {J : Judgements md} (hJ : RulesPack J) (F : Nat) :
    JudgeWHom (runJ (md := md) .verified F) (whnfRun .verified F) J Rules.Red where
  annot := fun h => hJ.annot _ _ _ _ (annotateCore_rules .verified _ F _ h)
  infer := fun h => hJ.infer _ _ _ _ (Rules.inferTypeCore_bridge h)
  defeq := fun h => hJ.defeq _ _ _ _ (Rules.isDefEqCore_bridge h)
  sort := fun h => hJ.sort _ _ _ _ (ensureSortCore_rules h)
  isZero := fun h => hJ.isZero _ (Level.isEquiv_sound h)
  whnf := fun h => Rules.whnf_bridge h

/-- **Soundness of `checkBlock` at `fueledOps .verified F`** into any `(J, Rules.Red)` with
`RulesPack J`. -/
theorem checkBlock_fueled_rulesJ {J : Judgements md} (hJ : RulesPack J) {F : Nat}
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat} {p₀ : BlockParts md}
    (hparts : blockParts? nP block = some p₀)
    (h : checkBlock (fueledOps .verified F) env block p₀ = .ok env₂) :
    DeclUniformRunJ J Rules.Red env block nP env₂ :=
  (checkBlock_fueled_runJ hparts h).mapJW (judgeWHom_runJ_rulesPack hJ F)

/-- `checkShapeless` checks formers and unconditionally throws; it never returns `.ok`. -/
theorem checkShapeless_ne_ok {ops : (CheckerOps md) (CheckM md)} {env env₂ : Env md}
    {block : List (ConstantInfo md)}
    (h : checkShapeless ops env block = .ok env₂) : False := by
  unfold checkShapeless at h
  simp only [Bind.bind, Except.bind] at h
  split at h <;> exact nomatch h

end Ix.Kernel

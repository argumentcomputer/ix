module

import IxCK.Kernel.Verify.Mono
public import IxCK.Kernel.Verify.Deep

public section

/-!
# The cache-refinement bridge, part A: fueled families

`FueledM` packages a fuel-indexed family of pure computations that is
monotone in the fuel (monotonicity of the components is `Mono.lean`'s
result, carried pointwise through `bind`).  The `atF` battery relates
the core bodies instantiated at `FueledM` (with the fueled record) to
their plain instantiations at `pureFns mode env F` — the same projection
game as `PairM`, one component instead of two.
-/

set_option linter.unusedSimpArgs false

namespace Ix.Kernel

variable {mode : CheckMode}
/- Task #172 B2: the ι cone's mode is decoupled from the knot's, so
that the `whnfCore` template's ι-cone mode can occupy it while the
knot stays at the tower's `mode`.  Generalization only — every landed
call site unifies `mi := mode`. -/
variable {mi : CheckMode}

/-- Monotone fuel-indexed families of pure computations. -/
@[expose] def FueledM (md : Mode) (α : Type) : Type :=
  {p : Nat → CheckM md α //
    ∀ {f f' : Nat} {v : α}, f ≤ f' → p f = .ok v → p f' = .ok v}

namespace FueledM

instance : Monad (FueledM md) where
  pure a := ⟨fun _ => pure a, fun _ h => h⟩
  bind x f :=
    ⟨fun F => x.val F >>= fun a => (f a).val F, by
      intro F F' v hle h
      simp only [Bind.bind] at h ⊢
      cases hx : x.val F with
      | error e => rw [hx] at h; exact nomatch h
      | ok a =>
        rw [hx] at h
        dsimp only [Except.bind] at h
        rw [x.property hle hx]
        dsimp only [Except.bind]
        exact (f a).property hle h⟩

instance : MonadExceptOf (CheckError md) (FueledM md) where
  throw e := ⟨fun _ => throw e, fun _ h => nomatch h⟩
  tryCatch _ _ :=
    ⟨fun _ => throw (.internal "tryCatch unsupported"), fun _ h => nomatch h⟩

@[simp] theorem atF_bind {α β : Type} (x : FueledM md α) (f : α → FueledM md β)
    (F : Nat) :
    (x >>= f).val F = x.val F >>= fun a => (f a).val F := rfl

@[simp] theorem atF_pure {α : Type} (a : α) (F : Nat) :
    (pure a : FueledM md α).val F = pure a := rfl

@[simp] theorem atF_throw {α : Type} (e : CheckError md) (F : Nat) :
    (throw e : FueledM md α).val F = throw e := rfl

@[simp] theorem atF_ite {α : Type} {c : Prop} [Decidable c]
    (x y : FueledM md α) (F : Nat) :
    (if c then x else y).val F = if c then x.val F else y.val F := by
  by_cases hc : c <;> simp [hc]

end FueledM

/-- The fueled record: each entry is the family of its fueled runs,
monotone by `Mono.lean`. -/
@[expose] def fueledFns (mode : CheckMode) (env : Env md) : (CoreFns md) (FueledM md) where
  whnfCore c d e := ⟨fun F => whnfCore mode env F d e c, fun hle h => whnfCore_mono hle h⟩
  whnf d e := ⟨fun F => whnf mode env F d e, fun hle h => whnf_mono hle h⟩
  infer d e := ⟨fun F => inferTypeCore mode env F d e,
    fun hle h => inferTypeCore_mono hle h⟩
  defeq d a b := ⟨fun F => isDefEqCore mode env F d a b,
    fun hle h => isDefEqCore_mono hle h⟩
  annotate d e := ⟨fun F => annotateCore mode env F d e,
    fun hle h => annotateCore_mono hle h⟩
  inferIO d e := ⟨fun F => inferTypeIO mode env F d e,
    fun hle h => inferTypeIO_mono hle h⟩

section AtF

variable {env : Env md}

theorem liftFueled_atF {α : Type} (what : String) (o : Option α) (F : Nat) :
    (liftFueled what o : FueledM md α).val F = liftFueled what o := by
  cases o <;> rfl

theorem iotaCerts_atF (d : Nat) (lic : Bool) (F : Nat) :
    ∀ (ty : Expr md) (args : List (Expr md)),
      (iotaCerts (fueledFns mode env) env d lic ty args).val F =
        iotaCerts (pureFns mode env F) env d lic ty args
  | _, [] => rfl
  | .forallE ty body mb, arg :: rest => by
    show (if lic && mb.pw.isNever then
        iotaCerts (fueledFns mode env) env d lic (body.instantiate1 arg) rest
      else (do
        let ta ← (fueledFns mode env).inferIO d arg
        if ← (fueledFns mode env).defeq d ta ty then
          iotaCerts (fueledFns mode env) env d lic (body.instantiate1 arg) rest
        else pure false : FueledM md Bool)).val F = (if lic && mb.pw.isNever then
        iotaCerts (pureFns mode env F) env d lic (body.instantiate1 arg) rest
      else do
        let ta ← (pureFns mode env F).inferIO d arg
        if ← (pureFns mode env F).defeq d ta ty then
          iotaCerts (pureFns mode env F) env d lic (body.instantiate1 arg) rest
        else pure false)
    by_cases hg : (lic && mb.pw.isNever) = true
    · rw [if_pos hg, if_pos hg]
      exact iotaCerts_atF d lic F (body.instantiate1 arg) rest
    · rw [if_neg hg, if_neg hg]
      rw [FueledM.atF_bind]
      congr 1
      funext ta
      rw [FueledM.atF_bind]
      congr 1
      funext b
      cases b with
      | true =>
        simp only [↓reduceIte]
        exact iotaCerts_atF d lic F (body.instantiate1 arg) rest
      | false => rfl
  | .bvar _, _ :: _ | .fvar _ _, _ :: _ | .sort _, _ :: _
  | .const _ _, _ :: _ | .app _ _, _ :: _ | .lam _ _ _, _ :: _
  | .letE _ _ _ _, _ :: _ | .lit _, _ :: _ | .proj _ _ _, _ :: _ => rfl

theorem defEqList_atF (d : Nat) (F : Nat) :
    ∀ (as bs : List (Expr md)),
      (defEqList (fueledFns mode env) env d as bs).val F =
        defEqList (pureFns mode env F) env d as bs
  | [], [] => rfl
  | a :: as, b :: bs => by
    show ((do
        if ← (fueledFns mode env).defeq d a b then
          defEqList (fueledFns mode env) env d as bs
        else pure false : FueledM md Bool)).val F = (do
        if ← (pureFns mode env F).defeq d a b then
          defEqList (pureFns mode env F) env d as bs
        else pure false)
    rw [FueledM.atF_bind]
    congr 1
    funext r
    cases r with
    | true =>
      simp only [↓reduceIte]
      exact defEqList_atF d F as bs
    | false => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

theorem structEtaProjCerts_atF (d : Nat) (F : Nat) (T : Key md)
    (us' : List Level) (targs : List (Expr md)) (b : Expr md) (lpsT : List LevelParam) :
    ∀ (idxs : List Nat),
      (structEtaProjCerts (fueledFns mode env) env d T us' targs b lpsT
        idxs).val F =
      structEtaProjCerts (pureFns mode env F) env d T us' targs b lpsT idxs
  | [] => rfl
  | i :: rest => by
    simp only [structEtaProjCerts]
    cases hf : env.find? (projFnName T i) with
    | none => rfl
    | some ci =>
      cases ci with
      | recInfo cvp mI rP rules =>
        dsimp only
        split
        · rw [FueledM.atF_bind, iotaCerts_atF]
          congr 1
          funext r
          cases r with
          | true =>
            simp only [↓reduceIte]
            exact structEtaProjCerts_atF d F T us' targs b lpsT rest
          | false => rfl
        · rfl
      | projInfo entry => rfl
      | axiomInfo cv => rfl
      | defnInfo cv value => rfl
      | thmInfo cv value => rfl
      | indInfo cv caps => rfl
      | ctorInfo cv nP nF => rfl

theorem defeqSpine_atF (d : Nat) (a b : Expr md) (F : Nat) :
    (defeqSpine (fueledFns mode env) env d a b).val F =
      defeqSpine (pureFns mode env F) env d a b := by
  unfold defeqSpine
  repeat (first
    | rfl
    | (rw [defEqList_atF])
    | ((rw [FueledM.atF_bind]; congr 1 <;> try rfl) <;> try funext _)
    | (dsimp only [])
    | split)

theorem iotaIndexOk_atF (d : Nat) (F : Nat) (mI rP cnP : Nat) (tyCtor : Expr md)
    (margs idx : List (Expr md)) :
    (iotaIndexOk (fueledFns mode env) env d mI rP cnP tyCtor margs idx).val F =
      iotaIndexOk (pureFns mode env F) env d mI rP cnP tyCtor margs idx := by
  by_cases hmr : mI = rP
  · simp only [iotaIndexOk, if_pos hmr]; rfl
  · simp only [iotaIndexOk, if_neg hmr]
    cases piResidual tyCtor margs with
    | none => rfl
    | some residual => exact defEqList_atF d F _ _

macro "atF_step" : tactic =>
  `(tactic| repeat (first
    | rfl
    | (rw [liftFueled_atF])
    | (rw [iotaCerts_atF])
    | (rw [iotaIndexOk_atF])
    | (rw [defEqList_atF])
    | (rw [structEtaProjCerts_atF])
    | ((rw [FueledM.atF_bind]; congr 1 <;> try rfl) <;> try funext _)
    | (dsimp only [])
    | split))

macro "atF_tac" : tactic =>
  `(tactic| atF_step <;> atF_step <;> atF_step <;> atF_step <;>
    atF_step <;> atF_step <;> atF_step <;> atF_step <;>
    atF_step <;> atF_step <;> atF_step <;> atF_step <;>
    atF_step <;> atF_step <;> atF_step)

theorem reduceNat_atF (d : Nat) (e : Expr md) (F : Nat) :
    (reduceNat (fueledFns mode env) env d e).val F =
      reduceNat (pureFns mode env F) env d e := by
  unfold reduceNat
  atF_tac

theorem boolTrueShortcut_atF (d : Nat) (e : Expr md) (F : Nat) :
    (boolTrueShortcut (fueledFns mode env) d e).val F =
      boolTrueShortcut (pureFns mode env F) d e := by
  unfold boolTrueShortcut
  atF_tac

theorem ensureSort_atF (d : Nat) (e : Expr md) (F : Nat) :
    (ensureSort (fueledFns mode env) env d e).val F =
      ensureSort (pureFns mode env F) env d e := by
  unfold ensureSort
  atF_tac

/-- Task #161 P5: the ∀/λ writes at a fixed fuel.  Both are the chain
read, or `infer`/`ensureSort` calls the cascade already knows. -/
theorem annotPwPi_atF {env : Env md} (d : Nat) (e : Expr md) (F : Nat) :
    (annotPwPi (fueledFns mode env) env d e).val F =
      annotPwPi (pureFns mode env F) env d e := by
  unfold annotPwPi
  atF_tac <;> exact ensureSort_atF _ _ _

theorem annotPwLam_atF {env : Env md} (d : Nat) (e : Expr md) (F : Nat) :
    (annotPwLam (fueledFns mode env) env d e).val F =
      annotPwLam (pureFns mode env F) env d e := by
  unfold annotPwLam
  atF_tac <;> exact ensureSort_atF _ _ _

theorem proofIrrel_atF (d : Nat) (a b : Expr md) (F : Nat) :
    (proofIrrel (fueledFns mode env) env d a b).val F =
      proofIrrel (pureFns mode env F) env d a b := by
  unfold proofIrrel
  atF_tac

theorem propIrrel_atF (d : Nat) (a b : Expr md) (F : Nat) :
    (propIrrel (fueledFns mode env) env d a b).val F =
      propIrrel (pureFns mode env F) env d a b := by
  unfold propIrrel
  atF_tac

theorem structEtaCertWith_atF (d : Nat) (a b wtb : Expr md) (F : Nat) :
    (structEtaCertWith mi (fueledFns mode env) env d a b wtb).val F =
      structEtaCertWith mi (pureFns mode env F) env d a b wtb := by
  unfold structEtaCertWith
  atF_tac

theorem structUnitCert_atF (d : Nat) (a b : Expr md) (F : Nat) :
    (structUnitCert (fueledFns mode env) env d a b).val F =
      structUnitCert (pureFns mode env F) env d a b := by
  unfold structUnitCert
  atF_tac

theorem etaCert_atF (d : Nat) (ty body : Expr md) (mb : BinderMeta) (b : Expr md) (F : Nat) :
    (etaCert mi (fueledFns mode env) env d ty body mb b).val F =
      etaCert mi (pureFns mode env F) env d ty body mb b := by
  unfold etaCert
  atF_tac

theorem projCert_atF (d : Nat) (lic : Bool) (c : Key md) (us : List Level)
    (args : List (Expr md)) (F : Nat) :
    (projCert (fueledFns mode env) env d lic c us args).val F =
      projCert (pureFns mode env F) env d lic c us args := by
  unfold projCert
  split
  · exact iotaCerts_atF d lic F _ _
  · rfl

theorem projCertAt_atF (d : Nat) (v lic : Bool) (c : Key md) (us : List Level)
    (args : List (Expr md)) (F : Nat) :
    (projCertAt (fueledFns mode env) env d v lic c us args).val F =
      projCertAt (pureFns mode env F) env d v lic c us args := by
  unfold projCertAt
  split
  · exact projCert_atF d lic c us args F
  · rfl

macro "atF_step2" : tactic =>
  `(tactic| repeat (first
    | rfl
    | (rw [liftFueled_atF])
    | (rw [iotaCerts_atF])
    | (rw [iotaIndexOk_atF])
    | (rw [defEqList_atF])
    | (rw [structEtaProjCerts_atF])
    | (rw [reduceNat_atF])
    | (rw [boolTrueShortcut_atF])
    | (rw [ensureSort_atF])
    | (rw [proofIrrel_atF])
    | (rw [propIrrel_atF])
    | (rw [structEtaCertWith_atF])
    | (rw [structUnitCert_atF])
    | (rw [etaCert_atF])
    | (rw [projCertAt_atF])
    | (rw [projCert_atF])
    | ((rw [FueledM.atF_bind]; congr 1 <;> try rfl) <;> try funext _)
    | (dsimp only [])
    | split))

macro "atF_tac2" : tactic =>
  `(tactic| atF_step2 <;> atF_step2 <;> atF_step2 <;> atF_step2 <;>
    atF_step2 <;> atF_step2 <;> atF_step2 <;> atF_step2 <;>
    atF_step2 <;> atF_step2 <;> atF_step2 <;> atF_step2 <;>
    atF_step2 <;> atF_step2 <;> atF_step2)

theorem structEtaCert_atF (d : Nat) (a b : Expr md) (F : Nat) :
    (structEtaCert mi (fueledFns mode env) env d a b).val F =
      structEtaCert mi (pureFns mode env F) env d a b := by
  unfold structEtaCert
  atF_tac2

theorem propIrrelCommit_atF (d : Nat) (a b : Expr md) (F : Nat) :
    (propIrrelCommit (fueledFns mode env) env d a b).val F =
      propIrrelCommit (pureFns mode env F) env d a b := by
  unfold propIrrelCommit
  atF_tac2

-- Outer casing peeled by hand (as in `IxCK/Kernel/Verify/PairM.lean`): the
-- body outgrew the split-driven macro.
set_option maxHeartbeats 800000 in
theorem majorToCtor_atF (d : Nat) (c : Key md) (rules : List (RecRule md)) (e : Expr md) (F : Nat) :
    (majorToCtor mi (fueledFns mode env) env d c rules e).val F =
      majorToCtor mi (pureFns mode env F) env d c rules e := by
  unfold majorToCtor
  by_cases hca : isCtorApp env e = true
  · rw [if_pos hca, if_pos hca]; rfl
  rw [if_neg hca, if_neg hca]
  match rules with
  | [] => rfl
  | _ :: _ :: _ => rfl
  | [rl] =>
    dsimp only
    cases hfr : env.find? rl.ctor <;> try rfl
    case some ci =>
    cases ci <;> try rfl
    case ctorInfo cvj cnP cnF =>
    dsimp only
    cases (cvj.type.piResult).getAppFn <;> try rfl
    case const T us₀ =>
    dsimp only
    cases env.find? T <;> try rfl
    case some ciT =>
    cases ciT <;> try rfl
    case indInfo cvT caps =>
    dsimp only
    by_cases hK : rl.k = true
    · rw [if_pos hK, if_pos hK]
      atF_tac2
    rw [if_neg hK, if_neg hK]
    by_cases hE : rl.eta = true
    · rw [if_pos hE, if_pos hE]
      atF_tac2
    rw [if_neg hE, if_neg hE]
    by_cases hA : T = andName
    · rw [if_pos hA, if_pos hA]
      atF_tac2
    rw [if_neg hA, if_neg hA]
    rfl

theorem litMajorToCtor_atF (d : Nat) (e : Expr md) (F : Nat) :
    (litMajorToCtor (fueledFns mode env) env d e).val F =
      litMajorToCtor (pureFns mode env F) env d e := by
  unfold litMajorToCtor
  atF_tac2

theorem prepareMajor_atF (d : Nat) (c : Key md) (rules : List (RecRule md)) (e : Expr md)
    (F : Nat) :
    (prepareMajor mi (fueledFns mode env) env d c rules e).val F =
      prepareMajor mi (pureFns mode env F) env d c rules e := by
  unfold prepareMajor
  split <;> (repeat (first
    | rfl
    | (rw [majorToCtor_atF])
    | (rw [litMajorToCtor_atF])
    | ((rw [FueledM.atF_bind]; congr 1 <;> try rfl) <;> try funext _)
    | (dsimp only [])))

theorem projLitToCtor_atF (d : Nat) (e : Expr md) (F : Nat) :
    (projLitToCtor (fueledFns mode env) env d e).val F =
      projLitToCtor (pureFns mode env F) env d e := by
  unfold projLitToCtor
  atF_tac2

macro "atF_core3" x:tactic : tactic =>
  `(tactic| repeat (first
    | rfl
    | $x:tactic
    | (rw [liftFueled_atF])
    | (rw [iotaCerts_atF])
    | (rw [iotaIndexOk_atF])
    | (rw [defEqList_atF])
    | (rw [structEtaProjCerts_atF])
    | (rw [reduceNat_atF])
    | (rw [boolTrueShortcut_atF])
    | (rw [ensureSort_atF])
    | (rw [proofIrrel_atF])
    | (rw [propIrrel_atF])
    | (rw [propIrrelCommit_atF])
    | (rw [structEtaCertWith_atF])
    | (rw [structUnitCert_atF])
    | (rw [etaCert_atF])
    | (rw [projCertAt_atF])
    | (rw [projCert_atF])
    | (rw [structEtaCert_atF])
    | (rw [majorToCtor_atF])
    | (rw [litMajorToCtor_atF])
    | (rw [prepareMajor_atF])
    | ((rw [FueledM.atF_bind]; congr 1 <;> try rfl) <;> try funext _)
    | (dsimp only [])
    | split))

macro "atF_step3" : tactic => `(tactic| atF_core3 (fail))

macro "atF_tac3" : tactic =>
  `(tactic| atF_step3 <;> atF_step3 <;> atF_step3 <;> atF_step3 <;>
    atF_step3 <;> atF_step3 <;> atF_step3 <;> atF_step3 <;>
    atF_step3 <;> atF_step3 <;> atF_step3 <;> atF_step3 <;>
    atF_step3 <;> atF_step3 <;> atF_step3)

theorem stuckIrrel_atF (d : Nat) (a b : Expr md) (F : Nat) :
    (stuckIrrel mi (fueledFns mode env) env d a b).val F =
      stuckIrrel mi (pureFns mode env F) env d a b := by
  unfold stuckIrrel
  atF_tac3

theorem iotaRec_atF (d : Nat) (e : Expr md) (F : Nat) :
    (iotaRec mi (fueledFns mode env) env d e).val F =
      iotaRec mi (pureFns mode env F) env d e := by
  unfold iotaRec
  atF_tac3

theorem reduceProjCore_atF (d : Nat) (sn : Key md) (i : Nat) (e : Expr md) (F : Nat) :
    (reduceProjCore mi (fueledFns mode env) env d sn i e).val F =
      reduceProjCore mi (pureFns mode env F) env d sn i e := by
  unfold reduceProjCore
  atF_core3 (rw [projLitToCtor_atF])

theorem quickDefEq_atF (d : Nat) (a b : Expr md) (F : Nat) :
    (quickDefEq mi (fueledFns mode env) d a b).val F =
      quickDefEq mi (pureFns mode env F) d a b := by
  unfold quickDefEq
  atF_tac3

theorem defeqOffset_atF (d : Nat) (a b : Expr md) (F : Nat) :
    (defeqOffset (fueledFns mode env) d a b).val F =
      defeqOffset (pureFns mode env F) d a b := by
  unfold defeqOffset
  atF_tac3

theorem tryUnfoldProjApp_atF (d : Nat) (e : Expr md) (F : Nat) :
    (tryUnfoldProjApp (fueledFns mode env) d e).val F =
      tryUnfoldProjApp (pureFns mode env F) d e := by
  unfold tryUnfoldProjApp
  atF_tac3

theorem deltaQuick_atF (d : Nat) (a b : Expr md) (F : Nat) :
    (deltaQuick mi (fueledFns mode env) d a b).val F =
      deltaQuick mi (pureFns mode env F) d a b := by
  unfold deltaQuick
  atF_core3 (rw [quickDefEq_atF])

theorem lazyDeltaStep_atF (d : Nat) (a b : Expr md) (F : Nat) :
    (lazyDeltaStep mi (fueledFns mode env) env d a b).val F =
      lazyDeltaStep mi (pureFns mode env F) env d a b := by
  unfold lazyDeltaStep
  atF_core3 (first | rw [deltaQuick_atF] | rw [tryUnfoldProjApp_atF] | rw [defeqSpine_atF])

theorem lazyDeltaReduction_atF (d : Nat) (F : Nat) :
    ∀ (n : Nat) (a b : Expr md),
      (lazyDeltaReduction mi (fueledFns mode env) env d n a b).val F =
        lazyDeltaReduction mi (pureFns mode env F) env d n a b
  | 0, _, _ => rfl
  | n + 1, a, b => by
    unfold lazyDeltaReduction
    atF_core3 (first | rw [lazyDeltaStep_atF] | rw [defeqOffset_atF] | rw [lazyDeltaReduction_atF d F n])

theorem lazyDeltaProjReduction_atF (d : Nat) (sn : Key md) (i : Nat) (F : Nat) :
    ∀ (n : Nat) (a b : Expr md),
      (lazyDeltaProjReduction mi (fueledFns mode env) env d sn i n a b).val F =
        lazyDeltaProjReduction mi (pureFns mode env F) env d sn i n a b
  | 0, _, _ => rfl
  | n + 1, a, b => by
    unfold lazyDeltaProjReduction
    atF_core3 (first | rw [lazyDeltaStep_atF] | rw [reduceProjCore_atF] | rw [lazyDeltaProjReduction_atF d sn i F n])

theorem defeqProjPair_atF (d : Nat) (a b : Expr md) (F : Nat) :
    (defeqProjPair mi (fueledFns mode env) env d a b).val F =
      defeqProjPair mi (pureFns mode env F) env d a b := by
  unfold defeqProjPair
  atF_core3 (rw [lazyDeltaProjReduction_atF])

theorem defeqStuck_atF (d : Nat) (a b : Expr md) (F : Nat) :
    (defeqStuck mi (fueledFns mode env) env d a b).val F =
      defeqStuck mi (pureFns mode env F) env d a b := by
  unfold defeqStuck
  atF_core3 (rw [stuckIrrel_atF])

/-- The level-4 cascade, parameterized over one extra alternative so
that the loop-body lemmas can feed in their continuation hypothesis
(`atF_step4k`) without duplicating the rewrite list. -/
macro "atF_core4" x:tactic : tactic =>
  `(tactic| repeat (first
    | rfl
    | $x:tactic
    | (rw [liftFueled_atF])
    | (rw [iotaCerts_atF])
    | (rw [iotaIndexOk_atF])
    | (rw [defEqList_atF])
    | (rw [structEtaProjCerts_atF])
    | (rw [reduceNat_atF])
    | (rw [boolTrueShortcut_atF])
    | (rw [ensureSort_atF])
    | (rw [proofIrrel_atF])
    | (rw [propIrrel_atF])
    | (rw [propIrrelCommit_atF])
    | (rw [structEtaCertWith_atF])
    | (rw [structUnitCert_atF])
    | (rw [etaCert_atF])
    | (rw [projCertAt_atF])
    | (rw [projCert_atF])
    | (rw [structEtaCert_atF])
    | (rw [majorToCtor_atF])
    | (rw [stuckIrrel_atF])
    | (rw [iotaRec_atF])
    | (rw [projLitToCtor_atF])
    | (rw [defeqSpine_atF])
    | (rw [reduceProjCore_atF])
    | (rw [quickDefEq_atF])
    | (rw [lazyDeltaReduction_atF])
    | (rw [defeqProjPair_atF])
    | (rw [defeqStuck_atF])
    | ((rw [FueledM.atF_bind]; congr 1 <;> try rfl) <;> try funext _)
    -- task #161: the β gate's dead branch — unfolding the *one* gate
    -- primitive hands both arms back to the cascade's own `split`
    | ((rw [FueledM.atF_ite]; congr 1) <;> try rfl)
    | (dsimp only [])
    | split))

macro "atF_step4" : tactic => `(tactic| atF_core4 (fail))

macro "atF_step4k" hk:ident : tactic =>
  `(tactic| atF_core4 (rw [$hk:ident]))

macro "atF_tac4k" hk:ident : tactic =>
  `(tactic| atF_step4k $hk <;> atF_step4k $hk <;> atF_step4k $hk <;>
    atF_step4k $hk <;> atF_step4k $hk <;> atF_step4k $hk <;>
    atF_step4k $hk <;> atF_step4k $hk <;> atF_step4k $hk <;>
    atF_step4k $hk <;> atF_step4k $hk <;> atF_step4k $hk <;>
    atF_step4k $hk <;> atF_step4k $hk <;> atF_step4k $hk)

macro "atF_tac4" : tactic =>
  `(tactic| atF_step4 <;> atF_step4 <;> atF_step4 <;> atF_step4 <;>
    atF_step4 <;> atF_step4 <;> atF_step4 <;> atF_step4 <;>
    atF_step4 <;> atF_step4 <;> atF_step4 <;> atF_step4 <;>
    atF_step4 <;> atF_step4 <;> atF_step4)

theorem whnfCoreBody_atF (c : Bool) (d : Nat) (e : Expr md) (F : Nat) :
    (whnfCoreBody mode (fueledFns mode env) env c d e).val F =
      whnfCoreBody mode (pureFns mode env F) env c d e := by
  unfold whnfCoreBody
  atF_tac4

theorem whnfStep_atF (d : Nat) (k : Expr md → FueledM md (Expr md))
    (kF : Expr md → CheckM md (Expr md)) (hk : ∀ e, (k e).val F = kF e) (e : Expr md) :
    (whnfStep (fueledFns mode env) env d k e).val F =
      whnfStep (pureFns mode env F) env d kF e := by
  unfold whnfStep
  atF_tac4k hk

theorem whnfLoop_atF (d : Nat) (F : Nat) :
    ∀ (n : Nat) (e : Expr md),
      (whnfLoop (fueledFns mode env) env d n e).val F =
        whnfLoop (pureFns mode env F) env d n e
  | 0, _ => rfl
  | n + 1, e => whnfStep_atF d _ _ (fun e' => whnfLoop_atF d F n e') e

theorem whnfBody_atF (d : Nat) (e : Expr md) (F : Nat) :
    (whnfBody (fueledFns mode env) env d e).val F =
      whnfBody (pureFns mode env F) env d e :=
  whnfLoop_atF d F whnfLoopFuel e

theorem inferBody_atF (d : Nat) (e : Expr md) (F : Nat) :
    (inferBody mode (fueledFns mode env) env d e).val F =
      inferBody mode (pureFns mode env F) env d e := by
  unfold inferBody
  atF_tac4

/-- The io inference body over the io-grade views (task #172 B4): the
same walk, the slot's family in the recursion sites. -/
theorem inferBodyIO_atF (d : Nat) (e : Expr md) (F : Nat) :
    (inferBodyIO mode (CoreFns.ioView (fueledFns mode env)) env d e).val F =
      inferBodyIO mode (CoreFns.ioView (pureFns mode env F)) env d e := by
  unfold inferBodyIO CoreFns.ioView
  atF_tac4
  -- the residual `ensureSort` goals: the view leaves `whnf` (the only
  -- field `ensureSort` reads) untouched, so the plain lemma closes them
  all_goals exact ensureSort_atF _ _ _

theorem defeqBody_atF (d : Nat) (a b : Expr md) (F : Nat) :
    (defeqBody mode (fueledFns mode env) env d a b).val F =
      defeqBody mode (pureFns mode env F) env d a b := by
  unfold defeqBody
  atF_tac4

theorem annotateBody_atF (d : Nat) (e : Expr md) (F : Nat) :
    (annotateBody (fueledFns mode env) env d e).val F =
      annotateBody (pureFns mode env F) env d e := by
  -- task #161 P5: `annotPwPi`/`annotPwLam` unfold alongside the body,
  -- as in `PairM.lean` — the writes are infer + `ensureSort` calls the
  -- cascade already commutes.
  unfold annotateBody annotPwPi annotPwLam
  atF_tac4

end AtF

end Ix.Kernel

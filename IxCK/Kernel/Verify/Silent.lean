module

public import IxCK.Kernel.Checker.Silent
public import IxCK.Kernel.Verify.EvidencePure
public import IxCK.Kernel.Verify.PairM
public import IxCK.Kernel.Verify.BlockRel.Nat
public import IxCK.Kernel.Verify.Rules.Bridge
public import IxCK.Kernel.Rules.Annot
public import IxCK.Kernel.Semantics.DeclJ
import IxCK.Kernel.Semantics.Bridge.Decl
import IxCK.Kernel.Verify.Level

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000

public section

/-!
# Soundness and equivalence of the `SilentM` (`Except Unit`) pure kernel

Proves:
1. Exact monad-morphism agreement between `toSilent ∘ coreKnot mode env id F`
   and `coreKnotSilent mode env false F`, and `rfl`-independence of the five
   non-`annotate` slots from `preAnnotated`.
2. `checkDeclSilent_sound_pure`, `checkDeclsSilentFrom_sound_pure`, and
   `checkDeclsSilent_sound_pure`: accepting runs of `checkDeclsSilent` refine
   `checkDeclsPure` (hence `AcceptsRef`), using `evidenceLocalTrie_sound`.
3. `checkDeclSilent_eq_toSilent_of_not_divMod` and `checkDeclsSilent_iff_of_no_divMod`:
   exact `Iff` equivalence with `checkDeclsPure` whenever no `natDivModNames`
   definition triggers the locality walk.
4. `annotateSilent_rules` and `checkDeclSilentPre_step`: accepting runs with
   `preAnnotated = true` (skipping `annotPwPi`/`annotPwLam` on 100% of binders)
   produce `Rules.Annot` and `Semantics.DeclRunJ` records for any `RulesPack`
   judgement package (instantiated at `Model.rulesJ` in
   `IxCK/Kernel/Verify/Cached/SilentRef.lean`).
-/

namespace Ix.Kernel

/-! ## `toSilent` monad morphism laws -/

@[simp] theorem toSilent_pure {α : Type} (a : α) :
    toSilent (pure a : CheckM md α) = (pure a : SilentM md α) := rfl

@[simp] theorem toSilent_throw {α : Type} (e : CheckError md) :
    toSilent (throw e : CheckM md α) = (throw e : SilentM md α) := rfl

@[simp] theorem toSilent_ok {α : Type} (a : α) :
    toSilent (Except.ok a : CheckM md α) = .ok a := rfl

@[simp] theorem toSilent_error {α : Type} (e : CheckError md) :
    toSilent (Except.error e : CheckM md α) = .error () := rfl

@[simp] theorem toSilent_bind {α β : Type} (x : CheckM md α) (f : α → CheckM md β) :
    toSilent (x >>= f) = (toSilent x >>= fun a => toSilent (f a)) := by
  cases x <;> rfl

@[simp] theorem toSilent_map {α β : Type} (f : α → β) (x : CheckM md α) :
    toSilent (f <$> x) = (f <$> toSilent x) := by
  cases x <;> rfl

@[simp] theorem toSilent_seqRight {α β : Type} (x : CheckM md α) (y : CheckM md β) :
    toSilent (x *> y) = (toSilent x *> toSilent y) := by
  cases x <;> rfl

@[simp] theorem toSilent_seqLeft {α β : Type} (x : CheckM md α) (y : CheckM md β) :
    toSilent (x <* y) = (toSilent x <* toSilent y) := by
  cases x with
  | error _ => rfl
  | ok _ => cases y <;> rfl

@[simp] theorem toSilent_ite {α : Type} {c : Prop} [Decidable c] (x y : CheckM md α) :
    toSilent (if c then x else y) = if c then toSilent x else toSilent y := by
  by_cases hc : c <;> simp [hc]

@[simp] theorem toSilent_liftFueled {α : Type} (what : String) (o : Option α) :
    toSilent (liftFueled what o : CheckM md α) = (liftFueled what o : SilentM md α) := by
  cases o <;> rfl

@[simp] theorem toSilent_unwrapOr {α : Type} (o : Option α) (e : CheckError md) :
    toSilent (unwrapOr o e : CheckM md α) = (unwrapOr o e : SilentM md α) := by
  cases o <;> rfl

theorem toSilent_foldlM {α β : Type} (g : β → α → CheckM md β) :
    ∀ (l : List α) (init : β),
      toSilent (l.foldlM g init) = l.foldlM (fun b a => toSilent (g b a)) init
  | [], _ => rfl
  | a :: l, init => by
    show toSilent (g init a >>= fun b => l.foldlM g b) = _
    rw [toSilent_bind]
    show _ = toSilent (g init a) >>= fun b => l.foldlM (fun b a => toSilent (g b a)) b
    congr 1
    funext b
    exact toSilent_foldlM g l b

theorem toSilent_eq_ok {α : Type} {c : CheckM md α} {a : α}
    (h : toSilent c = .ok a) : c = .ok a := by
  cases c with
  | ok v => exact congrArg Except.ok (SilentM.ok.inj h)
  | error _ => exact nomatch h

theorem toSilent_eq_ok_iff {α : Type} {c : CheckM md α} {a : α} :
    toSilent c = .ok a ↔ c = .ok a :=
  ⟨toSilent_eq_ok, fun h => by rw [h]; rfl⟩

/-! ## `PairM` relation between `CheckM md` and `SilentM` -/

/-- Exact monad relation witnessing `toSilent c = s`. -/
def silentRel : MonadRel (md := md) (CheckM md) (SilentM md) where
  R c s := toSilent c = s
  pure_rel _ := rfl
  bind_rel := by
    intro _ _ x₁ x₂ _ _ hx hf
    rw [toSilent_bind, ← hx]
    cases x₁ with
    | error _ => rfl
    | ok a => exact hf a
  throw_rel _ := rfl

/-- At `preAnnotated = false`, `annotateBodySilent` agrees identically with `annotateBody`
at `SilentM md` (using `Expr.getAppArgsFast_eq`). -/
theorem annotateBodySilent_false (r : (CoreFns md) (SilentM md)) (env : Env md) (d : Nat) (e : Expr md) :
    annotateBodySilent false r env d e = annotateBody r env d e := by
  cases e with
  | bvar _ | sort _ | const _ _ => rfl
  | fvar idx ty =>
    simp only [annotateBodySilent, annotateBody, SilentM.throw_eq]
  | lit l =>
    cases l <;> simp only [annotateBodySilent, annotateBody, SilentM.throw_eq]
  | app f a => rfl
  | forallE ty body mb =>
    simp only [annotateBodySilent, annotateBody, Bool.false_or]
    congr 1; funext ty'
    congr 1; funext body'
    cases pwWritten mb.pw <;> rfl
  | lam ty body mb =>
    simp only [annotateBodySilent, annotateBody, Bool.false_or]
    congr 1; funext ty'
    congr 1; funext body'
    cases pwWritten mb.pw <;> rfl
  | letE _ _ _ _ =>
    simp only [annotateBodySilent, annotateBody, SilentM.throw_eq]
  | proj _ _ _ =>
    simp only [annotateBodySilent, annotateBody, Expr.getAppArgsFast_eq, SilentM.throw_eq]
    rfl

/-- Exact agreement of `coreKnotSilent mode env false fuel` with `toSilent ∘ coreKnot`. -/
theorem coreKnotSilent_rel (mode : CheckMode) (env : Env md) :
    ∀ fuel : Nat,
      FnsRel (silentRel (md := md)) (coreKnot mode env id fuel) (coreKnotSilent mode env false fuel)
  | 0 => ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩
  | fuel + 1 => by
    have ih := coreKnotSilent_rel mode env fuel
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c d e
      have hp := (whnfCoreBody mode (pairFns _ _ ih) env c d e).property
      rwa [whnfCoreBody_fst_proj, whnfCoreBody_snd_proj] at hp
    · intro d e
      have hp := (whnfBody (pairFns _ _ ih) env d e).property
      rwa [whnfBody_fst_proj, whnfBody_snd_proj] at hp
    · intro d e
      have hp := (inferBody mode (pairFns _ _ ih) env d e).property
      rwa [inferBody_fst_proj, inferBody_snd_proj] at hp
    · intro d a b
      have hp := (defeqBody mode (pairFns _ _ ih) env d a b).property
      rwa [defeqBody_fst_proj, defeqBody_snd_proj] at hp
    · intro d e
      have hp := (annotateBody (pairFns _ _ ih) env d e).property
      rw [annotateBody_fst_proj, annotateBody_snd_proj] at hp
      exact hp.trans (annotateBodySilent_false _ env d e).symm
    · intro d e
      simp only [coreKnot, id, coreKnotSilent]
      by_cases hbg : mode.betaGate = true
      · simp only [hbg, ↓reduceIte]
        have hp := (inferBodyIO mode (pairFns _ _ ih.ioView) env d e).property
        rwa [inferBodyIO_fst_proj, inferBodyIO_snd_proj] at hp
      · simp only [hbg, Bool.false_eq_true, ↓reduceIte]
        have hp := (inferBody mode (pairFns _ _ ih) env d e).property
        rwa [inferBody_fst_proj, inferBody_snd_proj] at hp

theorem coreKnotSilent_whnfCore_indep (mode : CheckMode) (env : Env md) (pre : Bool) (F : Nat) :
    (coreKnotSilent mode env pre F).whnfCore = (coreKnotSilent mode env false F).whnfCore := by
  cases F <;> rfl

theorem coreKnotSilent_whnf_indep (mode : CheckMode) (env : Env md) (pre : Bool) (F : Nat) :
    (coreKnotSilent mode env pre F).whnf = (coreKnotSilent mode env false F).whnf := by
  cases F <;> rfl

theorem coreKnotSilent_infer_indep (mode : CheckMode) (env : Env md) (pre : Bool) (F : Nat) :
    (coreKnotSilent mode env pre F).infer = (coreKnotSilent mode env false F).infer := by
  cases F <;> rfl

theorem coreKnotSilent_defeq_indep (mode : CheckMode) (env : Env md) (pre : Bool) (F : Nat) :
    (coreKnotSilent mode env pre F).defeq = (coreKnotSilent mode env false F).defeq := by
  cases F <;> rfl

theorem coreKnotSilent_inferIO_indep (mode : CheckMode) (env : Env md) (pre : Bool) (F : Nat) :
    (coreKnotSilent mode env pre F).inferIO = (coreKnotSilent mode env false F).inferIO := by
  cases F <;> rfl

theorem toSilent_whnfCore (mode : CheckMode) (env : Env md) (F d : Nat) (e : Expr md)
    (c : Bool := false) :
    toSilent (whnfCore mode env F d e c) = whnfCoreSilent mode env F d e c :=
  (coreKnotSilent_rel mode env F).1 c d e

theorem toSilent_whnf (mode : CheckMode) (env : Env md) (F d : Nat) (e : Expr md) :
    toSilent (whnf mode env F d e) = whnfSilent mode env F d e :=
  (coreKnotSilent_rel mode env F).2.1 d e

theorem toSilent_inferType (mode : CheckMode) (env : Env md) (F d : Nat) (e : Expr md) :
    toSilent (inferTypeCore mode env F d e) = inferTypeSilent mode env F d e :=
  (coreKnotSilent_rel mode env F).2.2.1 d e

theorem toSilent_isDefEq (mode : CheckMode) (env : Env md) (F d : Nat) (a b : Expr md) :
    toSilent (isDefEqCore mode env F d a b) = isDefEqSilent mode env F d a b :=
  (coreKnotSilent_rel mode env F).2.2.2.1 d a b

theorem toSilent_annotate_false (mode : CheckMode) (env : Env md) (F d : Nat) (e : Expr md) :
    toSilent (annotateCore mode env F d e) = annotateSilent mode env false F d e :=
  (coreKnotSilent_rel mode env F).2.2.2.2.1 d e

theorem toSilent_ensureSort (mode : CheckMode) (env : Env md) (F d : Nat) (e : Expr md) :
    toSilent (ensureSortCore mode env F d e) = ensureSortSilent mode env F d e := by
  have hp := (ensureSort (pairFns _ _ (coreKnotSilent_rel mode env F)) env d e).property
  rwa [ensureSort_fst_proj, ensureSort_snd_proj] at hp

theorem toSilent_fueledOps_annotate (mode : CheckMode) (F : Nat) (env : Env md) (d : Nat) (e : Expr md) :
    toSilent ((fueledOps mode F).annotate env d e) = (fueledOpsSilent mode F false).annotate env d e :=
  toSilent_annotate_false mode env F d e

theorem toSilent_fueledOps_inferType_pre (mode : CheckMode) (F : Nat) (pre : Bool) (env : Env md)
    (d : Nat) (e : Expr md) :
    toSilent ((fueledOps mode F).inferType env d e) = (fueledOpsSilent mode F pre).inferType env d e := by
  simp only [fueledOps, fueledOpsSilent, coreKnotSilent_infer_indep]
  exact toSilent_inferType mode env F d e

theorem toSilent_fueledOps_inferType (mode : CheckMode) (F : Nat) (env : Env md)
    (d : Nat) (e : Expr md) :
    toSilent ((fueledOps mode F).inferType env d e) = (fueledOpsSilent mode F false).inferType env d e :=
  toSilent_fueledOps_inferType_pre mode F false env d e

theorem toSilent_fueledOps_isDefEq_pre (mode : CheckMode) (F : Nat) (pre : Bool) (env : Env md)
    (d : Nat) (a b : Expr md) :
    toSilent ((fueledOps mode F).isDefEq env d a b) = (fueledOpsSilent mode F pre).isDefEq env d a b := by
  simp only [fueledOps, fueledOpsSilent, coreKnotSilent_defeq_indep]
  exact toSilent_isDefEq mode env F d a b

theorem toSilent_fueledOps_isDefEq (mode : CheckMode) (F : Nat) (env : Env md)
    (d : Nat) (a b : Expr md) :
    toSilent ((fueledOps mode F).isDefEq env d a b) = (fueledOpsSilent mode F false).isDefEq env d a b :=
  toSilent_fueledOps_isDefEq_pre mode F false env d a b

theorem toSilent_fueledOps_ensureSort_pre (mode : CheckMode) (F : Nat) (pre : Bool) (env : Env md)
    (d : Nat) (e : Expr md) :
    toSilent ((fueledOps mode F).ensureSort env d e) = (fueledOpsSilent mode F pre).ensureSort env d e := by
  simp only [fueledOps, fueledOpsSilent, ensureSort, coreKnotSilent_whnf_indep]
  exact toSilent_ensureSort mode env F d e

theorem toSilent_fueledOps_ensureSort (mode : CheckMode) (F : Nat) (env : Env md)
    (d : Nat) (e : Expr md) :
    toSilent ((fueledOps mode F).ensureSort env d e) = (fueledOpsSilent mode F false).ensureSort env d e :=
  toSilent_fueledOps_ensureSort_pre mode F false env d e

theorem toSilent_fueledOps_whnf (mode : CheckMode) (F : Nat) (env : Env md)
    (d : Nat) (e : Expr md) :
    toSilent ((fueledOps mode F).whnf env d e) = (fueledOpsSilent mode F false).whnf env d e := by
  simp only [fueledOps, fueledOpsSilent, coreKnotSilent_whnf_indep]
  exact toSilent_whnf mode env F d e

theorem toSilent_fueledOps_leqLevel (mode : CheckMode) (F : Nat) (u v : Level) :
    toSilent ((fueledOps (md := md) mode F).leqLevel u v) =
      (fueledOpsSilent (md := md) mode F false).leqLevel u v := by
  simp only [fueledOps, fueledOpsSilent]
  cases Level.leq u v <;> rfl

theorem toSilent_fueledOps_orElse (mode : CheckMode) (F : Nat)
    (x : CheckM md Bool) (k : Option (CheckError md) → CheckM md Unit) :
    toSilent ((fueledOps mode F).orElse x k) =
      (fueledOpsSilent mode F false).orElse (toSilent x) (fun r => toSilent (k r)) := by
  simp only [fueledOps, fueledOpsSilent]
  cases x with
  | ok b => cases b <;> rfl
  | error _ => rfl

/-! ## Silent inversions for `checkConstantValSilent`, `checkDefnValSilent`, etc. -/

theorem checkConstantValSilent_inv {ops : (CheckerOps md) (SilentM md)} {env : Env md}
    {cv cv' : ConstantVal md} (h : checkConstantValSilent ops env cv = .ok cv') :
    (env.find? cv.name).isNone = true ∧
    reservedBasisNames.contains cv.name = false ∧
    cv.name.isProjFnShape = false ∧
    LevelParam.nodup cv.levelParams = true ∧
    cv.type.looseBVarsBounded 0 = true ∧
    cv.type.hasFvar = false ∧
    ∃ type' stype u,
      ops.annotate env 0 cv.type = .ok type' ∧
      cv.type.allLevelParamsDefined cv.levelParams = true ∧
      type'.allLevelParamsDefined cv.levelParams = true ∧
      type'.constsResolve env = true ∧
      ops.inferType env 0 type' = .ok stype ∧
      ops.ensureSort env 0 stype = .ok u ∧
      cv' = { cv with type := type' } := by
  unfold checkConstantValSilent at h
  by_cases hdup : (env.find? cv.name).isSome = true
  · rw [if_pos hdup] at h; exact nomatch h
  rw [if_neg hdup] at h
  have hnone : (env.find? cv.name).isNone = true := by
    cases hf : env.find? cv.name with
    | none => rfl
    | some _ => rw [hf] at hdup; exact absurd rfl hdup
  by_cases hres : reservedBasisNames.contains cv.name = true
  · rw [if_pos hres] at h; exact nomatch h
  rw [if_neg hres] at h
  have hresF : reservedBasisNames.contains cv.name = false := by
    cases hr : reservedBasisNames.contains cv.name with
    | false => rfl
    | true => exact absurd hr hres
  by_cases hpsh : cv.name.isProjFnShape = true
  · rw [if_pos hpsh] at h; exact nomatch h
  rw [if_neg hpsh] at h
  have hpshF : cv.name.isProjFnShape = false := by
    cases hp : cv.name.isProjFnShape with
    | false => rfl
    | true => exact absurd hp hpsh
  by_cases hnd : LevelParam.nodup cv.levelParams = true
  case neg => simp [hnd] at h
  simp only [hnd, ↓reduceIte, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure, Except.bind, pure_bind] at h
  by_cases hlb : cv.type.looseBVarsBounded 0 = true
  case neg => simp [hlb] at h
  simp only [hlb, ↓reduceIte, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure, Except.bind, pure_bind] at h
  by_cases hfv : cv.type.hasFvar = true
  · rw [if_pos hfv] at h; exact nomatch h
  rw [if_neg hfv] at h
  have hfvF : cv.type.hasFvar = false := by
    cases hf : cv.type.hasFvar with
    | false => rfl
    | true => exact absurd hf hfv
  cases hann : ops.annotate env 0 cv.type with
  | error _ => rw [hann] at h; exact nomatch h
  | ok type' =>
    rw [hann] at h
    dsimp only at h
    by_cases hlp : (cv.type.allLevelParamsDefined cv.levelParams &&
        type'.allLevelParamsDefined cv.levelParams) = true
    case neg => simp [hlp] at h
    simp only [hlp, ↓reduceIte] at h
    obtain ⟨hlp1, hlp2⟩ := Bool.and_eq_true _ _ |>.mp hlp
    by_cases hcr : type'.constsResolve env = true
    case neg => simp [hcr] at h
    simp only [hcr, ↓reduceIte] at h
    cases hinf : ops.inferType env 0 type' with
    | error _ => rw [hinf] at h; exact nomatch h
    | ok stype =>
      rw [hinf] at h
      dsimp only at h
      cases hsort : ops.ensureSort env 0 stype with
      | error _ => rw [hsort] at h; exact nomatch h
      | ok u =>
        rw [hsort] at h
        simp only [SilentM.pure_eq, SilentM.pure_def, SilentM.ok.injEq] at h
        exact ⟨hnone, hresF, hpshF, hnd, hlb, hfvF, type', stype, u,
          rfl, hlp1, hlp2, hcr, hinf, hsort, h.symm⟩

theorem checkDefnValSilent_inv {ops : (CheckerOps md) (SilentM md)} {env env2 : Env md}
    {cv : ConstantVal md} {value : Expr md} {hint : ReducibilityHint}
    (h : checkDefnValSilent ops env cv value hint = .ok env2) :
    value.looseBVarsBounded 0 = true ∧
    value.hasFvar = false ∧
    ∃ jv vtype,
      ops.annotate env 0 value = .ok jv ∧
      value.allLevelParamsDefined cv.levelParams = true ∧
      jv.allLevelParamsDefined cv.levelParams = true ∧
      jv.constsResolve env = true ∧
      ops.inferType env 0 jv = .ok vtype ∧
      ops.isDefEq env 0 vtype cv.type = .ok true ∧
      env2 = ⟨.defnInfo cv jv hint :: env.consts⟩ := by
  unfold checkDefnValSilent at h
  by_cases hlb : value.looseBVarsBounded 0 = true
  case neg => simp [hlb] at h
  simp only [hlb, ↓reduceIte, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure, Except.bind, pure_bind] at h
  by_cases hfv : value.hasFvar = true
  · rw [if_pos hfv] at h; exact nomatch h
  rw [if_neg hfv] at h
  have hfvF : value.hasFvar = false := by
    cases hf : value.hasFvar with
    | false => rfl
    | true => exact absurd hf hfv
  cases hann : ops.annotate env 0 value with
  | error _ => rw [hann] at h; exact nomatch h
  | ok jv =>
    rw [hann] at h
    dsimp only at h
    by_cases hlp : (value.allLevelParamsDefined cv.levelParams &&
        jv.allLevelParamsDefined cv.levelParams) = true
    case neg => simp [hlp] at h
    simp only [hlp, ↓reduceIte] at h
    obtain ⟨hlp1, hlp2⟩ := Bool.and_eq_true _ _ |>.mp hlp
    by_cases hcr : jv.constsResolve env = true
    case neg => simp [hcr] at h
    simp only [hcr, ↓reduceIte] at h
    cases hinf : ops.inferType env 0 jv with
    | error _ => rw [hinf] at h; exact nomatch h
    | ok vtype =>
      rw [hinf] at h
      dsimp only at h
      cases hde : ops.isDefEq env 0 vtype cv.type with
      | error _ => rw [hde] at h; exact nomatch h
      | ok b =>
        rw [hde] at h
        cases b with
        | false => exact nomatch h
        | true =>
          simp only [↓reduceIte, SilentM.pure_eq, SilentM.pure_def, SilentM.ok.injEq] at h
          exact ⟨hlb, hfvF, jv, vtype, rfl, hlp1, hlp2, hcr, hinf, hde, h.symm⟩

theorem checkThmValSilent_inv {ops : (CheckerOps md) (SilentM md)} {env env2 : Env md}
    {cv : ConstantVal md} {value : Expr md} {storeAnnot : Bool}
    (h : checkThmValSilent ops env cv value storeAnnot = .ok env2) :
    (∃ stype u, ops.inferType env 0 cv.type = .ok stype ∧
      ops.ensureSort env 0 stype = .ok u ∧
      Level.isEquiv u .zero = some true) ∧
    value.looseBVarsBounded 0 = true ∧
    value.hasFvar = false ∧
    ∃ jv vtype,
      ops.annotate env 0 value = .ok jv ∧
      value.allLevelParamsDefined cv.levelParams = true ∧
      jv.allLevelParamsDefined cv.levelParams = true ∧
      jv.constsResolve env = true ∧
      ops.inferType env 0 jv = .ok vtype ∧
      ops.isDefEq env 0 vtype cv.type = .ok true ∧
      env2 = ⟨.thmInfo cv (if storeAnnot then jv else value) :: env.consts⟩ := by
  unfold checkThmValSilent at h
  simp only [SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure, Bind.bind, Except.bind] at h
  cases hst : ops.inferType env 0 cv.type with
  | error _ => rw [hst] at h; exact nomatch h
  | ok stype =>
    rw [hst] at h
    dsimp only at h
    cases hsort : ops.ensureSort env 0 stype with
    | error _ => rw [hsort] at h; exact nomatch h
    | ok u =>
      rw [hsort] at h
      dsimp only at h
      cases heq0 : Level.isEquiv u .zero with
      | none => rw [heq0] at h; exact nomatch h
      | some b0 =>
        rw [heq0] at h
        cases b0 with
        | false => exact nomatch h
        | true =>
          dsimp only [SilentM.pure_eq, SilentM.pure, pure, Except.pure] at h
          by_cases hlb : value.looseBVarsBounded 0 = true
          case neg => simp [hlb] at h
          simp only [hlb, ↓reduceIte] at h
          by_cases hfv : value.hasFvar = true
          · rw [if_pos hfv] at h; exact nomatch h
          rw [if_neg hfv] at h
          have hfvF : value.hasFvar = false := by
            cases hf : value.hasFvar with
            | false => rfl
            | true => exact absurd hf hfv
          cases hann : ops.annotate env 0 value with
          | error _ => rw [hann] at h; exact nomatch h
          | ok jv =>
            rw [hann] at h
            dsimp only at h
            by_cases hlp : (value.allLevelParamsDefined cv.levelParams &&
                jv.allLevelParamsDefined cv.levelParams) = true
            case neg => simp [hlp] at h
            simp only [hlp, ↓reduceIte] at h
            obtain ⟨hlp1, hlp2⟩ := Bool.and_eq_true _ _ |>.mp hlp
            by_cases hcr : jv.constsResolve env = true
            case neg => simp [hcr] at h
            simp only [hcr, ↓reduceIte] at h
            cases hinf : ops.inferType env 0 jv with
            | error _ => rw [hinf] at h; exact nomatch h
            | ok vtype =>
              rw [hinf] at h
              dsimp only at h
              cases hde : ops.isDefEq env 0 vtype cv.type with
              | error _ => rw [hde] at h; exact nomatch h
              | ok b =>
                rw [hde] at h
                cases b with
                | false => exact nomatch h
                | true =>
                  simp only [↓reduceIte, SilentM.pure_eq, SilentM.pure_def, SilentM.ok.injEq] at h
                  exact ⟨⟨stype, u, rfl, hsort, heq0⟩, hlb, hfvF, jv, vtype,
                    rfl, hlp1, hlp2, hcr, hinf, hde, h.symm⟩

theorem checkOpaqueValSilent_inv {ops : (CheckerOps md) (SilentM md)} {env env2 : Env md}
    {cv : ConstantVal md} {value : Expr md}
    (h : checkOpaqueValSilent ops env cv value = .ok env2) :
    value.looseBVarsBounded 0 = true ∧
    value.hasFvar = false ∧
    ∃ jv vtype,
      ops.annotate env 0 value = .ok jv ∧
      value.allLevelParamsDefined cv.levelParams = true ∧
      jv.allLevelParamsDefined cv.levelParams = true ∧
      jv.constsResolve env = true ∧
      ops.inferType env 0 jv = .ok vtype ∧
      ops.isDefEq env 0 vtype cv.type = .ok true ∧
      env2 = ⟨.axiomInfo cv :: env.consts⟩ := by
  unfold checkOpaqueValSilent at h
  by_cases hlb : value.looseBVarsBounded 0 = true
  case neg => simp [hlb] at h
  simp only [hlb, ↓reduceIte, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure, Except.bind, pure_bind] at h
  by_cases hfv : value.hasFvar = true
  · rw [if_pos hfv] at h; exact nomatch h
  rw [if_neg hfv] at h
  have hfvF : value.hasFvar = false := by
    cases hf : value.hasFvar with
    | false => rfl
    | true => exact absurd hf hfv
  cases hann : ops.annotate env 0 value with
  | error _ => rw [hann] at h; exact nomatch h
  | ok jv =>
    rw [hann] at h
    dsimp only at h
    by_cases hlp : (value.allLevelParamsDefined cv.levelParams &&
        jv.allLevelParamsDefined cv.levelParams) = true
    case neg => simp [hlp] at h
    simp only [hlp, ↓reduceIte] at h
    obtain ⟨hlp1, hlp2⟩ := Bool.and_eq_true _ _ |>.mp hlp
    by_cases hcr : jv.constsResolve env = true
    case neg => simp [hcr] at h
    simp only [hcr, ↓reduceIte] at h
    cases hinf : ops.inferType env 0 jv with
    | error _ => rw [hinf] at h; exact nomatch h
    | ok vtype =>
      rw [hinf] at h
      dsimp only at h
      cases hde : ops.isDefEq env 0 vtype cv.type with
      | error _ => rw [hde] at h; exact nomatch h
      | ok b =>
        rw [hde] at h
        cases b with
        | false => exact nomatch h
        | true =>
          simp only [↓reduceIte, SilentM.pure_eq, SilentM.pure_def, SilentM.ok.injEq] at h
          exact ⟨hlb, hfvF, jv, vtype, rfl, hlp1, hlp2, hcr, hinf, hde, h.symm⟩

/-! ## `toSilent` battery over declaration helpers (`checkNative`, `checkModeled`, etc.) -/

section DeclToSilent

variable {mode : CheckMode}

theorem toSilent_installBasisDecl (env : Env md) (ci : ConstantInfo md) :
    toSilent (installBasisDecl (m := CheckM md) env ci) = installBasisDeclSilent env ci := by
  unfold installBasisDecl installBasisDeclSilent
  by_cases h : (env.find? ci.name).isNone = true
  · simp [h]
  · simp [h, toSilent_throw, SilentM.throw_eq]

theorem toSilent_checkBasisDecl (env : Env md) (kind : BasisKind) :
    toSilent (checkBasisDecl (m := CheckM md) env kind) = checkBasisDeclSilent env kind := by
  unfold checkBasisDecl checkBasisDeclSilent
  by_cases hq : kind = .quotK
  · simp only [hq, ↓reduceIte]
    by_cases he : env.find? eqName = some eqA
    · simp only [he, ↓reduceIte, toSilent_foldlM]
      congr 1; funext e ci; exact toSilent_installBasisDecl e ci
    · simp only [he, ↓reduceIte, toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_throw,
        SilentM.throw_eq]
      rfl
  · simp only [hq, ↓reduceIte, toSilent_foldlM]
    congr 1; funext e ci; exact toSilent_installBasisDecl e ci

theorem toSilent_checkConstantVal (F : Nat) (env : Env md) (cv : ConstantVal md) :
    toSilent (checkConstantVal (fueledOps mode F) env cv) =
      checkConstantVal (fueledOpsSilent mode F false) env cv := by
  unfold checkConstantVal
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_ite,
    toSilent_fueledOps_annotate, toSilent_fueledOps_inferType, toSilent_fueledOps_ensureSort]

theorem checkConstantValSilent_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (cv : ConstantVal md) :
    checkConstantValSilent ops env cv = checkConstantVal ops env cv := by
  unfold checkConstantValSilent checkConstantVal
  simp only [SilentM.throw_eq]

theorem toSilent_checkConstantValSilent (F : Nat) (env : Env md) (cv : ConstantVal md) :
    toSilent (checkConstantVal (fueledOps mode F) env cv) =
      checkConstantValSilent (fueledOpsSilent mode F false) env cv :=
  (toSilent_checkConstantVal F env cv).trans (checkConstantValSilent_eq _ env cv).symm

theorem toSilent_checkDefnValSilent (F : Nat) (env : Env md) (cv : ConstantVal md)
    (value : Expr md) (hint : ReducibilityHint) :
    toSilent (checkDefnVal (fueledOps mode F) env cv value hint) =
      checkDefnValSilent (fueledOpsSilent mode F false) env cv value hint := by
  unfold checkDefnVal checkDefnValSilent
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_error, SilentM.throw_eq, toSilent_ite,
    toSilent_fueledOps_annotate, toSilent_fueledOps_inferType, toSilent_fueledOps_isDefEq]

theorem toSilent_checkThmValSilent (F : Nat) (env : Env md) (cv : ConstantVal md)
    (value : Expr md) :
    toSilent (checkThmVal (fueledOps mode F) env cv value) =
      checkThmValSilent (fueledOpsSilent mode F false) env cv value false := by
  unfold checkThmVal checkThmValSilent
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_error, SilentM.throw_eq, toSilent_ite,
    toSilent_fueledOps_annotate, toSilent_fueledOps_inferType, toSilent_fueledOps_isDefEq,
    toSilent_fueledOps_ensureSort, toSilent_liftFueled, Bool.false_eq_true, ↓reduceIte]
  congr 1; funext stype
  congr 1; funext u
  cases Level.isEquiv u .zero with
  | none => rfl
  | some b =>
    cases b with
    | false => rfl
    | true =>
      simp only [liftFueled, SilentM.pure_eq, SilentM.pure_def, ↓reduceIte]
      rfl

theorem toSilent_checkOpaqueValSilent (F : Nat) (env : Env md) (cv : ConstantVal md)
    (value : Expr md) :
    toSilent (checkOpaqueVal (fueledOps mode F) env cv value) =
      checkOpaqueValSilent (fueledOpsSilent mode F false) env cv value := by
  unfold checkOpaqueVal checkOpaqueValSilent
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_error, SilentM.throw_eq, toSilent_ite,
    toSilent_fueledOps_annotate, toSilent_fueledOps_inferType, toSilent_fueledOps_isDefEq]

theorem toSilent_certifyNatEqs (F : Nat) (env : Env md) :
    ∀ eqs : List (Expr md × Expr md),
      toSilent (certifyNatEqs (fueledOps mode F) env eqs) =
        certifyNatEqs (fueledOpsSilent mode F false) env eqs
  | [] => rfl
  | eq :: rest => by
    simp only [certifyNatEqs, toSilent_bind, toSilent_pure, toSilent_ite,
      toSilent_fueledOps_isDefEq, toSilent_certifyNatEqs F env rest]

theorem toSilent_checkDivModCerts (F : Nat) (env : Env md) (c : Key md) (annVal : Expr md) :
    ∀ (stmts : List (List (Expr md) × Expr md)) (proofs : List (Expr md)),
      toSilent (checkDivModCerts (fueledOps mode F) env c annVal stmts proofs) =
        checkDivModCerts (fueledOpsSilent mode F false) env c annVal stmts proofs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (hyps, eqE) :: srest, proof :: prest => by
    simp only [checkDivModCerts]
    split
    · simp only [toSilent_bind, toSilent_pure, toSilent_ite,
        toSilent_fueledOps_annotate, toSilent_fueledOps_inferType, toSilent_fueledOps_isDefEq,
        toSilent_checkDivModCerts F env c annVal srest prest]
    · rfl

/-! ### `toSilent` for `checkNative` -/

theorem toSilent_checkStructDomsAt (F : Nat) (env : Env md) (off : Nat) (fvs doms : List (Expr md)) :
    ∀ j : Nat,
      toSilent (checkStructDomsAt (fueledOps mode F) env off fvs doms j) =
        checkStructDomsAt (fueledOpsSilent mode F false) env off fvs doms j
  | 0 => rfl
  | j + 1 => by
    unfold checkStructDomsAt
    simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite,
      toSilent_unwrapOr, toSilent_fueledOps_isDefEq,
      toSilent_checkStructDomsAt F env off fvs doms j]

theorem toSilent_checkStructProjTable (T C : Key md) (lps : List LevelParam)
    (nP nF : Nat) (rs : Level) (guards : List Level) (off : Nat) (cvCa : ConstantVal md)
    (env : Env md) :
    toSilent (checkStructProjTable (m := CheckM md) T C lps nP nF rs guards off cvCa env) =
      checkStructProjTable (m := SilentM md) T C lps nP nF rs guards off cvCa env := by
  unfold checkStructProjTable
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_ite, toSilent_unwrapOr]

theorem toSilent_whnfTelescope (F : Nat) (env : Env md) :
    ∀ (i n : Nat) (e : Expr md),
      toSilent (whnfTelescope (fueledOps mode F) env i n e) =
        whnfTelescope (fueledOpsSilent mode F false) env i n e
  | i, 0, e => by
    unfold whnfTelescope
    simp only [toSilent_bind, toSilent_fueledOps_whnf]
    congr 1; funext e'
    split <;> simp only [toSilent_pure, toSilent_throw]
  | i, n + 1, e => by
    unfold whnfTelescope
    simp only [toSilent_bind, toSilent_fueledOps_whnf]
    congr 1; funext e'
    split
    · next dom body bm =>
      simp only [toSilent_bind, toSilent_map, toSilent_pure,
        toSilent_whnfTelescope F env (i + 1) n (body.instantiate1 (.fvar i dom))]
    · simp only [toSilent_throw]

theorem toSilent_checkSumTele (F : Nat) (env : Env md) (cv : ConstantVal md) (n : Nat)
    (cvTa₀ : ConstantVal md) :
    toSilent (checkSumTele (fueledOps mode F) env cv n cvTa₀) =
      checkSumTele (fueledOpsSilent mode F false) env cv n cvTa₀ := by
  unfold checkSumTele
  cases cvTa₀.type.stripPis n with
  | none =>
    simp only [toSilent_bind, toSilent_map, toSilent_pure, toSilent_whnfTelescope,
      toSilent_checkConstantVal]
  | some q =>
    obtain ⟨bs, body⟩ := q
    cases body <;> simp only [toSilent_bind, toSilent_map, toSilent_pure, toSilent_whnfTelescope,
      toSilent_checkConstantVal]

theorem toSilent_checkSumInd (F : Nat) (env : Env md) (p : InductiveShape md)
    (capsOf : InductiveShape md → IndCaps md) :
    toSilent (checkSumInd (fueledOps mode F) env p capsOf) =
      checkSumInd (fueledOpsSilent mode F false) env p capsOf := by
  unfold checkSumInd
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_ite,
    toSilent_unwrapOr, toSilent_checkConstantVal, toSilent_checkSumTele]

theorem toSilent_checkStructFieldSortsI (F : Nat) (env : Env md) (isProp large : Bool)
    (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) :
    ∀ j : Nat,
      toSilent (checkStructFieldSortsI (fueledOps mode F) env isProp large s nP fvs idxArgs j) =
        checkStructFieldSortsI (fueledOpsSilent mode F false) env isProp large s nP fvs idxArgs j
  | 0 => rfl
  | j + 1 => by
    unfold checkStructFieldSortsI
    simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
      toSilent_pure, toSilent_throw, toSilent_ite,
      toSilent_unwrapOr, toSilent_fueledOps_inferType, toSilent_fueledOps_ensureSort,
      toSilent_fueledOps_leqLevel,
      toSilent_checkStructFieldSortsI F env isProp large s nP fvs idxArgs j]

theorem toSilent_normPosDom (F : Nat) (env : Env md) (T : Key md) :
    ∀ (fuel d : Nat) (e : Expr md),
      toSilent (normPosDom (fueledOps mode F) env T d fuel e) =
        normPosDom (fueledOpsSilent mode F false) env T d fuel e
  | 0, _, _ => rfl
  | fuel + 1, d, e => by
    unfold normPosDom
    split
    · rfl
    simp only [toSilent_bind, toSilent_fueledOps_whnf]
    congr 1; funext w
    split
    · rfl
    · split
      · rename_i dom body bm _
        split
        · rfl
        · simp only [toSilent_bind, toSilent_map, toSilent_pure,
            toSilent_normPosDom F env T fuel (d + 1) (body.instantiate1 (.fvar d dom))]
      · rfl

theorem toSilent_normFieldDoms (F : Nat) (env : Env md) (T : Key md) :
    ∀ (n i : Nat) (e : Expr md),
      toSilent (normFieldDoms (fueledOps mode F) env T i n e) =
        normFieldDoms (fueledOpsSilent mode F false) env T i n e
  | 0, _, _ => rfl
  | n + 1, i, e => by
    match e with
    | .forallE dom body bm =>
      simp only [normFieldDoms, toSilent_bind, toSilent_normPosDom F env T 1024 i dom]
      congr 1; funext dom'
      simp only [toSilent_bind, toSilent_map, toSilent_pure,
        toSilent_normFieldDoms F env T n (i + 1) (body.instantiate1 (.fvar i dom))]
    | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _ | .letE _ _ _ _
    | .lit _ | .proj _ _ _ => rfl

theorem toSilent_normCtorVal (F : Nat) (env : Env md) (T : Key md) (nP nF : Nat)
    (cvC cvCa : ConstantVal md) :
    toSilent (normCtorVal (fueledOps mode F) env T nP nF cvC cvCa) =
      normCtorVal (fueledOpsSilent mode F false) env T nP nF cvC cvCa := by
  unfold normCtorVal
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_ite,
    toSilent_unwrapOr, toSilent_checkConstantVal, toSilent_normFieldDoms]

theorem toSilent_checkSumCtor (F : Nat) (env₀ env : Env md) (T : Key md) (lps : List LevelParam)
    (nP nIdx : Nat) (rs : Level) (isProp large : Bool) (cvC : ConstantVal md) (nF : Nat)
    (cvTa : ConstantVal md) :
    toSilent (checkSumCtor (fueledOps mode F) env₀ env T lps nP nIdx rs isProp large cvC nF cvTa) =
      checkSumCtor (fueledOpsSilent mode F false) env₀ env T lps nP nIdx rs isProp large cvC nF cvTa := by
  unfold checkSumCtor
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_ite,
    toSilent_unwrapOr, toSilent_checkConstantVal, toSilent_normCtorVal,
    toSilent_checkStructFieldSortsI, toSilent_checkStructDomsAt]

theorem toSilent_checkSumCtors (F : Nat) (env₀ env : Env md) (T : Key md) (lps : List LevelParam)
    (nP nIdx : Nat) (rs : Level) (isProp large : Bool) (cvTa : ConstantVal md) :
    ∀ cs : List (ConstantVal md × Nat),
      toSilent (checkSumCtors (fueledOps mode F) env₀ env T lps nP nIdx rs isProp large cvTa cs) =
        checkSumCtors (fueledOpsSilent mode F false) env₀ env T lps nP nIdx rs isProp large cvTa cs
  | [] => rfl
  | c :: cs => by
    unfold checkSumCtors
    simp only [toSilent_bind, toSilent_map, toSilent_pure, toSilent_checkSumCtor,
      toSilent_checkSumCtors F env₀ env T lps nP nIdx rs isProp large cvTa cs]

theorem toSilent_checkNativeRules (envR : Env md) (rlps : List LevelParam) (T : Key md)
    (lps : List LevelParam) (elim : LevelParam) (large : Bool) (nP nIdx : Nat) (tty : Expr md)
    (ctors : List (Key md × Nat × Expr md × List Nat)) (recC : Key md) (rlvls : List Level) :
    ∀ k j : Nat,
      toSilent (checkNativeRules (m := CheckM md) envR rlps T lps elim large nP nIdx tty ctors
          recC rlvls k j) =
        checkNativeRules (m := SilentM md) envR rlps T lps elim large nP nIdx tty ctors
          recC rlvls k j
  | 0, _ => rfl
  | k + 1, j => by
    unfold checkNativeRules
    simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
      toSilent_pure, toSilent_throw, toSilent_ite, toSilent_unwrapOr,
      toSilent_checkNativeRules envR rlps T lps elim large nP nIdx tty ctors recC rlvls k (j + 1)]

theorem toSilent_checkNativeRec (F : Nat) (env : Env md) (p : NativeParts md)
    (cvTa : ConstantVal md) (ctorsA : List (ConstantVal md × Nat)) :
    toSilent (checkNativeRec (fueledOps mode F) env p cvTa ctorsA) =
      checkNativeRec (fueledOpsSilent mode F false) env p cvTa ctorsA := by
  unfold checkNativeRec
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_ite,
    toSilent_fueledOps_isDefEq, toSilent_fueledOps_inferType, toSilent_fueledOps_ensureSort,
    toSilent_unwrapOr, toSilent_checkConstantVal, toSilent_checkNativeRules]

theorem toSilent_checkNativeTable (p : NativeParts md) (ctorsA : List (ConstantVal md × Nat))
    (sortss : List (List Level)) (env : Env md) :
    toSilent (checkNativeTable (m := CheckM md) p ctorsA sortss env) =
      checkNativeTable (m := SilentM md) p ctorsA sortss env := by
  unfold checkNativeTable
  split
  · split
    · exact toSilent_checkStructProjTable ..
    · rfl
  · rfl

theorem toSilent_classifyFixKinds (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (ctorsA : List (ConstantVal md × Nat)) :
    toSilent (classifyFixKinds (m := CheckM md) T lps nP nIdx ctorsA) =
      classifyFixKinds (m := SilentM md) T lps nP nIdx ctorsA := by
  unfold classifyFixKinds
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_ite, toSilent_unwrapOr]

theorem toSilent_checkNativePass (F : Nat) (env : Env md) (p : NativeParts md) (isRec : Bool) :
    toSilent (checkNativePass (fueledOps mode F) env p isRec) =
      checkNativePass (fueledOpsSilent mode F false) env p isRec := by
  unfold checkNativePass
  simp only [toSilent_bind, toSilent_map, toSilent_pure, toSilent_checkSumInd, toSilent_checkSumCtors,
    toSilent_classifyFixKinds]

theorem toSilent_checkNativeTail (F : Nat) (env : Env md) (q : (NativePass md) (Env md)) :
    toSilent (checkNativeTail (fueledOps mode F) env q) =
      checkNativeTail (fueledOpsSilent mode F false) env q := by
  unfold checkNativeTail
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_ite,
    toSilent_checkNativeTable, toSilent_checkNativeRec, toSilent_unwrapOr,
    toSilent_checkStructFieldSortsI]

theorem toSilent_checkNative (F : Nat) (env : Env md) (p : NativeParts md) :
    toSilent (checkNative (fueledOps mode F) env p) =
      checkNative (fueledOpsSilent mode F false) env p := by
  unfold checkNative
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_ite,
    toSilent_checkNativePass, toSilent_checkNativeTail]

/-! ### `toSilent` for `checkModeled` -/

theorem toSilent_checkDefEqList (F : Nat) (env : Env md) (depth : Nat) :
    ∀ (as bs : List (Expr md)),
      toSilent (checkDefEqList (fueledOps mode F) env depth as bs) =
        checkDefEqList (fueledOpsSilent mode F false) env depth as bs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    unfold checkDefEqList
    simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
      toSilent_pure, toSilent_throw, toSilent_ite,
      toSilent_fueledOps_isDefEq, toSilent_checkDefEqList F env depth as bs]

theorem toSilent_checkTypedList (F : Nat) (env : Env md) (depth : Nat) :
    ∀ (as bs : List (Expr md)),
      toSilent (checkTypedList (fueledOps mode F) env depth as bs) =
        checkTypedList (fueledOpsSilent mode F false) env depth as bs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    unfold checkTypedList
    simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
      toSilent_pure, toSilent_throw, toSilent_ite,
      toSilent_fueledOps_inferType, toSilent_fueledOps_isDefEq,
      toSilent_checkTypedList F env depth as bs]

theorem toSilent_checkAnnotList (F : Nat) (env : Env md) (depth : Nat) :
    ∀ (as : List (Expr md)),
      toSilent (checkAnnotList (fueledOps mode F) env depth as) =
        checkAnnotList (fueledOpsSilent mode F false) env depth as
  | [] => rfl
  | a :: as => by
    unfold checkAnnotList
    simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
      toSilent_pure, toSilent_throw, toSilent_ite,
      toSilent_fueledOps_annotate, toSilent_checkAnnotList F env depth as]

theorem toSilent_checkIotaSidesTy (F : Nat) (envSelf : Env md) (depth : Nat)
    (alphaS lhsS rhsS : Expr md) (ℓA : Level) (cvName : Key md) :
    toSilent (checkIotaSidesTy mode (fueledOps mode F) envSelf depth alphaS lhsS rhsS ℓA cvName) =
      checkIotaSidesTy mode (fueledOpsSilent mode F false) envSelf depth alphaS lhsS rhsS ℓA cvName := by
  unfold checkIotaSidesTy
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_ite,
    toSilent_fueledOps_inferType, toSilent_fueledOps_isDefEq]

theorem toSilent_checkProjLookups (env' : Env md) (T ctorName : Key md) (lps : List LevelParam)
    (nP nF i : Nat) :
    toSilent (checkProjLookups (m := CheckM md) env' T ctorName lps nP nF i) =
      checkProjLookups (m := SilentM md) env' T ctorName lps nP nF i := by
  unfold checkProjLookups
  repeat' (first | rfl | (rw [toSilent_bind]; congr 1 <;> try funext _) | split)

theorem toSilent_checkProjTy (env' : Env md) (T ctorName : Key md) (lps : List LevelParam)
    (mty : Expr md) (nP nF : Nat) :
    toSilent (checkProjTy (m := CheckM md) env' T ctorName lps mty nP nF) =
      checkProjTy (m := SilentM md) env' T ctorName lps mty nP nF := by
  unfold checkProjTy
  repeat' (first
    | rfl
    | (simp +zetaHave only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
        toSilent_pure, toSilent_throw, toSilent_ite])
    | (congr 1; funext _)
    | split)

theorem toSilent_checkProjShape (pty cty : Expr md) (nP nF : Nat) (cjLps : List LevelParam) :
    toSilent (checkProjShape (m := CheckM md) pty cty nP nF cjLps) =
      checkProjShape (m := SilentM md) pty cty nP nF cjLps := by
  unfold checkProjShape
  repeat' (first | rfl | (rw [toSilent_bind]; congr 1 <;> try funext _) | split)

theorem toSilent_checkProjIota (F : Nat) (env' envSelf : Env md) (T ctorName : Key md)
    (lps : List LevelParam) (cvj : ConstantVal md) (nP nF i : Nat) :
    toSilent (checkProjIota mode (fueledOps mode F) env' envSelf T ctorName lps cvj nP nF i) =
      checkProjIota mode (fueledOpsSilent mode F false) env' envSelf T ctorName lps cvj nP nF i := by
  unfold checkProjIota
  cases env'.find? (auxKey (projModelName T i) .projIota) with
  | none => rfl
  | some ci =>
    cases ci with
    | thmInfo tcv _ =>
      dsimp only
      by_cases hlp : tcv.levelParams = lps
      · simp +zetaHave only [hlp, ↓reduceIte]
        cases tcv.type.stripPis (nP + nF) with
        | none =>
          simp +zetaHave only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_throw,
            SilentM.throw_eq, SilentM.error_bind, SilentM.map_error, SilentM.seqRight_error] <;> rfl
        | some sb =>
          cases cvj.type.stripPis (nP + nF) with
          | none =>
            simp +zetaHave only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_throw,
              SilentM.throw_eq, SilentM.error_bind, SilentM.map_error, SilentM.seqRight_error] <;> rfl
          | some cb =>
            dsimp only
            by_cases hdom : domsMatchAux (fun _ e => e.renameConsts (projFwd T ctorName nF))
                sb.1 cb.1 0 0 (nP + nF) = true
            · simp +zetaHave only [hdom, ↓reduceIte]
              split <;>
              simp +zetaHave only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
                toSilent_pure, toSilent_throw, SilentM.throw_eq, SilentM.error_bind,
                SilentM.map_error, SilentM.seqRight_error, toSilent_ite, toSilent_unwrapOr,
                toSilent_checkIotaSidesTy] <;> rfl
            · simp +zetaHave only [hdom, Bool.false_eq_true, ↓reduceIte, toSilent_bind,
                toSilent_map, toSilent_seqRight, toSilent_throw, SilentM.throw_eq,
                SilentM.error_bind, SilentM.map_error, SilentM.seqRight_error] <;> rfl
      · simp +zetaHave only [hlp, ↓reduceIte, toSilent_bind, toSilent_map, toSilent_seqRight,
          toSilent_throw, SilentM.throw_eq, SilentM.error_bind, SilentM.map_error,
          SilentM.seqRight_error] <;> rfl
    | _ => rfl

theorem toSilent_checkProjRule (F : Nat) (env' : Env md) (pty : Expr md) (cvj : ConstantVal md)
    (lps : List LevelParam) (nP nF i : Nat) :
    toSilent (checkProjRule (fueledOps mode F) env' pty cvj lps nP nF i) =
      checkProjRule (fueledOpsSilent mode F false) env' pty cvj lps nP nF i := by
  unfold checkProjRule
  repeat' (first
    | rfl
    | (simp +zetaHave only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
        toSilent_pure, toSilent_throw, toSilent_ite, toSilent_unwrapOr, toSilent_checkDefEqList,
        toSilent_fueledOps_annotate, toSilent_fueledOps_inferType, toSilent_fueledOps_isDefEq])
    | (congr 1; funext _)
    | split)

theorem toSilent_checkProjFn (F : Nat) (env' : Env md) (T ctorName : Key md)
    (lps : List LevelParam) (nP nF i : Nat) :
    toSilent (checkProjFn mode (fueledOps mode F) env' T ctorName lps nP nF i) =
      checkProjFn mode (fueledOpsSilent mode F false) env' T ctorName lps nP nF i := by
  unfold checkProjFn
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_ite,
    toSilent_checkProjLookups, toSilent_checkProjTy, toSilent_checkProjShape,
    toSilent_checkProjRule, toSilent_checkProjIota, toSilent_fueledOps_inferType] <;>
  repeat' (first | rfl | (congr 1; funext _) | split)

theorem toSilent_installProjFnStep (F : Nat) (T ctorName : Key md) (lps : List LevelParam)
    (nP nF : Nat) (e : Env md) (i : Nat) :
    toSilent (installProjFnStep mode (fueledOps mode F) T ctorName lps nP nF e i) =
      installProjFnStep mode (fueledOpsSilent mode F false) T ctorName lps nP nF e i := by
  unfold installProjFnStep
  split
  · exact toSilent_checkProjFn F e T ctorName lps nP nF i
  · rfl

theorem toSilent_checkIotaThm (F : Nat) (env' envSelf : Env md) (f : Key md → Key md)
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md) (mI rP j : Nat) (r : RecRule md)
    (cvj : ConstantVal md) (cnP cnF : Nat) (rhsA : Expr md) :
    toSilent (checkIotaThm mode (fueledOps mode F) env' envSelf f cvName lps tyA
        mI rP j r cvj cnP cnF rhsA) =
      checkIotaThm mode (fueledOpsSilent mode F false) env' envSelf f cvName lps tyA
        mI rP j r cvj cnP cnF rhsA := by
  unfold checkIotaThm
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_ite,
    toSilent_fueledOps_isDefEq, toSilent_fueledOps_inferType, toSilent_unwrapOr,
    toSilent_checkDefEqList, toSilent_checkTypedList, toSilent_checkIotaSidesTy]

theorem toSilent_checkIotaThmN (F : Nat) (env' envSelf : Env md) (f : Key md → Key md)
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md) (mI rP j : Nat) (r : RecRule md)
    (cvj : ConstantVal md) (cnP cnF : Nat) (rhsA : Expr md) :
    toSilent (checkIotaThmN mode (fueledOps mode F) env' envSelf f cvName lps tyA
        mI rP j r cvj cnP cnF rhsA) =
      checkIotaThmN mode (fueledOpsSilent mode F false) env' envSelf f cvName lps tyA
        mI rP j r cvj cnP cnF rhsA := by
  unfold checkIotaThmN
  split
  · rfl
  · simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
      toSilent_pure, toSilent_throw, toSilent_ite,
      toSilent_fueledOps_isDefEq, toSilent_fueledOps_inferType, toSilent_unwrapOr,
      toSilent_checkDefEqList, toSilent_checkTypedList, toSilent_checkAnnotList,
      toSilent_checkIotaSidesTy]

theorem toSilent_checkIotaRule (F : Nat) (env' envSelf : Env md) (f : Key md → Key md)
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md) (mI rP j : Nat) (r : RecRule md) :
    toSilent (checkIotaRule mode (fueledOps mode F) env' envSelf f cvName lps tyA mI rP j r) =
      checkIotaRule mode (fueledOpsSilent mode F false) env' envSelf f cvName lps tyA mI rP j r := by
  unfold checkIotaRule
  repeat' (first
    | rfl
    | (simp +zetaHave only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
        toSilent_pure, toSilent_throw, toSilent_ite,
        toSilent_fueledOps_annotate, toSilent_fueledOps_inferType,
        toSilent_checkIotaThm, toSilent_checkIotaThmN])
    | (congr 1; funext _)
    | split)

theorem toSilent_checkIotaRules (F : Nat) (env' envSelf : Env md) (f : Key md → Key md)
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md) (mI rP : Nat) :
    ∀ (j : Nat) (rules : List (RecRule md)),
      toSilent (checkIotaRules mode (fueledOps mode F) env' envSelf f cvName lps tyA mI rP j rules) =
        checkIotaRules mode (fueledOpsSilent mode F false) env' envSelf f cvName lps tyA mI rP j rules
  | _, [] => rfl
  | j, r :: rest => by
    unfold checkIotaRules
    simp only [toSilent_bind, toSilent_map, toSilent_pure, toSilent_checkIotaRule,
      toSilent_checkIotaRules F env' envSelf f cvName lps tyA mI rP (j + 1) rest]

theorem toSilent_checkMemberVal (F : Nat) (blockNames : List (Key md)) (env' : Env md)
    (cv : ConstantVal md) :
    toSilent (checkMemberVal (fueledOps mode F) blockNames env' cv) =
      checkMemberVal (fueledOpsSilent mode F false) blockNames env' cv := by
  unfold checkMemberVal
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_ite, toSilent_checkConstantVal] <;>
  repeat' (first | rfl | (congr 1; funext _) | split)

theorem toSilent_checkIndMember (F : Nat) (blockNames : List (Key md)) (caps : IndCaps md)
    (env' : Env md) (ci : ConstantInfo md) :
    toSilent (checkIndMember (fueledOps mode F) blockNames caps env' ci) =
      checkIndMember (fueledOpsSilent mode F false) blockNames caps env' ci := by
  unfold checkIndMember
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_checkMemberVal] <;>
  repeat' (first | rfl | (congr 1; funext _) | split)

theorem toSilent_provisionRecs (F : Nat) (blockNames : List (Key md)) :
    ∀ (envAcc : Env md) (recs : List (ConstantInfo md)),
      toSilent (provisionRecs (fueledOps mode F) blockNames envAcc recs) =
        provisionRecs (fueledOpsSilent mode F false) blockNames envAcc recs
  | _, [] => rfl
  | envAcc, ci :: rest => by
    unfold provisionRecs
    cases ci with
    | recInfo cv mI rP rules =>
      simp only [toSilent_bind, toSilent_map, toSilent_pure, toSilent_checkMemberVal,
        toSilent_provisionRecs F blockNames _ rest]
    | _ => rfl

theorem toSilent_checkIndRecs (F : Nat) (blockNames : List (Key md)) (env₂ : Env md)
    (recs : List (ConstantInfo md)) :
    toSilent (checkIndRecs mode (fueledOps mode F) blockNames env₂ recs) =
      checkIndRecs mode (fueledOpsSilent mode F false) blockNames env₂ recs := by
  unfold checkIndRecs
  simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
    toSilent_pure, toSilent_throw, toSilent_ite,
    toSilent_provisionRecs, toSilent_foldlM, toSilent_checkIotaRules]

theorem toSilent_checkModeled (F : Nat) (env : Env md) (block : List (ConstantInfo md)) :
    toSilent (checkModeled mode (fueledOps mode F) env block) =
      checkModeled mode (fueledOpsSilent mode F false) env block := by
  unfold checkModeled
  repeat' (first
    | rfl
    | (simp +zetaHave only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_seqLeft,
        toSilent_pure, toSilent_throw, toSilent_ite,
        toSilent_foldlM, toSilent_checkIndMember, toSilent_checkIndRecs, toSilent_installProjFnStep])
    | (congr 1; funext _)
    | split)

/-! ### `toSilent` for the uniform installer (`checkBlock`) and the shapeless decline

One instantiation of the installer's stage lemmas (`BlockRel/Inst.lean`) at
the erasure relation `silentRelX` (`BlockRel/Nat.lean`). -/

theorem fueledOps_silentOpsRelAt (F : Nat) (env : Env md) :
    OpsRelAt silentRelX env (fueledOps mode F) (fueledOpsSilent mode F false) :=
  ⟨toSilent_fueledOps_annotate mode F env, toSilent_fueledOps_inferType mode F env,
    toSilent_fueledOps_isDefEq mode F env, toSilent_fueledOps_ensureSort mode F env,
    toSilent_fueledOps_whnf mode F env, toSilent_fueledOps_leqLevel mode F⟩

theorem toSilent_checkBlock (F : Nat) (env : Env md) (block : List (ConstantInfo md))
    (p : BlockParts md) :
    toSilent (checkBlock (fueledOps mode F) env block p) =
      checkBlock (fueledOpsSilent mode F false) env block p :=
  checkBlock_rel (fun env' => fueledOps_silentOpsRelAt F env') env block p

theorem toSilent_checkShapeless (F : Nat) (env : Env md) (block : List (ConstantInfo md)) :
    toSilent (checkShapeless (fueledOps mode F) env block) =
      checkShapeless (fueledOpsSilent mode F false) env block :=
  checkShapeless_rel (fueledOps_silentOpsRelAt F env) block

/-- The shapeless decline never returns (silent form). -/
theorem checkShapeless_silent_error (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (block : List (ConstantInfo md)) : checkShapeless ops env block = .error () := by
  have key : ∀ {α β : Type} (x : SilentM md α) (e : CheckError md),
      (x >>= fun _ => (throw e : SilentM md β)) = .error () := by
    intro α β x e
    cases x <;> rfl
  unfold checkShapeless
  exact key _ _

/-- The shapeless decline never returns (erased form). -/
theorem toSilent_checkShapeless_error (F : Nat) (env : Env md) (block : List (ConstantInfo md)) :
    toSilent (checkShapeless (fueledOps mode F) env block) = .error () :=
  (toSilent_checkShapeless F env block).trans (checkShapeless_silent_error _ env block)

/-! ### `checkDivModEvidenceSilent` and `checkDeclSilent` soundness -/

theorem checkDivModEvidenceSilent_sound_pure {F : Nat} {ev : Evidences md}
    {env env2 : Env md} {c : Key md}
    (h : checkDivModEvidenceSilent (fueledOpsSilent mode F false) ev env env2 c = .ok ()) :
    checkDivModEvidence (m := CheckM md) (fueledOps mode F) ev env env2 c = .ok () := by
  unfold checkDivModEvidenceSilent at h
  unfold checkDivModEvidence
  by_cases hg : divModEnvGuard env2 c = true
  case neg => simp [hg] at h
  simp only [hg, ↓reduceIte] at h ⊢
  cases hf : env2.find? c with
  | none => simp [hf] at h
  | some ci =>
    rw [hf] at h
    cases ci with
    | defnInfo cv value' hint =>
      cases hp : evidenceProofs ev c with
      | none => simp [hp] at h
      | some proofs =>
        rw [hp] at h
        dsimp only at h ⊢
        by_cases hloc : (divModCertsGuard proofs env c value' &&
            evidenceLocalTrie env.find? c value' proofs) = true
        case neg => simp [hloc] at h
        simp only [hloc, ↓reduceIte] at h
        obtain ⟨hcg, hlt⟩ := Bool.and_eq_true _ _ |>.mp hloc
        have hle := evidenceLocalTrie_sound env.find? c value' proofs hlt
        simp only [hcg, hle, Bool.and_self, ↓reduceIte]
        have hcerts : checkDivModCerts (fueledOpsSilent mode F false) env c value'
            (divModCertStmts c) proofs = .ok true := by
          change (match checkDivModCerts (fueledOpsSilent mode F false) env c value'
              (divModCertStmts c) proofs with
            | SilentM.ok true => SilentM.pure ()
            | _ => SilentM.error ()) = SilentM.ok () at h
          cases hc : checkDivModCerts (fueledOpsSilent mode F false) env c value'
              (divModCertStmts c) proofs with
          | error _ => rw [hc] at h; exact nomatch h
          | ok b =>
            rw [hc] at h
            cases b with
            | true => rfl
            | false => exact nomatch h
        rw [← toSilent_checkDivModCerts] at hcerts
        have hcertsP := toSilent_eq_ok hcerts
        rw [hcertsP]
        rfl
    | _ => simp at h

/-- **Soundness of `checkDeclSilent`**: every declaration accepted by the `Msg`-erased,
`HashSet`-free pure checker is accepted with the exact same resulting environment by
`checkDecl mode (fueledOps mode F) ev`. -/
theorem checkDeclSilent_sound_pure {F : Nat} {ev : Evidences md}
    {env env' : Env md} {d : Declaration md}
    (h : checkDeclSilent mode F ev env d = .ok env') :
    checkDecl mode (fueledOps mode F) ev env d = .ok env' := by
  unfold checkDeclSilent checkDeclSilentWith at h
  cases d with
  | defnDecl cv value hint =>
    dsimp only at h
    unfold checkDecl
    dsimp only
    by_cases hct : cv.name.isCompilerTrust = true
    · rw [if_pos hct] at h; exact nomatch h
    rw [if_neg hct] at h ⊢
    rw [← toSilent_checkConstantValSilent] at h
    cases hccv : checkConstantVal (fueledOps mode F) env cv with
    | error _ => rw [hccv] at h; exact nomatch h
    | ok cv' =>
      rw [hccv] at h
      dsimp only [toSilent_ok, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure_def, Bind.bind, Except.bind] at h ⊢
      rw [← toSilent_checkDefnValSilent] at h
      cases hdef : checkDefnVal (fueledOps mode F) env cv' value hint with
      | error _ => rw [hdef] at h; exact nomatch h
      | ok env2 =>
        rw [hdef] at h
        dsimp only [toSilent_ok, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure_def, Bind.bind, Except.bind] at h ⊢
        by_cases hno : natOpNames.contains cv'.name = true
        · rw [if_pos hno] at h ⊢
          by_cases hev : evidenceDefeqOk ev cv'.name = true
          case neg => simp [hev] at h
          simp only [hev, ↓reduceIte] at h ⊢
          by_cases hg : (natOpGuard env2 cv'.name &&
              (natOpDeps cv'.name).all (natOpStoredOk env2)) = true
          case neg => simp [hg] at h
          simp only [hg, ↓reduceIte] at h ⊢
          cases hf : env2.find? cv'.name with
          | none => simp [hf] at h
          | some ci =>
            rw [hf] at h
            cases ci with
            | defnInfo _ value' _ =>
              dsimp only at h ⊢
              rw [← toSilent_certifyNatEqs] at h
              cases hcert : certifyNatEqs (fueledOps mode F) env
                  ((natOpEquations 0 cv'.name).map fun eq =>
                    (Expr.substConst0 cv'.name value' eq.1,
                     Expr.substConst0 cv'.name value' eq.2)) with
              | error _ => rw [hcert] at h; exact nomatch h
              | ok okB =>
                rw [hcert] at h
                cases okB with
                | false => simp [toSilent_ok] at h
                | true =>
                  simp only [toSilent_ok, ↓reduceIte, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure_def, Except.bind, pure_bind] at h ⊢
                  by_cases hdm : natDivModNames.contains cv'.name = true
                  · rw [if_pos hdm] at h ⊢
                    cases hdiv : checkDivModEvidenceSilent (fueledOpsSilent mode F false)
                        ev env env2 cv'.name with
                    | error _ => rw [hdiv] at h; exact nomatch h
                    | ok u =>
                      cases u
                      rw [hdiv] at h
                      rw [checkDivModEvidenceSilent_sound_pure hdiv]
                      simpa [Bind.bind, Except.bind, pure, Except.pure] using h
                  · rw [if_neg hdm] at h ⊢
                    simpa [Bind.bind, Except.bind, pure, Except.pure] using h
            | _ => simp at h
        · rw [if_neg hno] at h ⊢
          by_cases hdm : natDivModNames.contains cv'.name = true
          · rw [if_pos hdm] at h ⊢
            cases hdiv : checkDivModEvidenceSilent (fueledOpsSilent mode F false)
                ev env env2 cv'.name with
            | error _ => rw [hdiv] at h; exact nomatch h
            | ok u =>
              cases u
              rw [hdiv] at h
              rw [checkDivModEvidenceSilent_sound_pure hdiv]
              simpa [Bind.bind, Except.bind, pure, Except.pure] using h
          · rw [if_neg hdm] at h ⊢
            simpa [Bind.bind, Except.bind, pure, Except.pure] using h
  | thmDecl cv value =>
    dsimp only at h
    unfold checkDecl
    dsimp only
    by_cases hct : cv.name.isCompilerTrust = true
    · rw [if_pos hct] at h; exact nomatch h
    rw [if_neg hct] at h ⊢
    rw [← toSilent_checkConstantValSilent] at h
    cases hccv : checkConstantVal (fueledOps mode F) env cv with
    | error _ => rw [hccv] at h; exact nomatch h
    | ok cv' =>
      rw [hccv] at h
      dsimp only [toSilent_ok, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure_def, Bind.bind, Except.bind] at h ⊢
      rw [← toSilent_checkThmValSilent] at h
      exact toSilent_eq_ok h
  | opaqueDecl cv value =>
    dsimp only at h
    unfold checkDecl
    dsimp only
    by_cases hct : cv.name.isCompilerTrustOpaque = true
    · rw [if_pos hct] at h ⊢
      by_cases hpin : (anchorMismatch? cv).isNone = true
      case neg => rw [if_neg hpin] at h; exact nomatch h
      rw [if_pos hpin] at h ⊢
      by_cases hdup : (env.find? cv.name).isSome = true
      · rw [if_pos hdup] at h; exact nomatch h
      rw [if_neg hdup] at h ⊢
      by_cases hlb : value.looseBVarsBounded 0 = true
      case neg => simp [hlb] at h
      simp only [hlb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hfv : value.hasFvar = true
      · rw [if_pos hfv] at h; exact nomatch h
      rw [if_neg hfv] at h ⊢
      by_cases hlp : value.allLevelParamsDefined cv.levelParams = true
      case neg => simp [hlp] at h
      simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [← toSilent_checkConstantValSilent] at h
      cases hccv : checkConstantVal (fueledOps mode F) env cv with
      | error _ => rw [hccv] at h; exact nomatch h
      | ok _ =>
        rw [hccv] at h
        simpa [toSilent_ok, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure_def, Bind.bind, Except.bind, pure, Except.pure] using h
    · rw [if_neg hct] at h ⊢
      by_cases hcta : cv.name.isCompilerTrustAxiom = true
      · rw [if_pos hcta] at h; exact nomatch h
      rw [if_neg hcta] at h ⊢
      rw [← toSilent_checkConstantValSilent] at h
      cases hccv : checkConstantVal (fueledOps mode F) env cv with
      | error _ => rw [hccv] at h; exact nomatch h
      | ok cv' =>
        rw [hccv] at h
        dsimp only [toSilent_ok, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure_def, Bind.bind, Except.bind] at h ⊢
        rw [← toSilent_checkOpaqueValSilent] at h
        exact toSilent_eq_ok h
  | axiomDecl cv =>
    dsimp only at h
    unfold checkDecl
    dsimp only
    by_cases hqs : cv.name = quotSoundName
    · rw [if_pos hqs] at h ⊢
      by_cases hpin : ConstantInfo.canonEq (.axiomInfo cv)
          (quotBasis.getD 4 (.axiomInfo default)) = true
      · rw [if_pos hpin] at h ⊢
        simpa [Bind.bind, Except.bind, pure, Except.pure] using h
      · rw [if_neg hpin] at h; exact nomatch h
    · rw [if_neg hqs] at h ⊢
      by_cases hct : cv.name.isCompilerTrustAxiom = true
      · rw [if_pos hct] at h ⊢
        by_cases hpin : (anchorMismatch? cv).isNone = true
        case neg => rw [if_neg hpin] at h; exact nomatch h
        rw [if_pos hpin] at h ⊢
        by_cases hdup : (env.find? cv.name).isSome = true
        · rw [if_pos hdup] at h; exact nomatch h
        rw [if_neg hdup] at h ⊢
        by_cases htc : cv.name.isTrustCompiler = true
        · rw [if_pos htc] at h
          rw [if_pos (Key.isTrustCompiler_iff.mp htc)]
          rw [← toSilent_checkConstantValSilent] at h
          cases hccv : checkConstantVal (fueledOps mode F) env cv with
          | error _ => rw [hccv] at h; exact nomatch h
          | ok _ =>
            rw [hccv] at h
            simpa [toSilent_ok, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure_def, Bind.bind, Except.bind, pure, Except.pure] using h
        · rw [if_neg htc] at h
          rw [if_neg (fun heq => htc (Key.isTrustCompiler_iff.mpr heq))]
          by_cases hnd : LevelParam.nodup cv.levelParams = true
          case neg => simp [hnd] at h
          simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hlb : cv.type.looseBVarsBounded 0 = true
          case neg => simp [hlb] at h
          simp only [hlb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hfv : cv.type.hasFvar = true
          · rw [if_pos hfv] at h; exact nomatch h
          rw [if_neg hfv] at h ⊢
          by_cases hlp : cv.type.allLevelParamsDefined cv.levelParams = true
          case neg => simp [hlp] at h
          simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
          simpa [Bind.bind, Except.bind, pure, Except.pure] using h
      · rw [if_neg hct] at h ⊢
        by_cases hcto : cv.name.isCompilerTrustOpaque = true
        · rw [if_pos hcto] at h; exact nomatch h
        rw [if_neg hcto] at h ⊢
        rw [← toSilent_checkConstantValSilent] at h
        cases hccv : checkConstantVal (fueledOps mode F) env cv with
        | error _ => rw [hccv] at h; exact nomatch h
        | ok cvA =>
          rw [hccv] at h
          dsimp only [toSilent_ok, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure_def, Bind.bind, Except.bind] at h ⊢
          by_cases hstd : stdAxiomOk env cvA = true
          · rw [if_pos hstd] at h ⊢
            simpa [Bind.bind, Except.bind, pure, Except.pure] using h
          · rw [if_neg hstd] at h ⊢
            by_cases hpc : cvA.name = propextName ∨ cvA.name = choiceName
            · rw [if_pos hpc] at h; exact nomatch h
            · rw [if_neg hpc] at h ⊢
              by_cases htol : cvA.name = sorryAxName
              · rw [if_pos htol] at h ⊢
                simpa [Bind.bind, Except.bind, pure, Except.pure] using h
              · rw [if_neg htol] at h; exact nomatch h
  | basisDecl kind =>
    dsimp only at h
    rw [← toSilent_checkBasisDecl] at h
    exact toSilent_eq_ok h
  | indDecl block nP =>
    dsimp only at h
    unfold checkDecl
    dsimp only
    by_cases hsh : indShapeOk env.find? block = true
    case neg => simp [hsh] at h
    simp only [hsh, ↓reduceIte, checkIndShape, pure_bind] at h ⊢
    cases hpin : basisPinHit block with
    | some kind =>
      rw [hpin] at h
      dsimp only at h ⊢
      rw [← toSilent_checkBasisDecl] at h
      exact toSilent_eq_ok h
    | none =>
      rw [hpin] at h
      dsimp only at h ⊢
      by_cases hnp : indParamsOk nP block = true
      case neg => rw [if_neg hnp] at h; exact nomatch h
      rw [if_pos hnp] at h ⊢
      cases hbp : blockParts? nP block with
      | some p =>
        rw [hbp] at h
        dsimp only at h ⊢
        rw [← toSilent_checkBlock] at h
        exact toSilent_eq_ok h
      | none =>
        rw [hbp] at h
        exact nomatch h
  | quotDecl k cv =>
    dsimp only at h
    unfold checkDecl
    dsimp only
    by_cases hqp : quotPinHit k cv = true
    case neg => rw [if_neg hqp] at h; exact nomatch h
    rw [if_pos hqp] at h ⊢
    cases k with
    | type =>
      rw [← toSilent_checkBasisDecl] at h
      exact toSilent_eq_ok h
    | _ => simpa [Bind.bind, Except.bind, pure, Except.pure] using h

/-- **Soundness of `checkDeclsSilentFrom`**: folding `checkDeclSilent` from `env₀`
refines folding `checkDecl mode (fueledOps mode F) ev` from `env₀`. -/
theorem checkDeclsSilentFrom_sound_pure {F : Nat} {ev : Evidences md} :
    ∀ {ds : List (Declaration md)} {env₀ env' : Env md},
      checkDeclsSilentFrom mode F ev env₀ ds = .ok env' →
      ds.foldlM (checkDecl mode (fueledOps mode F) ev) env₀ = .ok env'
  | [], _, _, h => by
    simp only [checkDeclsSilentFrom, List.foldlM, SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h ⊢
    exact h
  | d :: ds, env₀, env', h => by
    simp only [checkDeclsSilentFrom, List.foldlM, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure, Bind.bind, Except.bind] at h ⊢
    cases hd : checkDeclSilent mode F ev env₀ d with
    | error _ => rw [hd] at h; exact nomatch h
    | ok env₁ =>
      rw [hd] at h
      rw [checkDeclSilent_sound_pure hd]
      exact checkDeclsSilentFrom_sound_pure h

/-- **Soundness of `checkDeclsSilent`**: accepting runs of `checkDeclsSilent` refine
`checkDeclsPure mode (fueledOps mode F) ev`. -/
theorem checkDeclsSilent_sound_pure {F : Nat} {ev : Evidences md}
    {ds : List (Declaration md)} {env' : Env md}
    (h : checkDeclsSilent mode F ev ds = .ok env') :
    checkDeclsPure mode (fueledOps mode F) ev ds = .ok env' :=
  checkDeclsSilentFrom_sound_pure h

/-- Exact equality `checkDeclSilent = toSilent ∘ checkDecl` on any declaration that
is not a `natDivModNames` definition. -/
theorem checkDeclSilent_eq_toSilent_of_not_divMod (F : Nat) (ev : Evidences md)
    (env : Env md) (d : Declaration md)
    (hndm : ∀ cv v hint, d = .defnDecl cv v hint → natDivModNames.contains cv.name = false) :
    checkDeclSilent mode F ev env d =
      toSilent (checkDecl mode (fueledOps mode F) ev env d) := by
  unfold checkDeclSilent checkDeclSilentWith checkDecl
  cases d with
  | defnDecl cv value hint =>
    have hdm := hndm cv value hint rfl
    dsimp only
    by_cases hct : cv.name.isCompilerTrust = true
    · simp [hct]
    simp only [hct, Bool.false_eq_true, ↓reduceIte, toSilent_bind,
      ← toSilent_checkConstantValSilent]
    cases hccv : checkConstantVal (fueledOps mode F) env cv with
    | error _ => rfl
    | ok cv' =>
      have hccvS : checkConstantValSilent (fueledOpsSilent mode F false) env cv = .ok cv' := by
        rw [← toSilent_checkConstantValSilent, hccv]; rfl
      obtain ⟨_, _, _, _, _, _, type', _, _, _, _, _, _, _, _, rfl⟩ :=
        checkConstantValSilent_inv hccvS
      simp only [toSilent_bind, toSilent_ok, SilentM.ok_bind, ← toSilent_checkDefnValSilent]
      cases hdef : checkDefnVal (fueledOps mode F) env { cv with type := type' } value hint with
      | error _ => rfl
      | ok env2 =>
        simp +zetaHave only [toSilent_ok, SilentM.ok_bind, toSilent_bind, toSilent_map,
          toSilent_seqRight, toSilent_ite, toSilent_pure, toSilent_throw, SilentM.throw_eq,
          SilentM.map_error, SilentM.error_bind, SilentM.seqRight_error,
          hdm, Bool.false_eq_true, ↓reduceIte]
        by_cases hno : natOpNames.contains cv.name = true
        · simp +zetaHave only [hno, ↓reduceIte, toSilent_bind, toSilent_map, toSilent_seqRight,
            toSilent_ite, toSilent_pure, toSilent_throw, SilentM.throw_eq, SilentM.map_error,
            SilentM.error_bind, SilentM.seqRight_error]
          by_cases hev : evidenceDefeqOk ev cv.name = true
          · simp +zetaHave only [hev, ↓reduceIte, toSilent_bind, toSilent_map, toSilent_seqRight,
              toSilent_ite, toSilent_pure, toSilent_throw, SilentM.throw_eq, SilentM.map_error,
              SilentM.error_bind, SilentM.seqRight_error]
            by_cases hg : (natOpGuard env2 cv.name &&
                (natOpDeps cv.name).all (natOpStoredOk env2)) = true
            · simp +zetaHave only [hg, ↓reduceIte, toSilent_bind, toSilent_map, toSilent_seqRight,
                toSilent_ite, toSilent_pure, toSilent_throw, SilentM.throw_eq, SilentM.map_error,
                SilentM.error_bind, SilentM.seqRight_error]
              cases env2.find? cv.name with
              | none => rfl
              | some ci =>
                cases ci with
                | defnInfo _ value' _ =>
                  simp +zetaHave only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_ite,
                    toSilent_pure, toSilent_throw, SilentM.throw_eq, SilentM.map_error,
                    SilentM.error_bind, SilentM.seqRight_error, toSilent_certifyNatEqs] <;>
                  (congr 1; funext ok; cases ok <;> rfl)
                | _ => rfl
            · simp [hg]
          · simp [hev]
        · simp [List.contains_iff_mem] at hno; simp [hno]
  | thmDecl cv value =>
    dsimp only
    by_cases hct : cv.name.isCompilerTrust = true
    · simp [hct]
    simp only [hct, Bool.false_eq_true, ↓reduceIte, toSilent_bind,
      toSilent_checkConstantValSilent, toSilent_checkThmValSilent]
  | opaqueDecl cv value =>
    dsimp only
    by_cases hct : cv.name.isCompilerTrustOpaque = true
    · simp only [hct, ↓reduceIte, toSilent_ite, toSilent_throw, SilentM.throw_eq,
        toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_pure,
        toSilent_checkConstantValSilent]
    · simp only [hct, Bool.false_eq_true, ↓reduceIte, toSilent_ite, toSilent_throw,
        SilentM.throw_eq, toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_pure,
        toSilent_checkConstantValSilent, toSilent_checkOpaqueValSilent]
  | axiomDecl cv =>
    dsimp only
    by_cases hqs : cv.name = quotSoundName
    · simp only [hqs, ↓reduceIte, toSilent_ite, toSilent_pure, toSilent_throw, SilentM.throw_eq]
    · simp only [hqs, ↓reduceIte]
      by_cases hct : cv.name.isCompilerTrustAxiom = true
      · simp only [hct, ↓reduceIte, toSilent_ite, toSilent_throw, SilentM.throw_eq, toSilent_pure]
        by_cases hpin : (anchorMismatch? cv).isNone = true
        · simp only [hpin, ↓reduceIte]
          by_cases hdup : (env.find? cv.name).isSome = true
          · simp [hdup]
          · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
            by_cases htc : cv.name.isTrustCompiler = true
            · rw [if_pos htc, if_pos (Key.isTrustCompiler_iff.mp htc)]
              simp only [toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_pure,
                toSilent_checkConstantValSilent]
            · rw [if_neg htc, if_neg (fun heq => htc (Key.isTrustCompiler_iff.mpr heq))]
        · simp [hpin]
      · simp only [hct, Bool.false_eq_true, ↓reduceIte, toSilent_ite, toSilent_throw,
          SilentM.throw_eq, toSilent_bind, toSilent_map, toSilent_seqRight, toSilent_pure,
          toSilent_checkConstantValSilent]
  | basisDecl kind =>
    exact (toSilent_checkBasisDecl env kind).symm
  | indDecl block nP =>
    dsimp only
    by_cases hsh : indShapeOk env.find? block = true
    · simp only [hsh, ↓reduceIte, checkIndShape, toSilent_bind, toSilent_pure, pure_bind]
      cases basisPinHit block with
      | some kind => exact (toSilent_checkBasisDecl env kind).symm
      | none =>
        by_cases hnp : indParamsOk nP block = true
        · simp only [hnp, ↓reduceIte]
          cases blockParts? nP block with
          | some p => exact (toSilent_checkBlock F env block p).symm
          | none => exact (toSilent_checkShapeless_error F env block).symm
        · simp [hnp]
    · simp [hsh, checkIndShape]
  | quotDecl k cv =>
    dsimp only
    by_cases hqp : quotPinHit k cv = true
    · simp only [hqp, ↓reduceIte]
      cases k with
      | type => exact (toSilent_checkBasisDecl env .quotK).symm
      | _ => rfl
    · simp [hqp]

/-- Exact `Iff` equivalence of `checkDeclsSilentFrom` and `foldlM (checkDecl ...)`
on declaration lists without `natDivModNames` definitions. -/
theorem checkDeclsSilentFrom_iff_of_no_divMod {F : Nat} {ev : Evidences md} :
    ∀ {ds : List (Declaration md)} {env₀ env' : Env md},
      (∀ d ∈ ds, ∀ cv v hint, d = .defnDecl cv v hint → natDivModNames.contains cv.name = false) →
      (checkDeclsSilentFrom mode F ev env₀ ds = .ok env' ↔
       ds.foldlM (checkDecl mode (fueledOps mode F) ev) env₀ = .ok env')
  | [], _, _, _ => by
    simp [checkDeclsSilentFrom, List.foldlM, pure, Except.pure]
  | d :: ds, env₀, env', hndm => by
    have hdEq := checkDeclSilent_eq_toSilent_of_not_divMod (mode := mode) F ev env₀ d
      (hndm d List.mem_cons_self)
    simp only [checkDeclsSilentFrom, List.foldlM, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure_def, Bind.bind, Except.bind, hdEq]
    cases hd : checkDecl mode (fueledOps mode F) ev env₀ d with
    | error _ => simp
    | ok env₁ =>
      exact checkDeclsSilentFrom_iff_of_no_divMod (F := F) (ev := ev) (ds := ds)
        (env₀ := env₁) (env' := env') (fun x hx => hndm x (List.mem_cons_of_mem d hx))

theorem checkDeclsSilent_iff_of_no_divMod {F : Nat} {ev : Evidences md}
    {ds : List (Declaration md)} {env' : Env md}
    (hndm : ∀ d ∈ ds, ∀ cv v hint, d = .defnDecl cv v hint → natDivModNames.contains cv.name = false) :
    checkDeclsSilent mode F ev ds = .ok env' ↔
      checkDeclsPure mode (fueledOps mode F) ev ds = .ok env' :=
  checkDeclsSilentFrom_iff_of_no_divMod hndm

end DeclToSilent

/-! ## `preAnnotated` soundness into `Rules.Annot` and `DeclRunJ` -/

/-- For ANY `preAnnotated : Bool`, an accepting run of `annotateSilent` satisfies
`Rules.Annot d e e'`. Skipping `annotPwPi`/`annotPwLam` leaves binder `pw`
fields untouched, which `Rules.Annot` permits and `inferBody` validates. -/
theorem annotateSilent_rules (mode : CheckMode) (env : Env md) (preAnnotated : Bool) :
    ∀ (fuel d : Nat) {e e' : Expr md},
      annotateSilent mode env preAnnotated fuel d e = .ok e' →
      Rules.Annot d e e'
  | 0, _, _, _, h => nomatch h
  | fuel + 1, d, e, e', h => by
    simp only [annotateSilent, coreKnotSilent, annotateBodySilent] at h
    cases e with
    | bvar i =>
      simp only [SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact .bvar
    | fvar idx ty =>
      by_cases hlt : idx < d
      · simp only [hlt, ↓reduceIte, SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h
        subst h; exact .fvar hlt
      · simp only [hlt, ↓reduceIte] at h; exact nomatch h
    | sort u =>
      simp only [SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact .sort
    | const n us =>
      simp only [SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact .const
    | lit l =>
      cases l with
      | natVal nv =>
        by_cases hs : natLitSupported env = true
        · simp only [hs, ↓reduceIte, SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h
          subst h; exact .lit
        · simp only [hs, ↓reduceIte] at h; exact nomatch h
      | strVal sv =>
        by_cases hs : strLitSupported env = true
        · simp only [hs, ↓reduceIte, SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h
          subst h; exact .lit
        · simp only [hs, ↓reduceIte] at h; exact nomatch h
    | app f a =>
      simp only [SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure_def] at h
      cases hf : (coreKnotSilent mode env preAnnotated fuel).annotate d f with
      | error _ => rw [hf] at h; exact nomatch h
      | ok f' =>
        rw [hf] at h
        dsimp only at h
        cases ha : (coreKnotSilent mode env preAnnotated fuel).annotate d a with
        | error _ => rw [ha] at h; exact nomatch h
        | ok a' =>
          rw [ha] at h
          dsimp only at h
          simp only [SilentM.pure_eq, SilentM.pure_def, SilentM.ok.injEq] at h
          subst h
          exact .app (annotateSilent_rules mode env preAnnotated fuel d hf)
            (annotateSilent_rules mode env preAnnotated fuel d ha)
    | forallE ty body mb =>
      simp only [SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure_def] at h
      cases hty : (coreKnotSilent mode env preAnnotated fuel).annotate d ty with
      | error _ => rw [hty] at h; exact nomatch h
      | ok ty' =>
        rw [hty] at h
        dsimp only at h
        cases hb : (coreKnotSilent mode env preAnnotated fuel).annotate (d + 1)
            (body.instantiate1 (.fvar d ty')) with
        | error _ => rw [hb] at h; exact nomatch h
        | ok body' =>
          rw [hb] at h
          dsimp only at h
          by_cases hpre : (preAnnotated || pwWritten mb.pw) = true
          · simp only [hpre, ↓reduceIte, SilentM.pure_eq, SilentM.pure_def, SilentM.bind_ok,
              SilentM.ok.injEq] at h
            subst h
            exact .forallE (annotateSilent_rules mode env preAnnotated fuel d hty)
              (annotateSilent_rules mode env preAnnotated fuel (d + 1) hb)
          · simp only [hpre, Bool.false_eq_true, ↓reduceIte] at h
            cases hpw : annotPwPi (coreKnotSilent mode env preAnnotated fuel) env (d + 1) body' with
            | error _ => rw [hpw] at h; exact nomatch h
            | ok pw =>
              rw [hpw] at h
              dsimp only at h
              simp only [SilentM.pure_eq, SilentM.pure_def, SilentM.ok.injEq] at h
              subst h
              exact .forallE (annotateSilent_rules mode env preAnnotated fuel d hty)
                (annotateSilent_rules mode env preAnnotated fuel (d + 1) hb)
    | lam ty body mb =>
      simp only [SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure_def] at h
      cases hty : (coreKnotSilent mode env preAnnotated fuel).annotate d ty with
      | error _ => rw [hty] at h; exact nomatch h
      | ok ty' =>
        rw [hty] at h
        dsimp only at h
        cases hb : (coreKnotSilent mode env preAnnotated fuel).annotate (d + 1)
            (body.instantiate1 (.fvar d ty')) with
        | error _ => rw [hb] at h; exact nomatch h
        | ok body' =>
          rw [hb] at h
          dsimp only at h
          by_cases hpre : (preAnnotated || pwWritten mb.pw) = true
          · simp only [hpre, ↓reduceIte, SilentM.pure_eq, SilentM.pure_def, SilentM.bind_ok,
              SilentM.ok.injEq] at h
            subst h
            exact .lam (annotateSilent_rules mode env preAnnotated fuel d hty)
              (annotateSilent_rules mode env preAnnotated fuel (d + 1) hb)
          · simp only [hpre, Bool.false_eq_true, ↓reduceIte] at h
            cases hpw : annotPwLam (coreKnotSilent mode env preAnnotated fuel) env (d + 1) body' with
            | error _ => rw [hpw] at h; exact nomatch h
            | ok pw =>
              rw [hpw] at h
              dsimp only at h
              simp only [SilentM.pure_eq, SilentM.pure_def, SilentM.ok.injEq] at h
              subst h
              exact .lam (annotateSilent_rules mode env preAnnotated fuel d hty)
                (annotateSilent_rules mode env preAnnotated fuel (d + 1) hb)
    | letE ty v b lm =>
      simp only [SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure_def] at h
      cases hty : (coreKnotSilent mode env preAnnotated fuel).annotate d ty with
      | error _ => rw [hty] at h; exact nomatch h
      | ok ty' =>
        rw [hty] at h
        dsimp only at h
        cases hity : (coreKnotSilent mode env preAnnotated fuel).infer d ty' with
        | error _ => rw [hity] at h; exact nomatch h
        | ok sty =>
          rw [hity] at h
          dsimp only at h
          cases hsort : ensureSort (coreKnotSilent mode env preAnnotated fuel) env d sty with
          | error _ => rw [hsort] at h; exact nomatch h
          | ok _ =>
            rw [hsort] at h
            dsimp only at h
            cases hv : (coreKnotSilent mode env preAnnotated fuel).annotate d v with
            | error _ => rw [hv] at h; exact nomatch h
            | ok v' =>
              rw [hv] at h
              dsimp only at h
              cases hiv : (coreKnotSilent mode env preAnnotated fuel).infer d v' with
              | error _ => rw [hiv] at h; exact nomatch h
              | ok tv =>
                rw [hiv] at h
                dsimp only at h
                cases hde : (coreKnotSilent mode env preAnnotated fuel).defeq d tv ty' with
                | error _ => rw [hde] at h; exact nomatch h
                | ok bde =>
                  rw [hde] at h
                  dsimp only at h
                  cases bde with
                  | false => exact nomatch h
                  | true =>
                    simp only [↓reduceIte] at h
                    exact .letE (annotateSilent_rules mode env preAnnotated fuel d h)
    | proj sn i pe =>
      simp only [SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure_def] at h
      cases hpe : (coreKnotSilent mode env preAnnotated fuel).annotate d pe with
      | error _ => rw [hpe] at h; exact nomatch h
      | ok pe' =>
        rw [hpe] at h
        dsimp only at h
        cases hinf : (coreKnotSilent mode env preAnnotated fuel).inferIO d pe' with
        | error _ => rw [hinf] at h; exact nomatch h
        | ok tpe =>
          rw [hinf] at h
          dsimp only at h
          cases hw : (coreKnotSilent mode env preAnnotated fuel).whnf d tpe with
          | error _ => rw [hw] at h; exact nomatch h
          | ok te =>
            rw [hw] at h
            dsimp only at h
            cases hfn : te.getAppFn with
            | const T us =>
              rw [hfn] at h
              dsimp only at h
              cases hfp : env.findProj? T i with
              | none => rw [hfp] at h; exact nomatch h
              | some entry =>
                rw [hfp] at h
                dsimp only at h
                by_cases hT : T = sn
                case neg => simp [hT] at h
                simp only [hT, ↓reduceIte] at h
                by_cases hlen : te.getAppArgsFast.length = entry.numParams
                case neg => simp [hlen] at h
                simp only [hlen, ↓reduceIte, SilentM.pure_eq, SilentM.pure_def, SilentM.ok.injEq] at h
                subst h
                exact .proj (annotateSilent_rules mode env preAnnotated fuel d hpe)
            | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
            | lit _ | proj _ _ _ =>
              rw [hfn] at h; exact nomatch h

/-- Abstract interface of the rules-tier judgement package (`Model.rulesJ`),
allowing `Verify/Silent.lean` to remain in the base verification lane without
importing `Model.*`. -/
structure RulesPack (J : Semantics.Judgements md) : Prop where
  annot : ∀ env d e e', Rules.Annot d e e' → J.annot env d e e'
  infer : ∀ env d e t, Rules.Infer env .full d e t → J.infer env d e t
  defeq : ∀ env d a b, Rules.DefEq env d a b → J.defeq env d a b
  sort : ∀ env d t u, Rules.Red env d t (.sort u) → J.sort env d t u
  isZero : ∀ u, (∀ φ : LevelParam → Nat, Level.eval φ u = 0) → J.isZero u
  thmValue : ∀ v v' : Expr md, J.thmValue v v' = v'

theorem fueledOpsSilent_infer_rules {F : Nat} {pre : Bool} {env : Env md} {d : Nat} {e t : Expr md}
    (h : (fueledOpsSilent .verified F pre).inferType env d e = .ok t) :
    Rules.Infer env .full d e t := by
  rw [← toSilent_fueledOps_inferType_pre] at h
  exact Rules.inferTypeCore_bridge (toSilent_eq_ok h)

theorem fueledOpsSilent_defeq_rules {F : Nat} {pre : Bool} {env : Env md} {d : Nat} {a b : Expr md}
    (h : (fueledOpsSilent .verified F pre).isDefEq env d a b = .ok true) :
    Rules.DefEq env d a b := by
  rw [← toSilent_fueledOps_isDefEq_pre] at h
  exact Rules.isDefEqCore_bridge (toSilent_eq_ok h)

theorem fueledOpsSilent_ensureSort_rules {F : Nat} {pre : Bool} {env : Env md} {d : Nat}
    {t : Expr md} {u : Level}
    (h : (fueledOpsSilent .verified F pre).ensureSort env d t = .ok u) :
    Rules.Red env d t (.sort u) := by
  rw [← toSilent_fueledOps_ensureSort_pre] at h
  have h1 := toSilent_eq_ok h
  simp only [fueledOps, ensureSortCore, ensureSort, Bind.bind, Except.bind] at h1
  rw [show (pureFns .verified env F).whnf d t = whnf .verified env F d t from rfl] at h1
  cases hw : whnf .verified env F d t with
  | error _ => rw [hw] at h1; exact nomatch h1
  | ok w =>
    rw [hw] at h1
    cases w with
    | sort v =>
      simp only [pure, Except.pure, Except.ok.injEq] at h1
      subst h1
      exact Rules.whnf_bridge hw
    | _ => exact nomatch h1

theorem checkConstantValSilent_rulesJ {J : Semantics.Judgements md} (hJ : RulesPack J)
    {F : Nat} {pre : Bool} {env : Env md} {cv cv' : ConstantVal md}
    (h : checkConstantValSilent (fueledOpsSilent .verified F pre) env cv = .ok cv') :
    ∃ type', cv' = { cv with type := type' } ∧ Semantics.ConstantValRunJ J env cv type' := by
  obtain ⟨hnone, hres, hpsh, hnd, hlb, hfv, type', stype, u,
    hann, _, hlp2, hcr, hinf, hsort, rfl⟩ := checkConstantValSilent_inv h
  exact ⟨type', rfl, hnone, hres, hpsh, hnd, hlb, hfv,
    hJ.annot env 0 cv.type type' (annotateSilent_rules .verified env pre F 0 hann),
    hlp2, hcr, stype, u,
    hJ.infer env 0 type' stype (fueledOpsSilent_infer_rules hinf),
    hJ.sort env 0 stype u (fueledOpsSilent_ensureSort_rules hsort)⟩

theorem certifyNatEqs_silent_rulesJ {J : Semantics.Judgements md} (hJ : RulesPack J)
    {F : Nat} {pre : Bool} {env : Env md} :
    ∀ {eqs : List (Expr md × Expr md)},
      certifyNatEqs (fueledOpsSilent .verified F pre) env eqs = .ok true →
      Semantics.NatEqsRunJ J env eqs
  | [], _ => fun _ h => nomatch h
  | eq :: rest, h => by
    simp only [certifyNatEqs, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure, Bind.bind, Except.bind] at h
    cases hde : (fueledOpsSilent .verified F pre).isDefEq env 2 eq.1 eq.2 with
    | error _ => rw [hde] at h; exact nomatch h
    | ok b =>
      rw [hde] at h
      cases b with
      | false => exact nomatch h
      | true =>
        simp only [↓reduceIte] at h
        intro e he
        rcases List.mem_cons.mp he with heq | he'
        · rw [heq]
          exact hJ.defeq env 2 eq.1 eq.2 (fueledOpsSilent_defeq_rules hde)
        · exact certifyNatEqs_silent_rulesJ hJ h e he'

theorem checkDivModCerts_silent_rulesJ {J : Semantics.Judgements md} (hJ : RulesPack J)
    {F : Nat} {pre : Bool} {env : Env md} {c : Key md} {annVal : Expr md} :
    ∀ {stmts : List (List (Expr md) × Expr md)} {proofs : List (Expr md)},
      checkDivModCerts (fueledOpsSilent .verified F pre) env c annVal stmts proofs = .ok true →
      Semantics.DivModCertsJ J env c annVal stmts proofs
  | [], [], _ => .nil
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | (hyps, eqE) :: srest, proof :: prest, h => by
    simp only [checkDivModCerts] at h
    by_cases hg : divModCertGuard env c annVal hyps eqE proof = true
    case neg => simp [hg] at h
    simp only [hg, ↓reduceIte, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure_def] at h
    cases hann : (fueledOpsSilent .verified F pre).annotate env 4
        (divModCertApplied (Expr.substConstAll c annVal proof)
          (hyps.map (Expr.substConst0 c annVal))) with
    | error _ => rw [hann] at h; exact nomatch h
    | ok appliedA =>
      rw [hann] at h
      dsimp only at h
      cases hinf : (fueledOpsSilent .verified F pre).inferType env 4 appliedA with
      | error _ => rw [hinf] at h; exact nomatch h
      | ok tp =>
        rw [hinf] at h
        dsimp only at h
        cases hde : (fueledOpsSilent .verified F pre).isDefEq env 4 tp
            (Expr.substConst0 c annVal eqE) with
        | error _ => rw [hde] at h; exact nomatch h
        | ok b =>
          rw [hde] at h
          dsimp only at h
          cases b with
          | false => exact nomatch h
          | true =>
            simp only [↓reduceIte] at h
            exact .cons hg
              (hJ.annot env 4 _ appliedA (annotateSilent_rules .verified env pre F 4 hann))
              (hJ.infer env 4 appliedA tp (fueledOpsSilent_infer_rules hinf))
              (hJ.defeq env 4 tp _ (fueledOpsSilent_defeq_rules hde))
              (checkDivModCerts_silent_rulesJ hJ h)

/-- **Per-declaration step soundness for `checkDeclSilentPre`**:
every accepted declaration at `.verified` (with arbitrary `preAnnotated : Bool`)
either is an inert no-op (`env' = env`) or produces a `Semantics.DeclRunJ J` step
(with `.indDecl` discharged by `checkDecl .verified (fueledOps .verified F)`). -/
theorem checkDeclSilentPre_step {J : Semantics.Judgements md} (hJ : RulesPack J)
    {F : Nat} {ev : Evidences md} {env env' : Env md} {dp : Declaration md × Bool}
    (h : checkDeclSilentPre .verified F ev env dp = .ok env') :
    env' = env ∨
    Semantics.DeclRunJ J
      (fun b nP e₂ => checkDecl .verified (fueledOps .verified F) ev env (.indDecl b nP) = .ok e₂)
      env dp.1 env' := by
  obtain ⟨d, pre⟩ := dp
  unfold checkDeclSilentPre checkDeclSilentWith at h
  dsimp only at h
  cases d with
  | defnDecl cv value hint =>
    dsimp only at h
    by_cases hct : cv.name.isCompilerTrust = true
    · rw [if_pos hct] at h; exact nomatch h
    rw [if_neg hct] at h
    simp only [SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure, Bind.bind, Except.bind] at h
    cases hccv : checkConstantValSilent (fueledOpsSilent .verified F pre) env cv with
    | error _ => rw [hccv] at h; exact nomatch h
    | ok cv' =>
      rw [hccv] at h
      obtain ⟨type', rfl, hcvJ⟩ := checkConstantValSilent_rulesJ hJ hccv
      dsimp only at h
      cases hdef : checkDefnValSilent (fueledOpsSilent .verified F pre) env
          { cv with type := type' } value hint with
      | error _ => rw [hdef] at h; exact nomatch h
      | ok env2 =>
        rw [hdef] at h
        obtain ⟨hlbv, hfvv, value', vtype, hannv, _, hlpv, hcrv, hinfv, hdev, henv2⟩ :=
          checkDefnValSilent_inv hdef
        have hvfJ : Semantics.ValueFrontRunJ J env cv value type' value' :=
          ⟨hlbv, hfvv,
            hJ.annot env 0 value value' (annotateSilent_rules .verified env pre F 0 hannv),
            hlpv, hcrv, vtype,
            hJ.infer env 0 value' vtype (fueledOpsSilent_infer_rules hinfv),
            hJ.defeq env 0 vtype type' (fueledOpsSilent_defeq_rules hdev)⟩
        have hfind2 : env2.find? cv.name = some (.defnInfo { cv with type := type' } value' hint) := by
          rw [henv2, Env.find?_cons]; exact if_pos rfl
        have hdivStep : ∀ (hdiv : checkDivModEvidenceSilent (fueledOpsSilent .verified F pre)
            ev env env2 cv.name = .ok ()), Semantics.DivModCertRunJ J env env2 cv.name value' := by
          intro hdiv
          unfold checkDivModEvidenceSilent at hdiv
          by_cases hg : divModEnvGuard env2 cv.name = true
          case neg => simp [hg] at hdiv
          simp only [hg, ↓reduceIte, hfind2] at hdiv
          cases hp : evidenceProofs ev cv.name with
          | none => simp [hp] at hdiv
          | some proofs =>
            rw [hp] at hdiv
            by_cases hloc : (divModCertsGuard proofs env cv.name value' &&
                evidenceLocalTrie env.find? cv.name value' proofs) = true
            case neg => simp [hloc] at hdiv
            simp only [hloc, ↓reduceIte] at hdiv
            obtain ⟨hcg, _⟩ := Bool.and_eq_true _ _ |>.mp hloc
            have hcerts : checkDivModCerts (fueledOpsSilent .verified F pre) env cv.name value'
                (divModCertStmts cv.name) proofs = .ok true := by
              change (match checkDivModCerts (fueledOpsSilent .verified F pre) env cv.name value'
                  (divModCertStmts cv.name) proofs with
                | SilentM.ok true => SilentM.pure ()
                | _ => SilentM.error ()) = SilentM.ok () at hdiv
              cases hc : checkDivModCerts (fueledOpsSilent .verified F pre) env cv.name value'
                  (divModCertStmts cv.name) proofs with
              | error _ => rw [hc] at hdiv; exact nomatch hdiv
              | ok b =>
                rw [hc] at hdiv
                cases b with
                | true => rfl
                | false => exact nomatch hdiv
            exact ⟨hg, proofs, hcg, checkDivModCerts_silent_rulesJ hJ hcerts⟩
        right
        dsimp only at h
        by_cases hno : natOpNames.contains cv.name = true
        · rw [if_pos hno] at h
          by_cases hev : evidenceDefeqOk ev cv.name = true
          case neg => simp [hev] at h
          simp only [hev, ↓reduceIte] at h
          by_cases hg : (natOpGuard env2 cv.name &&
              (natOpDeps cv.name).all (natOpStoredOk env2)) = true
          case neg => simp [hg] at h
          simp only [hg, ↓reduceIte, hfind2] at h
          obtain ⟨hg1, hg2⟩ := Bool.and_eq_true _ _ |>.mp hg
          cases hcert : certifyNatEqs (fueledOpsSilent .verified F pre) env
              ((natOpEquations 0 cv.name).map fun eq =>
                (Expr.substConst0 cv.name value' eq.1,
                 Expr.substConst0 cv.name value' eq.2)) with
          | error _ => rw [hcert] at h; exact nomatch h
          | ok okB =>
            rw [hcert] at h
            cases okB with
            | false => exact nomatch h
            | true =>
              simp only [↓reduceIte] at h
              by_cases hdm : natDivModNames.contains cv.name = true
              · rw [if_pos hdm] at h
                cases hdiv : checkDivModEvidenceSilent (fueledOpsSilent .verified F pre)
                    ev env env2 cv.name with
                | error _ => rw [hdiv] at h; exact nomatch h
                | ok u =>
                  cases u; rw [hdiv] at h
                  simp only [SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h
                  subst h
                  exact ⟨type', value', hcvJ, hvfJ, henv2,
                    fun _ => ⟨hg1, hg2, certifyNatEqs_silent_rulesJ hJ hcert⟩,
                    fun _ => hdivStep hdiv⟩
              · rw [if_neg hdm] at h
                simp only [SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h
                subst h
                exact ⟨type', value', hcvJ, hvfJ, henv2,
                  fun _ => ⟨hg1, hg2, certifyNatEqs_silent_rulesJ hJ hcert⟩,
                  fun hc => absurd hc hdm⟩
        · rw [if_neg hno] at h
          by_cases hdm : natDivModNames.contains cv.name = true
          · rw [if_pos hdm] at h
            cases hdiv : checkDivModEvidenceSilent (fueledOpsSilent .verified F pre)
                ev env env2 cv.name with
            | error _ => rw [hdiv] at h; exact nomatch h
            | ok u =>
              cases u; rw [hdiv] at h
              simp only [SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h
              subst h
              exact ⟨type', value', hcvJ, hvfJ, henv2,
                fun hc => absurd hc hno,
                fun _ => hdivStep hdiv⟩
          · rw [if_neg hdm] at h
            simp only [SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h
            subst h
            exact ⟨type', value', hcvJ, hvfJ, henv2,
              fun hc => absurd hc hno,
              fun hc => absurd hc hdm⟩
  | thmDecl cv value =>
    dsimp only at h
    by_cases hct : cv.name.isCompilerTrust = true
    · rw [if_pos hct] at h; exact nomatch h
    rw [if_neg hct] at h
    simp only [SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure, Bind.bind, Except.bind] at h
    cases hccv : checkConstantValSilent (fueledOpsSilent .verified F pre) env cv with
    | error _ => rw [hccv] at h; exact nomatch h
    | ok cv' =>
      rw [hccv] at h
      obtain ⟨type', rfl, hcvJ⟩ := checkConstantValSilent_rulesJ hJ hccv
      obtain ⟨⟨stype, u, hst, hsort, heq0⟩, hlbv, hfvv, value', vtype,
        hannv, _, hlpv, hcrv, hinfv, hdev, henv'⟩ := checkThmValSilent_inv h
      simp only [↓reduceIte] at henv'
      right
      refine ⟨type', value', hcvJ,
        ⟨stype, u,
          hJ.infer env 0 type' stype (fueledOpsSilent_infer_rules hst),
          hJ.sort env 0 stype u (fueledOpsSilent_ensureSort_rules hsort),
          hJ.isZero u (fun φ => by
            have := Level.isEquiv_sound heq0 φ
            simpa [Level.eval] using this)⟩,
        ⟨hlbv, hfvv,
          hJ.annot env 0 value value' (annotateSilent_rules .verified env pre F 0 hannv),
          hlpv, hcrv, vtype,
          hJ.infer env 0 value' vtype (fueledOpsSilent_infer_rules hinfv),
          hJ.defeq env 0 vtype type' (fueledOpsSilent_defeq_rules hdev)⟩,
        ?_⟩
      rw [hJ.thmValue value value']
      exact henv'
  | opaqueDecl cv value =>
    dsimp only at h
    by_cases hct : cv.name.isCompilerTrustOpaque = true
    · rw [if_pos hct] at h
      by_cases hpin : (anchorMismatch? cv).isNone = true
      case neg => rw [if_neg hpin] at h; exact nomatch h
      rw [if_pos hpin] at h
      by_cases hdup : (env.find? cv.name).isSome = true
      · rw [if_pos hdup] at h; exact nomatch h
      rw [if_neg hdup] at h
      by_cases hlb : value.looseBVarsBounded 0 = true
      case neg => simp [hlb] at h
      simp only [hlb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hfv : value.hasFvar = true
      · rw [if_pos hfv] at h; exact nomatch h
      rw [if_neg hfv] at h
      by_cases hlp : value.allLevelParamsDefined cv.levelParams = true
      case neg => simp [hlp] at h
      simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure, Bind.bind, Except.bind] at h
      cases hccv : checkConstantValSilent (fueledOpsSilent .verified F pre) env cv with
      | error _ => rw [hccv] at h; exact nomatch h
      | ok _ =>
        rw [hccv] at h
        simp only [SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h
        exact Or.inl h.symm
    · rw [if_neg hct] at h
      by_cases hcta : cv.name.isCompilerTrustAxiom = true
      · rw [if_pos hcta] at h; exact nomatch h
      rw [if_neg hcta] at h
      simp only [SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure, Bind.bind, Except.bind] at h
      cases hccv : checkConstantValSilent (fueledOpsSilent .verified F pre) env cv with
      | error _ => rw [hccv] at h; exact nomatch h
      | ok cv' =>
        rw [hccv] at h
        obtain ⟨type', rfl, hcvJ⟩ := checkConstantValSilent_rulesJ hJ hccv
        obtain ⟨hlbv, hfvv, value', vtype, hannv, _, hlpv, hcrv, hinfv, hdev, henv'⟩ :=
          checkOpaqueValSilent_inv h
        right
        exact ⟨type', value', hcvJ,
          ⟨hlbv, hfvv,
            hJ.annot env 0 value value' (annotateSilent_rules .verified env pre F 0 hannv),
            hlpv, hcrv, vtype,
            hJ.infer env 0 value' vtype (fueledOpsSilent_infer_rules hinfv),
            hJ.defeq env 0 vtype type' (fueledOpsSilent_defeq_rules hdev)⟩,
          henv'⟩
  | axiomDecl cv =>
    dsimp only at h
    by_cases hqs : cv.name = quotSoundName
    · rw [if_pos hqs] at h
      by_cases hpin : ConstantInfo.canonEq (.axiomInfo cv)
          (quotBasis.getD 4 (.axiomInfo default)) = true
      case neg => rw [if_neg hpin] at h; exact nomatch h
      rw [if_pos hpin] at h
      simp only [SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h
      exact Or.inl h.symm
    · rw [if_neg hqs] at h
      by_cases hct : cv.name.isCompilerTrustAxiom = true
      · rw [if_pos hct] at h
        by_cases hpin : (anchorMismatch? cv).isNone = true
        case neg => rw [if_neg hpin] at h; exact nomatch h
        rw [if_pos hpin] at h
        by_cases hdup : (env.find? cv.name).isSome = true
        · rw [if_pos hdup] at h; exact nomatch h
        rw [if_neg hdup] at h
        by_cases htc : cv.name.isTrustCompiler = true
        · rw [if_pos htc] at h
          simp only [SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure, Bind.bind, Except.bind] at h
          cases hccv : checkConstantValSilent (fueledOpsSilent .verified F pre) env cv with
          | error _ => rw [hccv] at h; exact nomatch h
          | ok _ =>
            rw [hccv] at h
            simp only [SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h
            exact Or.inl h.symm
        · rw [if_neg htc] at h
          by_cases hnd : LevelParam.nodup cv.levelParams = true
          case neg => simp [hnd] at h
          simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hlb : cv.type.looseBVarsBounded 0 = true
          case neg => simp [hlb] at h
          simp only [hlb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hfv : cv.type.hasFvar = true
          · rw [if_pos hfv] at h; exact nomatch h
          rw [if_neg hfv] at h
          by_cases hlp : cv.type.allLevelParamsDefined cv.levelParams = true
          case neg => simp [hlp] at h
          simp only [hlp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h
          exact Or.inl h.symm
      · rw [if_neg hct] at h
        by_cases hcto : cv.name.isCompilerTrustOpaque = true
        · rw [if_pos hcto] at h; exact nomatch h
        rw [if_neg hcto] at h
        simp only [SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure, Bind.bind, Except.bind] at h
        cases hccv : checkConstantValSilent (fueledOpsSilent .verified F pre) env cv with
        | error _ => rw [hccv] at h; exact nomatch h
        | ok cvA =>
          rw [hccv] at h
          obtain ⟨type', rfl, hcvJ⟩ := checkConstantValSilent_rulesJ hJ hccv
          dsimp only at h
          right
          right
          refine ⟨type', hcvJ, ?_⟩
          by_cases hstd : stdAxiomOk env { cv with type := type' } = true
          · rw [if_pos hstd] at h
            simp only [SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h
            exact Or.inl ⟨hstd, h.symm⟩
          · rw [if_neg hstd] at h
            have hstdF : stdAxiomOk env { cv with type := type' } = false := by
              cases hs : stdAxiomOk env { cv with type := type' } with
              | false => rfl
              | true => exact absurd hs hstd
            by_cases hpc : cv.name = propextName ∨ cv.name = choiceName
            · rw [if_pos hpc] at h; exact nomatch h
            · rw [if_neg hpc] at h
              by_cases htol : cv.name = sorryAxName
              · rw [if_pos htol] at h
                simp only [SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h
                exact Or.inr ⟨hstdF, fun hh => hpc (Or.inl hh), fun hh => hpc (Or.inr hh),
                  htol, h.symm⟩
              · rw [if_neg htol] at h; exact nomatch h
  | basisDecl kind =>
    dsimp only at h
    rw [← toSilent_checkBasisDecl] at h
    exact Or.inr (Semantics.declBasisRunOf (toSilent_eq_ok h))
  | indDecl block nP =>
    dsimp only at h
    right
    show (match basisPinHit block with
      | some kind => Semantics.DeclBasisRun env kind env'
      | none => checkDecl .verified (fueledOps .verified F) ev env (.indDecl block nP) = .ok env')
    by_cases hsh : indShapeOk env.find? block = true
    case neg => simp [hsh] at h
    simp only [hsh, ↓reduceIte, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure, Except.bind, pure_bind] at h
    cases hpin : basisPinHit block with
    | some kind =>
      rw [hpin] at h
      dsimp only at h
      rw [← toSilent_checkBasisDecl] at h
      exact Semantics.declBasisRunOf (toSilent_eq_ok h)
    | none =>
      rw [hpin] at h
      dsimp only at h
      unfold checkDecl
      simp only [checkIndShape, hsh, ↓reduceIte, SilentM.bind_eq, SilentM.bind, SilentM.pure_eq, SilentM.pure, Except.bind, pure_bind, hpin]
      by_cases hnp : indParamsOk nP block = true
      case neg => rw [if_neg hnp] at h; exact nomatch h
      rw [if_pos hnp] at h ⊢
      cases hbp : blockParts? nP block with
      | some p =>
        rw [hbp] at h
        dsimp only at h ⊢
        rw [← toSilent_checkBlock] at h
        exact toSilent_eq_ok h
      | none =>
        rw [hbp] at h
        exact nomatch h
  | quotDecl k cv =>
    dsimp only at h
    by_cases hqp : quotPinHit k cv = true
    case neg => rw [if_neg hqp] at h; exact nomatch h
    rw [if_pos hqp] at h
    right
    cases k with
    | type =>
      rw [← toSilent_checkBasisDecl] at h
      exact Semantics.declBasisRunOf (toSilent_eq_ok h)
    | _ =>
      simp only [SilentM.pure_eq, SilentM.pure, SilentM.ok.injEq, pure, Except.pure, Except.ok.injEq] at h
      exact h.symm

end Ix.Kernel

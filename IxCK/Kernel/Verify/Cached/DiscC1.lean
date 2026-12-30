module

import IxCK.Kernel.Cached.CoreC
public import IxCK.Kernel.Verify.Cached.GuardsC
public import IxCK.Kernel.Verify.Cached.SimCEff
import IxCK.Kernel.Verify.InstSpine

public section

/-!
# Cached body walks, part 1: list helpers and small twins (task #163)

Per-helper simulation walks: each cached twin
(`IxCK/Kernel/Cached/CoreC.lean`) is `SimC`-related to its `Expr` original
at the fueled record, on well-scoped inputs.  Ports of
`IxCK/Kernel/Verify/DiscI1.lean`'s walks under the recipe (DESIGN.md,
task #163): `SimAt → SimC`, denotation hypotheses → `RelC`/`RelCL`,
no `Ext`, node inversion by `cases` instead of
`denoteNode` unpacking.  The pure comparand side of every statement is
byte-identical to the interned original's.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel.Expr

variable {mode : CheckMode}

/-- The cached conditional simulation at fuel `f` (the `SSimI` mirror):
every cached entry point simulates the corresponding fueled family on
well-scoped inputs.  Declared here so the per-body walks can
take it as their induction hypothesis; the knot batch proves it at
every fuel. -/
structure SSimC (mode : CheckMode) (env : Env md) (f : Nat) : Prop where
  whnfCore : ∀ {c : Bool} {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md},
    CSOK mode env s₀ → RelC i e → Expr.WScoped d e →
    SimC mode env s₀ (RelEC d)
      ((coreKnotI mode (mkFEnv env) f).whnfCore c d i)
      ((fueledFns mode env).whnfCore c d e)
  whnf : ∀ {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md},
    CSOK mode env s₀ → RelC i e → Expr.WScoped d e →
    SimC mode env s₀ (RelEC d)
      ((coreKnotI mode (mkFEnv env) f).whnf d i)
      ((fueledFns mode env).whnf d e)
  infer : ∀ {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md},
    CSOK mode env s₀ → RelC i e → Expr.WScoped d e →
    SimC mode env s₀ (RelEC d)
      ((coreKnotI mode (mkFEnv env) f).infer d i)
      ((fueledFns mode env).infer d e)
  defeq : ∀ {s₀ : CState md} {d : Nat} {i j : Expr md} {a b : Expr md},
    CSOK mode env s₀ → RelC i a → RelC j b →
    Expr.WScoped d a → Expr.WScoped d b →
    SimC mode env s₀ RelVC
      ((coreKnotI mode (mkFEnv env) f).defeq d i j)
      ((fueledFns mode env).defeq d a b)
  annotate : ∀ {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md},
    CSOK mode env s₀ → RelC i e → Expr.WScoped d e →
    SimC mode env s₀ (RelEC d)
      ((coreKnotI mode (mkFEnv env) f).annotate d i)
      ((fueledFns mode env).annotate d e)
  /-- the io slot (task #172 B4): the memoized knot's `inferIO` entry
  simulates the fueled io-slot family -/
  inferIO : ∀ {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md},
    CSOK mode env s₀ → RelC i e → Expr.WScoped d e →
    SimC mode env s₀ (RelEC d)
      ((coreKnotI mode (mkFEnv env) f).inferIO d i)
      ((fueledFns mode env).inferIO d e)

/-- The base case: fuel `0` throws everywhere. -/
theorem ssimC_zero (env : Env md) : SSimC mode env 0 :=
  { whnfCore := fun _ _ _ => SimC.throw
    whnf := fun _ _ _ => SimC.throw
    infer := fun _ _ _ => SimC.throw
    defeq := fun _ _ _ _ _ => SimC.throw
    annotate := fun _ _ _ => SimC.throw
    inferIO := fun _ _ _ => SimC.throw }

section Walks

variable {env : Env md} {f : Nat}

/-- Port of `defEqListI_sim`: the pairwise definitional-equality
helper simulates its fueled original on related, well-scoped lists. -/
theorem defEqListC_sim (ih : SSimC mode env f) {d : Nat} :
    ∀ {args : List (Expr md)} {xs : List (Expr md)} {brgs : List (Expr md)}
      {ys : List (Expr md)} {s₀ : CState md}, CSOK mode env s₀ →
      RelCL args xs → RelCL brgs ys →
      (∀ x ∈ xs, Expr.WScoped d x) → (∀ y ∈ ys, Expr.WScoped d y) →
      SimC mode env s₀ RelVC
        (defEqListI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d args brgs)
        (defEqList (fueledFns mode env) env d xs ys) := by
  intro args
  induction args with
  | nil =>
    intro xs brgs ys s₀ hs hargs hbrgs _ _
    obtain rfl := hargs.nil_inv
    match brgs, ys, hbrgs.length with
    | [], [], _ => exact SimC.pure hs rfl
    | b :: bs, y :: ys, _ => exact SimC.pure hs rfl
  | cons a as iha =>
    intro xs brgs ys s₀ hs hargs hbrgs hwx hwy
    obtain ⟨x, xs, rfl, hax, hasxs⟩ := hargs.cons_inv
    match brgs, ys, hbrgs.length with
    | [], [], _ => exact SimC.pure hs rfl
    | b :: bs, ys', hlen =>
      obtain ⟨y, ys, rfl, hby, hbsys⟩ := hbrgs.cons_inv
      show SimC mode env s₀ RelVC
        ((coreKnotI mode (mkFEnv env) f).defeq d a b >>= fun r =>
          if r then defEqListI (coreKnotI mode (mkFEnv env) f)
            (mkFEnv env) d as bs
          else pure false)
        ((fueledFns mode env).defeq d x y >>= fun r =>
          if r then defEqList (fueledFns mode env) env d xs ys
          else pure false)
      refine SimC.bind (ih.defeq hs hax hby
        (hwx x (List.mem_cons_self ..)) (hwy y (List.mem_cons_self ..)))
        (fun s₁ rb r hs₁ hP => ?_)
      obtain rfl : rb = r := hP
      cases rb with
      | true =>
        simp only [↓reduceIte]
        exact iha hs₁ hasxs hbsys
          (fun x hx => hwx x (List.mem_cons_of_mem _ hx))
          (fun y hy => hwy y (List.mem_cons_of_mem _ hy))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact SimC.pure hs₁ rfl

/-- Port of `iotaCertsIAux_sim`: the bulk-accumulating iota-certificate
loop simulates its fueled original. -/
theorem iotaCertsCAux_sim (ih : SSimC mode env f) {d : Nat} {lic : Bool} :
    ∀ {args : List (Expr md)} {xs : List (Expr md)} {acc : List (Expr md)}
      {ws : List (Expr md)} {ty : Expr md} {tyx : Expr md} {s₀ : CState md},
      CSOK mode env s₀ →
      RelC ty tyx → RelCL acc ws →
      Expr.WScoped d (tyx.instantiateList ws) →
      RelCL args xs → (∀ x ∈ xs, Expr.WScoped d x) →
      SimC mode env s₀ RelVC
        (iotaCertsIAux (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d lic ty acc
          args)
        (iotaCerts (fueledFns mode env) env d lic (tyx.instantiateList ws) xs)
  | [], xs, acc, ws, ty, tyx, s₀, hs, hty, hacc, hwty, hargs, hwargs => by
    obtain rfl := hargs.nil_inv
    rw [iotaCertsIAux.eq_def]
    dsimp only
    exact SimC.pure hs rfl
  | a :: as, xs, acc, ws, ty, tyx, s₀, hs, hty, hacc, hwty, hargs, hwargs => by
    obtain ⟨x, xs, rfl, hax, hasxs⟩ := hargs.cons_inv
    rw [iotaCertsIAux.eq_def]
    obtain rfl := hty
    cases ty with
    | forallE t b m =>
      rw [show (Expr.instantiateList (Expr.forallE t b m) ws)
          = .forallE ((Expr.instantiateList t ws))
              ((Expr.instantiateList b ws 1)) m by
        simp [Expr.instantiateList]] at hwty ⊢
      have hwtb : Expr.WScoped d ((Expr.instantiateList t ws))
          ∧ Expr.WScoped d ((Expr.instantiateList b ws 1)) := by
        simpa only [Expr.WScoped] using hwty
      show SimC mode env s₀ RelVC
        (if lic && m.pw.isNever then
          iotaCertsIAux (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d lic b
            (a :: acc) as
        else
          instListM t acc >>= fun dom' =>
          (coreKnotI mode (mkFEnv env) f).inferIO d a >>= fun ta =>
          (coreKnotI mode (mkFEnv env) f).defeq d ta dom' >>= fun r =>
          if r then iotaCertsIAux (coreKnotI mode (mkFEnv env) f)
            (mkFEnv env) d lic b (a :: acc) as
          else pure false)
        (if lic && m.pw.isNever then
          iotaCerts (fueledFns mode env) env d lic
            (((Expr.instantiateList b ws 1)).instantiate1 x) xs
        else
          (fueledFns mode env).inferIO d x >>= fun ta =>
          (fueledFns mode env).defeq d ta ((Expr.instantiateList t ws)) >>=
            fun r =>
          if r then iotaCerts (fueledFns mode env) env d lic
            (((Expr.instantiateList b ws 1)).instantiate1 x) xs
          else pure false)
      have hwx : Expr.WScoped d x := hwargs x (List.mem_cons_self ..)
      -- the licensed slot: no run on either side
      have htail : SimC mode env s₀ RelVC
          (iotaCertsIAux (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d lic b
            (a :: acc) as)
          (iotaCerts (fueledFns mode env) env d lic
            (((Expr.instantiateList b ws 1)).instantiate1 x) xs) := by
        rw [← Expr.instantiateList_cons]
        refine iotaCertsCAux_sim ih hs rfl (RelCL.cons hax hacc) ?_
          hasxs (fun x' hx' => hwargs x' (List.mem_cons_of_mem _ hx'))
        rw [Expr.instantiateList_cons]
        exact Expr.WScoped.instantiate1_gen hwx 0 hwtb.2
      by_cases hg : (lic && m.pw.isNever) = true
      · rw [if_pos hg, if_pos hg]
        exact htail
      rw [if_neg hg, if_neg hg]
      refine SimC.bind_left (instListM_eff (d := 0) hs rfl hacc)
        (fun s₁ dom' hs₁ hQdom => ?_)
      refine SimC.bind (ih.inferIO hs₁ hax hwx) (fun s₂ ta tax hs₂ hP => ?_)
      obtain ⟨htax, hwtax⟩ := hP
      refine SimC.bind (ih.defeq hs₂ htax hQdom hwtax hwtb.1)
        (fun s₃ rb r hs₃ hP₂ => ?_)
      obtain rfl : rb = r := hP₂
      cases rb with
      | true =>
        simp only [↓reduceIte]
        rw [← Expr.instantiateList_cons]
        refine iotaCertsCAux_sim ih hs₃ rfl (RelCL.cons hax hacc) ?_
          hasxs (fun x' hx' => hwargs x' (List.mem_cons_of_mem _ hx'))
        rw [Expr.instantiateList_cons]
        exact Expr.WScoped.instantiate1_gen hwx 0 hwtb.2
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact SimC.pure hs₃ rfl
    | bvar k =>
      match acc with
      | [] =>
        obtain rfl := hacc.nil_inv
        rw [Expr.instantiateList_nil]
        exact SimC.pure hs rfl
      | a' :: acc' =>
        obtain ⟨w, ws', rfl, ha'w, hacc'⟩ := hacc.cons_inv
        show SimC mode env s₀ RelVC
          (instListM (Expr.bvar k) (a' :: acc') >>= fun ty' =>
            iotaCertsIAux (coreKnotI mode (mkFEnv env) f) (mkFEnv env)
              d lic ty' [] (a :: as))
          (iotaCerts (fueledFns mode env) env d lic
            ((Expr.instantiateList (Expr.bvar k) (w :: ws')))
            (x :: xs))
        refine SimC.bind_left (instListM_eff (d := 0) hs rfl hacc)
          (fun s₁ ty' hs₁ hQty => ?_)
        have := iotaCertsCAux_sim ih (lic := lic) (acc := []) (ws := [])
          (args := a :: as) (xs := x :: xs) hs₁ hQty RelCL.nil
          (by rw [Expr.instantiateList_nil]; exact hwty)
          (RelCL.cons hax hasxs) hwargs
        rwa [Expr.instantiateList_nil] at this
    | sort u =>
      rw [show (Expr.instantiateList (Expr.sort u) ws)
          = .sort u by simp [Expr.instantiateList]]
      exact SimC.pure hs rfl
    | const nm us =>
      rw [show (Expr.instantiateList (Expr.const nm us) ws)
          = .const nm us by simp [Expr.instantiateList]]
      exact SimC.pure hs rfl
    | lit l =>
      rw [show (Expr.instantiateList (Expr.lit l) ws)
          = .lit l by simp [Expr.instantiateList]]
      exact SimC.pure hs rfl
    | fvar idx t =>
      rw [show (Expr.instantiateList (Expr.fvar idx t) ws)
          = .fvar idx t by simp [Expr.instantiateList]]
      exact SimC.pure hs rfl
    | app f' a' =>
      rw [show (Expr.instantiateList (Expr.app f' a') ws)
          = .app ((Expr.instantiateList f' ws))
              ((Expr.instantiateList a' ws)) by
        simp [Expr.instantiateList]]
      exact SimC.pure hs rfl
    | lam t b m =>
      rw [show (Expr.instantiateList (Expr.lam t b m) ws)
          = .lam ((Expr.instantiateList t ws))
              ((Expr.instantiateList b ws 1)) m by
        simp [Expr.instantiateList]]
      exact SimC.pure hs rfl
    | letE t v b lmeta =>
      rw [show (Expr.instantiateList (Expr.letE t v b lmeta) ws)
          = .letE ((Expr.instantiateList t ws))
              ((Expr.instantiateList v ws))
              ((Expr.instantiateList b ws 1)) lmeta by
        simp [Expr.instantiateList]]
      exact SimC.pure hs rfl
    | proj sn j e' =>
      rw [show (Expr.instantiateList (Expr.proj sn j e') ws)
          = .proj sn j ((Expr.instantiateList e' ws)) by
        simp [Expr.instantiateList]]
      exact SimC.pure hs rfl
termination_by args _ acc => (args.length, acc.length)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp; done)
    | (apply Prod.Lex.right' <;> simp)

/-- Port of `iotaCertsI_sim`. -/
theorem iotaCertsC_sim (ih : SSimC mode env f) {d : Nat} {lic : Bool} :
    ∀ {args : List (Expr md)} {xs : List (Expr md)} {ty : Expr md} {tyx : Expr md}
      {s₀ : CState md}, CSOK mode env s₀ →
      RelC ty tyx → Expr.WScoped d tyx →
      RelCL args xs → (∀ x ∈ xs, Expr.WScoped d x) →
      SimC mode env s₀ RelVC
        (iotaCertsI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d lic ty args)
        (iotaCerts (fueledFns mode env) env d lic tyx xs) := by
  intro args xs ty tyx s₀ hs hty hwty hargs hwargs
  have := iotaCertsCAux_sim ih (lic := lic) (acc := []) (ws := []) hs hty RelCL.nil
    (by rw [Expr.instantiateList_nil]; exact hwty) hargs hwargs
  rw [Expr.instantiateList_nil] at this
  exact this

end Walks

section Walks2

variable {env : Env md} {f : Nat}

/-- Port of `ensureSortI_sim`. -/
theorem ensureSortC_sim (ih : SSimC mode env f) {d : Nat} {i : Expr md}
    {e : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hden : RelC i e) (hw : Expr.WScoped d e) :
    SimC mode env s₀ RelVC (ensureSortI (coreKnotI mode (mkFEnv env) f) d i)
      (ensureSort (fueledFns mode env) env d e) := by
  show SimC mode env s₀ RelVC
    ((coreKnotI mode (mkFEnv env) f).whnf d i >>= fun w =>
      
      match w with
      | .sort u => pure u
      | _ => throw (.invalid "expected a sort"))
    ((fueledFns mode env).whnf d e >>= fun w =>
      match w with
      | .sort u => pure u
      | _ => throw (.invalid "expected a sort"))
  refine SimC.bind (ih.whnf hs hden hw) (fun s₁ w wx hs₁ hP => ?_)
  obtain ⟨hwden, hww⟩ := hP
  obtain rfl := hwden
  cases w with
  | sort u => exact SimC.pure hs₁ rfl
  | bvar k => exact SimC.throw
  | const nm us => exact SimC.throw
  | lit l => exact SimC.throw
  | fvar idx t => exact SimC.throw
  | app f' a' => exact SimC.throw
  | lam t b m => exact SimC.throw
  | forallE t b m => exact SimC.throw
  | letE t v b _ => exact SimC.throw
  | proj sn j e' => exact SimC.throw

/-- Port of `litToCtorIfNatI_eff`: the cached twin computes the spec's
`litToCtorIfNat`. -/
theorem litToCtorIfNatC_eff {s₀ : CState md} (hs : CSOK mode env s₀)
    {i : Expr md} {e : Expr md} (hden : RelC i e) :
    CEff mode env s₀ (fun r => RelC r (litToCtorIfNat env e))
      (litToCtorIfNatI (mkFEnv env) i) := by
  show CEff mode env s₀ _ (
    match i with
    | .lit (.natVal n) =>
      if natLitSupportedF (mkFEnv env) then
        pure (natLitToConstructor n)
      else pure i
    | _ => pure i)
  obtain rfl := hden
  have hden : RelC i i := rfl
  cases i with
  | lit l =>
    cases l with
    | natVal k =>
      dsimp only
      rw [natLitSupportedF_eq]
      rw [show litToCtorIfNat env ((Expr.lit (.natVal k))) =
        (if natLitSupported env then natLitToConstructor k
         else .lit (.natVal k)) from rfl]
      by_cases hg : natLitSupported env
      · rw [if_pos hg, if_pos hg]
        exact pureC_eff hs _
      · rw [if_neg hg, if_neg hg]
        exact CEff.pure hs hden
    | strVal str => exact CEff.pure hs hden
  | bvar k =>
    exact CEff.pure hs hden
  | sort u =>
    exact CEff.pure hs hden
  | const nm us =>
    exact CEff.pure hs hden
  | fvar idx t =>
    exact CEff.pure hs hden
  | app f' a' =>
    exact CEff.pure hs hden
  | lam t b m =>
    exact CEff.pure hs hden
  | forallE t b m =>
    exact CEff.pure hs hden
  | letE t v b _ =>
    exact CEff.pure hs hden
  | proj sn j e' =>
    exact CEff.pure hs hden

/-- `defEqList` distributes over equal-length list appends. -/
private theorem defEqList_append {r : (CoreFns md) (FueledM md)} {env : Env md} {d : Nat} :
    ∀ {xs₁ ys₁ xs₂ ys₂ : List (Expr md)}, xs₁.length = ys₁.length →
      defEqList r env d (xs₁ ++ xs₂) (ys₁ ++ ys₂) =
        (defEqList r env d xs₁ ys₁ >>= fun ok =>
          if ok then defEqList r env d xs₂ ys₂ else pure false)
  | [], [], xs₂, ys₂, _ => by
    apply Subtype.ext; funext F; rfl
  | _ :: _, [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h
  | x :: xs₁, y :: ys₁, xs₂, ys₂, h => by
    have hlen : xs₁.length = ys₁.length := by simpa using h
    apply Subtype.ext; funext F
    simp only [List.cons_append, defEqList, Bind.bind, Pure.pure, Except.bind, Except.pure]
    cases (r.defeq d x y).val F with
    | error _ => rfl
    | ok b =>
      cases b with
      | false => rfl
      | true => exact congrFun (congrArg Subtype.val (defEqList_append hlen)) F

/-- Zero-allocation `defEqAppArgsI` simulates `defEqList` on equal-length
application spines, in exact left-to-right order. -/
theorem defEqAppArgsC_sim (ih : SSimC mode env f) {d : Nat} :
    ∀ {a b : Expr md} {s₀ : CState md}, CSOK mode env s₀ →
      (Expr.getAppArgs a).length = (Expr.getAppArgs b).length →
      Expr.WScoped d a → Expr.WScoped d b →
      SimC mode env s₀ RelVC
        (defEqAppArgsI (coreKnotI mode (mkFEnv env) f) d a b)
        (defEqList (fueledFns mode env) env d (Expr.getAppArgs a) (Expr.getAppArgs b)) := by
  intro a
  induction a with
  | app f₁ x₁ ihf _ =>
    intro b s₀ hs hlen hwa hwb
    cases b with
    | app f₂ x₂ =>
      have h1 : Expr.WScoped d f₁ ∧ Expr.WScoped d x₁ := by simpa only [Expr.WScoped] using hwa
      have h2 : Expr.WScoped d f₂ ∧ Expr.WScoped d x₂ := by simpa only [Expr.WScoped] using hwb
      have hfl : (Expr.getAppArgs f₁).length = (Expr.getAppArgs f₂).length := by
        simp [Expr.getAppArgs] at hlen; exact hlen
      rw [defEqAppArgsI,
        show (Expr.app f₁ x₁).getAppArgs = f₁.getAppArgs ++ [x₁] from rfl,
        show (Expr.app f₂ x₂).getAppArgs = f₂.getAppArgs ++ [x₂] from rfl,
        defEqList_append hfl]
      refine SimC.bind (ihf hs hfl h1.1 h2.1) (fun s₁ ok ok' hs₁ hPok => ?_)
      obtain rfl : ok = ok' := hPok
      cases ok with
      | false => exact SimC.pure hs₁ rfl
      | true =>
        have hsingle : defEqList (fueledFns mode env) env d [x₁] [x₂] =
            (fueledFns mode env).defeq d x₁ x₂ := by
          apply Subtype.ext; funext F
          simp only [defEqList, Bind.bind, Pure.pure, Except.bind, Except.pure]
          cases ((fueledFns mode env).defeq d x₁ x₂).val F with
          | error _ => rfl
          | ok b => cases b <;> rfl
        simp only [↓reduceIte, hsingle]
        exact ih.defeq hs₁ rfl rfl h1.2 h2.2
    | _ => simp [Expr.getAppArgs] at hlen
  | _ =>
    intro b s₀ hs hlen _ _
    cases b with
    | app _ _ => simp [Expr.getAppArgs] at hlen
    | _ => exact SimC.pure hs rfl

/-- `unfoldWithInfoI` simulates `unfoldDefinition` when the head info matches
the environment. -/
theorem unfoldWithInfoI_eff {s₀ : CState md} (hs : CSOK mode env s₀)
    {e : Expr md} {n : Key md} {us : List Level} {cv : ConstantVal md}
    {v : Expr md} {hint : ReducibilityHint}
    (hfn : Expr.getAppFn e = .const n us)
    (hfind : env.find? n = some (.defnInfo cv v hint))
    (hlen : us.length = cv.levelParams.length) :
    CEff mode env s₀
      (fun r => unfoldDefinition env e = some r)
      (unfoldWithInfoI n us cv v e) := by
  unfold unfoldWithInfoI
  refine CEff.bind (constValAtWithM_eff hs hfind) ?_
  intro s₁ v' hs₁ hv'
  refine CEff.pure hs₁ ?_
  unfold unfoldDefinition
  rw [hfn]
  dsimp only
  rw [hfind]
  dsimp only
  rw [if_pos hlen, Expr.reApplySpine_eq, hv']

/-- Port of `unfoldDefinitionI_eff`: the cached twin computes the
spec's pure `unfoldDefinition`. -/
theorem unfoldDefinitionC_eff {s₀ : CState md} (hs : CSOK mode env s₀)
    {i : Expr md} {e : Expr md} (hden : RelC i e) :
    CEff mode env s₀ (fun o => OptEr o (unfoldDefinition env e))
      (unfoldDefinitionI (mkFEnv env) i) := by
  obtain rfl := hden
  unfold unfoldDefinitionI unfoldInfoC unfoldDefinition
  cases hfn : Expr.getAppFn i with
  | const nm us =>
    dsimp only
    rw [mkFEnv_find?]
    cases hfc : env.find? nm with
    | none => exact CEff.pure hs trivial
    | some ci =>
      cases ci with
      | defnInfo cv value hint =>
        dsimp only
        by_cases hlen : us.length = cv.levelParams.length
        · simp only [sameLen_eq, hlen, beq_self_eq_true, ↓reduceIte]
          refine CEff.bind (unfoldWithInfoI_eff hs hfn hfc hlen) ?_
          intro s₁ r hs₁ hr
          unfold unfoldDefinition at hr
          rw [hfn] at hr
          dsimp only at hr
          rw [hfc] at hr
          dsimp only at hr
          rw [if_pos hlen] at hr
          exact CEff.pure hs₁ (by show _ = _; exact (Option.some.inj hr).symm)
        · have hbeq : (us.length == cv.levelParams.length) = false := beq_false_of_ne hlen
          simp only [sameLen_eq, hbeq, hlen, Bool.false_eq_true, ↓reduceIte]
          exact CEff.pure hs trivial
      | _ => exact CEff.pure hs trivial
  | _ => exact CEff.pure hs trivial

end Walks2

section Walks3

variable {env : Env md} {f : Nat}

/-- A twin-only effect against a pure fueled value. -/
theorem SimC.of_eff {s₀ : CState md} {β α : Type} {Q : β → Prop}
    {P : β → α → Prop} {c : (CheckCM md) β}
    (h : CEff mode env s₀ Q c) (a : α) (hPa : ∀ b, Q b → P b a) :
    SimC mode env s₀ P c (pure a) := by
  intro v' s' hr
  obtain ⟨hs', hQ⟩ := h v' s' hr
  exact ⟨hs', a, hPa v' hQ, 0, rfl⟩

/-- Port of `litMajorToCtorI_sim`. -/
theorem litMajorToCtorC_sim (ih : SSimC mode env f) {d : Nat} {i : Expr md}
    {e : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hden : RelC i e) (hw : Expr.WScoped d e) :
    SimC mode env s₀ (RelEC d)
      (litMajorToCtorI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i)
      (litMajorToCtor (fueledFns mode env) env d e) := by
  unfold litMajorToCtorI
  obtain rfl := hden
  have hden : RelC i i := rfl
  cases i with
  | lit l =>
    cases l with
    | strVal str =>
      dsimp only
      rw [show litMajorToCtor (fueledFns mode env) env d
          ((Expr.lit (.strVal str))) =
        (if strLitSupported env then
          (fueledFns mode env).whnf d (strLitToConstructor str)
         else pure (.lit (.strVal str))) from rfl]
      rw [strLitSupportedF_eq]
      by_cases hg : strLitSupported env
      · rw [if_pos hg, if_pos hg]
        refine SimC.bind_left (pureC_eff hs (strLitToConstructor str))
          (fun s₁ x hs₁ hQ => ?_)
        exact ih.whnf hs₁ hQ (strLitToConstructor_WScoped str d)
      · rw [if_neg hg, if_neg hg]
        exact SimC.pure hs ⟨hden, hw⟩
    | natVal k =>
      refine SimC.of_eff (litToCtorIfNatC_eff hs hden) _ ?_
      intro b hQ
      exact ⟨hQ, litToCtorIfNat_WScoped hw⟩
  | bvar k =>
    exact SimC.of_eff (litToCtorIfNatC_eff hs hden) _
      (fun b hQ => ⟨hQ, litToCtorIfNat_WScoped hw⟩)
  | sort u =>
    exact SimC.of_eff (litToCtorIfNatC_eff hs hden) _
      (fun b hQ => ⟨hQ, litToCtorIfNat_WScoped hw⟩)
  | const nm us =>
    exact SimC.of_eff (litToCtorIfNatC_eff hs hden) _
      (fun b hQ => ⟨hQ, litToCtorIfNat_WScoped hw⟩)
  | fvar idx t =>
    exact SimC.of_eff (litToCtorIfNatC_eff hs hden) _
      (fun b hQ => ⟨hQ, litToCtorIfNat_WScoped hw⟩)
  | app f' a' =>
    exact SimC.of_eff (litToCtorIfNatC_eff hs hden) _
      (fun b hQ => ⟨hQ, litToCtorIfNat_WScoped hw⟩)
  | lam t b m =>
    exact SimC.of_eff (litToCtorIfNatC_eff hs hden) _
      (fun b hQ => ⟨hQ, litToCtorIfNat_WScoped hw⟩)
  | forallE t b m =>
    exact SimC.of_eff (litToCtorIfNatC_eff hs hden) _
      (fun b hQ => ⟨hQ, litToCtorIfNat_WScoped hw⟩)
  | letE t v b _ =>
    exact SimC.of_eff (litToCtorIfNatC_eff hs hden) _
      (fun b hQ => ⟨hQ, litToCtorIfNat_WScoped hw⟩)
  | proj sn jj e' =>
    exact SimC.of_eff (litToCtorIfNatC_eff hs hden) _
      (fun b hQ => ⟨hQ, litToCtorIfNat_WScoped hw⟩)

/-- Port of `projLitToCtorI_sim`. -/
theorem projLitToCtorC_sim (ih : SSimC mode env f) {d : Nat} {i : Expr md}
    {e : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hden : RelC i e) (hw : Expr.WScoped d e) :
    SimC mode env s₀ (RelEC d)
      (projLitToCtorI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i)
      (projLitToCtor (fueledFns mode env) env d e) := by
  unfold projLitToCtorI
  obtain rfl := hden
  have hden : RelC i i := rfl
  cases i with
  | lit l =>
    cases l with
    | strVal str =>
      dsimp only
      rw [show projLitToCtor (fueledFns mode env) env d
          ((Expr.lit (.strVal str))) =
        (if strLitSupported env then
          (fueledFns mode env).whnf d (strLitToConstructor str)
         else pure (.lit (.strVal str))) from rfl]
      rw [strLitSupportedF_eq]
      by_cases hg : strLitSupported env
      · rw [if_pos hg, if_pos hg]
        refine SimC.bind_left (pureC_eff hs (strLitToConstructor str))
          (fun s₁ x hs₁ hQ => ?_)
        exact ih.whnf hs₁ hQ (strLitToConstructor_WScoped str d)
      · rw [if_neg hg, if_neg hg]
        exact SimC.pure hs ⟨hden, hw⟩
    | natVal k => exact SimC.pure hs ⟨hden, hw⟩
  | bvar k => exact SimC.pure hs ⟨hden, hw⟩
  | sort u => exact SimC.pure hs ⟨hden, hw⟩
  | const nm us => exact SimC.pure hs ⟨hden, hw⟩
  | fvar idx t => exact SimC.pure hs ⟨hden, hw⟩
  | app f' a' => exact SimC.pure hs ⟨hden, hw⟩
  | lam t b m => exact SimC.pure hs ⟨hden, hw⟩
  | forallE t b m => exact SimC.pure hs ⟨hden, hw⟩
  | letE t v b _ => exact SimC.pure hs ⟨hden, hw⟩
  | proj sn jj e' => exact SimC.pure hs ⟨hden, hw⟩

/-- Port of `defeqSpineI_sim`. -/
theorem defeqSpineC_sim (ih : SSimC mode env f) {d : Nat} {i j : Expr md}
    {a b : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hdena : RelC i a) (hdenb : RelC j b)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    SimC mode env s₀ RelVC
      (defeqSpineI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i j)
      (defeqSpine (fueledFns mode env) env d a b) := by
  obtain rfl := hdena
  obtain rfl := hdenb
  unfold defeqSpineI defeqSpine
  cases Expr.getAppFn i with
  | const nm us =>
    dsimp only
    cases Expr.getAppFn j with
    | const nm' us' =>
      dsimp only
      rw [Expr.appSpineLen_zero, Expr.appSpineLen_zero]
      by_cases hcnd : nm = nm' ∧ (Expr.getAppArgs i).length = (Expr.getAppArgs j).length
      · have hcond : (nm == nm' && (Expr.getAppArgs i).length == (Expr.getAppArgs j).length) = true := by
          simp [hcnd.1, hcnd.2]
        rw [if_pos hcond, if_pos hcnd]
        refine SimC.bind_left (isEquivListLM_eff hs) ?_
        intro s₁ ob hs₁ hob
        subst hob
        cases hlv : Level.isEquivList us us' with
        | some tv =>
          cases tv with
          | true => exact defEqAppArgsC_sim ih hs₁ hcnd.2 hwa hwb
          | false => exact SimC.pure hs₁ rfl
        | none => exact SimC.pure hs₁ rfl
      · have hcond : (nm == nm' && (Expr.getAppArgs i).length == (Expr.getAppArgs j).length) = false := by
          cases h1 : (nm == nm') <;> cases h2 : ((Expr.getAppArgs i).length == (Expr.getAppArgs j).length) <;>
            simp_all
        rw [if_neg (by simp [hcond]), if_neg hcnd]
        exact SimC.pure hs rfl
    | _ => exact SimC.pure hs rfl
  | _ => exact SimC.pure hs rfl

end Walks3

section Walks4

variable {env : Env md} {f : Nat}

private theorem relOC_some_lit {r : Expr md} {n : Nat} {d : Nat}
    (h : RelC r (.lit (.natVal n))) :
    RelOC d (some r) (some (.lit (.natVal n))) :=
  ⟨h, by simp [Expr.WScoped]⟩

/-- `NatBinOp.ofKey?` finds an operation iff `c` is one of the 14 Nat binary
operations, and identifies its key, WF status, and execution result. -/
theorem NatBinOp.ofKey?_some {c : Key md} {op : NatBinOp} (h : NatBinOp.ofKey? c = some op) :
    c = op.key ∧
    (c = natAddName ∨ c = natSubName ∨ c = natMulName ∨
      c = natPowName ∨ c = natBeqName ∨ c = natBleName ∨
      c = natDivName ∨ c = natModName ∨ c = natGcdName ∨
      c = natLandName ∨ c = natLorName ∨ c = natXorName ∨
      c = natShiftLeftName ∨ c = natShiftRightName) ∧
    op.isWf = natOpWfNames.contains c ∧
    (∀ a b, (op.resultExec a b : Option (Expr md)) = natOpResultExec c a b) := by
  cases c with
  | role r =>
    cases r <;> simp only [NatBinOp.ofKey?] at h
    all_goals first | contradiction | (
      cases h
      refine ⟨rfl, by simp, ?_, fun a b => ?_⟩ <;>
      simp [NatBinOp.isWf, NatBinOp.resultExec, natOpWfNames,
        natOpResultExec, natOpResult, natAddName, natSubName, natMulName,
        natPowName, natBeqName, natBleName, natDivName, natModName, natGcdName,
        natLandName, natLorName, natXorName, natShiftLeftName, natShiftRightName,
        roleKey] <;>
      (try (split <;> simp_all)))
  | _ => simp [NatBinOp.ofKey?] at h

/-- When `NatBinOp.ofKey? c = none`, `c` is none of the 14 binary Nat
operations and not in `natOpWfNames`. -/
theorem NatBinOp.ofKey?_none {c : Key md} (h : NatBinOp.ofKey? c = none) :
    ¬ (c = natAddName ∨ c = natSubName ∨ c = natMulName ∨
      c = natPowName ∨ c = natBeqName ∨ c = natBleName ∨
      c = natDivName ∨ c = natModName ∨ c = natGcdName ∨
      c = natLandName ∨ c = natLorName ∨ c = natXorName ∨
      c = natShiftLeftName ∨ c = natShiftRightName) ∧
    natOpWfNames.contains c = false := by
  cases c with
  | role r =>
    cases r <;> simp only [NatBinOp.ofKey?] at h
    all_goals first | contradiction |
      simp [natOpWfNames, natAddName, natSubName, natMulName, natPowName,
        natBeqName, natBleName, natDivName, natModName, natGcdName, natLandName,
        natLorName, natXorName, natShiftLeftName, natShiftRightName, roleKey]
  | _ =>
    simp [natOpWfNames, natAddName, natSubName, natMulName, natPowName,
      natBeqName, natBleName, natDivName, natModName, natGcdName, natLandName,
      natLorName, natXorName, natShiftLeftName, natShiftRightName, roleKey]

/-- Port of `reduceNatI_sim`. -/
theorem reduceNatC_sim (ih : SSimC mode env f) {d : Nat} {i : Expr md}
    {e : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hden : RelC i e) (hw : Expr.WScoped d e) :
    SimC mode env s₀ (RelOC d)
      (reduceNatI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i)
      (reduceNat (fueledFns mode env) env d e) := by
  unfold reduceNatI
  obtain rfl := hden
  cases i with
  | app f₁ b =>
    have hwfb : Expr.WScoped d f₁ ∧ Expr.WScoped d b := by
      simpa only [Expr.WScoped] using hw
    cases f₁ with
    | const c us =>
      cases us with
      | cons u us' => exact SimC.pure hs trivial
      | nil =>
        rw [show reduceNat (fueledFns mode env) env d (.app (.const c []) b) =
          (if c = natSuccName ∧ natLitSupported env then
            (fueledFns mode env).whnf d b >>= fun w =>
            match rawNatLit? w with
            | some n => pure (some (.lit (.natVal (n + 1))))
            | none => pure none
          else pure none) from rfl]
        cases c with
        | role r =>
          cases r with
          | natSucc =>
            dsimp only
            rw [natLitSupportedF_eq]
            by_cases hsup : natLitSupported env = true
            · rw [if_pos hsup, if_pos ⟨rfl, hsup⟩]
              refine SimC.bind (ih.whnf hs rfl hwfb.2)
                (fun s₁ w wx hs₁ hP => ?_)
              obtain ⟨hwden, _⟩ := hP
              rw [rawNatLitC?_spec' hwden]
              cases rawNatLit? wx with
              | some k => exact SimC.pure hs₁ (relOC_some_lit rfl)
              | none => exact SimC.pure hs₁ trivial
            · rw [if_neg hsup, if_neg (fun h => hsup h.2)]
              exact SimC.pure hs trivial
          | _ =>
            dsimp only
            rw [if_neg (by intro h; cases h.1)]
            exact SimC.pure hs trivial
        | _ =>
          dsimp only
          rw [if_neg (by intro h; cases h.1)]
          exact SimC.pure hs trivial
    | app f₂ a =>
      have hwf₂a : Expr.WScoped d f₂ ∧ Expr.WScoped d a := by
        simpa only [Expr.WScoped] using hwfb.1
      cases f₂ with
      | const c us =>
        cases us with
        | cons u us' => exact SimC.pure hs trivial
        | nil =>
          rw [show reduceNat (fueledFns mode env) env d (.app (.app (.const c []) a) b) =
            (if (c = natAddName ∨ c = natSubName ∨ c = natMulName ∨
                c = natPowName ∨ c = natBeqName ∨ c = natBleName ∨
                c = natDivName ∨ c = natModName ∨ c = natGcdName ∨
                c = natLandName ∨ c = natLorName ∨ c = natXorName ∨
                c = natShiftLeftName ∨ c = natShiftRightName) ∧
                natOpStored env c = true then
              (fueledFns mode env).whnf d a >>= fun w₁ =>
              match rawNatLit? w₁ with
              | some n₁ =>
                (fueledFns mode env).whnf d b >>= fun w₂ =>
                match rawNatLit? w₂ with
                | some n₂ => pure (natOpResultExec c n₁ n₂)
                | none => pure none
              | none => pure none
            else if natOpWfNames.contains c ∧ natLitSupported env then
              (fueledFns mode env).whnf d a >>= fun w₁ =>
              match rawNatLit? w₁ with
              | some _ =>
                (fueledFns mode env).whnf d b >>= fun w₂ =>
                match rawNatLit? w₂ with
                | some _ => throw (.notImplemented
                    msg!"native Nat computation on literals ({c})")
                | none => pure none
              | none => pure none
            else pure none) from rfl]
          dsimp only
          cases hop : NatBinOp.ofKey? c with
          | none =>
            obtain ⟨hno, hwf⟩ := NatBinOp.ofKey?_none hop
            dsimp only
            rw [if_neg (fun h => hno h.1), if_neg (fun h => by rw [hwf] at h; exact Bool.false_ne_true h.1)]
            exact SimC.pure hs trivial
          | some op =>
            obtain ⟨_, hin, hwf, hresEq⟩ := NatBinOp.ofKey?_some hop
            dsimp only
            rw [natOpStoredF_eq, natLitSupportedF_eq]
            by_cases hst : natOpStored env c = true
            · rw [if_pos hst, if_pos ⟨hin, hst⟩]
              refine SimC.bind (ih.whnf hs rfl hwf₂a.2)
                (fun s₁ w₁ wx₁ hs₁ hP₁ => ?_)
              obtain ⟨hw1den, _⟩ := hP₁
              rw [rawNatLitC?_spec' hw1den]
              cases rawNatLit? wx₁ with
              | some n₁ =>
                refine SimC.bind (ih.whnf hs₁ rfl hwfb.2)
                  (fun s₂ w₂ wx₂ hs₂ hP₂ => ?_)
                obtain ⟨hw2den, _⟩ := hP₂
                rw [rawNatLitC?_spec' hw2den]
                cases rawNatLit? wx₂ with
                | some n₂ =>
                  dsimp only
                  rw [hresEq n₁ n₂]
                  cases hres : natOpResultExec c n₁ n₂ with
                  | some x =>
                    refine SimC.pure hs₂ ⟨rfl, ?_⟩
                    rcases natOpResult_shape (natOpResultExec_sound hres) with ⟨n', rfl⟩ |
                      ⟨bn, rfl⟩ <;> simp [Expr.WScoped]
                  | none => exact SimC.pure hs₂ trivial
                | none => exact SimC.pure hs₂ trivial
              | none => exact SimC.pure hs₁ trivial
            · have hns : ¬((c = natAddName ∨ c = natSubName ∨ c = natMulName ∨
                  c = natPowName ∨ c = natBeqName ∨ c = natBleName ∨
                  c = natDivName ∨ c = natModName ∨ c = natGcdName ∨
                  c = natLandName ∨ c = natLorName ∨ c = natXorName ∨
                  c = natShiftLeftName ∨ c = natShiftRightName) ∧
                  natOpStored env c = true) := fun h => hst h.2
              rw [if_neg hst, if_neg hns]
              rw [hwf]
              by_cases hg2 : natOpWfNames.contains c = true ∧ natLitSupported env = true
              · have hg2b : (natOpWfNames.contains c && natLitSupported env) = true :=
                  Bool.and_eq_true _ _ |>.mpr hg2
                rw [if_pos hg2b, if_pos hg2]
                refine SimC.bind (ih.whnf hs rfl hwf₂a.2)
                  (fun s₁ w₁ wx₁ hs₁ hP₁ => ?_)
                obtain ⟨hw1den, _⟩ := hP₁
                rw [rawNatLitC?_spec' hw1den]
                cases rawNatLit? wx₁ with
                | some _ =>
                  refine SimC.bind (ih.whnf hs₁ rfl hwfb.2)
                    (fun s₂ w₂ wx₂ hs₂ hP₂ => ?_)
                  obtain ⟨hw2den, _⟩ := hP₂
                  rw [rawNatLitC?_spec' hw2den]
                  cases rawNatLit? wx₂ with
                  | some _ => exact SimC.throw
                  | none => exact SimC.pure hs₂ trivial
                | none => exact SimC.pure hs₁ trivial
              · have hg2b : (natOpWfNames.contains c && natLitSupported env) ≠ true :=
                  fun h => hg2 (Bool.and_eq_true _ _ |>.mp h)
                rw [if_neg hg2b, if_neg hg2]
                exact SimC.pure hs trivial
      | _ => exact SimC.pure hs trivial
    | _ => exact SimC.pure hs trivial
  | _ => exact SimC.pure hs trivial

/-- `reduceNatC_sim` under the defeq-side fvar guard (the guard is the
same `Bool` on both sides after the `hasFvarI` read is peeled, so the
pruned branch is `pure none` twinned). -/
theorem reduceNatIfC_sim (ih : SSimC mode env f) {d : Nat} {i : Expr md}
    {e : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hden : RelC i e) (hw : Expr.WScoped d e) (g : Bool) :
    SimC mode env s₀ (RelOC d)
      (if g then reduceNatI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i
        else pure none)
      (if g then reduceNat (fueledFns mode env) env d e else pure none) := by
  cases g
  · exact SimC.pure hs trivial
  · exact reduceNatC_sim ih hs hden hw

end Walks4

end Ix.Kernel.Cached

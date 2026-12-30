module

public import IxCK.Kernel.Verify.Cached.BinderLoopC
import IxCK.Kernel.Verify.BetaSpine

public section

/-!
# Cached body walks, part 4: head normalization and the whnf loop

The port of `IxCK/Kernel/Verify/DiscI4.lean` under the recipe (DESIGN.md,
task #163): simulation walks for the cached `whnfAppI`/`betaPeelI`,
`whnfCoreStepI`/`whnfCoreLoopI`/`whnfCoreBodyI`,
`whnfStepI`/`whnfLoopI`/`whnfBodyI`, `inferSpineI` and `inferBodyI`
(`IxCK/Kernel/Cached/CoreC.lean`) against the same pure fueled comparands
the interned walks use.  `SimAt → SimC`, denotation hypotheses →
`RelC`/`RelCL`, no `Ext`, node inversion by `cases` on
the `Expr` constructor.  The pure comparand side of every statement is
byte-identical to the interned original's.

The one code-shape deviation from the interned original (recorded at
the batch-10 re-sync) lives in `inferBodyI`: the binder-telescope peel
fuel is `peelFuelToM` (the binders before a closed residual the memo
holds; the constant `peelFuel` until 2026-11), opaque to the binder-loop
tails, which quantify over the fuel (`peelFuelToM_eff`).
-/

set_option linter.unusedSimpArgs false

namespace Ix.Kernel.Cached

open Ix.Kernel.Expr

variable {mode : CheckMode}

section Walks

variable {env : Env md} {f : Nat}

/-- Array-slice helpers connecting `Array.extract` to `List.take`/`List.drop`. -/
private theorem extract_to_size_nil {α : Type} (a : Array α) {i : Nat} (hi : ¬ i < a.size) :
    (a.extract i a.size).toList = [] := by
  rw [Array.toList_extract]
  have h0 : a.size - i = 0 := by omega
  simp [h0]

private theorem extract_to_size_cons {α : Type} (a : Array α) {i : Nat} (hi : i < a.size) :
    (a.extract i a.size).toList = a[i] :: (a.extract (i + 1) a.size).toList := by
  rw [Array.toList_extract, Array.toList_extract, List.extract_eq_drop_take, List.extract_eq_drop_take]
  have h1 : a.size - i = (a.size - (i + 1)) + 1 := by omega
  rw [h1, List.drop_eq_getElem_cons (show i < a.toList.length from hi), List.take_succ_cons]
  rfl

private theorem extract_to_size_eq_drop {α : Type} (a : Array α) (i : Nat) :
    (a.extract i a.size).toList = a.toList.drop i := by
  rw [Array.toList_extract, List.extract_eq_drop_take]
  have hlen : (a.toList.drop i).length ≤ a.size - i := by
    simp only [List.length_drop]; have : a.toList.length = a.size := rfl; omega
  exact List.take_of_length_le hlen

private theorem extract_rev_succ {α : Type} (a : Array α) {s i : Nat} (hs : s ≤ i) (hi : i < a.size) :
    (a.extract s (i + 1)).toList.reverse = a[i] :: (a.extract s i).toList.reverse := by
  rw [Array.toList_extract, Array.toList_extract, List.extract_eq_drop_take, List.extract_eq_drop_take]
  have htake : (a.toList.drop s).take (i + 1 - s) =
      (a.toList.drop s).take (i - s) ++ [a[i]] := by
    have hlt : i - s < (a.toList.drop s).length := by
      simp only [List.length_drop]; have : a.toList.length = a.size := rfl; omega
    have hsub : i + 1 - s = (i - s) + 1 := by omega
    rw [hsub, List.take_succ_eq_append_getElem hlt]
    simp only [List.getElem_drop]
    have hidx : s + (i - s) = i := by omega
    simp [hidx]
  rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append]

private theorem extract_rev_single {α : Type} (a : Array α) {i : Nat} (hi : i < a.size) :
    (a.extract i (i + 1)).toList.reverse = [a[i]] := by
  rw [extract_rev_succ a (Nat.le_refl i) hi]
  simp [Array.toList_extract]

private theorem extract_rev_empty {α : Type} (a : Array α) (s : Nat) :
    (a.extract s s).toList.reverse = [] := by
  simp [Array.toList_extract]

private theorem fueledM_pure_bind {α β : Type} (a : α) (k : α → FueledM md β) :
    (pure a >>= k) = k a :=
  Subtype.ext (funext fun _ => rfl)

private theorem fueledM_bind_pure {α : Type} (x : FueledM md α) :
    (x >>= pure) = x := by
  apply Subtype.ext; funext F
  simp only [FueledM.atF_bind, FueledM.atF_pure, Bind.bind, Pure.pure, Except.bind, Except.pure]
  cases x.val F <;> rfl

private theorem mkAppN_append_eq {md : Mode} (f : Expr md) (xs ys : List (Expr md)) :
    Expr.mkAppN (Expr.mkAppN f xs) ys = Expr.mkAppN f (xs ++ ys) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

private theorem getAppFn_mkAppN (g : Expr md) (ys : List (Expr md)) :
    (Expr.mkAppN g ys).getAppFn = g.getAppFn := by
  induction ys generalizing g with
  | nil => rfl
  | cons y ys ih => exact (ih (.app g y)).trans rfl

private theorem getAppArgs_mkAppN (g : Expr md) (ys : List (Expr md)) :
    (Expr.mkAppN g ys).getAppArgs = g.getAppArgs ++ ys := by
  induction ys generalizing g with
  | nil => simp [Expr.mkAppN]
  | cons y ys ih =>
    show (Expr.mkAppN (.app g y) ys).getAppArgs = g.getAppArgs ++ (y :: ys)
    rw [ih]
    change (g.getAppArgs ++ [y]) ++ ys = g.getAppArgs ++ (y :: ys)
    simp [List.append_assoc]

private theorem mkAppN_getAppFn_getAppArgs (e : Expr md) :
    Expr.mkAppN e.getAppFn e.getAppArgs = e := by
  induction e with
  | app f a ihf _ =>
    change Expr.mkAppN f.getAppFn (f.getAppArgs ++ [a]) = .app f a
    rw [← mkAppN_append_eq, ihf]
    rfl
  | _ => rfl

private theorem mkAppN_ne_lam {h : Expr md} (hnl : ∀ t b m, h ≠ .lam t b m) :
    ∀ (pre : List (Expr md)) (t b : Expr md) (m : BinderMeta),
      Expr.mkAppN h pre ≠ .lam t b m
  | [], t, b, m => hnl t b m
  | a :: rest, t, b, m => by
    induction rest generalizing a with
    | nil => intro heq; exact nomatch heq
    | cons x xs ih =>
      show Expr.mkAppN (Expr.app h a) (x :: xs) ≠ .lam t b m
      clear ih hnl
      have aux : ∀ (g x : Expr md) (ys : List (Expr md)),
          Expr.mkAppN (.app g x) ys ≠ .lam t b m := by
        intro g x ys
        induction ys generalizing g x with
        | nil => intro heq; exact nomatch heq
        | cons y ys' ihy => exact ihy (.app g x) y
      exact aux h a (x :: xs)

/-- Where the arity pre-check fails, the ι step has nothing to do: its
own guard returns `none` on exactly the same three grounds (the head is
not a constant, it is not a stored recursor, or the spine has the wrong
number of arguments or of levels). -/
private theorem iotaRecI_of_arityOk_false {mi : CheckMode} {r : CoreFnsI md}
    {fe : FEnv md} {d : Nat} {e : Expr md} (h : iotaArityOk fe e = false) :
    iotaRecI mi r fe d e = pure none := by
  unfold iotaArityOk at h
  unfold iotaRecI
  cases hg : Expr.getAppFn e with
  | const c us =>
    rw [hg] at h
    dsimp only at h ⊢
    cases hf : fe.find? c with
    | none => rfl
    | some ci =>
      rw [hf] at h
      cases ci with
      | recInfo cv mI rP rules =>
        dsimp only at h ⊢
        rw [if_neg]
        rintro ⟨hlen, hlvl⟩
        simp [iotaNumArgs, sameLen_eq, hlen, hlvl] at h
      | _ => rfl
  | _ => rfl

/-- The pre-check in the spine loop changes no verdict. -/
private theorem iotaArityOk_guard {mi : CheckMode} {r : CoreFnsI md}
    {fe : FEnv md} {d : Nat} {e : Expr md} :
    (if iotaArityOk fe e then iotaRecI mi r fe d e else pure none)
      = iotaRecI mi r fe d e := by
  by_cases h : iotaArityOk fe e = true
  · rw [if_pos h]
  · rw [if_neg h, iotaRecI_of_arityOk_false (Bool.not_eq_true _ |>.mp h)]

private theorem whnfCoreStepM_unfold (env : Env md) (cheap : Bool) (d : Nat)
    (kM : Expr md → FueledM md (Expr md)) (e : Expr md) :
    whnfCoreStepM mode (fueledFns mode env) env cheap d kM e =
    (match e with
    | .sort u => pure (.sort u)
    | .fvar idx ty => pure (.fvar idx ty)
    | .forallE ty body bi => pure (.forallE ty body bi)
    | .lam ty body mb => pure (.lam ty body mb)
    | .const n us => pure (.const n us)
    | .lit l => pure (.lit l)
    | .app g' a =>
      (fueledFns mode env).whnfCore cheap d (Expr.app g' a).getAppFn >>= fun v =>
        whnfApp mode (fueledFns mode env) env d kM v (Expr.app g' a).getAppArgs
    | .proj sn i pe =>
      (if cheap then (fueledFns mode env).whnfCore true d pe
        else (fueledFns mode env).whnf d pe) >>= fun c =>
      reduceProjCore mode (fueledFns mode env) env d sn i c >>= fun o =>
      match o with
      | some m' => kM m'
      | none => pure (.proj sn i pe)
    | .letE _ _ _ _ =>
      throw (.internal "whnfCore: `let` in an annotated expression")
    | .bvar _ =>
      throw (.notImplemented "whnf beyond the supported fragment")) := by
  cases e <;> try rfl
  case proj sn i pe => cases cheap <;> rfl

/-- The projection rule simulates its specification. -/
theorem reduceProjCoreC_sim (ih : SSimC mode env f) (henv : EnvWF env)
    {d : Nat} {sn : Key md} {ip : Nat} {i : Expr md} {ex : Expr md} {s₀ : CState md}
    (hs : CSOK mode env s₀) (hden : RelC i ex) (hw : Expr.WScoped d ex) :
    SimC mode env s₀ (RelOC d)
      (reduceProjCoreI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d sn ip i)
      (reduceProjCore mode (fueledFns mode env) env d sn ip ex) := by
  unfold reduceProjCoreI reduceProjCore
  refine SimC.bind (projLitToCtorC_sim ih hs hden hw)
    (fun s₁ e' e'x hs₁ hP => ?_)
  obtain ⟨rfl, hwe'⟩ := hP
  refine SimC.bind_left (pureEq_eff hs₁ sn)
    (fun s₁' snw hs₁ hsnw => ?_)
  subst snw
  rw [mkFEnv_findProj?]
  cases hfp : env.findProj? sn ip with
  | none => exact SimC.pure hs₁ trivial
  | some entry =>
    dsimp only
    generalize hg : Expr.getAppFn e' = g
    cases g with
    | const c us =>
      dsimp only
      refine SimC.pureB ?_
      have hargs : RelCL (Expr.getAppArgsC e') ((Expr.getAppArgs e')) :=
        Expr.getAppArgsC_spec e'
      refine SimC.bind_left (pureEq_eff hs₁ (c == entry.ctor))
        (fun s₁b bq hs₁ hbq => ?_)
      subst bq
      rw [hargs.length]
      simp only [beq_iff_eq]
      have hwarg : Expr.WScoped d
          ((Expr.getAppArgs e').getD (entry.numParams + ip) (.bvar 0)) :=
        wscoped_getD hwe'.getAppArgs _
      split
      · rename_i hcond
        obtain ⟨rfl, -, -, -⟩ := hcond
        refine SimC.bind_left
          (pureBvar_eff hs₁ 0)
          (fun s₂ bvar0 hs₂ hQ0 => ?_)
        refine SimC.bind (projCertAtC_sim ih henv hs₂ hargs
            (fun x hx => hwe'.getAppArgs x hx))
          (fun s₃ b b' hs₃ hPb => ?_)
        obtain rfl : b = b' := hPb
        cases b with
        | true =>
          simp only [↓reduceIte]
          exact SimC.pure hs₃
            (show RelEC d _ _ from ⟨RelCL.getD hQ0 (entry.numParams + ip) hargs, hwarg⟩)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact SimC.pure hs₃ trivial
      · exact SimC.pure hs₁ trivial
    | _ => exact SimC.pure hs₁ trivial

mutual

/-- The bulk-beta argument loop on array spines simulates its pure mirror. -/
theorem whnfAppC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f) (henv : EnvWF env) {d : Nat}
    {kI : Expr md → (CheckCM md) (Expr md)} {kM : Expr md → FueledM md (Expr md)}
    (hk : ∀ {s : CState md} {i : Expr md} {ex : Expr md}, CSOK mode env s →
      RelC i ex → Expr.WScoped d ex →
      SimC mode env s (RelEC d) (kI i) (kM ex))
    {args : Array (Expr md)} (i : Nat) {v vx : Expr md} {s₀ : CState md}
    (hs : CSOK mode env s₀)
    (hv : RelC v vx) (hwv : Expr.WScoped d vx)
    (hwargs : ∀ x ∈ (args.extract i args.size).toList, Expr.WScoped d x) :
    SimC mode env s₀ (RelEC d)
      (whnfAppI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d kI v args i)
      (whnfApp mode (fueledFns mode env) env d kM vx (args.extract i args.size).toList) := by
  rw [whnfAppI]
  by_cases hi : i < args.size
  · rw [dif_pos hi, extract_to_size_cons args hi]
    dsimp only
    obtain rfl := hv
    have hvr : RelC v v := rfl
    have hwxa : Expr.WScoped d args[i] :=
      hwargs args[i] (by rw [extract_to_size_cons args hi]; exact List.mem_cons_self ..)
    have hwrest : ∀ x ∈ (args.extract (i + 1) args.size).toList, Expr.WScoped d x :=
      fun x hx => hwargs x (by rw [extract_to_size_cons args hi]; exact List.mem_cons_of_mem _ hx)
    cases v
    case lam ty body mb =>
      dsimp only
      have hwtb : Expr.WScoped d ty ∧ Expr.WScoped d body := by
        simpa only [Expr.WScoped] using hwv
      have hwsub : Expr.WScoped d (body.instantiateList (args.extract i (i + 1)).toList.reverse) := by
        rw [extract_rev_single args hi, Expr.instantiateList_cons, Expr.instantiateList_nil]
        exact Expr.WScoped.instantiate1_gen hwxa 0 hwtb.2
      rw [whnfApp_lam]
      unfold whnfAppLam
      rw [betaSkip_of_verifiedChecks hμ]
      by_cases hgate : betaGateFires mode mb.pw = true
      · simp only [hgate, ↓reduceIte]
        rw [← extract_rev_single args hi]
        exact betaPeelC_sim hμ ih henv hk i (i + 1) (Nat.le_succ i) hi hs rfl hwsub hwrest
      have hgf : betaGateFires mode mb.pw = false := by
        simpa only [Bool.not_eq_true] using hgate
      simp only [hgf, Bool.false_eq_true, ↓reduceIte]
      refine SimC.bind (ih.inferIO hs rfl hwxa)
        (fun s₁ ta tax hs₁ hP => ?_)
      obtain ⟨htad, hwta⟩ := hP
      refine SimC.bind (ih.defeq hs₁ htad rfl hwta hwtb.1)
        (fun s₂ b b' hs₂ hPb => ?_)
      obtain rfl : b = b' := hPb
      cases b with
      | true =>
        simp only [↓reduceIte]
        rw [← extract_rev_single args hi]
        exact betaPeelC_sim hμ ih henv hk i (i + 1) (Nat.le_succ i) hi hs₂ rfl hwsub hwrest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine SimC.pure hs₂ ⟨Expr.mkAppRange_eq .., ?_⟩
        refine Expr.WScoped.mkAppN ?_ hwrest
        simp only [Expr.WScoped]
        exact ⟨hwtb, hwxa⟩
    all_goals
      rw [whnfApp_ne_lam _ _ _ _ (by intro _ _ _ h; cases h)]
      exact whnfAppIotaC_sim hμ ih henv hk hi hs rfl hwv hwxa hwrest
  · rw [dif_neg hi, extract_to_size_nil args hi, whnfApp_nil]
    exact SimC.pure hs ⟨hv, hwv⟩
termination_by (args.size - i, 1)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; omega)

/-- The iota arm of the array-spine loop simulates its mirror. -/
theorem whnfAppIotaC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f) (henv : EnvWF env) {d : Nat}
    {kI : Expr md → (CheckCM md) (Expr md)} {kM : Expr md → FueledM md (Expr md)}
    (hk : ∀ {s : CState md} {i : Expr md} {ex : Expr md}, CSOK mode env s →
      RelC i ex → Expr.WScoped d ex →
      SimC mode env s (RelEC d) (kI i) (kM ex))
    {args : Array (Expr md)} {i : Nat} (hi : i < args.size)
    {v vx : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hv : RelC v vx) (hwv : Expr.WScoped d vx)
    (hwxa : Expr.WScoped d args[i])
    (hwrest : ∀ x ∈ (args.extract (i + 1) args.size).toList, Expr.WScoped d x) :
    SimC mode env s₀ (RelEC d)
      ((if iotaArityOk (mkFEnv env) (Expr.app v args[i]) then
          iotaRecI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d (Expr.app v args[i])
        else pure none) >>= fun o =>
        match o with
        | some e'' =>
          kI e'' >>= fun v' =>
            whnfAppI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d kI v' args (i + 1)
        | none =>
          whnfAppI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d kI
            (Expr.app v args[i]) args (i + 1))
      (whnfAppIota mode (fueledFns mode env) env d kM vx args[i]
        (args.extract (i + 1) args.size).toList) := by
  simp only [iotaArityOk_guard]
  unfold whnfAppIota
  obtain rfl := hv
  have hwapp : Expr.WScoped d (.app v args[i]) := by
    simp only [Expr.WScoped]
    exact ⟨hwv, hwxa⟩
  refine SimC.bind (iotaRecC_sim hμ ih henv hμ hs rfl hwapp)
    (fun s₂ o ox hs₂ hPo => ?_)
  cases o with
  | some e'' =>
    cases ox with
    | none => exact absurd hPo (by simp [RelOC])
    | some e''x =>
      obtain ⟨hred, hwred⟩ := hPo
      refine SimC.bind (hk hs₂ hred hwred)
        (fun s₃ v' v'x hs₃ hP => ?_)
      obtain ⟨hv'd, hwv'⟩ := hP
      exact whnfAppC_sim hμ ih henv hk (i + 1) hs₃ hv'd hwv' hwrest
  | none =>
    cases ox with
    | some e''x => exact absurd hPo (by simp [RelOC])
    | none =>
      exact whnfAppC_sim hμ ih henv hk (i + 1) hs₂ rfl hwapp hwrest
termination_by (args.size - i, 0)
decreasing_by
  all_goals (apply Prod.Lex.left; omega)

/-- The peel loop on array slices simulates its pure mirror. -/
theorem betaPeelC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f) (henv : EnvWF env) {d : Nat}
    {kI : Expr md → (CheckCM md) (Expr md)} {kM : Expr md → FueledM md (Expr md)}
    (hk : ∀ {s : CState md} {i : Expr md} {ex : Expr md}, CSOK mode env s →
      RelC i ex → Expr.WScoped d ex →
      SimC mode env s (RelEC d) (kI i) (kM ex))
    {args : Array (Expr md)} (s i : Nat) (hsi : s ≤ i) (_hle : i ≤ args.size)
    {t tx : Expr md} {s₀ : CState md}
    (hs : CSOK mode env s₀)
    (ht : RelC t tx)
    (hwty : Expr.WScoped d (tx.instantiateList (args.extract s i).toList.reverse))
    (hwargs : ∀ x ∈ (args.extract i args.size).toList, Expr.WScoped d x) :
    SimC mode env s₀ (RelEC d)
      (betaPeelI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d kI t s args i)
      (betaPeel mode (fueledFns mode env) env d kM tx
        (args.extract s i).toList.reverse (args.extract i args.size).toList) := by
  rw [betaPeelI]
  by_cases hi : i < args.size
  · rw [dif_pos hi, extract_to_size_cons args hi]
    dsimp only
    obtain rfl := ht
    have hwxa : Expr.WScoped d args[i] :=
      hwargs args[i] (by rw [extract_to_size_cons args hi]; exact List.mem_cons_self ..)
    have hwrest : ∀ x ∈ (args.extract (i + 1) args.size).toList, Expr.WScoped d x :=
      fun x hx => hwargs x (by rw [extract_to_size_cons args hi]; exact List.mem_cons_of_mem _ hx)
    cases t
    case lam ty body mb =>
      dsimp only
      rw [betaPeel_lam]
      unfold betaPeelLam
      have hcomp : Expr.WScoped d (ty.instantiateList (args.extract s i).toList.reverse)
          ∧ Expr.WScoped d (body.instantiateList (args.extract s i).toList.reverse 1) := by
        have hw' := hwty
        rw [instList_lam] at hw'
        simpa only [Expr.WScoped] using hw'
      have hwsub : Expr.WScoped d (body.instantiateList (args.extract s (i + 1)).toList.reverse) := by
        rw [extract_rev_succ args hsi hi, Expr.instantiateList_cons]
        exact Expr.WScoped.instantiate1_gen hwxa 0 hcomp.2
      rw [betaSkip_of_verifiedChecks hμ]
      by_cases hgate : betaGateFires mode mb.pw = true
      · simp only [hgate, ↓reduceIte]
        rw [← extract_rev_succ args hsi hi]
        exact betaPeelC_sim hμ ih henv hk s (i + 1) (by omega) hi hs rfl hwsub hwrest
      have hgf : betaGateFires mode mb.pw = false := by
        simpa only [Bool.not_eq_true] using hgate
      simp only [hgf, Bool.false_eq_true, ↓reduceIte]
      have htyEq : Expr.instantiateRevRange ty args s i =
          ty.instantiateList (args.extract s i).toList.reverse :=
        Expr.instantiateRevRange_spec
      refine SimC.bind (ih.inferIO hs rfl hwxa)
        (fun s₂ ta tax hs₂ hP => ?_)
      obtain ⟨htad, hwta⟩ := hP
      refine SimC.bind (ih.defeq hs₂ htad htyEq hwta hcomp.1)
        (fun s₃ b b' hs₃ hPb => ?_)
      obtain rfl : b = b' := hPb
      cases b with
      | true =>
        simp only [↓reduceIte]
        rw [← extract_rev_succ args hsi hi]
        exact betaPeelC_sim hμ ih henv hk s (i + 1) (by omega) hi hs₃ rfl hwsub hwrest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hfEq : Expr.instantiateRevRange (.lam ty body mb) args s i =
            (Expr.lam ty body mb).instantiateList (args.extract s i).toList.reverse :=
          Expr.instantiateRevRange_spec
        refine SimC.pure hs₃ ⟨show RelC _ _ from by show _ = _; rw [Expr.mkAppRange_eq, hfEq], ?_⟩
        refine Expr.WScoped.mkAppN ?_ hwrest
        simp only [Expr.WScoped]
        exact ⟨hwty, hwxa⟩
    all_goals
      rw [betaPeel_ne_lam _ _ _ _ (by intro _ _ _ h; cases h)]
      refine SimC.bind (hk hs Expr.instantiateRevRange_spec hwty) (fun s₂ vv vvx hs₂ hP => ?_)
      obtain ⟨hvd, hwv'⟩ := hP
      rw [← extract_to_size_cons args hi]
      exact whnfAppC_sim hμ ih henv hk i hs₂ hvd hwv' hwargs
  · rw [dif_neg hi, extract_to_size_nil args hi, betaPeel_nil]
    obtain rfl := ht
    exact hk hs Expr.instantiateRevRange_spec hwty
termination_by (args.size - i, 2)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; omega)

end

/-- When an application prefix cannot fire ι at `fueledFns`, `iotaRec` is
pure `none`. -/
private theorem iotaRec_fueled_none {d : Nat} {ex : Expr md}
    (h : match ex.getAppFn with
      | .const c us =>
        match env.find? c with
        | some (.recInfo cv mI _ _) =>
          ¬ (ex.getAppArgs.length = mI + 1 ∧ us.length = cv.levelParams.length)
        | _ => True
      | _ => True) :
    iotaRec mode (fueledFns mode env) env d ex = pure none := by
  unfold iotaRec
  cases hg : ex.getAppFn with
  | const c us =>
    rw [hg] at h
    dsimp only at h ⊢
    cases hfc : env.find? c with
    | none => rfl
    | some ci =>
      rw [hfc] at h
      cases ci with
      | recInfo cv mI rP rules =>
        dsimp only at h ⊢
        rw [if_neg h]
      | _ => rfl
  | _ => rfl

/-- If `h` is not a λ and `iotaRec` is `pure none` at every prefix along `xs`,
`whnfApp` rebuilds the application spine without effect. -/
private theorem whnfApp_stuck_prefix {d : Nat}
    {kM : Expr md → FueledM md (Expr md)}
    {h : Expr md} (hnl : ∀ t b m, h ≠ .lam t b m) :
    ∀ (pre xs : List (Expr md)),
      (∀ j < xs.length,
        iotaRec mode (fueledFns mode env) env d
          (Expr.mkAppN h (pre ++ xs.take (j + 1))) = pure none) →
      whnfApp mode (fueledFns mode env) env d kM (Expr.mkAppN h pre) xs =
        pure (Expr.mkAppN h (pre ++ xs))
  | pre, [], _ => by
    rw [whnfApp_nil, List.append_nil]
  | pre, a :: rest, hnone => by
    rw [whnfApp_ne_lam _ _ _ _ (mkAppN_ne_lam hnl pre)]
    unfold whnfAppIota
    have h0 := hnone 0 (Nat.zero_lt_succ _)
    simp only [List.take_succ_cons, List.take_zero] at h0
    rw [show Expr.app (Expr.mkAppN h pre) a = Expr.mkAppN h (pre ++ [a]) by
      rw [← mkAppN_append_eq]; rfl]
    rw [h0, fueledM_pure_bind]
    dsimp only
    rw [whnfApp_stuck_prefix hnl (pre ++ [a]) rest]
    · simp [List.append_assoc]
    · intro j hj
      have h1 := hnone (j + 1) (Nat.succ_lt_succ hj)
      simp only [List.take_succ_cons, List.append_assoc, List.singleton_append] at h1 ⊢
      exact h1

/-- If `h` is not a λ and `iotaRec` is `pure none` at every prefix of `pre'`,
`whnfApp` advances directly to the `iotaRec` check at `pre ++ pre' ++ [a]`. -/
private theorem whnfApp_stuck_split {d : Nat}
    {kM : Expr md → FueledM md (Expr md)}
    {h : Expr md} (hnl : ∀ t b m, h ≠ .lam t b m) :
    ∀ (pre pre' : List (Expr md)) (a : Expr md) (rest : List (Expr md)),
      (∀ j < pre'.length,
        iotaRec mode (fueledFns mode env) env d
          (Expr.mkAppN h (pre ++ pre'.take (j + 1))) = pure none) →
      whnfApp mode (fueledFns mode env) env d kM (Expr.mkAppN h pre) (pre' ++ a :: rest) =
        (iotaRec mode (fueledFns mode env) env d (Expr.mkAppN h (pre ++ pre' ++ [a])) >>= fun o =>
          match o with
          | some e'' =>
            kM e'' >>= fun v' => whnfApp mode (fueledFns mode env) env d kM v' rest
          | none =>
            whnfApp mode (fueledFns mode env) env d kM (Expr.mkAppN h (pre ++ pre' ++ [a])) rest)
  | pre, [], a, rest, _ => by
    simp only [List.nil_append, List.append_nil]
    rw [whnfApp_ne_lam _ _ _ _ (mkAppN_ne_lam hnl pre)]
    unfold whnfAppIota
    rw [show Expr.app (Expr.mkAppN h pre) a = Expr.mkAppN h (pre ++ [a]) by
      rw [← mkAppN_append_eq]; rfl]
    rfl
  | pre, b :: bs, a, rest, hnone => by
    simp only [List.cons_append]
    rw [whnfApp_ne_lam _ _ _ _ (mkAppN_ne_lam hnl pre)]
    unfold whnfAppIota
    have h0 := hnone 0 (Nat.zero_lt_succ _)
    simp only [List.take_succ_cons, List.take_zero] at h0
    rw [show Expr.app (Expr.mkAppN h pre) b = Expr.mkAppN h (pre ++ [b]) by
      rw [← mkAppN_append_eq]; rfl]
    rw [h0, fueledM_pure_bind]
    dsimp only
    rw [whnfApp_stuck_split hnl (pre ++ [b]) bs a rest]
    · simp [List.append_assoc]
    · intro j hj
      have h1 := hnone (j + 1) (Nat.succ_lt_succ hj)
      simp only [List.take_succ_cons, List.append_assoc, List.singleton_append] at h1 ⊢
      exact h1

/-- `m₁` refines `m₂`: any `.ok v` output at some fuel is produced by `m₂` at some fuel. -/
@[expose] def FRefines {α : Type} (m₁ m₂ : FueledM md α) : Prop :=
  ∀ v F, m₁.val F = .ok v → ∃ F', m₂.val F' = .ok v

private theorem FRefines.refl {α : Type} (m : FueledM md α) : FRefines m m :=
  fun _ F h => ⟨F, h⟩

private theorem FRefines.trans {α : Type} {m₁ m₂ m₃ : FueledM md α}
    (h₁ : FRefines m₁ m₂) (h₂ : FRefines m₂ m₃) : FRefines m₁ m₃ :=
  fun v F h => let ⟨F', h'⟩ := h₁ v F h; h₂ v F' h'

private theorem FRefines.bind {α β : Type} {m₁ m₂ : FueledM md α}
    {k₁ k₂ : α → FueledM md β}
    (hm : FRefines m₁ m₂) (hk : ∀ a, FRefines (k₁ a) (k₂ a)) :
    FRefines (m₁ >>= k₁) (m₂ >>= k₂) := by
  intro v F h
  simp only [FueledM.atF_bind, Bind.bind, Except.bind] at h
  cases h₁ : m₁.val F with
  | error e => rw [h₁] at h; exact nomatch h
  | ok a =>
    rw [h₁] at h
    obtain ⟨F₁, hF₁⟩ := hm a F h₁
    obtain ⟨F₂, hF₂⟩ := hk a v F h
    refine ⟨max F₁ F₂, ?_⟩
    simp only [FueledM.atF_bind, Bind.bind, Except.bind]
    rw [m₂.property (Nat.le_max_left F₁ F₂) hF₁]
    exact (k₂ a).property (Nat.le_max_right F₁ F₂) hF₂

mutual

private theorem whnfApp_mono {d : Nat}
    {k₁ k₂ : Expr md → FueledM md (Expr md)}
    (hk : ∀ e, FRefines (k₁ e) (k₂ e)) :
    ∀ (v : Expr md) (xs : List (Expr md)),
      FRefines (whnfApp mode (fueledFns mode env) env d k₁ v xs)
        (whnfApp mode (fueledFns mode env) env d k₂ v xs)
  | v, [] => by rw [whnfApp_nil, whnfApp_nil]; exact FRefines.refl _
  | v, a :: rest => by
    cases v
    case lam ty body mb =>
      rw [whnfApp_lam, whnfApp_lam]
      unfold whnfAppLam
      by_cases hg : betaGateFires mode mb.pw = true
      · rw [if_pos hg, if_pos hg]
        exact betaPeel_mono hk body [a] rest
      · rw [if_neg hg, if_neg hg]
        refine FRefines.bind (FRefines.refl _) fun ta =>
          FRefines.bind (FRefines.refl _) fun ok => ?_
        cases ok with
        | true => simp only [↓reduceIte]; exact betaPeel_mono hk body [a] rest
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact FRefines.refl _
    all_goals
      rw [whnfApp_ne_lam _ _ _ _ (by intro _ _ _ h; cases h),
          whnfApp_ne_lam _ _ _ _ (by intro _ _ _ h; cases h)]
      unfold whnfAppIota
      refine FRefines.bind (FRefines.refl _) fun o => ?_
      cases o with
      | none => exact whnfApp_mono hk _ rest
      | some e'' =>
        refine FRefines.bind (hk e'') fun v' => whnfApp_mono hk v' rest
termination_by _ xs => (xs.length, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp; done)
    | (apply Prod.Lex.right' <;> simp)

private theorem betaPeel_mono {d : Nat}
    {k₁ k₂ : Expr md → FueledM md (Expr md)}
    (hk : ∀ e, FRefines (k₁ e) (k₂ e)) :
    ∀ (t : Expr md) (acc xs : List (Expr md)),
      FRefines (betaPeel mode (fueledFns mode env) env d k₁ t acc xs)
        (betaPeel mode (fueledFns mode env) env d k₂ t acc xs)
  | t, acc, [] => by rw [betaPeel_nil, betaPeel_nil]; exact hk _
  | t, acc, a :: rest => by
    cases t
    case lam ty body mb =>
      rw [betaPeel_lam, betaPeel_lam]
      unfold betaPeelLam
      by_cases hg : betaGateFires mode mb.pw = true
      · rw [if_pos hg, if_pos hg]
        exact betaPeel_mono hk body (a :: acc) rest
      · rw [if_neg hg, if_neg hg]
        refine FRefines.bind (FRefines.refl _) fun ta =>
          FRefines.bind (FRefines.refl _) fun ok => ?_
        cases ok with
        | true => simp only [↓reduceIte]; exact betaPeel_mono hk body (a :: acc) rest
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact FRefines.refl _
    all_goals
      rw [betaPeel_ne_lam _ _ _ _ (by intro _ _ _ h; cases h),
          betaPeel_ne_lam _ _ _ _ (by intro _ _ _ h; cases h)]
      exact FRefines.bind (hk _) fun v => whnfApp_mono hk v (a :: rest)
termination_by _ _ xs => (xs.length, 1)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp; done)
    | (apply Prod.Lex.right' <;> simp)

end

private theorem whnfCoreStepM_mono {c : Bool} {d : Nat}
    {k₁ k₂ : Expr md → FueledM md (Expr md)}
    (hk : ∀ e, FRefines (k₁ e) (k₂ e)) (e : Expr md) :
    FRefines (whnfCoreStepM mode (fueledFns mode env) env c d k₁ e)
      (whnfCoreStepM mode (fueledFns mode env) env c d k₂ e) := by
  rw [whnfCoreStepM_unfold, whnfCoreStepM_unfold]
  cases e with
  | app g' a =>
    exact FRefines.bind (FRefines.refl _) fun v => whnfApp_mono hk v _
  | proj sn i pe =>
    refine FRefines.bind (FRefines.refl _) fun c' =>
      FRefines.bind (FRefines.refl _) fun o => ?_
    cases o with
    | none => exact FRefines.refl _
    | some m' => exact hk m'
  | _ => exact FRefines.refl _

private theorem whnfCoreLoopM_mono {c : Bool} {d : Nat} :
    ∀ {n m : Nat}, n ≤ m → ∀ (e : Expr md),
      FRefines (whnfCoreLoopM mode (fueledFns mode env) env c d n e)
        (whnfCoreLoopM mode (fueledFns mode env) env c d m e)
  | 0, _, _, _ => fun _ _ h => by
    simp only [whnfCoreLoopM] at h
    exact nomatch h
  | n + 1, 0, hle, _ => by omega
  | n + 1, m + 1, hle, e => by
    simp only [whnfCoreLoopM]
    exact whnfCoreStepM_mono (whnfCoreLoopM_mono (Nat.le_of_succ_le_succ hle)) e

private theorem mkAppN_cons_is_app (f a : Expr md) (rest : List (Expr md)) :
    ∃ g x, Expr.mkAppN f (a :: rest) = .app g x := by
  induction rest generalizing f a with
  | nil => exact ⟨f, a, rfl⟩
  | cons b bs ih => exact ih (.app f a) b

private theorem whnfCore_lam_one {c : Bool} {d : Nat} {ty body : Expr md} {mb : BinderMeta} :
    whnfCore mode env 1 d (.lam ty body mb) c = .ok (.lam ty body mb) := by
  rw [whnfCore_succ, whnfCoreBody.eq_def]; rfl

private theorem whnfApp_lam_refines_step {c : Bool} {d : Nat}
    {kM : Expr md → FueledM md (Expr md)}
    {ty body : Expr md} {mb : BinderMeta} {a : Expr md} {rest : List (Expr md)} :
    FRefines
      (whnfApp mode (fueledFns mode env) env d kM (.lam ty body mb) (a :: rest))
      (whnfCoreStepM mode (fueledFns mode env) env c d kM
        (Expr.mkAppN (.lam ty body mb) (a :: rest))) := by
  intro v F hF
  obtain ⟨g, x, happ⟩ := mkAppN_cons_is_app (.lam ty body mb) a rest
  refine ⟨max F 1, ?_⟩
  rw [happ, whnfCoreStepM_unfold]
  dsimp only
  simp only [FueledM.atF_bind, Bind.bind, Except.bind]
  have hfn : (Expr.app g x).getAppFn = .lam ty body mb := by
    rw [← happ, getAppFn_mkAppN]; rfl
  have hargs : (Expr.app g x).getAppArgs = a :: rest := by
    rw [← happ, getAppArgs_mkAppN]; rfl
  rw [hfn, hargs]
  have hwc : ((fueledFns mode env).whnfCore c d (.lam ty body mb)).val (max F 1) =
      .ok (.lam ty body mb) :=
    whnfCore_mono (Nat.le_max_right F 1) whnfCore_lam_one
  rw [hwc]
  exact (whnfApp mode (fueledFns mode env) env d kM (.lam ty body mb) (a :: rest)).property
    (Nat.le_max_left F 1) hF

private theorem betaPeel_allLamBetaSkip {d : Nat}
    {kM : Expr md → FueledM md (Expr md)}
    {lps : List LevelParam} {us : List Level} :
    ∀ {k : Nat} {t : Expr md} {acc xs : List (Expr md)},
      xs.length = k →
      allLamBetaSkip .verified lps us k t = true →
      betaPeel .verified (fueledFns .verified env) env d kM
        (t.instantiateLevelParams lps us) acc xs =
      kM (((lamBodyN k t).instantiateLevelParams lps us).instantiateList (xs.reverse ++ acc))
  | 0, t, acc, [], _, _ => by
    rw [betaPeel_nil]
    simp [lamBodyN]
  | 0, _, _, _ :: _, hlen, _ => by simp at hlen
  | _ + 1, _, _, [], hlen, _ => by simp at hlen
  | k + 1, t, acc, a :: rest, hlen, hskip => by
    cases t with
    | lam ty body mb =>
      simp only [allLamBetaSkip, verified_betaSkip_short, Bool.and_eq_true] at hskip
      have hgate : betaGateFires .verified (Level.substPW lps us mb.pw) = true := by
        simp [betaGateFires, CheckMode.betaGate, hskip.1]
      simp only [Expr.instantiateLevelParams, lamBodyN]
      rw [betaPeel_lam]
      unfold betaPeelLam
      rw [if_pos hgate]
      have hrec := betaPeel_allLamBetaSkip (d := d) (kM := kM) (lps := lps) (us := us)
        (k := k) (t := body) (acc := a :: acc) (xs := rest) (by simp at hlen; omega) hskip.2
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hrec
    | _ => simp [allLamBetaSkip] at hskip

private theorem whnfApp_allLamBetaSkip {d : Nat}
    {kM : Expr md → FueledM md (Expr md)}
    {lps : List LevelParam} {us : List Level}
    {k : Nat} {t : Expr md} {a : Expr md} {rest : List (Expr md)}
    (hlen : (a :: rest).length = k + 1)
    (hskip : allLamBetaSkip .verified lps us (k + 1) t = true) :
    whnfApp .verified (fueledFns .verified env) env d kM
      (t.instantiateLevelParams lps us) (a :: rest) =
    kM (((lamBodyN (k + 1) t).instantiateLevelParams lps us).instantiateList (a :: rest).reverse) := by
  cases t with
  | lam ty body mb =>
    simp only [allLamBetaSkip, verified_betaSkip_short, Bool.and_eq_true] at hskip
    have hgate : betaGateFires .verified (Level.substPW lps us mb.pw) = true := by
      simp [betaGateFires, CheckMode.betaGate, hskip.1]
    simp only [Expr.instantiateLevelParams, lamBodyN]
    rw [whnfApp_lam]
    unfold whnfAppLam
    rw [if_pos hgate]
    have hrec := betaPeel_allLamBetaSkip (env := env) (d := d) (kM := kM) (lps := lps) (us := us)
      (k := k) (t := body) (acc := [a]) (xs := rest) (by simp at hlen; omega) hskip.2
    simpa only [List.reverse_cons] using hrec
  | _ => simp [allLamBetaSkip] at hskip

private theorem lamBodyN_hasFvar : ∀ (k : Nat) {e : Expr md},
    e.hasFvar = false → (lamBodyN k e).hasFvar = false
  | 0, _, h => h
  | k + 1, .lam _ body _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact lamBodyN_hasFvar k h.2
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h
  | _ + 1, .const _ _, h | _ + 1, .app _ _, h | _ + 1, .forallE _ _ _, h
  | _ + 1, .letE _ _ _ _, h | _ + 1, .lit _, h | _ + 1, .proj _ _ _, h => h

private theorem wscoped_instantiateList {d : Nat} :
    ∀ (xs : List (Expr md)) (k : Nat) {t : Expr md},
      Expr.WScoped d t → (∀ x ∈ xs, Expr.WScoped d x) →
      Expr.WScoped d (t.instantiateList xs k)
  | [], _, _, ht, _ => by rw [Expr.instantiateList_nil]; exact ht
  | x :: xs, k, t, ht, hxs => by
    rw [Expr.instantiateList_cons]
    exact Expr.WScoped.instantiate1_gen (hxs x (List.mem_cons_self ..)) k
      (wscoped_instantiateList xs (k + 1) ht (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))

/-- The stuck-spine fast path (`whnfStuckI`, with B12 direct ι-β reduction)
simulates `whnfApp` at a stuck head. -/
theorem whnfStuckC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f) (henv : EnvWF env)
    {d : Nat} {kI : Expr md → (CheckCM md) (Expr md)}
    {kM₁ kM₂ : Expr md → FueledM md (Expr md)}
    (hk : ∀ {s : CState md} {i : Expr md} {ex : Expr md}, CSOK mode env s →
      RelC i ex → Expr.WScoped d ex →
      SimC mode env s (RelEC d) (kI i) (kM₁ ex))
    (hkMono : ∀ ex, FRefines (kM₁ ex) (kM₂ ex))
    (hkLam : ∀ ty body mb a rest,
      FRefines (whnfApp mode (fueledFns mode env) env d kM₁ (.lam ty body mb) (a :: rest))
        (kM₂ (Expr.mkAppN (.lam ty body mb) (a :: rest))))
    {e : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hstuck : isStuckHeadC e.getAppFn = true)
    (hw : Expr.WScoped d e) :
    SimC mode env s₀ (RelEC d)
      (whnfStuckI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d kI e.getAppFn e)
      (whnfApp mode (fueledFns mode env) env d kM₂ e.getAppFn e.getAppArgs) := by
  obtain rfl := CheckMode.eq_verified hμ
  have hnl : ∀ t b m, e.getAppFn ≠ .lam t b m := by
    intro t b m h; rw [h] at hstuck; exact nomatch hstuck
  have hna : ∀ g a, e.getAppFn ≠ .app g a := by
    intro g a h; rw [h] at hstuck; exact nomatch hstuck
  have hfn_mk : ∀ xs, (Expr.mkAppN e.getAppFn xs).getAppFn = e.getAppFn := fun xs => by
    rw [getAppFn_mkAppN]
    cases hg : e.getAppFn with
    | app g a => exact absurd hg (hna g a)
    | _ => rfl
  have hargs_mk : ∀ xs, (Expr.mkAppN e.getAppFn xs).getAppArgs = xs := fun xs => by
    rw [getAppArgs_mkAppN]
    have h0 : e.getAppFn.getAppArgs = [] := by
      cases hg : e.getAppFn with
      | app g a => exact absurd hg (hna g a)
      | _ => rfl
    rw [h0, List.nil_append]
  have hstuckAll :
      (∀ j < e.getAppArgs.length,
        iotaRec .verified (fueledFns .verified env) env d
          (Expr.mkAppN e.getAppFn (e.getAppArgs.take (j + 1))) = pure none) →
      SimC .verified env s₀ (RelEC d) (pure e)
        (whnfApp .verified (fueledFns .verified env) env d kM₂ e.getAppFn e.getAppArgs) := by
    intro hnone
    have hwa := whnfApp_stuck_prefix (mode := .verified) (env := env) (d := d) (kM := kM₂) hnl
      [] e.getAppArgs (by simpa using hnone)
    simp only [Expr.mkAppN, List.nil_append] at hwa
    rw [hwa, mkAppN_getAppFn_getAppArgs]
    exact SimC.pure hs ⟨rfl, hw⟩
  unfold whnfStuckI
  generalize hg : e.getAppFn = h
  rw [hg] at hnl hna hfn_mk hargs_mk hstuckAll
  cases h
  case const c us =>
    dsimp only
    rw [mkFEnv_find?]
    cases hfc : env.find? c with
    | none =>
      dsimp only
      exact hstuckAll fun j _ => iotaRec_fueled_none (by
        rw [hfn_mk]; dsimp only; rw [hfc]; trivial)
    | some ci =>
      cases ci
      case recInfo cv mI rP rules =>
        dsimp only
        rw [Expr.appSpineLen_zero]
        by_cases hcond : us.length = cv.levelParams.length ∧ mI + 1 ≤ e.getAppArgs.length
        · rw [if_pos hcond]
          have hmI : mI < (Expr.getAppArgsArr e).size := by
            rw [Expr.getAppArgsArr_size]; omega
          rw [dif_pos hmI]
          have hsplit : e.getAppArgs =
              e.getAppArgs.take mI ++ e.getAppArgs[mI]'(by omega) :: e.getAppArgs.drop (mI + 1) := by
            have h1 := List.take_append_drop mI e.getAppArgs
            rw [List.drop_eq_getElem_cons (show mI < e.getAppArgs.length by omega)] at h1
            exact h1.symm
          have hpre_take : e.getAppArgs.take mI ++ [e.getAppArgs[mI]'(by omega)] =
              e.getAppArgs.take (mI + 1) :=
            (List.take_succ_eq_append_getElem (by omega)).symm
          have hwa := whnfApp_stuck_split (mode := .verified) (env := env) (d := d) (kM := kM₂) hnl
            [] (e.getAppArgs.take mI) (e.getAppArgs[mI]'(by omega)) (e.getAppArgs.drop (mI + 1))
            (fun j hj => iotaRec_fueled_none (by
              rw [hfn_mk]; dsimp only; rw [hfc]; dsimp only
              rw [hargs_mk, List.nil_append, List.length_take]
              have hlen : (e.getAppArgs.take mI).length = mI := by
                rw [List.length_take]; omega
              omega))
          simp only [Expr.mkAppN, List.nil_append, hpre_take] at hwa
          rw [hsplit, hwa]
          let ex := Expr.mkAppN (.const c us) (e.getAppArgs.take (mI + 1))
          have hexFn : ex.getAppFn = .const c us := hfn_mk _
          have hexArgs : ex.getAppArgs = (Expr.getAppArgsArr e).toList.take (mI + 1) := by
            rw [hargs_mk, Expr.getAppArgsArr_toList]
          have hexW : Expr.WScoped d ex :=
            Expr.WScoped.mkAppN (by rw [← hg]; exact hw.getAppFn)
              (fun x hx => hw.getAppArgs x (List.mem_of_mem_take hx))
          unfold iotaRecStepArrI
          simp only [bind_assoc]
          refine SimC.bind
            (iotaCheckArrC_sim rfl ih henv rfl hmI hs hexFn hexArgs hfc hcond.1 hexW)
            (fun s₂ o ox hs₂ hPo => ?_)
          cases o with
          | none =>
            cases ox with
            | some _ => exact absurd hPo (by simp [RelIotaCheck])
            | none =>
              simp only [pure_bind]
              have htail := whnfApp_stuck_prefix (mode := .verified) (env := env) (d := d) (kM := kM₂) hnl
                (e.getAppArgs.take (mI + 1)) (e.getAppArgs.drop (mI + 1))
                (fun j hj => iotaRec_fueled_none (by
                  rw [hfn_mk]; dsimp only; rw [hfc]; dsimp only
                  rw [hargs_mk, List.length_append, List.length_take, List.length_take]
                  have hlt : 0 < (e.getAppArgs.drop (mI + 1)).length := by omega
                  omega))
              rw [htail, List.take_append_drop, ← hg, mkAppN_getAppFn_getAppArgs]
              exact SimC.pure hs₂ ⟨rfl, hw⟩
          | some pr =>
            obtain ⟨rl, margs⟩ := pr
            cases ox with
            | none => exact absurd hPo (by simp [RelIotaCheck])
            | some e''x =>
              obtain ⟨hrule, hrlMem, hmlen, hwmargs, he''x⟩ := hPo
              dsimp only
              have hpost : ∀ {s : CState md} {comp : (CheckCM md) (Expr md)},
                  SimC .verified env s (RelEC d) comp (kM₂ e''x) →
                  SimC .verified env s (RelEC d)
                    (if (mI + 1 == (Expr.getAppArgsArr e).size) = true then comp
                     else comp >>= fun v' =>
                       whnfAppI .verified (coreKnotI .verified (mkFEnv env) f) (mkFEnv env) d kI v'
                         (Expr.getAppArgsArr e) (mI + 1))
                    (kM₂ e''x >>= fun v' =>
                      whnfApp .verified (fueledFns .verified env) env d kM₂ v'
                        (e.getAppArgs.drop (mI + 1))) := by
                intro s comp hcomp
                by_cases hlast : (mI + 1 == (Expr.getAppArgsArr e).size) = true
                · rw [if_pos hlast]
                  have hdrop0 : e.getAppArgs.drop (mI + 1) = [] := by
                    have hsize : mI + 1 = e.getAppArgs.length := by
                      have hsz := Expr.getAppArgsArr_size e
                      simp only [beq_iff_eq] at hlast; omega
                    rw [hsize, List.drop_length]
                  rw [hdrop0]
                  have hwh : (fun v' => whnfApp .verified (fueledFns .verified env) env d kM₂ v' []) = pure :=
                    funext fun v' => whnfApp_nil ..
                  rw [hwh, fueledM_bind_pure]
                  exact hcomp
                · rw [if_neg hlast]
                  refine SimC.bind hcomp fun s₃ v' v'x hs₃ hP => ?_
                  obtain ⟨hv'd, hwv'⟩ := hP
                  have hdropEq : ((Expr.getAppArgsArr e).extract (mI + 1) (Expr.getAppArgsArr e).size).toList =
                      e.getAppArgs.drop (mI + 1) := by
                    rw [extract_to_size_eq_drop, Expr.getAppArgsArr_toList]
                  rw [← hdropEq]
                  exact whnfAppC_sim rfl ih henv
                    (fun h1 h2 h3 => SimC.wr (hk h1 h2 h3) (hkMono _))
                    (mI + 1) hs₃ hv'd hwv'
                    (fun x hx => hw.getAppArgs x (by rw [hdropEq] at hx; exact List.mem_of_mem_drop hx))
              have hrlWF : rl.rhs.hasFvar = false ∧ rl.rhs.looseBVarsBounded 0 = true := by
                obtain ⟨-, -, -, -, -, hrules, -⟩ := henv _ (find?_mem hfc)
                obtain ⟨hrf, -, -, hrb, -⟩ := hrules cv mI rP rules rfl rl hrlMem
                exact ⟨hrf, hrb⟩
              have htake_rP' : ((Expr.getAppArgsArr e).toList.take (min rP (mI + 1))) =
                  ex.getAppArgs.take rP := by
                rw [hexArgs, List.take_take]
              have hwvals : ∀ x ∈ ex.getAppArgs.take rP ++ margs.toList.drop rl.ctorParams,
                  Expr.WScoped d x := by
                intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · exact hexW.getAppArgs x (List.mem_of_mem_take hx)
                · exact hwmargs x (List.mem_of_mem_drop hx)
              have hwe''x : Expr.WScoped d e''x := by
                rw [he''x]
                exact Expr.WScoped.mkAppN
                  (wscoped_instLevels_of_not_hasFvar hrlWF.1 _ _) hwvals
              by_cases hfast : (decide (rP ≤ mI + 1) &&
                  allLamBetaSkip .verified cv.levelParams us (rP + rl.nfields) rl.rhs) = true
              · rw [if_pos hfast]
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
                obtain ⟨hrPle, hskip⟩ := hfast
                have htake_rP : (Expr.getAppArgsArr e).toList.take rP = ex.getAppArgs.take rP := by
                  rw [← htake_rP', Nat.min_eq_left hrPle]
                have hlenVals : (ex.getAppArgs.take rP ++ margs.toList.drop rl.ctorParams).length =
                    rP + rl.nfields := by
                  rw [List.length_append, ← htake_rP, List.length_take, List.length_drop]
                  have hAsz : (Expr.getAppArgsArr e).toList.length = (Expr.getAppArgsArr e).size := rfl
                  have hMsz : margs.toList.length = margs.size := rfl
                  omega
                have hwred : Expr.WScoped d
                    (((lamBodyN (rP + rl.nfields) rl.rhs).instantiateLevelParams cv.levelParams us).instantiateList
                      (ex.getAppArgs.take rP ++ margs.toList.drop rl.ctorParams).reverse) :=
                  wscoped_instantiateList _ 0
                    (wscoped_instLevels_of_not_hasFvar (lamBodyN_hasFvar _ hrlWF.1) _ _)
                    (fun x hx => hwvals x (List.mem_reverse.mp hx))
                have href : FRefines
                    (kM₁ (((lamBodyN (rP + rl.nfields) rl.rhs).instantiateLevelParams cv.levelParams us).instantiateList
                      (ex.getAppArgs.take rP ++ margs.toList.drop rl.ctorParams).reverse))
                    (kM₂ e''x) := by
                  cases hv : ex.getAppArgs.take rP ++ margs.toList.drop rl.ctorParams with
                  | nil =>
                    have h0 : rP + rl.nfields = 0 := by rw [hv] at hlenVals; simpa using hlenVals.symm
                    have he''0 : e''x = rl.rhs.instantiateLevelParams cv.levelParams us := by
                      rw [he''x]
                      exact congrArg (Expr.mkAppN (rl.rhs.instantiateLevelParams cv.levelParams us)) hv
                    simp only [h0, lamBodyN, List.reverse_nil, Expr.instantiateList_nil, he''0]
                    exact hkMono _
                  | cons a rest =>
                    have hpos : ∃ k, rP + rl.nfields = k + 1 := by
                      rw [hv] at hlenVals; exact ⟨rest.length, by simpa using hlenVals.symm⟩
                    obtain ⟨k, hkEq⟩ := hpos
                    rw [hkEq] at hskip ⊢
                    cases hrhs : rl.rhs with
                    | lam ty body mb =>
                      have hwaSkip := whnfApp_allLamBetaSkip (env := env) (d := d) (kM := kM₁)
                        (lps := cv.levelParams) (us := us) (k := k) (t := rl.rhs)
                        (a := a) (rest := rest)
                        (by rw [← hv, hlenVals, hkEq]) hskip
                      have he''1 : e''x = Expr.mkAppN
                          ((Expr.lam ty body mb).instantiateLevelParams cv.levelParams us) (a :: rest) := by
                        rw [he''x, hrhs]
                        exact congrArg (Expr.mkAppN _) hv
                      rw [hrhs] at hwaSkip
                      rw [← hwaSkip, he''1]
                      simp only [Expr.instantiateLevelParams]
                      exact hkLam _ _ _ a rest
                    | _ => rw [hrhs] at hskip; simp [allLamBetaSkip] at hskip
                have hpnEq : dropArgsC ((Expr.getAppArgsArr e).size - rP) e =
                    Expr.mkAppN (.const c us) ((Expr.getAppArgsArr e).toList.take rP) := by
                  have heMk : Expr.mkAppN (.const c us) (Expr.getAppArgsArr e).toList = e := by
                    rw [Expr.getAppArgsArr_toList, ← hg, mkAppN_getAppFn_getAppArgs]
                  simpa only [heMk] using dropArgsC_mkAppN (.const c us) (Expr.getAppArgsArr e) rP
                by_cases hcl : (dropArgsC ((Expr.getAppArgsArr e).size - rP) e).looseBVarsBounded 0 = true
                · rw [if_pos hcl]
                  simp only [bind_assoc]
                  refine SimC.bind_left (ruleBodyAtWithM_eff hs₂ hfc hrule)
                    fun s₃ body hs₃ hQbody => ?_
                  obtain rfl : body = foldedRuleBody c cv.levelParams us rP rl := hQbody
                  simp only [pure_bind]
                  have hredEq : Expr.instantiateRev (foldedRuleBody c cv.levelParams us rP rl)
                      (iotaValsAt (dropArgsC ((Expr.getAppArgsArr e).size - rP) e)
                        (Expr.getAppArgsArr e) rP margs rl.ctorParams) =
                      ((lamBodyN (rP + rl.nfields) rl.rhs).instantiateLevelParams cv.levelParams us).instantiateList
                        (ex.getAppArgs.take rP ++ margs.toList.drop rl.ctorParams).reverse := by
                    rw [hpnEq, ← htake_rP]
                    exact iotaReduct_folded_eq hrlWF.2 (by omega) hmlen (by rwa [← hpnEq])
                  rw [hredEq]
                  exact hpost (SimC.wr (hk hs₃ rfl hwred) href)
                · rw [if_neg hcl]
                  simp only [pure_bind]
                  have hbodyEq :
                      (if (isIdLevelSubstS cv.levelParams us ||
                          !(lamBodyN (rP + rl.nfields) rl.rhs).hasLP) = true
                       then lamBodyN (rP + rl.nfields) rl.rhs
                       else Expr.instLevelParams cv.levelParams us (lamBodyN (rP + rl.nfields) rl.rhs)) =
                      (lamBodyN (rP + rl.nfields) rl.rhs).instantiateLevelParams cv.levelParams us := by
                    by_cases hsk : (isIdLevelSubstS cv.levelParams us ||
                        !(lamBodyN (rP + rl.nfields) rl.rhs).hasLP) = true
                    · rw [if_pos hsk]
                      exact (instantiateLevelParams_of_skip hsk).symm
                    · rw [if_neg hsk, instLevelParams_spec]
                  have hredEq : Expr.instantiateRev
                      (if (isIdLevelSubstS cv.levelParams us ||
                          !(lamBodyN (rP + rl.nfields) rl.rhs).hasLP) = true
                       then lamBodyN (rP + rl.nfields) rl.rhs
                       else Expr.instLevelParams cv.levelParams us (lamBodyN (rP + rl.nfields) rl.rhs))
                      (iotaVals (Expr.getAppArgsArr e) rP margs rl.ctorParams) =
                      ((lamBodyN (rP + rl.nfields) rl.rhs).instantiateLevelParams cv.levelParams us).instantiateList
                        (ex.getAppArgs.take rP ++ margs.toList.drop rl.ctorParams).reverse := by
                    rw [hbodyEq, Expr.instantiateRev_spec, iotaVals_toList, htake_rP]
                  rw [hredEq]
                  exact hpost (SimC.wr (hk hs₂ rfl hwred) href)
              · rw [if_neg hfast]
                simp only [bind_assoc]
                refine SimC.bind_left (ruleRhsAtWithM_eff hs₂ hfc hrule)
                  fun s₃ rhs hs₃ hQrhs => ?_
                obtain rfl : rhs = rl.rhs.instantiateLevelParams cv.levelParams us := hQrhs
                cases hrhs : rl.rhs.instantiateLevelParams cv.levelParams us with
                | lam ty body mb =>
                  dsimp only
                  have hvalsToList : (iotaVals (Expr.getAppArgsArr e) (min rP (mI + 1)) margs rl.ctorParams).toList =
                      ex.getAppArgs.take rP ++ margs.toList.drop rl.ctorParams := by
                    rw [iotaVals_toList, htake_rP']
                  by_cases hvpos : (iotaVals (Expr.getAppArgsArr e) (min rP (mI + 1)) margs rl.ctorParams).size > 0
                  · rw [if_pos hvpos]
                    simp only [pure_bind]
                    have hcons : ∃ a rest,
                        (iotaVals (Expr.getAppArgsArr e) (min rP (mI + 1)) margs rl.ctorParams).toList = a :: rest := by
                      cases htl : (iotaVals (Expr.getAppArgsArr e) (min rP (mI + 1)) margs rl.ctorParams).toList with
                      | nil =>
                        have hsz0 : (iotaVals (Expr.getAppArgsArr e) (min rP (mI + 1)) margs rl.ctorParams).size = 0 := by
                          rw [← Array.length_toList, htl]; rfl
                        omega
                      | cons a rest => exact ⟨a, rest, rfl⟩
                    obtain ⟨a, rest, hcons⟩ := hcons
                    have hwapp : SimC .verified env s₃ (RelEC d)
                        (whnfAppI .verified (coreKnotI .verified (mkFEnv env) f) (mkFEnv env) d kI
                          (.lam ty body mb)
                          (iotaVals (Expr.getAppArgsArr e) (min rP (mI + 1)) margs rl.ctorParams) 0)
                        (whnfApp .verified (fueledFns .verified env) env d kM₁
                          (.lam ty body mb) (a :: rest)) := by
                      have hslice : ((iotaVals (Expr.getAppArgsArr e) (min rP (mI + 1)) margs rl.ctorParams).extract 0
                          (iotaVals (Expr.getAppArgsArr e) (min rP (mI + 1)) margs rl.ctorParams).size).toList =
                          a :: rest := by
                        rw [extract_to_size_eq_drop, List.drop_zero, hcons]
                      rw [← hslice]
                      exact whnfAppC_sim rfl ih henv hk 0 hs₃ rfl
                        (by rw [← hrhs]; exact wscoped_instLevels_of_not_hasFvar hrlWF.1 _ _)
                        (fun x hx => hwvals x (by rw [← hvalsToList, hcons, ← hslice]; exact hx))
                    have he''x' : e''x = Expr.mkAppN (.lam ty body mb) (a :: rest) := by
                      rw [he''x, hrhs, ← hvalsToList, hcons]
                    exact hpost (SimC.wr hwapp (by rw [he''x']; exact hkLam ty body mb a rest))
                  · rw [if_neg hvpos]
                    simp only [pure_bind]
                    have hnil : ex.getAppArgs.take rP ++ margs.toList.drop rl.ctorParams = [] := by
                      rw [← hvalsToList]
                      have hsz0 : (iotaVals (Expr.getAppArgsArr e) (min rP (mI + 1)) margs rl.ctorParams).size = 0 := by omega
                      cases htl : (iotaVals (Expr.getAppArgsArr e) (min rP (mI + 1)) margs rl.ctorParams).toList with
                      | nil => rfl
                      | cons _ _ =>
                        have : (iotaVals (Expr.getAppArgsArr e) (min rP (mI + 1)) margs rl.ctorParams).size > 0 := by
                          rw [← Array.length_toList, htl]; simp
                        omega
                    have he''x' : Expr.lam ty body mb = e''x := by
                      rw [he''x, hrhs, hnil, Expr.mkAppN]
                    exact hpost (SimC.wr (hk hs₃ he''x' hwe''x) (hkMono e''x))
                | _ =>
                  dsimp only
                  simp only [pure_bind]
                  have hredEq : Expr.mkAppRange
                      (Expr.mkAppRange (rl.rhs.instantiateLevelParams cv.levelParams us)
                        (Expr.getAppArgsArr e) 0 (min rP (mI + 1)))
                      margs rl.ctorParams margs.size = e''x := by
                    rw [he''x, Expr.mkAppRange_eq, Expr.mkAppRange_eq, mkAppN_append_eq,
                      extract_to_size_eq_drop, Array.toList_extract, List.extract_eq_drop_take,
                      List.drop_zero, Nat.sub_zero, htake_rP']
                  rw [← hrhs]
                  exact hpost (SimC.wr (hk hs₃ hredEq hwe''x) (hkMono e''x))
        · rw [if_neg hcond]
          exact hstuckAll fun j hj => iotaRec_fueled_none (by
            rw [hfn_mk]; dsimp only; rw [hfc]; dsimp only
            rw [hargs_mk, List.length_take]
            omega)
      all_goals
        dsimp only
        exact hstuckAll fun j _ => iotaRec_fueled_none (by
          rw [hfn_mk]; dsimp only; rw [hfc]; trivial)
  all_goals
    dsimp only
    exact hstuckAll fun j _ => iotaRec_fueled_none (by
      rw [hfn_mk]; trivial)

private theorem whnfCore_atom_one {c : Bool} {d : Nat} {h : Expr md}
    (hstuck : isStuckHeadC h = true) :
    whnfCore mode env 1 d h c = .ok h := by
  rw [whnfCore_succ, whnfCoreBody.eq_def]
  cases h <;> first | rfl | (simp [isStuckHeadC] at hstuck)

theorem whnfCoreStepC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f) (henv : EnvWF env)
    {c : Bool} {d : Nat} {kI : Expr md → (CheckCM md) (Expr md)}
    {kM₁ kM₂ : Expr md → FueledM md (Expr md)}
    (hk : ∀ {s : CState md} {i : Expr md} {ex : Expr md}, CSOK mode env s →
      RelC i ex → Expr.WScoped d ex →
      SimC mode env s (RelEC d) (kI i) (kM₁ ex))
    (hkMono : ∀ ex, FRefines (kM₁ ex) (kM₂ ex))
    (hkLam : ∀ ty body mb a rest,
      FRefines (whnfApp mode (fueledFns mode env) env d kM₁ (.lam ty body mb) (a :: rest))
        (kM₂ (Expr.mkAppN (.lam ty body mb) (a :: rest))))
    {i : Expr md} {ex : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hden : RelC i ex) (hw : Expr.WScoped d ex) :
    SimC mode env s₀ (RelEC d)
      (whnfCoreStepI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) c d kI i)
      (whnfCoreStepM mode (fueledFns mode env) env c d kM₂ ex) := by
  have hk₂ : ∀ {s : CState md} {i : Expr md} {ex : Expr md}, CSOK mode env s →
      RelC i ex → Expr.WScoped d ex →
      SimC mode env s (RelEC d) (kI i) (kM₂ ex) :=
    fun hs hden hw => SimC.wr (hk hs hden hw) (hkMono _)
  unfold whnfCoreStepI
  rw [whnfCoreStepM_unfold]
  obtain rfl := hden
  have hden : RelC i i := rfl
  cases i with
  | sort u => exact SimC.pure hs ⟨hden, hw⟩
  | fvar idx t => exact SimC.pure hs ⟨hden, hw⟩
  | forallE t b m => exact SimC.pure hs ⟨hden, hw⟩
  | lam t b m => exact SimC.pure hs ⟨hden, hw⟩
  | const nm us => exact SimC.pure hs ⟨hden, hw⟩
  | lit l => exact SimC.pure hs ⟨hden, hw⟩
  | bvar k => exact SimC.throw
  | letE t v b _ =>
    exact SimC.throw
  | app g' a =>
    dsimp only
    by_cases hst : isStuckHeadC (Expr.getAppFn (Expr.app g' a)) = true
    · rw [if_pos hst]
      have hsim := whnfStuckC_sim hμ ih henv hk hkMono hkLam hs hst hw
      intro v' s' hr
      obtain ⟨hs', v, hP, F, hF⟩ := hsim v' s' hr
      refine ⟨hs', v, hP, max F 1, ?_⟩
      simp only [FueledM.atF_bind, Bind.bind, Except.bind]
      have hwc : ((fueledFns mode env).whnfCore c d (Expr.app g' a).getAppFn).val (max F 1) =
          .ok (Expr.app g' a).getAppFn :=
        whnfCore_mono (Nat.le_max_right F 1) (whnfCore_atom_one hst)
      rw [hwc]
      exact (whnfApp mode (fueledFns mode env) env d kM₂ (Expr.app g' a).getAppFn
        (Expr.app g' a).getAppArgs).property (Nat.le_max_left F 1) hF
    · rw [if_neg hst]
      refine SimC.bind (ih.whnfCore hs rfl hw.getAppFn)
        (fun s₁ v vh hs₁ hP => ?_)
      have hslice : ((Expr.getAppArgsArr (Expr.app g' a)).extract 0
          (Expr.getAppArgsArr (Expr.app g' a)).size).toList = (Expr.app g' a).getAppArgs := by
        rw [extract_to_size_eq_drop, List.drop_zero, Expr.getAppArgsArr_toList]
      rw [← hslice]
      exact whnfAppC_sim hμ ih henv hk₂ 0 hs₁ hP.1 hP.2 (by rw [hslice]; exact hw.getAppArgs)
  | proj sn ip pe =>
    dsimp only
    have hwpe : Expr.WScoped d pe := by
      have hw' : Expr.WScoped d (Expr.proj sn ip pe) := hw
      simpa only [Expr.WScoped] using hw'
    have hwproj : Expr.WScoped d (Expr.proj sn ip pe) := hw
    cases c with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine SimC.bind (ih.whnf hs rfl hwpe)
        (fun s₀' e₀ e₀x hs₀' hP₀ => ?_)
      obtain ⟨he₀d, hwe₀⟩ := hP₀
      refine SimC.bind (reduceProjCoreC_sim ih henv hs₀' he₀d hwe₀)
        (fun s₁ o ox hs₁ hPo => ?_)
      cases o with
      | some m =>
        cases ox with
        | none => exact absurd hPo (by simp [RelOC])
        | some mx =>
          obtain ⟨hmd, hwm⟩ := hPo
          exact hk₂ hs₁ hmd hwm
      | none =>
        cases ox with
        | some mx => exact absurd hPo (by simp [RelOC])
        | none => exact SimC.pure hs₁ ⟨rfl, hwproj⟩
    | true =>
      simp only [↓reduceIte]
      refine SimC.bind (ih.whnfCore hs rfl hwpe)
        (fun s₀' e₀ e₀x hs₀' hP₀ => ?_)
      obtain ⟨he₀d, hwe₀⟩ := hP₀
      refine SimC.bind (reduceProjCoreC_sim ih henv hs₀' he₀d hwe₀)
        (fun s₁ o ox hs₁ hPo => ?_)
      cases o with
      | some m =>
        cases ox with
        | none => exact absurd hPo (by simp [RelOC])
        | some mx =>
          obtain ⟨hmd, hwm⟩ := hPo
          exact hk₂ hs₁ hmd hwm
      | none =>
        cases ox with
        | some mx => exact absurd hPo (by simp [RelOC])
        | none => exact SimC.pure hs₁ ⟨rfl, hwproj⟩

/-- The head-normalization *loop* simulates its mirror at double step budget
(accommodating fused B12 ι-β reductions in one cached iteration). -/
theorem whnfCoreLoopC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f) (henv : EnvWF env)
    {c : Bool} {d : Nat} :
    ∀ (n : Nat) {i : Expr md} {ex : Expr md} {s₀ : CState md}, CSOK mode env s₀ →
      RelC i ex → Expr.WScoped d ex →
      SimC mode env s₀ (RelEC d)
        (whnfCoreLoopI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) c d n i)
        (whnfCoreLoopM mode (fueledFns mode env) env c d (2 * n) ex)
  | 0, _, _, _, _, _, _ => SimC.throw
  | n + 1, _, _, _, hs, hden, hw => by
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2]
    simp only [whnfCoreLoopI, whnfCoreLoopM]
    exact whnfCoreStepC_sim hμ ih henv
      (kM₁ := whnfCoreLoopM mode (fueledFns mode env) env c d (2 * n))
      (kM₂ := whnfCoreLoopM mode (fueledFns mode env) env c d (2 * n + 1))
      (fun h1 h2 h3 => whnfCoreLoopC_sim hμ ih henv n h1 h2 h3)
      (fun ex => whnfCoreLoopM_mono (by omega) ex)
      (fun _ _ _ _ _ => whnfApp_lam_refines_step)
      hs hden hw

/-- The cached head-normalization body simulates the chained
specification body: the loop run is reproduced by `whnfCoreBody` at
some knot fuel (`whnfCoreLoop_sound_body`). -/
theorem whnfCoreBodyC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f) (henv : EnvWF env)
    {c : Bool} {d : Nat} {i : Expr md} {ex : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hden : RelC i ex) (hw : Expr.WScoped d ex) :
    SimC mode env s₀ (RelEC d)
      (whnfCoreBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) c d i)
      (whnfCoreBody mode (fueledFns mode env) env c d ex) := by
  unfold whnfCoreBodyI
  exact SimC.wr (whnfCoreLoopC_sim hμ ih henv whnfCoreLoopFuel hs hden hw)
    (fun v F hF => whnfCoreLoop_sound_body (c := c) d ex v (2 * whnfCoreLoopFuel) F hF)

/-! ## The named concrete core's simulation

The walks above are generic in `mode` (under `hμ : mode.verifiedChecks = true`),
so one proof serves every instantiation; the capstone is the
instance at `.verified`, where `hμ` is `rfl`.  The per-core lemma is
therefore `exact` with no conversion step and no restated lemma: the
tower instantiates, and per concrete core the `whnfCore` family
costs one proof line (a term application) and zero new proof steps.

`whnfCoreBodyRC_sim` was this letter's R twin.  It retired with its
subject when the R core went (2026-09-05): `whnfCoreBodyRC` and `cfgR`
are gone, so the statement has nothing left to be about.  The
measurement it recorded is not lost — it is the same one this letter
records, at the core that ships. -/

/-- The P core's head normalization simulates the specification. -/
theorem whnfCoreBodyPC_sim (ih : SSimC .verified env f) (henv : EnvWF env)
    {c : Bool} {d : Nat} {i : Expr md} {ex : Expr md} {s₀ : CState md}
    (hs : CSOK .verified env s₀)
    (hden : RelC i ex) (hw : Expr.WScoped d ex) :
    SimC .verified env s₀ (RelEC d)
      (whnfCoreBodyPC (coreKnotI .verified (mkFEnv env) f) (mkFEnv env) c d i)
      (whnfCoreBody .verified (fueledFns .verified env) env c d ex) :=
  whnfCoreBodyC_sim rfl ih henv hs hden hw

end Walks

section Walks2

variable {env : Env md} {f : Nat}

private theorem whnfStep_unfold (env : Env md) (d : Nat)
    (kM : Expr md → FueledM md (Expr md)) (e : Expr md) :
    whnfStep (fueledFns mode env) env d kM e =
    ((fueledFns mode env).whnfCore false d e >>= fun e₁ =>
      reduceNat (fueledFns mode env) env d e₁ >>= fun o =>
      match o with
      | some e₂ => kM e₂
      | none =>
        match unfoldDefinition env e₁ with
        | some e₂ => kM e₂
        | none => pure e₁) := rfl

/-- One iteration of the reduction loop simulates its specification
(task #106 + task #556 P-W `litDone` fast exit). -/
theorem whnfStepC_sim (ih : SSimC mode env f) (henv : EnvWF env)
    {d : Nat} {litDone : Bool}
    {kI : Expr md → (CheckCM md) (Expr md)} {kM : Expr md → FueledM md (Expr md)}
    (hk : ∀ {s : CState md} {j : Expr md} {ey : Expr md}, CSOK mode env s →
      RelC j ey → Expr.WScoped d ey →
      SimC mode env s (RelEC d) (kI j) (kM ey))
    (hklit : litDone = true → ∀ (l : Literal) {s : CState md}, CSOK mode env s →
      SimC mode env s (RelEC d) (pure (.lit l)) (kM (.lit l)))
    {i : Expr md} {ex : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hden : RelC i ex) (hw : Expr.WScoped d ex) :
    SimC mode env s₀ (RelEC d)
      (whnfStepI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d litDone kI i)
      (whnfStep (fueledFns mode env) env d kM ex) := by
  unfold whnfStepI
  rw [whnfStep_unfold]
  refine SimC.bind (ih.whnfCore hs hden hw)
    (fun s₁ e₁ e₁x hs₁ hP => ?_)
  obtain ⟨he₁d, hwe₁⟩ := hP
  refine SimC.bind (reduceNatC_sim ih hs₁ he₁d hwe₁)
    (fun s₂ o ox hs₂ hPo => ?_)
  cases o with
  | some e₂ =>
    cases ox with
    | none => exact absurd hPo (by simp [RelOC])
    | some e₂x =>
      obtain ⟨rfl, hwe₂⟩ := hPo
      dsimp only
      by_cases hld : (litDone && e₂.isLit) = true
      · rw [if_pos hld]
        obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hld
        cases e₂ with
        | lit l => exact hklit h1 l hs₂
        | _ => simp [Expr.isLit] at h2
      · rw [if_neg hld]
        exact hk hs₂ rfl hwe₂
  | none =>
    cases ox with
    | some e₂x => exact absurd hPo (by simp [RelOC])
    | none =>
      refine SimC.bind_left (unfoldDefinitionC_eff hs₂ he₁d)
        (fun s₃ o₂ hs₃ hQ => ?_)
      cases hu : unfoldDefinition env e₁x with
      | some e₂x =>
        rw [hu] at hQ
        cases o₂ with
        | none => exact absurd hQ (by simp [OptEr])
        | some e₂ =>
          exact hk hs₃ hQ (unfoldDefinition_WScoped henv hu hwe₁)
      | none =>
        rw [hu] at hQ
        cases o₂ with
        | some e₂ => exact absurd hQ (by simp [OptEr])
        | none => exact SimC.pure hs₃ ⟨he₁d, hwe₁⟩

/-- The reduction loop simulates its specification, by induction on the
shared step budget (task #106 + task #556 P-W). -/
theorem whnfLoopC_sim (ih : SSimC mode env f) (henv : EnvWF env) {d : Nat} :
    ∀ (n : Nat) {i : Expr md} {ex : Expr md} {s₀ : CState md}, CSOK mode env s₀ →
      RelC i ex → Expr.WScoped d ex →
      SimC mode env s₀ (RelEC d)
        (whnfLoopI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d n i)
        (whnfLoop (fueledFns mode env) env d n ex)
  | 0, _, _, _, _, _, _ => SimC.throw
  | n + 1, _, _, _, hs, hden, hw => by
    simp only [whnfLoopI, whnfLoop]
    refine whnfStepC_sim ih henv
      (fun h1 h2 h3 => whnfLoopC_sim ih henv n h1 h2 h3) ?_ hs hden hw
    intro hne l s hss v' s' hr
    cases n with
    | zero => simp at hne
    | succ m =>
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨hss, .lit l, ⟨rfl, by simp [Expr.WScoped]⟩, 1, ?_⟩
      show (whnfStep (fueledFns mode env) env d (whnfLoop (fueledFns mode env) env d m) (.lit l)).val 1 = .ok (.lit l)
      simp only [whnfStep, FueledM.atF_bind, Bind.bind, Except.bind]
      have hwc : whnfCore mode env 1 d (.lit l) false = .ok (.lit l) := by
        rw [whnfCore_succ, whnfCoreBody.eq_def]; rfl
      change (match whnfCore mode env 1 d (.lit l) false with | Except.error e => Except.error e | Except.ok e₁ => _) = _
      rw [hwc]
      simp [reduceNat, unfoldDefinition, Expr.getAppFn, pure, Except.pure]

theorem whnfBodyC_sim (ih : SSimC mode env f) (henv : EnvWF env)
    {d : Nat} {i : Expr md} {ex : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hden : RelC i ex) (hw : Expr.WScoped d ex) :
    SimC mode env s₀ (RelEC d)
      (whnfBodyI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i)
      (whnfBody (fueledFns mode env) env d ex) :=
  whnfLoopC_sim ih henv whnfLoopFuel hs hden hw

end Walks2

section Walks3

variable {env : Env md} {f : Nat}

/-- The application-inference spine loop on array slices simulates its pure
mirror. -/
theorem inferSpineC_sim (ih : SSimC mode env f) (henv : EnvWF env) {d : Nat}
    {args : Array (Expr md)} (s i : Nat) (hsi : s ≤ i) (_hle : i ≤ args.size)
    {ty tx : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (ht : RelC ty tx)
    (hwty : Expr.WScoped d (tx.instantiateList (args.extract s i).toList.reverse))
    (hwargs : ∀ x ∈ (args.extract i args.size).toList, Expr.WScoped d x) :
    SimC mode env s₀ (RelEC d)
      (inferSpineI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d ty args s i)
      (inferSpine (fueledFns mode env) d tx
        (args.extract s i).toList.reverse (args.extract i args.size).toList) := by
  rw [inferSpineI]
  by_cases hi : i < args.size
  · rw [dif_pos hi, extract_to_size_cons args hi]
    dsimp only
    obtain rfl := ht
    have hwxa : Expr.WScoped d args[i] :=
      hwargs args[i] (by rw [extract_to_size_cons args hi]; exact List.mem_cons_self ..)
    have hwrest : ∀ x ∈ (args.extract (i + 1) args.size).toList, Expr.WScoped d x :=
      fun x hx => hwargs x (by rw [extract_to_size_cons args hi]; exact List.mem_cons_of_mem _ hx)
    cases ty
    case forallE dom body mb =>
      dsimp only
      rw [inferSpine_pi]
      unfold inferSpinePi
      have hcomp : Expr.WScoped d (dom.instantiateList (args.extract s i).toList.reverse)
          ∧ Expr.WScoped d (body.instantiateList (args.extract s i).toList.reverse 1) := by
        have hw' := hwty
        rw [instList_forallE] at hw'
        simpa only [Expr.WScoped] using hw'
      have hwsub : Expr.WScoped d (body.instantiateList (args.extract s (i + 1)).toList.reverse) := by
        rw [extract_rev_succ args hsi hi, Expr.instantiateList_cons]
        exact Expr.WScoped.instantiate1_gen hwxa 0 hcomp.2
      have hdomEq : Expr.instantiateRevRange dom args s i =
          dom.instantiateList (args.extract s i).toList.reverse :=
        Expr.instantiateRevRange_spec
      refine SimC.bind (ih.infer hs rfl hwxa)
        (fun s₂ ta tax hs₂ hP => ?_)
      obtain ⟨htad, hwta⟩ := hP
      refine SimC.bind (ih.defeq hs₂ htad hdomEq hwta hcomp.1)
        (fun s₃ b b' hs₃ hPb => ?_)
      obtain rfl : b = b' := hPb
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact SimC.throw_bind
      | true =>
        simp only [↓reduceIte]
        rw [← extract_rev_succ args hsi hi]
        exact inferSpineC_sim ih henv s (i + 1) (by omega) hi hs₃ rfl hwsub hwrest
    all_goals
      dsimp only
      rw [inferSpine_ne_pi _ _ (by intro _ _ _ h; cases h)]
      unfold inferSpineWhnf
      refine SimC.bind (ih.whnf hs Expr.instantiateRevRange_spec hwty)
        (fun s₂ w wx hs₂ hP => ?_)
      obtain ⟨rfl, hww⟩ := hP
      cases w
      case forallE dom body mb =>
        dsimp only
        have hwtb : Expr.WScoped d dom ∧ Expr.WScoped d body := by
          simpa only [Expr.WScoped] using hww
        have hwsub : Expr.WScoped d (body.instantiateList (args.extract i (i + 1)).toList.reverse) := by
          rw [extract_rev_single args hi, instList_single]
          exact Expr.WScoped.instantiate1_gen hwxa 0 hwtb.2
        refine SimC.bind (ih.infer hs₂ rfl hwxa)
          (fun s₃ ta tax hs₃ hP₃ => ?_)
        obtain ⟨htad, hwta⟩ := hP₃
        refine SimC.bind (ih.defeq hs₃ htad rfl hwta hwtb.1)
          (fun s₄ b b' hs₄ hPb => ?_)
        obtain rfl : b = b' := hPb
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact SimC.throw_bind
        | true =>
          simp only [↓reduceIte]
          rw [← extract_rev_single args hi]
          exact inferSpineC_sim ih henv i (i + 1) (Nat.le_succ i) hi hs₄ rfl hwsub hwrest
      all_goals exact SimC.throw
  · rw [dif_neg hi, extract_to_size_nil args hi, inferSpine_nil]
    obtain rfl := ht
    exact SimC.pure hs ⟨Expr.instantiateRevRange_spec, hwty⟩
termination_by args.size - i

/-- The io-grade application-inference spine loop on array slices simulates
its pure mirror. -/
theorem inferSpineIOC_sim (hμ : mode.verifiedChecks = true) (ih : SSimC mode env f) (henv : EnvWF env) {d : Nat}
    {args : Array (Expr md)} (s i : Nat) (hsi : s ≤ i) (_hle : i ≤ args.size)
    {ty tx : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (ht : RelC ty tx)
    (hwty : Expr.WScoped d (tx.instantiateList (args.extract s i).toList.reverse))
    (hwargs : ∀ x ∈ (args.extract i args.size).toList, Expr.WScoped d x) :
    SimC mode env s₀ (RelEC d)
      (inferSpineIOI mode
        (CoreFnsI.ioView (coreKnotI mode (mkFEnv env) f)) (mkFEnv env)
        d ty args s i)
      (inferSpineIO (fueledFns mode env) d tx
        (args.extract s i).toList.reverse (args.extract i args.size).toList) := by
  rw [inferSpineIOI]
  by_cases hi : i < args.size
  · rw [dif_pos hi, extract_to_size_cons args hi]
    dsimp only
    obtain rfl := ht
    have hwxa : Expr.WScoped d args[i] :=
      hwargs args[i] (by rw [extract_to_size_cons args hi]; exact List.mem_cons_self ..)
    have hwrest : ∀ x ∈ (args.extract (i + 1) args.size).toList, Expr.WScoped d x :=
      fun x hx => hwargs x (by rw [extract_to_size_cons args hi]; exact List.mem_cons_of_mem _ hx)
    cases ty
    case forallE dom body mb =>
      dsimp only
      rw [inferSpineIO_pi]
      unfold inferSpineIOPi
      have hcomp : Expr.WScoped d (dom.instantiateList (args.extract s i).toList.reverse)
          ∧ Expr.WScoped d (body.instantiateList (args.extract s i).toList.reverse 1) := by
        have hw' := hwty
        rw [instList_forallE] at hw'
        simpa only [Expr.WScoped] using hw'
      have hwsub : Expr.WScoped d (body.instantiateList (args.extract s (i + 1)).toList.reverse) := by
        rw [extract_rev_succ args hsi hi, Expr.instantiateList_cons]
        exact Expr.WScoped.instantiate1_gen hwxa 0 hcomp.2
      by_cases hg2 : mb.pw.isNever = true
      · simp only [ioSkip_of_verifiedChecks hμ, hg2, ↓reduceIte]
        rw [← extract_rev_succ args hsi hi]
        exact inferSpineIOC_sim hμ ih henv s (i + 1) (by omega) hi hs rfl hwsub hwrest
      · simp only [ioSkip_of_verifiedChecks hμ, hg2, Bool.false_eq_true, ↓reduceIte]
        have hdomEq : Expr.instantiateRevRange dom args s i =
            dom.instantiateList (args.extract s i).toList.reverse :=
          Expr.instantiateRevRange_spec
        refine SimC.bind (ih.inferIO hs rfl hwxa)
          (fun s₂ ta tax hs₂ hP => ?_)
        obtain ⟨htad, hwta⟩ := hP
        refine SimC.bind (ih.defeq hs₂ htad hdomEq hwta hcomp.1)
          (fun s₃ b b' hs₃ hPb => ?_)
        obtain rfl : b = b' := hPb
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact SimC.throw_bind
        | true =>
          simp only [↓reduceIte]
          rw [← extract_rev_succ args hsi hi]
          exact inferSpineIOC_sim hμ ih henv s (i + 1) (by omega) hi hs₃ rfl hwsub hwrest
    all_goals
      dsimp only
      rw [inferSpineIO_ne_pi _ _ (by intro _ _ _ h; cases h)]
      unfold inferSpineIOWhnf
      refine SimC.bind (ih.whnf hs Expr.instantiateRevRange_spec hwty)
        (fun s₂ w wx hs₂ hP => ?_)
      obtain ⟨rfl, hww⟩ := hP
      cases w
      case forallE dom body mb =>
        dsimp only
        have hwtb : Expr.WScoped d dom ∧ Expr.WScoped d body := by
          simpa only [Expr.WScoped] using hww
        have hwsub : Expr.WScoped d (body.instantiateList (args.extract i (i + 1)).toList.reverse) := by
          rw [extract_rev_single args hi, instList_single]
          exact Expr.WScoped.instantiate1_gen hwxa 0 hwtb.2
        by_cases hg2 : mb.pw.isNever = true
        · simp only [ioSkip_of_verifiedChecks hμ, hg2, ↓reduceIte]
          rw [← extract_rev_single args hi]
          exact inferSpineIOC_sim hμ ih henv i (i + 1) (Nat.le_succ i) hi hs₂ rfl hwsub hwrest
        · simp only [ioSkip_of_verifiedChecks hμ, hg2, Bool.false_eq_true, ↓reduceIte]
          refine SimC.bind (ih.inferIO hs₂ rfl hwxa)
            (fun s₃ ta tax hs₃ hP₃ => ?_)
          obtain ⟨htad, hwta⟩ := hP₃
          refine SimC.bind (ih.defeq hs₃ htad rfl hwta hwtb.1)
            (fun s₄ b b' hs₄ hPb => ?_)
          obtain rfl : b = b' := hPb
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact SimC.throw_bind
          | true =>
            simp only [↓reduceIte]
            rw [← extract_rev_single args hi]
            exact inferSpineIOC_sim hμ ih henv i (i + 1) (Nat.le_succ i) hi hs₄ rfl hwsub hwrest
      all_goals exact SimC.throw
  · rw [dif_neg hi, extract_to_size_nil args hi, inferSpineIO_nil]
    obtain rfl := ht
    exact SimC.pure hs ⟨Expr.instantiateRevRange_spec, hwty⟩
termination_by args.size - i

theorem inferBodyC_sim (ih : SSimC mode env f) (henv : EnvWF env)
    {d : Nat} {i : Expr md} {ex : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hden : RelC i ex) (hw : Expr.WScoped d ex) :
    SimC mode env s₀ (RelEC d)
      (inferBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i)
      (inferBody mode (fueledFns mode env) env d ex) := by
  unfold inferBodyI
  obtain rfl := hden
  have hden : RelC i i := rfl
  cases i with
  | sort u =>
    dsimp only
    unfold inferBody
    dsimp only
    try dsimp only
    refine SimC.bind_left (pureEq_eff hs (Level.succ u))
      (fun s₁ su hs₁ hsu => ?_)
    subst su
    exact SimC.of_eff
      (pureC_eff hs₁ (x := Expr.sort (Level.succ u))) _
      (fun r hQ => ⟨hQ, by simp [Expr.WScoped]⟩)
  | bvar k =>
    dsimp only
    unfold inferBody
    dsimp only
    try dsimp only
    exact SimC.throw
  | letE t v b _ =>
    -- task #241: both sides are the same positive `.internal` error
    exact SimC.throw
  | fvar idx t =>
    simp only [inferBodyI, inferBody]
    have h' : idx < d ∧ Expr.WScoped idx t := by
      have hw' : Expr.WScoped d (Expr.fvar idx t) := hw
      simpa only [Expr.WScoped] using hw'
    by_cases hidx : idx < d
    · rw [if_pos hidx, if_pos hidx]
      exact SimC.pure hs
        ⟨rfl, Expr.WScoped.mono (Nat.le_of_lt h'.1) h'.2⟩
    · rw [if_neg hidx, if_neg hidx]
      exact SimC.throw
  | lit l =>
    dsimp only
    unfold inferBody
    dsimp only
    refine SimC.bind_pure_right ?_
    try dsimp only
    cases l with
    | natVal k =>
      rw [natLitSupportedF_eq]
      by_cases hg : natLitSupported env
      · rw [if_pos hg, if_pos hg]
        refine SimC.bind_left (pureEq_eff hs natName)
          (fun s₁ ni hs₁ hQni => ?_)
        subst ni
        exact SimC.of_eff
          (pureC_eff hs₁ (x := Expr.const natName [])) _
          (fun r hQ => ⟨hQ, by simp [Expr.WScoped]⟩)
      · rw [if_neg hg, if_neg hg]
        exact SimC.throw
    | strVal str =>
      rw [strLitSupportedF_eq]
      by_cases hg : strLitSupported env
      · rw [if_pos hg, if_pos hg]
        refine SimC.bind_left (pureEq_eff hs stringName)
          (fun s₁ ni hs₁ hQni => ?_)
        subst ni
        exact SimC.of_eff
          (pureC_eff hs₁ (x := Expr.const stringName [])) _
          (fun r hQ => ⟨hQ, by simp [Expr.WScoped]⟩)
      · rw [if_neg hg, if_neg hg]
        exact SimC.throw
  | const nm us =>
    dsimp only
    unfold inferBody
    dsimp only
    refine SimC.bind_pure_right ?_
    try dsimp only
    refine SimC.bind_left (pureEq_eff hs nm)
      (fun s₀' nw hs hnw => ?_)
    subst nw
    rw [mkFEnv_find?]
    cases hfn : env.find? nm with
    | none => exact SimC.throw
    | some ci =>
      dsimp only
      by_cases htw : (!ci.isTowerEntry) = true
      · rw [if_pos htw, if_pos htw]
        by_cases hlen : us.length = ci.toConstantVal.levelParams.length
        · rw [if_pos hlen, if_pos hlen]
          refine SimC.of_eff (constTyAtWithM_eff (us := us) hs hfn) _ (fun r hQ => ?_)
          refine ⟨hQ, ?_⟩
          obtain ⟨htf, -⟩ := henv _ (find?_mem hfn)
          exact wscoped_instLevels_of_not_hasFvar htf _ _
        · rw [if_neg hlen, if_neg hlen]
          exact SimC.throw_bind
      · rw [if_neg htw, if_neg htw]
        exact SimC.throw_bind
  | forallE t b m =>
    dsimp only
    have hwtb : Expr.WScoped d t ∧ Expr.WScoped d b := by
      have hw' : Expr.WScoped d
        (Expr.forallE t b m) := hw
      simpa only [Expr.WScoped] using hw'
    unfold inferBody
    dsimp only
    try dsimp only
    refine SimC.bind (ih.infer hs rfl hwtb.1)
      (fun s₁ tty ttyx hs₁ hP => ?_)
    obtain ⟨httyd, hwtty⟩ := hP
    refine SimC.bind (ih.whnf hs₁ httyd hwtty)
      (fun s₂ w wx hs₂ hP₂ => ?_)
    obtain ⟨rfl, hww⟩ := hP₂
    cases w with
    | sort u =>
      dsimp only
      refine SimC.bind_left
        (pureC_eff hs₂ (x := Expr.fvar d t))
        (fun s₃ fv hs₃ hQfv => ?_)
      refine SimC.bind_left (peelFuelToM_eff hs₃ _ _ _)
        (fun s₃f fuel hs₃f _hQfuel => ?_)
      exact inferPisC_tail_sim ih hs₃f rfl rfl hQfv hwtb.1 hwtb.2
    | bvar k' => exact SimC.throw
    | const nm' us' => exact SimC.throw
    | lit l' => exact SimC.throw
    | fvar idx' t' => exact SimC.throw
    | app f' a' => exact SimC.throw
    | lam t' b' m' => exact SimC.throw
    | forallE t' b' m' => exact SimC.throw
    | letE t' v' b' _ => exact SimC.throw
    | proj s' j' e' => exact SimC.throw
  | lam t b m =>
    dsimp only
    have hwtb : Expr.WScoped d t ∧ Expr.WScoped d b := by
      have hw' : Expr.WScoped d
        (Expr.lam t b m) := hw
      simpa only [Expr.WScoped] using hw'
    unfold inferBody
    dsimp only
    try dsimp only
    obtain ⟨mpw, mdisp⟩ := m
    refine SimC.bind (ih.infer hs rfl hwtb.1)
      (fun s₁ tty ttyx hs₁ hP => ?_)
    obtain ⟨httyd, hwtty⟩ := hP
    refine SimC.bind (ih.whnf hs₁ httyd hwtty)
      (fun s₂ w wx hs₂ hP₂ => ?_)
    obtain ⟨rfl, hww⟩ := hP₂
    cases w with
    | sort u =>
      dsimp only
      refine SimC.bind_left
        (pureC_eff hs₂ (x := Expr.fvar d t))
        (fun s₃ fv hs₃ hQfv => ?_)
      refine SimC.bind_left (peelFuelToM_eff hs₃ _ _ _)
        (fun s₃f fuel hs₃f _hQfuel => ?_)
      exact inferLamsC_tail_sim ih henv hs₃f rfl rfl hQfv
        hwtb.1 hwtb.2
    | bvar k' => exact SimC.throw
    | const nm' us' => exact SimC.throw
    | lit l' => exact SimC.throw
    | fvar idx' t' => exact SimC.throw
    | app f' a' => exact SimC.throw
    | lam t' b' m' => exact SimC.throw
    | forallE t' b' m' => exact SimC.throw
    | letE t' v' b' _ => exact SimC.throw
    | proj s' j' e' => exact SimC.throw
  | app g' a =>
    dsimp only
    -- Bulk telescope consumption (tasks #50, #583): the twin infers the spine
    -- head once and walks the Π-telescope on the array spine;
    -- `inferSpine_sound_body` reproduces the loop's verdict in the chained body.
    refine SimC.wr ?_
      (fun v F hF => inferSpine_sound_body d g' a v F hF)
    refine SimC.bind (ih.infer hs rfl hw.getAppFn)
      (fun s₁ tf tfx hs₁ hP => ?_)
    have hslice : ((Expr.getAppArgsArr (Expr.app g' a)).extract 0
        (Expr.getAppArgsArr (Expr.app g' a)).size).toList = (Expr.app g' a).getAppArgs := by
      rw [extract_to_size_eq_drop, List.drop_zero, Expr.getAppArgsArr_toList]
    rw [← extract_rev_empty (Expr.getAppArgsArr (Expr.app g' a)) 0, ← hslice]
    exact inferSpineC_sim ih henv 0 0 (Nat.le_refl 0) (Nat.zero_le _) hs₁ hP.1
      (by rw [extract_rev_empty, Expr.instantiateList_nil]; exact hP.2)
      (by rw [hslice]; exact hw.getAppArgs)
  | proj sn ip pe =>
    dsimp only
    have hwpe : Expr.WScoped d pe := by
      have hw' : Expr.WScoped d (Expr.proj sn ip pe) := hw
      simpa only [Expr.WScoped] using hw'
    unfold inferBody
    dsimp only
    try dsimp only
    refine SimC.bind (ih.infer hs rfl hwpe)
      (fun s₁ tpe tpex hs₁ hP => ?_)
    obtain ⟨htped, hwtpe⟩ := hP
    refine SimC.bind (ih.whnf hs₁ htped hwtpe)
      (fun s₂ te tex hs₂ hP₂ => ?_)
    obtain ⟨rfl, hwte⟩ := hP₂
    refine SimC.pureB ?_
    generalize hg : Expr.getAppFn te = g
    cases g with
    | const T us =>
      dsimp only
      refine SimC.bind_left (pureEq_eff hs₂ T)
        (fun s₂' Tw hs₂ hTw => ?_)
      subst Tw
      rw [mkFEnv_findProj?]
      cases hfp : env.findProj? T ip with
      | none => exact SimC.throw
      | some entry =>
        dsimp only
        refine SimC.pureB ?_
        have htargs : RelCL (Expr.getAppArgsC te) ((Expr.getAppArgs te)) :=
          Expr.getAppArgsC_spec te
        rw [htargs.length]
        split
        · -- the body at the spine and the subject —
          -- `Expr = Expr` (the identity world), so the two results
          -- coincide once `RelCL` rewrites the spine
          rename_i hcond
          rw [htargs]
          have hres : SimC mode env s₂' (RelEC d)
              (pure (entry.typeAtI us (Expr.getAppArgs te) pe))
              (pure (entry.typeAt us (Expr.getAppArgs te) pe) : FueledM md (Expr md)) :=
            SimC.pure hs₂ ⟨ProjEntry.typeAtI_eq entry us _ pe,
              projEntry_typeAt_WScoped henv hfp us
              hcond.2.1
              (fun a ha => hwte.getAppArgs a ha) hwpe⟩
          -- the Prop guard runs no walk of its own
          simp only [Level.isEquiv_zero_beq_true]
          split
          · split
            · exact hres
            · exact SimC.throw
          · exact hres
        · exact SimC.throw
    | bvar k' => exact SimC.throw
    | sort u' => exact SimC.throw
    | lit l' => exact SimC.throw
    | fvar idx' t' => exact SimC.throw
    | app f' a' => exact SimC.throw
    | lam t' b' m' => exact SimC.throw
    | forallE t' b' m' => exact SimC.throw
    | letE t' v' b' _ => exact SimC.throw
    | proj s' j' e' => exact SimC.throw

/-- The io inference body's walk (task #172 B4), at the gated mode
(the io memo step consults it only there; the gate-off slot is the
full-inference memo, covered by `inferBodyC_sim`).  The leaf, `letE`
and `proj` arms are `inferBodyC_sim`'s with the recursion at the io
slot; the two binder arms are the io lane's own **chained** clauses;
the application arm is the gated spine with
`inferSpineIO_sound_body`. -/
theorem inferBodyIOC_sim (hμ : mode.verifiedChecks = true) (hgb : mode.betaGate = true)
    (ih : SSimC mode env f) (henv : EnvWF env)
    {d : Nat} {i : Expr md} {ex : Expr md} {s₀ : CState md} (hs : CSOK mode env s₀)
    (hden : RelC i ex) (hw : Expr.WScoped d ex) :
    SimC mode env s₀ (RelEC d)
      (inferBodyIOI mode
        (CoreFnsI.ioView (coreKnotI mode (mkFEnv env) f)) (mkFEnv env) d i)
      (inferBodyIO mode (CoreFns.ioView (fueledFns mode env)) env d ex) := by
  unfold inferBodyIOI
  obtain rfl := hden
  have hden : RelC i i := rfl
  cases i with
  | sort u =>
    dsimp only
    unfold inferBodyI inferBodyIO
    dsimp only
    try dsimp only
    refine SimC.bind_left (pureEq_eff hs (Level.succ u))
      (fun s₁ su hs₁ hsu => ?_)
    subst su
    exact SimC.of_eff
      (pureC_eff hs₁ (x := Expr.sort (Level.succ u))) _
      (fun r hQ => ⟨hQ, by simp [Expr.WScoped]⟩)
  | bvar k =>
    dsimp only
    unfold inferBodyI inferBodyIO
    dsimp only
    try dsimp only
    exact SimC.throw
  | letE t v b _ =>
    -- task #241: both sides are the same positive `.internal` error
    exact SimC.throw
  | fvar idx t =>
    simp only [inferBodyI, inferBodyIO]
    have h' : idx < d ∧ Expr.WScoped idx t := by
      have hw' : Expr.WScoped d (Expr.fvar idx t) := hw
      simpa only [Expr.WScoped] using hw'
    by_cases hidx : idx < d
    · rw [if_pos hidx, if_pos hidx]
      exact SimC.pure hs
        ⟨rfl, Expr.WScoped.mono (Nat.le_of_lt h'.1) h'.2⟩
    · rw [if_neg hidx, if_neg hidx]
      exact SimC.throw
  | lit l =>
    dsimp only
    unfold inferBodyI inferBodyIO
    dsimp only
    refine SimC.bind_pure_right ?_
    try dsimp only
    cases l with
    | natVal k =>
      rw [natLitSupportedF_eq]
      by_cases hg : natLitSupported env
      · rw [if_pos hg, if_pos hg]
        refine SimC.bind_left (pureEq_eff hs natName)
          (fun s₁ ni hs₁ hQni => ?_)
        subst ni
        exact SimC.of_eff
          (pureC_eff hs₁ (x := Expr.const natName [])) _
          (fun r hQ => ⟨hQ, by simp [Expr.WScoped]⟩)
      · rw [if_neg hg, if_neg hg]
        exact SimC.throw
    | strVal str =>
      rw [strLitSupportedF_eq]
      by_cases hg : strLitSupported env
      · rw [if_pos hg, if_pos hg]
        refine SimC.bind_left (pureEq_eff hs stringName)
          (fun s₁ ni hs₁ hQni => ?_)
        subst ni
        exact SimC.of_eff
          (pureC_eff hs₁ (x := Expr.const stringName [])) _
          (fun r hQ => ⟨hQ, by simp [Expr.WScoped]⟩)
      · rw [if_neg hg, if_neg hg]
        exact SimC.throw
  | const nm us =>
    dsimp only
    unfold inferBodyI inferBodyIO
    dsimp only
    refine SimC.bind_pure_right ?_
    try dsimp only
    refine SimC.bind_left (pureEq_eff hs nm)
      (fun s₀' nw hs hnw => ?_)
    subst nw
    rw [mkFEnv_find?]
    cases hfn : env.find? nm with
    | none => exact SimC.throw
    | some ci =>
      dsimp only
      by_cases htw : (!ci.isTowerEntry) = true
      · rw [if_pos htw, if_pos htw]
        by_cases hlen : us.length = ci.toConstantVal.levelParams.length
        · rw [if_pos hlen, if_pos hlen]
          refine SimC.of_eff (constTyAtWithM_eff (us := us) hs hfn) _ (fun r hQ => ?_)
          refine ⟨hQ, ?_⟩
          obtain ⟨htf, -⟩ := henv _ (find?_mem hfn)
          exact wscoped_instLevels_of_not_hasFvar htf _ _
        · rw [if_neg hlen, if_neg hlen]
          exact SimC.throw_bind
      · rw [if_neg htw, if_neg htw]
        exact SimC.throw_bind
  | forallE t b m =>
    dsimp only
    have hwtb : Expr.WScoped d t ∧ Expr.WScoped d b := by
      have hw' : Expr.WScoped d
        (Expr.forallE t b m) := hw
      simpa only [Expr.WScoped] using hw'
    unfold inferBodyIO
    dsimp only
    try dsimp only
    refine SimC.bind (ih.inferIO hs rfl hwtb.1)
      (fun s₁ tty ttyx hs₁ hP => ?_)
    obtain ⟨httyd, hwtty⟩ := hP
    refine SimC.bind (ih.whnf hs₁ httyd hwtty)
      (fun s₂ w wx hs₂ hP₂ => ?_)
    obtain ⟨rfl, hww⟩ := hP₂
    cases w with
    | sort u =>
      dsimp only
      refine SimC.bind_left
        (pureC_eff hs₂ (x := Expr.fvar d t))
        (fun s₃ fv hs₃ hQfv => ?_)
      subst hQfv
      refine SimC.bind_left (inst1M_eff hs₃ rfl rfl)
        (fun s₄ ob hs₄ hQob => ?_)
      have hwopen : Expr.WScoped (d + 1)
          (b.instantiate1 (Expr.fvar d t)) :=
        Expr.WScoped.instantiate1 hwtb.1 0 hwtb.2
      refine SimC.bind (ih.inferIO hs₄ hQob hwopen)
        (fun s₅ bt btx hs₅ hP₅ => ?_)
      obtain ⟨hbtd, hwbt⟩ := hP₅
      refine SimC.bind (ensureSortC_sim ih hs₅ hbtd hwbt)
        (fun s₆ v lv hs₆ hPv => ?_)
      obtain rfl := hPv
      by_cases hv : mode.verifiedChecks = true
      · simp only [hv, ↓reduceIte]
        by_cases hc : (Level.zeronessOf v == m.pw) = true
        · simp only [hc, ↓reduceIte]
          refine SimC.bind_left (internLM_eff hs₆ (Level.imax u v))
            (fun s₇ iu hs₇ hQiu => ?_)
          subst hQiu
          exact SimC.of_eff
            (pureC_eff hs₇ (x := Expr.sort (Level.imax u v))) _
            (fun r hQ => ⟨hQ, by simp [Expr.WScoped]⟩)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact SimC.throw_bind
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        refine SimC.bind_left (internLM_eff hs₆ (Level.imax u v))
          (fun s₇ iu hs₇ hQiu => ?_)
        subst hQiu
        exact SimC.of_eff
          (pureC_eff hs₇ (x := Expr.sort (Level.imax u v))) _
          (fun r hQ => ⟨hQ, by simp [Expr.WScoped]⟩)
    | bvar k' => exact SimC.throw
    | const nm' us' => exact SimC.throw
    | lit l' => exact SimC.throw
    | fvar idx' t' => exact SimC.throw
    | app f' a' => exact SimC.throw
    | lam t' b' m' => exact SimC.throw
    | forallE t' b' m' => exact SimC.throw
    | letE t' v' b' _ => exact SimC.throw
    | proj s' j' e' => exact SimC.throw
  | lam t b m =>
    dsimp only
    have hwtb : Expr.WScoped d t ∧ Expr.WScoped d b := by
      have hw' : Expr.WScoped d
        (Expr.lam t b m) := hw
      simpa only [Expr.WScoped] using hw'
    unfold inferBodyIO
    dsimp only
    try dsimp only
    -- task #168 stage 2: no domain-sort run at the io λ clause
    refine SimC.bind_left
      (pureC_eff hs (x := Expr.fvar d t))
      (fun s₃ fv hs₃ hQfv => ?_)
    subst hQfv
    refine SimC.bind_left (inst1M_eff hs₃ rfl rfl)
      (fun s₄ ob hs₄ hQob => ?_)
    have hwopen : Expr.WScoped (d + 1)
        (b.instantiate1 (Expr.fvar d t)) :=
      Expr.WScoped.instantiate1 hwtb.1 0 hwtb.2
    refine SimC.bind (ih.inferIO hs₄ hQob hwopen)
      (fun s₅ bt btx hs₅ hP₅ => ?_)
    obtain ⟨hbtd, hwbt⟩ := hP₅
    obtain rfl := hbtd
    have hres : ∀ {s₆ : CState md}, CSOK mode env s₆ →
        SimC mode env s₆ (RelEC d)
          ((do
            let bAbs ← abstract1M bt d
            pure (Expr.forallE t bAbs m)) : (CheckCM md) (Expr md))
          ((pure (Expr.forallE t (Expr.abstract1 bt d) m) :
            FueledM md (Expr md))) := by
      intro s₆ hs₆
      refine SimC.bind_left (abstract1M_eff hs₆ rfl)
        (fun s₇ bAbs hs₇ hQ => ?_)
      subst hQ
      exact SimC.of_eff
        (pureC_eff hs₇
          (x := Expr.forallE t (Expr.abstract1 bt d) m)) _
        (fun r hQ => ⟨hQ, by
          simp only [Expr.WScoped]
          exact ⟨hwtb.1, Ix.Kernel.WScoped.abstract1 0 hwbt⟩⟩)
    by_cases hv : mode.verifiedChecks = true
    · simp only [hv, ↓reduceIte]
      cases hbp : b.lamPw with
      | some pwI =>
        dsimp only
        by_cases hc : (m.pw == pwI) = true
        · simp only [hc, ↓reduceIte]
          exact hres hs₅
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact SimC.throw_bind
      | none =>
        dsimp only
        refine SimC.bind (ih.inferIO hs₅ rfl hwbt)
          (fun s₆ btt bttx hs₆ hP₆ => ?_)
        obtain ⟨hbttd, hwbtt⟩ := hP₆
        refine SimC.bind (ensureSortC_sim ih hs₆ hbttd hwbtt)
          (fun s₇ vb lvb hs₇ hPv => ?_)
        obtain rfl := hPv
        by_cases hc : (Level.zeronessOf vb == m.pw) = true
        · simp only [hc, ↓reduceIte]
          exact hres hs₇
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact SimC.throw_bind
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact hres hs₅
  | app g' a =>
    dsimp only
    -- the gated spine; `inferSpineIO_sound_body` (at the gated mode)
    -- reproduces the loop's verdict in the chained io body over the
    -- io-grade view
    refine SimC.wr ?_
      (fun v F hF => inferSpineIO_sound_body hgb d g' a v F hF)
    refine SimC.bind (ih.inferIO hs rfl hw.getAppFn)
      (fun s₁ tf tfx hs₁ hP => ?_)
    have hslice : ((Expr.getAppArgsArr (Expr.app g' a)).extract 0
        (Expr.getAppArgsArr (Expr.app g' a)).size).toList = (Expr.app g' a).getAppArgs := by
      rw [extract_to_size_eq_drop, List.drop_zero, Expr.getAppArgsArr_toList]
    rw [← extract_rev_empty (Expr.getAppArgsArr (Expr.app g' a)) 0, ← hslice]
    exact inferSpineIOC_sim hμ ih henv 0 0 (Nat.le_refl 0) (Nat.zero_le _) hs₁ hP.1
      (by rw [extract_rev_empty, Expr.instantiateList_nil]; exact hP.2)
      (by rw [hslice]; exact hw.getAppArgs)
  | proj sn ip pe =>
    dsimp only
    have hwpe : Expr.WScoped d pe := by
      have hw' : Expr.WScoped d (Expr.proj sn ip pe) := hw
      simpa only [Expr.WScoped] using hw'
    unfold inferBodyI inferBodyIO
    dsimp only
    try dsimp only
    refine SimC.bind (ih.inferIO hs rfl hwpe)
      (fun s₁ tpe tpex hs₁ hP => ?_)
    obtain ⟨htped, hwtpe⟩ := hP
    refine SimC.bind (ih.whnf hs₁ htped hwtpe)
      (fun s₂ te tex hs₂ hP₂ => ?_)
    obtain ⟨rfl, hwte⟩ := hP₂
    refine SimC.pureB ?_
    generalize hg : Expr.getAppFn te = g
    cases g with
    | const T us =>
      dsimp only
      refine SimC.bind_left (pureEq_eff hs₂ T)
        (fun s₂' Tw hs₂ hTw => ?_)
      subst Tw
      rw [mkFEnv_findProj?]
      cases hfp : env.findProj? T ip with
      | none => exact SimC.throw
      | some entry =>
        dsimp only
        refine SimC.pureB ?_
        have htargs : RelCL (Expr.getAppArgsC te) ((Expr.getAppArgs te)) :=
          Expr.getAppArgsC_spec te
        rw [htargs.length]
        split
        · -- the body at the spine and the subject, as in
          -- `inferBodyC_sim`
          rename_i hcond
          rw [htargs]
          have hres : SimC mode env s₂' (RelEC d)
              (pure (entry.typeAtI us (Expr.getAppArgs te) pe))
              (pure (entry.typeAt us (Expr.getAppArgs te) pe) : FueledM md (Expr md)) :=
            SimC.pure hs₂ ⟨ProjEntry.typeAtI_eq entry us _ pe,
              projEntry_typeAt_WScoped henv hfp us
              hcond.2.1
              (fun a ha => hwte.getAppArgs a ha) hwpe⟩
          -- the Prop guard runs no walk of its own
          simp only [Level.isEquiv_zero_beq_true]
          split
          · split
            · exact hres
            · exact SimC.throw
          · exact hres
        · exact SimC.throw
    | bvar k' => exact SimC.throw
    | sort u' => exact SimC.throw
    | lit l' => exact SimC.throw
    | fvar idx' t' => exact SimC.throw
    | app f' a' => exact SimC.throw
    | lam t' b' m' => exact SimC.throw
    | forallE t' b' m' => exact SimC.throw
    | letE t' v' b' _ => exact SimC.throw
    | proj s' j' e' => exact SimC.throw


end Walks3

end Ix.Kernel.Cached

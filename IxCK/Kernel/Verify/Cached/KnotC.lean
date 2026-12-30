module

public import IxCK.Kernel.Verify.Cached.DiscC6

public section

/-!
# The cached knot: memo wrappers and the conditional simulation

Port of `IxCK/Kernel/Verify/SimIKnot.lean` and `IxCK/Kernel/Verify/BridgeI.lean`'s
induction (lines 22-51) under the recipe (DESIGN.md, task #163).

`SSimC mode env f` (declared in `IxCK/Kernel/Verify/Cached/DiscC1.lean`) is
the cached analogue of `SSimI`: at fuel `f`, every cached entry point
(`Ix.Kernel.Cached.coreKnotI mode (mkFEnv env) f`) simulates the
corresponding fueled family on well-scoped inputs.  This module
proves the *memo-wrapper step*: from per-body simulation walks at fuel
`f` (`IxCK/Kernel/Verify/Cached/DiscC4-6.lean`), each entry point simulates
at `f + 1` — a cache hit consumes the backed `CSOK` clause at the query
key (an *erasure-function* of the key, so it yields the pure run at the
query's erasure directly), a miss runs the body walk and re-inserts the
result in the depth-universal form via the `Expr`-side depth-invariance
theorems (`IxCK/Kernel/Verify/Deep.lean`), exactly as the interned and
`Expr`-level bridges do.  `ssimC` then ties the two by fuel induction.

The pure comparand side of every statement is byte-identical to the
interned original's.
-/

set_option linter.unusedSimpArgs false

namespace Ix.Kernel.Cached

open Ix.Kernel
open Ix.Kernel.Expr

variable {mode : CheckMode}

/-! ## Cache-insert preservation for the entry-point memos

The port of `ISOK.insert*`: the
depth-universal backing run replace the arena's two denotation legs.
A `beq` collision pins the stored key to the query (`beq_sound`),
which is exactly what the clauses — erasure
functions of their keys — need. -/

section Inserts

variable {env : Env md}

theorem CSOK.insertWhnfCoreC {s : CState md} (hs : CSOK mode env s)
    {i j : Expr md}
    (hrun : ∃ F, ∀ d, (Expr.wscopedB d i) = true →
      whnfCore mode env F d i = .ok j) :
    CSOK mode env { s with whnfCoreC := s.whnfCoreC.insert i j } := by
  refine ⟨hs.constTy, hs.constVal, hs.ruleRhs, hs.ruleBody, ?_, hs.whnfCoreCheapC, hs.whnfC, hs.inferC, hs.inferIOC,
    hs.annotC, hs.defeqC, hs.lsimp, hs.eqv, hs.instC⟩
  intro k v hl
  simp only at hl
  rw [Std.HashMap.getElem?_insert] at hl
  by_cases hk : i == k
  · rw [if_pos hk] at hl
    cases hl
    rw [← beq_sound hk]
    exact hrun
  · rw [if_neg hk] at hl
    exact hs.whnfCoreC k v hl

theorem CSOK.insertWhnfCoreCheapC {s : CState md} (hs : CSOK mode env s)
    {i j : Expr md}
    (hrun : ∃ F, ∀ d, (Expr.wscopedB d i) = true →
      whnfCore mode env F d i true = .ok j) :
    CSOK mode env { s with whnfCoreCheapC := s.whnfCoreCheapC.insert i j } := by
  refine ⟨hs.constTy, hs.constVal, hs.ruleRhs, hs.ruleBody, hs.whnfCoreC, ?_, hs.whnfC, hs.inferC,
    hs.inferIOC, hs.annotC, hs.defeqC, hs.lsimp, hs.eqv, hs.instC⟩
  intro k v hl
  simp only at hl
  rw [Std.HashMap.getElem?_insert] at hl
  by_cases hk : i == k
  · rw [if_pos hk] at hl
    cases hl
    rw [← beq_sound hk]
    exact hrun
  · rw [if_neg hk] at hl
    exact hs.whnfCoreCheapC k v hl

theorem CSOK.insertWhnfC {s : CState md} (hs : CSOK mode env s)
    {i j : Expr md}
    (hrun : ∃ F, ∀ d, (Expr.wscopedB d i) = true →
      whnf mode env F d i = .ok j) :
    CSOK mode env { s with whnfC := s.whnfC.insert i j } := by
  refine ⟨hs.constTy, hs.constVal, hs.ruleRhs, hs.ruleBody, hs.whnfCoreC, hs.whnfCoreCheapC, ?_, hs.inferC, hs.inferIOC,
    hs.annotC, hs.defeqC, hs.lsimp, hs.eqv, hs.instC⟩
  intro k v hl
  simp only at hl
  rw [Std.HashMap.getElem?_insert] at hl
  by_cases hk : i == k
  · rw [if_pos hk] at hl
    cases hl
    rw [← beq_sound hk]
    exact hrun
  · rw [if_neg hk] at hl
    exact hs.whnfC k v hl

theorem CSOK.insertInferC {s : CState md} (hs : CSOK mode env s)
    {i j : Expr md}
    (hrun : ∃ F, ∀ d, (Expr.wscopedB d i) = true →
      inferTypeCore mode env F d i = .ok j) :
    CSOK mode env { s with inferC := s.inferC.insert i j } := by
  refine ⟨hs.constTy, hs.constVal, hs.ruleRhs, hs.ruleBody, hs.whnfCoreC, hs.whnfCoreCheapC, hs.whnfC, ?_,
    hs.inferIOC, hs.annotC, hs.defeqC, hs.lsimp, hs.eqv, hs.instC⟩
  intro k v hl
  simp only at hl
  rw [Std.HashMap.getElem?_insert] at hl
  by_cases hk : i == k
  · rw [if_pos hk] at hl
    cases hl
    rw [← beq_sound hk]
    exact hrun
  · rw [if_neg hk] at hl
    exact hs.inferC k v hl

/-- Insert into the io memo (task #172 B4): the entry is backed by an
io-slot run — the weaker clause. -/
theorem CSOK.insertInferIOC {s : CState md} (hs : CSOK mode env s)
    {i j : Expr md}
    (hrun : ∃ F, ∀ d, (Expr.wscopedB d i) = true →
      inferTypeIO mode env F d i = .ok j) :
    CSOK mode env { s with inferIOC := s.inferIOC.insert i j } := by
  refine ⟨hs.constTy, hs.constVal, hs.ruleRhs, hs.ruleBody, hs.whnfCoreC, hs.whnfCoreCheapC, hs.whnfC,
    hs.inferC, ?_, hs.annotC, hs.defeqC, hs.lsimp, hs.eqv,
    hs.instC⟩
  intro k v hl
  simp only at hl
  rw [Std.HashMap.getElem?_insert] at hl
  by_cases hk : i == k
  · rw [if_pos hk] at hl
    cases hl
    rw [← beq_sound hk]
    exact hrun
  · rw [if_neg hk] at hl
    exact hs.inferIOC k v hl

theorem CSOK.insertAnnotC {s : CState md} (hs : CSOK mode env s)
    {i j : Expr md}
    (hrun : ∃ F, ∀ d, (Expr.wscopedB d i) = true →
      annotateCore mode env F d i = .ok j) :
    CSOK mode env { s with annotC := s.annotC.insert i j } := by
  refine ⟨hs.constTy, hs.constVal, hs.ruleRhs, hs.ruleBody, hs.whnfCoreC, hs.whnfCoreCheapC, hs.whnfC,
    hs.inferC, hs.inferIOC, ?_, hs.defeqC, hs.lsimp, hs.eqv,
    hs.instC⟩
  intro k v hl
  simp only at hl
  rw [Std.HashMap.getElem?_insert] at hl
  by_cases hk : i == k
  · rw [if_pos hk] at hl
    cases hl
    rw [← beq_sound hk]
    exact hrun
  · rw [if_neg hk] at hl
    exact hs.annotC k v hl

theorem CSOK.insertDefeqC {s : CState md} (hs : CSOK mode env s)
    {i j : Expr md} {r : Bool}
    (hrun : ∃ F, ∀ d, (Expr.wscopedB d i) = true →
      (Expr.wscopedB d j) = true →
      isDefEqCore mode env F d i j = .ok r) :
    CSOK mode env { s with defeqC := s.defeqC.insert (i, j) r } := by
  refine ⟨hs.constTy, hs.constVal, hs.ruleRhs, hs.ruleBody, hs.whnfCoreC, hs.whnfCoreCheapC, hs.whnfC,
    hs.inferC, hs.inferIOC, hs.annotC, ?_, hs.lsimp, hs.eqv, hs.instC⟩
  intro a b r' hl
  simp only at hl
  rw [Std.HashMap.getElem?_insert] at hl
  by_cases hk : ((i, j) : Expr md × Expr md) == (a, b)
  · rw [if_pos hk] at hl
    obtain ⟨hia, hjb⟩ := pairKey_inv hk
    have hjb' : j = b := beq_sound hjb
    cases hl
    rw [← hia, ← hjb']
    exact hrun
  · rw [if_neg hk] at hl
    exact hs.defeqC a b r' hl

end Inserts

/-! ## The memo-wrapper steps -/

section Wrappers

variable {env : Env md} {f : Nat}

private theorem isWhnfCoreStuck_app_fn {f a : Expr md}
    (h : isWhnfCoreStuck (mkFEnv env) (.app f a) = true) :
    isWhnfCoreStuck (mkFEnv env) f = true := by
  cases f with
  | app f' b =>
    unfold isWhnfCoreStuck at h ⊢
    dsimp only at h ⊢
    simp only [Expr.getAppFn] at h
    cases hg : Expr.getAppFn f' with
    | sort _ | fvar _ _ | forallE _ _ _ | lit _ => rfl
    | const c us =>
      rw [hg] at h
      dsimp only at h ⊢
      cases hf : (mkFEnv env).find? c with
      | none => rfl
      | some ci =>
        rw [hf] at h
        cases ci with
        | recInfo cv mI rP rules =>
          dsimp only at h ⊢
          rw [Expr.appSpineLen_zero] at h ⊢
          change !(us.length == cv.levelParams.length && decide (mI + 1 ≤ ((f'.app b).getAppArgs ++ [a]).length)) = true at h
          simp only [List.length_append, List.length_singleton] at h ⊢
          cases h1 : (us.length == cv.levelParams.length) <;> simp_all
          omega
        | _ => rfl
    | _ => rw [hg] at h; dsimp only at h; exact nomatch h
  | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | const _ _ | lit _ => rfl
  | bvar _ | letE _ _ _ _ | proj _ _ _ =>
    unfold isWhnfCoreStuck at h
    simp [Expr.getAppFn] at h

private theorem whnfCore_of_isWhnfCoreStuck (c : Bool) (d : Nat) :
    ∀ {e : Expr md}, isWhnfCoreStuck (mkFEnv env) e = true →
      ∃ F, whnfCore mode env F d e c = .ok e
  | .sort u, _ => ⟨1, by rw [whnfCore_succ, whnfCoreBody.eq_def]; rfl⟩
  | .fvar idx ty, _ => ⟨1, by rw [whnfCore_succ, whnfCoreBody.eq_def]; rfl⟩
  | .forallE ty body bi, _ => ⟨1, by rw [whnfCore_succ, whnfCoreBody.eq_def]; rfl⟩
  | .lam ty body mb, _ => ⟨1, by rw [whnfCore_succ, whnfCoreBody.eq_def]; rfl⟩
  | .const n us, _ => ⟨1, by rw [whnfCore_succ, whnfCoreBody.eq_def]; rfl⟩
  | .lit l, _ => ⟨1, by rw [whnfCore_succ, whnfCoreBody.eq_def]; rfl⟩
  | .bvar _, h => by simp [isWhnfCoreStuck] at h
  | .letE .., h => by simp [isWhnfCoreStuck] at h
  | .proj .., h => by simp [isWhnfCoreStuck] at h
  | .app g a, h => by
    obtain ⟨Fg, hFg⟩ := whnfCore_of_isWhnfCoreStuck c d (isWhnfCoreStuck_app_fn h)
    have hgnl : ∀ ty body mb, g ≠ .lam ty body mb := by
      intro ty body mb heq; subst heq; simp [isWhnfCoreStuck, Expr.getAppFn] at h
    have hiota : iotaRec mode (pureFns mode env Fg) env d (.app g a) = .ok none := by
      unfold iotaRec
      unfold isWhnfCoreStuck at h
      simp only [Expr.getAppFn]
      cases hg : g.getAppFn with
      | const cn us =>
        rw [hg] at h; dsimp only at h ⊢
        rw [mkFEnv_find?] at h
        cases hf : env.find? cn with
        | none => rfl
        | some ci =>
          rw [hf] at h
          cases ci with
          | recInfo cv mI rP rules =>
            dsimp only at h ⊢
            rw [Expr.appSpineLen_zero] at h
            simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
              decide_eq_false_iff_not] at h
            rw [if_neg (by
              rintro ⟨hlen, hus⟩
              rcases h with hne | hgt
              · exact hne hus
              · omega)]
            rfl
          | _ => rfl
      | _ => rfl
    refine ⟨Fg + 1, ?_⟩
    rw [whnfCore_succ, whnfCoreBody.eq_def]
    simp only [Bind.bind, Except.bind]
    have hFg' : (pureFns mode env Fg).whnfCore c d g = .ok g := hFg
    rw [hFg']
    cases g with
    | lam ty body mb => exact absurd rfl (hgnl ty body mb)
    | _ =>
      dsimp only
      rw [hiota]
      rfl

private theorem isWhnfCoreStuck_of_isWhnfStuck {e : Expr md}
    (h : isWhnfStuck (mkFEnv env) e = true) :
    isWhnfCoreStuck (mkFEnv env) e = true := by
  cases e with
  | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | const _ _ | lit _ => rfl
  | bvar _ | letE _ _ _ _ | proj _ _ _ => simp [isWhnfStuck] at h
  | app f a =>
    simp only [isWhnfStuck] at h
    simp only [isWhnfCoreStuck]
    cases hg : Expr.getAppFn f with
    | sort _ | fvar _ _ | forallE _ _ _ | lit _ => rfl
    | const c us =>
      rw [hg] at h; dsimp only at h ⊢
      cases hf : (mkFEnv env).find? c with
      | none => rfl
      | some ci =>
        rw [hf] at h
        cases ci with
        | defnInfo _ _ _ => simp at h
        | recInfo _ _ _ _ => simp at h
        | _ => rfl
    | _ => rw [hg] at h; dsimp only at h; exact nomatch h

private theorem whnf_of_isWhnfStuck (d : Nat) {e : Expr md}
    (h : isWhnfStuck (mkFEnv env) e = true) :
    ∃ F, whnf mode env F d e = .ok e := by
  obtain ⟨F₀, hwc⟩ := whnfCore_of_isWhnfCoreStuck (mode := mode) (env := env) false d
    (isWhnfCoreStuck_of_isWhnfStuck h)
  have hrn : reduceNat (pureFns mode env F₀) env d e = .ok none := by
    cases e with
    | app f₁ b =>
      cases f₁ with
      | const c us =>
        cases us with
        | cons _ _ => rfl
        | nil =>
          unfold isWhnfStuck at h
          simp only [Expr.getAppFn, mkFEnv_find?] at h
          have hnotSucc : c ≠ natSuccName := by
            intro hc; subst hc
            cases hf : env.find? natSuccName with
            | none => rw [hf] at h; simp [natSuccName, roleKey] at h
            | some ci =>
              rw [hf] at h
              cases ci <;> simp [natSuccName, roleKey] at h
          unfold reduceNat
          rw [if_neg (fun hc => hnotSucc hc.1)]
          rfl
      | app f₂ a =>
        cases f₂ with
        | const c us =>
          cases us with
          | cons _ _ => rfl
          | nil =>
            unfold isWhnfStuck at h
            simp only [Expr.getAppFn, mkFEnv_find?] at h
            have hnone : NatBinOp.ofKey? c = none := by
              cases hf : env.find? c with
              | none =>
                rw [hf] at h; dsimp only at h
                cases c with
                | role r =>
                  cases r with
                  | natSucc => simp at h
                  | _ =>
                    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    exact Option.isNone_iff_eq_none.mp h
                | _ => rfl
              | some ci =>
                rw [hf] at h
                cases ci with
                | defnInfo _ _ _ => simp at h
                | recInfo _ _ _ _ => simp at h
                | _ =>
                  dsimp only at h
                  cases c with
                  | role r =>
                    cases r with
                    | natSucc => simp at h
                    | _ =>
                      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      exact Option.isNone_iff_eq_none.mp h
                  | _ => rfl
            obtain ⟨hno, hwf⟩ := NatBinOp.ofKey?_none hnone
            unfold reduceNat
            rw [if_neg (fun hc => hno hc.1), if_neg (fun hc => by rw [hwf] at hc; exact Bool.false_ne_true hc.1)]
            rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  have hunf : unfoldDefinition env e = none := by
    unfold unfoldDefinition
    cases e with
    | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | lit _ => rfl
    | bvar _ | letE _ _ _ _ | proj _ _ _ => simp [isWhnfStuck] at h
    | const c us =>
      unfold isWhnfStuck at h
      rw [mkFEnv_find?] at h
      change (match env.find? c with | _ => _) = none
      cases hf : env.find? c with
      | none => rfl
      | some ci =>
        rw [hf] at h
        cases ci with
        | defnInfo cv v hint =>
          dsimp only at h ⊢
          have hne : us.length ≠ cv.levelParams.length := by simpa using h
          rw [if_neg hne]
        | _ => rfl
    | app f a =>
      unfold isWhnfStuck at h
      simp only [Expr.getAppFn]
      cases hg : Expr.getAppFn f with
      | const c us =>
        rw [hg] at h; dsimp only at h ⊢
        rw [mkFEnv_find?] at h
        cases hf : env.find? c with
        | none => rfl
        | some ci =>
          rw [hf] at h
          cases ci with
          | defnInfo _ _ _ => simp at h
          | _ => rfl
      | _ => rfl
  refine ⟨F₀ + 1, ?_⟩
  rw [whnf_succ, whnfBody.eq_def,
    show whnfLoopFuel = (whnfLoopFuel - 1) + 1 by unfold whnfLoopFuel; rfl,
    whnfLoop, whnfStep]
  simp only [Bind.bind, Except.bind]
  have hwc' : (pureFns mode env F₀).whnfCore false d e = .ok e := hwc
  rw [hwc']
  dsimp only
  rw [hrn]
  dsimp only
  rw [hunf]
  rfl

private theorem memoEI_whnfCoreFull_sim (henv : EnvWF env)
    (hbody : ∀ {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md},
      CSOK mode env s₀ → RelC i e → Expr.WScoped d e →
      SimC mode env s₀ (RelEC d)
        (whnfCoreBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) false d i)
        (whnfCoreBody mode (fueledFns mode env) env false d e))
    {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md}
    (hs : CSOK mode env s₀) (hden : RelC i e) (hw : Expr.WScoped d e) :
    SimC mode env s₀ (RelEC d) ((coreKnotI mode (mkFEnv env) (f + 1)).whnfCore false d i)
      ((fueledFns mode env).whnfCore false d e) := by
  obtain rfl := hden
  have hden : RelC i i := rfl
  have hPure : ∀ (hst : isWhnfCoreStuck (mkFEnv env) i = true) {v' s'},
      (pure i : CheckCM md (Expr md)) s₀ = .ok (v', s') →
      CSOK mode env s' ∧ ∃ v, RelEC d v' v ∧ ∃ F, whnfCore mode env F d i false = .ok v := by
    intro hst v' s' hr
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨F, hF⟩ := whnfCore_of_isWhnfCoreStuck (mode := mode) (env := env) false d hst
    exact ⟨hs, i, ⟨rfl, hw⟩, F, hF⟩
  have hDirect : ∀ {v' s'},
      whnfCoreBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) false d i s₀ = .ok (v', s') →
      CSOK mode env s' ∧ ∃ v, RelEC d v' v ∧ ∃ F, whnfCore mode env F d i false = .ok v := by
    intro v' s' hr
    obtain ⟨hs₁, v, ⟨rfl, hwv⟩, F, hF⟩ := hbody hs hden hw v' s' hr
    rw [whnfCoreBody_atF, ← whnfCore_succ] at hF
    exact ⟨hs₁, v', ⟨rfl, hwv⟩, F + 1, hF⟩
  have hMemo : ∀ {v' s'},
      memoEI (·.whnfCoreC) (fun st mp => { st with whnfCoreC := mp })
        (fun d e => whnfCoreBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) false d e)
        d i s₀ = .ok (v', s') →
      CSOK mode env s' ∧ ∃ v, RelEC d v' v ∧ ∃ F, whnfCore mode env F d i false = .ok v := by
    intro v' s' hr
    simp only [memoEI, Bind.bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
      Except.bind] at hr
    cases hl : s₀.whnfCoreC[i]? with
    | some j =>
      rw [hl] at hr
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hr
      obtain ⟨F, hall⟩ := hs.whnfCoreC i _ hl
      have hrun := hall d hw.to_wscopedB
      exact ⟨hs, j, ⟨rfl, whnfCore_WScoped henv F hrun hw⟩, F, hrun⟩
    | none =>
      rw [hl] at hr
      try dsimp only at hr
      try simp only [StateT.bind] at hr
      cases hb : whnfCoreBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) false d i s₀
          with
      | error err =>
        rw [hb] at hr
        simp only [Bind.bind, Except.bind] at hr
        exact nomatch hr
      | ok pr =>
        obtain ⟨r, s₁⟩ := pr
        rw [hb] at hr
        simp only [Bind.bind, StateT.bind, Except.bind, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure, pure,
          Except.pure, Except.ok.injEq] at hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hr
        obtain ⟨hs₁, v, ⟨rfl, hwv⟩, F, hF⟩ := hbody hs hden hw r s₁ hb
        rw [whnfCoreBody_atF, ← whnfCore_succ] at hF
        have hins := hs₁.insertWhnfCoreC
          ⟨F + 1, fun d' hd' => by
            rw [whnfCore_depth_inv henv (F + 1) hd' hw.to_wscopedB]
            exact hF⟩
        exact ⟨hins, r, ⟨rfl, hwv⟩, F + 1, hF⟩
  intro v' s' hr
  rw [show (coreKnotI mode (mkFEnv env) (f + 1)).whnfCore false d i =
    memoWhnfCoreFullI
      (fun d e => whnfCoreBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) false d e)
      d i from rfl] at hr
  unfold memoWhnfCoreFullI at hr
  cases i with
  | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | const _ _ | lit _ =>
    exact hPure rfl hr
  | app g a =>
    dsimp only at hr
    cases hgf : Expr.getAppFn g with
    | sort _ | fvar _ _ | forallE _ _ _ | lit _ =>
      rw [hgf] at hr
      exact hPure (by simp [isWhnfCoreStuck, hgf]) hr
    | const _ _ =>
      rw [hgf] at hr
      exact hDirect hr
    | _ =>
      rw [hgf] at hr
      exact hMemo hr
  | proj _ _ _ => exact hMemo hr
  | bvar _ | letE _ _ _ _ => exact hDirect hr

private theorem memoEI_whnfCoreCheap_sim (_henv : EnvWF env)
    (hbody : ∀ {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md},
      CSOK mode env s₀ → RelC i e → Expr.WScoped d e →
      SimC mode env s₀ (RelEC d)
        (whnfCoreBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) true d i)
        (whnfCoreBody mode (fueledFns mode env) env true d e))
    {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md}
    (hs : CSOK mode env s₀) (hden : RelC i e) (hw : Expr.WScoped d e) :
    SimC mode env s₀ (RelEC d) ((coreKnotI mode (mkFEnv env) (f + 1)).whnfCore true d i)
      ((fueledFns mode env).whnfCore true d e) := by
  obtain rfl := hden
  have hden : RelC i i := rfl
  have hPure : ∀ (hst : isWhnfCoreStuck (mkFEnv env) i = true) {v' s'},
      (pure i : CheckCM md (Expr md)) s₀ = .ok (v', s') →
      CSOK mode env s' ∧ ∃ v, RelEC d v' v ∧ ∃ F, whnfCore mode env F d i true = .ok v := by
    intro hst v' s' hr
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨F, hF⟩ := whnfCore_of_isWhnfCoreStuck (mode := mode) (env := env) true d hst
    exact ⟨hs, i, ⟨rfl, hw⟩, F, hF⟩
  have hDirect : ∀ {v' s'},
      whnfCoreBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) true d i s₀ = .ok (v', s') →
      CSOK mode env s' ∧ ∃ v, RelEC d v' v ∧ ∃ F, whnfCore mode env F d i true = .ok v := by
    intro v' s' hr
    obtain ⟨hs₁, v, ⟨rfl, hwv⟩, F, hF⟩ := hbody hs hden hw v' s' hr
    rw [whnfCoreBody_atF, ← whnfCore_succ] at hF
    exact ⟨hs₁, v', ⟨rfl, hwv⟩, F + 1, hF⟩
  intro v' s' hr
  rw [show (coreKnotI mode (mkFEnv env) (f + 1)).whnfCore true d i =
    memoWhnfCoreCheapI
      (fun d e => whnfCoreBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) true d e)
      d i from rfl] at hr
  unfold memoWhnfCoreCheapI at hr
  cases i with
  | sort _ | fvar _ _ | forallE _ _ _ | lam _ _ _ | const _ _ | lit _ =>
    exact hPure rfl hr
  | app g a =>
    dsimp only at hr
    cases hgf : Expr.getAppFn g with
    | sort _ | fvar _ _ | forallE _ _ _ | lit _ =>
      rw [hgf] at hr
      exact hPure (by simp [isWhnfCoreStuck, hgf]) hr
    | _ =>
      rw [hgf] at hr
      exact hDirect hr
  | _ => exact hDirect hr

theorem memoEI_whnfCore_sim (henv : EnvWF env)
    (hbody : ∀ {c : Bool} {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md},
      CSOK mode env s₀ → RelC i e → Expr.WScoped d e →
      SimC mode env s₀ (RelEC d)
        (whnfCoreBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) c d i)
        (whnfCoreBody mode (fueledFns mode env) env c d e))
    {c : Bool} {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md}
    (hs : CSOK mode env s₀) (hden : RelC i e) (hw : Expr.WScoped d e) :
    SimC mode env s₀ (RelEC d) ((coreKnotI mode (mkFEnv env) (f + 1)).whnfCore c d i)
      ((fueledFns mode env).whnfCore c d e) := by
  cases c
  · exact memoEI_whnfCoreFull_sim henv hbody hs hden hw
  · exact memoEI_whnfCoreCheap_sim henv hbody hs hden hw

theorem memoEI_whnf_sim (henv : EnvWF env)
    (hbody : ∀ {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md},
      CSOK mode env s₀ → RelC i e → Expr.WScoped d e →
      SimC mode env s₀ (RelEC d)
        (whnfBodyI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i)
        (whnfBody (fueledFns mode env) env d e))
    {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md}
    (hs : CSOK mode env s₀) (hden : RelC i e) (hw : Expr.WScoped d e) :
    SimC mode env s₀ (RelEC d) ((coreKnotI mode (mkFEnv env) (f + 1)).whnf d i)
      ((fueledFns mode env).whnf d e) := by
  obtain rfl := hden
  have hden : RelC i i := rfl
  intro v' s' hr
  rw [show (coreKnotI mode (mkFEnv env) (f + 1)).whnf d i =
    memoWhnfI (mkFEnv env)
      (fun d e => whnfBodyI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d e)
      d i from rfl] at hr
  unfold memoWhnfI at hr
  by_cases hst : isWhnfStuck (mkFEnv env) i = true
  · rw [if_pos hst] at hr
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨F, hF⟩ := whnf_of_isWhnfStuck (mode := mode) (env := env) d hst
    exact ⟨hs, i, ⟨rfl, hw⟩, F, hF⟩
  · rw [if_neg hst] at hr
    simp only [memoEI, Bind.bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
      Except.bind] at hr
    cases hl : s₀.whnfC[i]? with
    | some j =>
      rw [hl] at hr
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hr
      obtain ⟨F, hall⟩ := hs.whnfC i _ hl
      have hrun := hall d hw.to_wscopedB
      exact ⟨hs, j, ⟨rfl, whnf_WScoped henv F hrun hw⟩, F, hrun⟩
    | none =>
      rw [hl] at hr
      try dsimp only at hr
      try simp only [StateT.bind] at hr
      cases hb : whnfBodyI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i s₀ with
      | error err =>
        rw [hb] at hr
        simp only [Bind.bind, Except.bind] at hr
        exact nomatch hr
      | ok pr =>
        obtain ⟨r, s₁⟩ := pr
        rw [hb] at hr
        simp only [Bind.bind, Except.bind, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure, pure,
          Except.pure, Except.ok.injEq] at hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hr
        obtain ⟨hs₁, v, ⟨rfl, hwv⟩, F, hF⟩ := hbody hs hden hw r s₁ hb
        rw [whnfBody_atF] at hF
        rw [← whnf_succ] at hF
        have hins := hs₁.insertWhnfC
          ⟨F + 1, fun d' hd' => by
            rw [whnf_depth_inv henv (F + 1) hd' hw.to_wscopedB]
            exact hF⟩
        exact ⟨hins, r, ⟨rfl, hwv⟩, F + 1, hF⟩

theorem memoEI_infer_sim (henv : EnvWF env)
    (hbody : ∀ {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md},
      CSOK mode env s₀ → RelC i e → Expr.WScoped d e →
      SimC mode env s₀ (RelEC d)
        (inferBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i)
        (inferBody mode (fueledFns mode env) env d e))
    {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md}
    (hs : CSOK mode env s₀) (hden : RelC i e) (hw : Expr.WScoped d e) :
    SimC mode env s₀ (RelEC d) ((coreKnotI mode (mkFEnv env) (f + 1)).infer d i)
      ((fueledFns mode env).infer d e) := by
  obtain rfl := hden
  have hden : RelC i i := rfl
  intro v' s' hr
  rw [show (coreKnotI mode (mkFEnv env) (f + 1)).infer d i =
    memoInferI (·.inferC) (fun st mp => { st with inferC := mp })
      (fun d e => inferBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d e)
      d i from rfl] at hr
  have hmem :
      (match i with | .sort _ | .fvar .. => True | _ => False) ∨
      memoInferI (·.inferC) (fun st mp => { st with inferC := mp })
        (fun d e => inferBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d e) d i =
      memoEI (·.inferC) (fun st mp => { st with inferC := mp })
        (fun d e => inferBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d e) d i := by
    cases i <;> first | exact Or.inl trivial | exact Or.inr rfl
  rcases hmem with hatom | hmemo
  · have hr' : inferBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i s₀ = .ok (v', s') := by
      cases i with
      | sort _ | fvar _ _ => exact hr
      | bvar _ | const _ _ | lit _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ => cases hatom
    obtain ⟨hs₁, v, ⟨rfl, hwv⟩, F, hF⟩ := hbody hs hden hw v' s' hr'
    rw [inferBody_atF] at hF
    rw [← inferTypeCore_succ] at hF
    exact ⟨hs₁, v', ⟨rfl, hwv⟩, F + 1, hF⟩
  · rw [hmemo] at hr
    simp only [memoEI, Bind.bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
      Except.bind] at hr
    cases hl : s₀.inferC[i]? with
    | some j =>
      rw [hl] at hr
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hr
      obtain ⟨F, hall⟩ := hs.inferC i _ hl
      have hrun := hall d hw.to_wscopedB
      exact ⟨hs, j,
        ⟨rfl, inferTypeCore_WScoped henv F hrun hw⟩, F, hrun⟩
    | none =>
      rw [hl] at hr
      try dsimp only at hr
      try simp only [StateT.bind] at hr
      cases hb : inferBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i s₀ with
      | error err =>
        rw [hb] at hr
        simp only [Bind.bind, Except.bind] at hr
        exact nomatch hr
      | ok pr =>
        obtain ⟨r, s₁⟩ := pr
        rw [hb] at hr
        simp only [Bind.bind, Except.bind, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure, pure,
          Except.pure, Except.ok.injEq] at hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hr
        obtain ⟨hs₁, v, ⟨rfl, hwv⟩, F, hF⟩ := hbody hs hden hw r s₁ hb
        rw [inferBody_atF] at hF
        rw [← inferTypeCore_succ] at hF
        have hins := hs₁.insertInferC
          ⟨F + 1, fun d' hd' => by
            rw [inferTypeCore_depth_inv henv (F + 1) hd' hw.to_wscopedB]
            exact hF⟩
        exact ⟨hins, r, ⟨rfl, hwv⟩, F + 1, hF⟩

/-- The io memo-wrapper step (task #172 B4), **at the gated mode**:
the slot is the io body under its own memo (`CState.inferIOC`); a hit
consumes the io clause, a miss runs the io body walk and re-inserts in
depth-universal form through `inferTypeIO_depth_inv`. -/
theorem memoEI_inferIO_sim (hgb : mode.betaGate = true) (henv : EnvWF env)
    (hbody : ∀ {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md},
      CSOK mode env s₀ → RelC i e → Expr.WScoped d e →
      SimC mode env s₀ (RelEC d)
        (inferBodyIOI mode
          (CoreFnsI.ioView (coreKnotI mode (mkFEnv env) f)) (mkFEnv env) d i)
        (inferBodyIO mode (CoreFns.ioView (fueledFns mode env)) env d e))
    {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md}
    (hs : CSOK mode env s₀) (hden : RelC i e) (hw : Expr.WScoped d e) :
    SimC mode env s₀ (RelEC d)
      ((coreKnotI mode (mkFEnv env) (f + 1)).inferIO d i)
      ((fueledFns mode env).inferIO d e) := by
  obtain rfl := hden
  have hden : RelC i i := rfl
  intro v' s' hr
  have hslot : (coreKnotI mode (mkFEnv env) (f + 1)).inferIO =
      memoInferI (·.inferIOC) (fun st mp => { st with inferIOC := mp })
        (fun d e => inferBodyIOI mode
          (CoreFnsI.ioView (coreKnotI mode (mkFEnv env) f)) (mkFEnv env)
          d e) := by
    rfl
  rw [hslot] at hr
  have hmem :
      (match i with | .sort _ | .fvar .. => True | _ => False) ∨
      memoInferI (·.inferIOC) (fun st mp => { st with inferIOC := mp })
        (fun d e => inferBodyIOI mode
          (CoreFnsI.ioView (coreKnotI mode (mkFEnv env) f)) (mkFEnv env) d e) d i =
      memoEI (·.inferIOC) (fun st mp => { st with inferIOC := mp })
        (fun d e => inferBodyIOI mode
          (CoreFnsI.ioView (coreKnotI mode (mkFEnv env) f)) (mkFEnv env) d e) d i := by
    cases i <;> first | exact Or.inl trivial | exact Or.inr rfl
  rcases hmem with hatom | hmemo
  · have hr' : inferBodyIOI mode (CoreFnsI.ioView (coreKnotI mode (mkFEnv env) f)) (mkFEnv env) d i s₀ = .ok (v', s') := by
      cases i with
      | sort _ | fvar _ _ => exact hr
      | bvar _ | const _ _ | lit _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ => cases hatom
    obtain ⟨hs₁, v, ⟨rfl, hwv⟩, F, hF⟩ := hbody hs hden hw v' s' hr'
    rw [inferBodyIO_atF] at hF
    rw [show inferBodyIO mode (CoreFns.ioView (pureFns mode env F)) env d i
        = inferTypeIO mode env (F + 1) d i from by
      rw [inferTypeIO_succ, hgb]; simp only [↓reduceIte]] at hF
    exact ⟨hs₁, v', ⟨rfl, hwv⟩, F + 1, hF⟩
  · rw [hmemo] at hr
    simp only [memoEI, Bind.bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
      Except.bind] at hr
    cases hl : s₀.inferIOC[i]? with
    | some j =>
      rw [hl] at hr
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hr
      obtain ⟨F, hall⟩ := hs.inferIOC i _ hl
      have hrun := hall d hw.to_wscopedB
      exact ⟨hs, j,
        ⟨rfl, inferTypeIO_WScoped henv F hrun hw⟩, F, hrun⟩
    | none =>
      rw [hl] at hr
      try dsimp only at hr
      try simp only [StateT.bind] at hr
      cases hb : inferBodyIOI mode
          (CoreFnsI.ioView (coreKnotI mode (mkFEnv env) f)) (mkFEnv env) d i
          s₀ with
      | error err =>
        rw [hb] at hr
        simp only [Bind.bind, Except.bind] at hr
        exact nomatch hr
      | ok pr =>
        obtain ⟨r, s₁⟩ := pr
        rw [hb] at hr
        simp only [Bind.bind, Except.bind, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure, pure,
          Except.pure, Except.ok.injEq] at hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hr
        obtain ⟨hs₁, v, ⟨rfl, hwv⟩, F, hF⟩ := hbody hs hden hw r s₁ hb
        rw [inferBodyIO_atF] at hF
        rw [show inferBodyIO mode (CoreFns.ioView (pureFns mode env F)) env d i
            = inferTypeIO mode env (F + 1) d i from by
          rw [inferTypeIO_succ, hgb]; simp only [↓reduceIte]] at hF
        have hins := hs₁.insertInferIOC
          ⟨F + 1, fun d' hd' => by
            rw [inferTypeIO_depth_inv henv (F + 1) hd' hw.to_wscopedB]
            exact hF⟩
        exact ⟨hins, r, ⟨rfl, hwv⟩, F + 1, hF⟩

theorem memoEI_annotate_sim (henv : EnvWF env)
    (hbody : ∀ {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md},
      CSOK mode env s₀ → RelC i e → Expr.WScoped d e →
      SimC mode env s₀ (RelEC d)
        (annotateBodyI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i)
        (annotateBody (fueledFns mode env) env d e))
    {s₀ : CState md} {d : Nat} {i : Expr md} {e : Expr md}
    (hs : CSOK mode env s₀) (hden : RelC i e) (hw : Expr.WScoped d e) :
    SimC mode env s₀ (RelEC d) ((coreKnotI mode (mkFEnv env) (f + 1)).annotate d i)
      ((fueledFns mode env).annotate d e) := by
  obtain rfl := hden
  have hden : RelC i i := rfl
  intro v' s' hr
  rw [show (coreKnotI mode (mkFEnv env) (f + 1)).annotate d i =
    memoAnnotI (mkFEnv env)
      (fun d e => annotateBodyI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d e)
      d i from rfl] at hr
  have hmem :
      (match i with | .bvar _ | .fvar .. | .sort _ | .const .. | .lit _ => True | _ => False) ∨
      memoAnnotI (mkFEnv env)
        (fun d e => annotateBodyI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d e) d i =
      memoEI (·.annotC) (fun st mp => { st with annotC := mp })
        (fun d e => annotateBodyI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d e) d i := by
    cases i <;> first | exact Or.inl trivial | exact Or.inr rfl
  rcases hmem with hatom | hmemo
  · have hr' : annotateBodyI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i s₀ = .ok (v', s') := by
      cases i with
      | bvar _ | fvar _ _ | sort _ | const _ _ => exact hr
      | lit l => cases l <;> exact hr
      | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ => cases hatom
    obtain ⟨hs₁, v, ⟨rfl, hwv⟩, F, hF⟩ := hbody hs hden hw v' s' hr'
    rw [annotateBody_atF] at hF
    rw [← annotateCore_succ] at hF
    exact ⟨hs₁, v', ⟨rfl, hwv⟩, F + 1, hF⟩
  · rw [hmemo] at hr
    simp only [memoEI, Bind.bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
      Except.bind] at hr
    cases hl : s₀.annotC[i]? with
    | some j =>
      rw [hl] at hr
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hr
      obtain ⟨F, hall⟩ := hs.annotC i _ hl
      have hrun := hall d hw.to_wscopedB
      exact ⟨hs, j,
        ⟨rfl, annotateCore_WScoped F _ hrun hw⟩, F, hrun⟩
    | none =>
      rw [hl] at hr
      try dsimp only at hr
      try simp only [StateT.bind] at hr
      cases hb : annotateBodyI (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i s₀
          with
      | error err =>
        rw [hb] at hr
        simp only [Bind.bind, Except.bind] at hr
        exact nomatch hr
      | ok pr =>
        obtain ⟨r, s₁⟩ := pr
        rw [hb] at hr
        simp only [Bind.bind, Except.bind, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure, pure,
          Except.pure, Except.ok.injEq] at hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hr
        obtain ⟨hs₁, v, ⟨rfl, hwv⟩, F, hF⟩ := hbody hs hden hw r s₁ hb
        rw [annotateBody_atF] at hF
        rw [← annotateCore_succ] at hF
        have hins := hs₁.insertAnnotC
          ⟨F + 1, fun d' hd' => by
            rw [annotateCore_depth_inv henv (F + 1) hd' hw.to_wscopedB]
            exact hF⟩
        exact ⟨hins, r, ⟨rfl, hwv⟩, F + 1, hF⟩

theorem memoBI_defeq_sim (henv : EnvWF env)
    (hbody : ∀ {s₀ : CState md} {d : Nat} {i j : Expr md} {a b : Expr md},
      CSOK mode env s₀ → RelC i a → RelC j b →
      Expr.WScoped d a → Expr.WScoped d b →
      SimC mode env s₀ RelVC
        (defeqBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i j)
        (defeqBody mode (fueledFns mode env) env d a b))
    {s₀ : CState md} {d : Nat} {i j : Expr md} {a b : Expr md}
    (hs : CSOK mode env s₀) (hdena : RelC i a) (hdenb : RelC j b)
    (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    SimC mode env s₀ RelVC ((coreKnotI mode (mkFEnv env) (f + 1)).defeq d i j)
      ((fueledFns mode env).defeq d a b) := by
  obtain rfl := hdena
  obtain rfl := hdenb
  have hdena : RelC i i := rfl
  have hdenb : RelC j j := rfl
  intro v' s' hr
  rw [show (coreKnotI mode (mkFEnv env) (f + 1)).defeq d i j =
    memoDefeqI
      (fun d i j => defeqBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i j)
      d i j from rfl] at hr
  by_cases heq : (i == j) = true
  · have hr' : defeqBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i j s₀ = .ok (v', s') := by
      unfold memoDefeqI at hr
      unfold defeqBodyI
      simp only [heq, ↓reduceIte] at hr ⊢
      exact hr
    obtain ⟨hs₁, v, hrv, F, hF⟩ := hbody hs hdena hdenb hwa hwb v' s' hr'
    rw [defeqBody_atF] at hF
    rw [← isDefEqCore_succ] at hF
    exact ⟨hs₁, v, hrv, F + 1, hF⟩
  · unfold memoDefeqI at hr
    rw [if_neg heq] at hr
    simp only [memoBI, Bind.bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
      Except.bind] at hr
    cases hl : s₀.defeqC[((i, j) : Expr md × Expr md)]? with
    | some r =>
      rw [hl] at hr
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hr
      obtain ⟨F, hall⟩ := hs.defeqC i j _ hl
      exact ⟨hs, r, rfl, F, hall d hwa.to_wscopedB hwb.to_wscopedB⟩
    | none =>
      rw [hl] at hr
      try dsimp only at hr
      try simp only [StateT.bind] at hr
      cases hb : defeqBodyI mode (coreKnotI mode (mkFEnv env) f) (mkFEnv env) d i j s₀
          with
      | error err =>
        rw [hb] at hr
        simp only [Bind.bind, Except.bind] at hr
        exact nomatch hr
      | ok pr =>
        obtain ⟨r, s₁⟩ := pr
        rw [hb] at hr
        simp only [Bind.bind, Except.bind, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure, pure,
          Except.pure, Except.ok.injEq] at hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hr
        obtain ⟨hs₁, v, hrv, F, hF⟩ := hbody hs hdena hdenb hwa hwb r s₁ hb
        rw [defeqBody_atF] at hF
        rw [← isDefEqCore_succ] at hF
        obtain rfl : r = v := hrv
        have hins := hs₁.insertDefeqC
          ⟨F + 1, fun d' hda' hdb' => by
            rw [isDefEqCore_depth_inv henv (F + 1) hda' hdb'
              hwa.to_wscopedB hwb.to_wscopedB]
            exact hF⟩
        exact ⟨hins, r, rfl, F + 1, hF⟩

end Wrappers

/-! ## The knot induction -/

/-- Port of `ssimI`: the cached knot simulates the fueled families at
every fuel.  The wrapper steps tie each entry point at `f + 1` to the
body walks at `f`, which consume the simulation at `f` as their
induction hypothesis. -/
theorem ssimC (hμ : mode.verifiedChecks = true) (env : Env md) (henv : EnvWF env) : ∀ f, SSimC mode env f
  | 0 => ssimC_zero env
  | f + 1 =>
    { whnfCore := fun hs hden hw =>
        memoEI_whnfCore_sim henv
          (fun hs' hden' hw' =>
            whnfCoreBodyC_sim hμ (ssimC hμ env henv f) henv hs' hden' hw')
          hs hden hw
      whnf := fun hs hden hw =>
        memoEI_whnf_sim henv
          (fun hs' hden' hw' =>
            whnfBodyC_sim (ssimC hμ env henv f) henv hs' hden' hw')
          hs hden hw
      infer := fun hs hden hw =>
        memoEI_infer_sim henv
          (fun hs' hden' hw' =>
            inferBodyC_sim (ssimC hμ env henv f) henv hs' hden' hw')
          hs hden hw
      defeq := fun hs hdena hdenb hwa hwb =>
        memoBI_defeq_sim henv
          (fun hs' hdena' hdenb' hwa' hwb' =>
            defeqBodyC_sim hμ (ssimC hμ env henv f) henv hs' hdena' hdenb'
              hwa' hwb')
          hs hdena hdenb hwa hwb
      annotate := fun hs hden hw =>
        memoEI_annotate_sim henv
          (fun hs' hden' hw' =>
            annotateBodyC_sim (ssimC hμ env henv f) henv hs' hden' hw')
          hs hden hw
      inferIO := fun {s₀} {d} {i} {e} hs hden hw => by
        -- the io slot (task #172 B4): the cached knot's slot is the io
        -- body at every mode (`CheckMode.ioGate`), the spec's at the
        -- gated mode — which every verified mode is
        -- (`betaGate_of_verifiedChecks`, task #185; the gate-off arm
        -- that used to sit here, with the spec's `inferTypeIO_off`
        -- collapse, is not an instance of this tower any more)
        have hgb : mode.betaGate = true := betaGate_of_verifiedChecks hμ
        exact memoEI_inferIO_sim hgb henv
          (fun hs' hden' hw' =>
            inferBodyIOC_sim hμ hgb (ssimC hμ env henv f) henv hs' hden' hw')
          hs hden hw }

end Ix.Kernel.Cached

module

public import IxCK.ConIx.Verify.NbERedSound2a
import all IxCK.Kernel.Verify.NativeTypes
import all IxCK.Kernel.Verify.Level

@[expose] public section

/-!
# Mutual Step Soundness for `NbERed` — Part 2b (`IxCK.ConIx.Verify.NbERedSound2b`)

Layer 3c-2 of the formal ZFC model soundness proof for the zero-translation `Ix 0.7`
NbE + Proof-Blanking engine (`NbERed.lean`):
1. Small helper lemmas for `nbeIotaRec`, `nbeWhnfBetaSpine`, `nbeWhnfCoreStep`, `nbeWhnfCore`.
2. Step lemmas 19–22:
   - `step_nbeIotaRec`
   - `step_nbeWhnfBetaSpine`
   - `step_nbeWhnfCoreStep`
   - `step_nbeWhnfCore`

All 29 mutual step lemmas split cleanly across `NbERedSound1` (1–14), `NbERedSound2a` (15–18),
`NbERedSound2b` (19–22), and `NbERedSound` (23–29 + master induction + public theorems),
keeping every module `< 4s` build time and `< 2 GiB` Peak RSS!
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.Kernel (Mode Key Role Level LevelParam Literal BinderMeta PropWhen ReducibilityHint
  Expr ConstantVal ConstantInfo IndCaps RecRule RecRuleFire ProjEntry ProjTable
  Env EnvExt StoreClosed EnvWF
  HExpr HConstantVal HConstInfo HRecRule HRecRuleFire HProjEntry HProjTable FinalHEnv
  HIotaRecHead HIotaMajorRule HAppSpine HAppSpineRev HAppSpineArr HBetaPeelStep HConstHead
  FinalHEnvAgree HEnvAgree RecCtorsResolved NatOpGuardInv
  hexprEqFO levelEqFO levelListEqFO keyEqArr keyEqFO
  fvarBoundDeep
  hIsSmallMeta hAllBVarClosed hGetAppFn hGetAppArgs hNumArgs hEqInstListClosed
  hCollectAppSpineAcc hCollectAppSpineRev
  hCollectAppSpineArr hExprAsConst? hExprAsForall? hExprAsLam? hExprAsStrLit?
  hExprIsLam hExprNeedsWhnfCore hHeadIsProj hListRevFast hArrRevToList hArrSliceToList
  hArrRevDropFwdToList hPeelBetaNever hPeelBetaNeverArr hSlotsNever hPiResidual
  hRecRuleK hRecRuleFireIsInert hIotaMajorRule hRecFireComparands hRecHead hRecHeadArr
  hClassifyLit hClassifyProjHead hNatAddSuccStep hLitToCtorIfNat
  findRecRuleByCtor recFireComparands piResidual
  hexprEqFO_toExpr keyEqArr_sound
  hGetAppArgs_spec hAllBVarClosed_iff hPiResidual_spec
  hCollectAppSpineArr_spec hCollectAppSpineRev_spec hCollectAppSpineAcc_spec
  hListRevFast_eq hArrRevToList_eq hArrSliceToList_eq hArrRevDropFwdToList_eq
  hPeelBetaNeverArr_eq
  certs_of_hSlotsNever certs_of_hSlotsNever_instLevelParams
  constsResolve_piResidual constsResolve_getAppFn constsResolve_getAppArgs
  constsResolve_mkAppN constsResolve_instantiateList)
open Ix.Kernel.Rules (Grade Red DefEq DefEqList Infer Certs FireSem)
open Ix.ConIx

local instance (priority := high) instBEqU8NbER2b : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32NbER2b : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64NbER2b : BEq UInt64 := ⟨beqU64⟩

section MutualSteps2b

variable {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
  {lps : List LevelParam} {tLim fuel : Nat}

/-! ## Section 1: Small Helpers for `iotaRec` / `whnfBetaSpine` / `whnfCoreStep` / `whnfCore` -/

private theorem findRecRuleByCtor_eq_find?_nbe (cj : Key .anon) :
    ∀ rules : List (RecRule .anon),
      findRecRuleByCtor cj rules = rules.find? (fun r' => r'.ctor == cj)
  | [] => rfl
  | r :: rest => by
    simp only [findRecRuleByCtor, Ix.Kernel.keyEqFO_eq, List.find?_cons]
    cases r.ctor == cj with
    | true => rfl
    | false => exact findRecRuleByCtor_eq_find?_nbe cj rest

private theorem hRecRule_compareParams_eq_nbe (rl : HRecRule .anon) :
    rl.toRecRule.compareParams = rl.compareParams := by
  cases rl with | mk _ _ _ fire _ _ _ _ => cases fire <;> rfl

private theorem red_mkAppN_fn_nbe {env : Env .anon} {d : Nat} {f₁ f₂ : Expr .anon}
    (h : Red env d f₁ f₂) : ∀ xs : List (Expr .anon),
      Red env d (Expr.mkAppN f₁ xs) (Expr.mkAppN f₂ xs)
  | [] => h
  | _ :: xs => red_mkAppN_fn_nbe (.appFn h) xs

private theorem getAppFn_mkAppN_const_nbe (c : Key .anon) (us : List Level) :
    ∀ xs : List (Expr .anon), (Expr.mkAppN (.const c us) xs).getAppFn = .const c us
  | [] => rfl
  | x :: xs => by
    have h0 : ∀ (f : Expr .anon) (ys : List (Expr .anon)),
        (Expr.mkAppN f ys).getAppFn = f.getAppFn := by
      intro f ys; induction ys generalizing f with
      | nil => rfl
      | cons y ys ihy => exact ihy (.app f y)
    exact h0 (.app (.const c us) x) xs

private theorem getAppArgs_mkAppN_const_nbe (c : Key .anon) (us : List Level) :
    ∀ xs : List (Expr .anon), (Expr.mkAppN (.const c us) xs).getAppArgs = xs := by
  have h0 : ∀ (f : Expr .anon) (ys : List (Expr .anon)),
      (Expr.mkAppN f ys).getAppArgs = f.getAppArgs ++ ys := by
    intro f ys; induction ys generalizing f with
    | nil => simp [Expr.mkAppN]
    | cons y ys ihy =>
      simp only [Expr.mkAppN, ihy (.app f y), Expr.getAppArgs, List.append_assoc,
        List.singleton_append]
  intro xs; rw [h0]; rfl

private theorem nbeLetHead?_none_getAppFn {lts : NbELetStore} {e : HExpr .anon}
    (he : e.Wf) (h : nbeLetHead? lts e = none) :
    ∀ idx ty, e.toExpr.getAppFn = .fvar idx ty → lts.getVal? idx = none := by
  intro idx ty hfn
  unfold nbeLetHead? at h
  by_cases hlt : Nat.blt (HExpr.fvarBound e) nbeLetFVarBase = true
  · have hfb : fvarBoundDeep e.toExpr < nbeLetFVarBase := he.fvarBound_eq ▸ nat_lt_of_blt_eq_true_nbe hlt
    have hfnLe : fvarBoundDeep e.toExpr.getAppFn ≤ fvarBoundDeep e.toExpr :=
      fvarBoundDeep_getAppFn_le (Nat.le_refl _)
    rw [hfn] at hfnLe; dsimp only [fvarBoundDeep] at hfnLe
    exact expandLets_getVal_none_of_lt_base lts (by omega)
  · rw [ite_eq_right hlt] at h
    rw [← hGetAppFn_toExpr] at hfn
    cases hg : hGetAppFn e with
    | fvar _ _ i t =>
      rw [hg] at h hfn
      dsimp only [HExpr.toExpr] at hfn
      obtain ⟨rfl, _⟩ := Expr.fvar.inj hfn
      dsimp only at h
      cases hv : lts.getVal? i with
      | none => rfl
      | some v => rw [hv] at h; exact nomatch h
    | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _ | lam _ _ _ _ _
    | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
      rw [hg] at hfn; exact nomatch hfn

private theorem hExprAsLam?_eq_some_nbe {e : HExpr .anon} {p : Ix.Kernel.HBinderParts .anon}
    (h : hExprAsLam? e = some p) :
    ∃ hh mm, e = .lam hh mm p.ty p.body p.bmeta := by
  cases e with
  | lam hh mm ty body mb =>
    dsimp only [hExprAsLam?] at h; obtain rfl := Option.some.inj h; exact ⟨hh, mm, rfl⟩
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact nomatch h

private theorem hExprAsConst?_eq_some_nbe {e : HExpr .anon} {hd : HConstHead .anon}
    (h : hExprAsConst? e = some hd) : e.toExpr = .const hd.name hd.levels := by
  cases e with
  | const _ _ n us =>
    dsimp only [hExprAsConst?] at h; obtain rfl := Option.some.inj h; rfl
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact nomatch h

private theorem expandLets_instList_closed {env : Env .anon} {lps : List LevelParam}
    {lts : NbELetStore} (hli : NbELetInv env lps lts) {vs : List (HExpr .anon)}
    (hvs : ∀ v ∈ vs, v.toExpr.letsBelow lts.count.toNat ∧ v.toExpr.bvarBound = 0)
    (e : Expr .anon) (k : Nat) :
    expandLets lts (e.instantiateList (vs.map HExpr.toExpr) k) =
      (expandLets lts e).instantiateList (vs.map (fun v => expandLets lts v.toExpr)) k := by
  rw [expandLets_instantiateList hli (fun y hy => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    exact ⟨expandLets_bvarBound_zero hli (hvs v hv).1 (hvs v hv).2, (hvs v hv).2⟩), List.map_map]; rfl

private theorem getD_reverse_projH_nbe {argsRev : List (HExpr .anon)} {nP nF i : Nat}
    (hlen : argsRev.length = nP + nF) (hilt : i < nF) :
    argsRev.getD (nF - 1 - i) HExpr.dummy ∈ argsRev ∧
    (argsRev.getD (nF - 1 - i) HExpr.dummy).toExpr =
      (argsRev.reverse.map HExpr.toExpr).getD (nP + i) (.bvar 0) := by
  have hidx1 : nF - 1 - i < argsRev.length := by omega
  have hidx2 : nP + i < (argsRev.reverse.map HExpr.toExpr).length := by
    rw [List.length_map, List.length_reverse]; omega
  have heq : argsRev.getD (nF - 1 - i) HExpr.dummy = argsRev[nF - 1 - i]'hidx1 := by
    simp [List.getD, List.getElem?_eq_getElem hidx1]
  refine ⟨heq ▸ List.getElem_mem hidx1, ?_⟩
  rw [heq]
  simp only [List.getD, List.getElem?_eq_getElem hidx2, Option.getD_some,
    List.getElem_map, List.getElem_reverse]
  have hsub : argsRev.length - 1 - (nP + i) = nF - 1 - i := by omega
  simp only [hsub]

private theorem expandLets_getD_reverse_projH {lts : NbELetStore}
    {argsRev : List (HExpr .anon)} {nP nF i : Nat}
    (hlen : argsRev.length = nP + nF) (hilt : i < nF) :
    argsRev.getD (nF - 1 - i) HExpr.dummy ∈ argsRev ∧
    expandLets lts (argsRev.getD (nF - 1 - i) HExpr.dummy).toExpr =
      (argsRev.reverse.map (fun a => expandLets lts a.toExpr)).getD (nP + i) (.bvar 0) := by
  have hidx1 : nF - 1 - i < argsRev.length := by omega
  have hidx2 : nP + i < (argsRev.reverse.map (fun a => expandLets lts a.toExpr)).length := by
    rw [List.length_map, List.length_reverse]; omega
  have heq : argsRev.getD (nF - 1 - i) HExpr.dummy = argsRev[nF - 1 - i]'hidx1 := by
    simp [List.getD, List.getElem?_eq_getElem hidx1]
  refine ⟨heq ▸ List.getElem_mem hidx1, ?_⟩
  rw [heq]
  simp only [List.getD, List.getElem?_eq_getElem hidx2, Option.getD_some,
    List.getElem_map, List.getElem_reverse]
  have hsub : argsRev.length - 1 - (nP + i) = nF - 1 - i := by omega
  simp only [hsub]

private theorem mkAppN_letsBelow_nbe {n : Nat} :
    ∀ (f : Expr .anon) (xs : List (Expr .anon)),
      f.letsBelow n → (∀ x ∈ xs, x.letsBelow n) → (Expr.mkAppN f xs).letsBelow n
  | _, [], hf, _ => hf
  | f, x :: xs, hf, hxs =>
    mkAppN_letsBelow_nbe (.app f x) xs ⟨hf, hxs x (List.mem_cons_self ..)⟩
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

private theorem list_getD_map_eq {α β : Type} (f : α → β) (xs : List α) (i : Nat)
    (d₁ : α) (d₂ : β) (hi : i < xs.length) :
    (xs.map f).getD i d₂ = f (xs.getD i d₁) := by
  have hi' : i < (xs.map f).length := by rw [List.length_map]; exact hi
  simp [List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']

private theorem hExprAsStrLit?_eq_some_nbe {e : HExpr .anon} {s : String}
    (h : hExprAsStrLit? e = some s) : ∃ hh mm, e = .lit hh mm (.strVal s) := by
  cases e with
  | lit hh mm l =>
    cases l with
    | strVal s' =>
      dsimp only [hExprAsStrLit?] at h; obtain rfl := Option.some.inj h; exact ⟨hh, mm, rfl⟩
    | natVal _ => exact nomatch h
  | _ => exact nomatch h

private theorem hClassifyLit_strExpand {e : HExpr .anon} {s : String}
    (h : hClassifyLit e = .strExpand s) : ∃ hh mm, e = .lit hh mm (.strVal s) := by
  cases e with
  | lit hh mm l =>
    cases l with
    | strVal s' =>
      dsimp only [hClassifyLit] at h; obtain rfl := Ix.Kernel.LitAction.strExpand.inj h; exact ⟨hh, mm, rfl⟩
    | natVal _ => exact nomatch h
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
  | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ => exact nomatch h

private theorem hClassifyLit_natCtor {e : HExpr .anon} {n : Nat}
    (h : hClassifyLit e = .natCtor n) : ∃ hh mm, e = .lit hh mm (.natVal n) := by
  cases e with
  | lit hh mm l =>
    cases l with
    | natVal n' =>
      dsimp only [hClassifyLit] at h; obtain rfl := Ix.Kernel.LitAction.natCtor.inj h; exact ⟨hh, mm, rfl⟩
    | strVal _ => exact nomatch h
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
  | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | proj _ _ _ _ _ => exact nomatch h

private theorem hPeelBetaNever_exprOk_ws {env : Env .anon} {lts : NbELetStore} {d : Nat} :
    ∀ (e0 : HExpr .anon) (sr ar : List (HExpr .anon)),
      (∀ s ∈ sr, NbEExprOk env lts s ∧ (expandLets lts s.toExpr).wscopedB d = true) →
      (∀ a ∈ ar, NbEExprOk env lts a ∧ (expandLets lts a.toExpr).wscopedB d = true) →
      NbEExprOk env lts e0 → (expandLets lts e0.toExpr).wscopedB d = true →
      let bp := hPeelBetaNever e0 sr ar
      NbEExprOk env lts bp.expr ∧
      (expandLets lts bp.expr.toExpr).wscopedB d = true ∧
      (∀ s ∈ bp.subsRev, NbEExprOk env lts s ∧ (expandLets lts s.toExpr).wscopedB d = true) ∧
      (∀ a ∈ bp.rest, NbEExprOk env lts a ∧ (expandLets lts a.toExpr).wscopedB d = true) := by
  intro e0 sr ar
  induction ar generalizing e0 sr with
  | nil => intro hsr _ he0 hws0; unfold hPeelBetaNever; exact ⟨he0, hws0, hsr, fun _ hx => nomatch hx⟩
  | cons a rs iha =>
    intro hsr har he0 hws0
    cases e0 with
    | lam _ _ ty body mb =>
      unfold hPeelBetaNever; dsimp only
      by_cases hnv : mb.pw.isNever = true
      · rw [ite_eq_left hnv]
        have hbCr : (expandLets lts body.toExpr).constsResolve env = true := by
          have h0 := he0.2.2; rw [HExpr.toExpr, expandLets_lam, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.2
        have hbWs : (expandLets lts body.toExpr).wscopedB d = true := by
          rw [HExpr.toExpr, expandLets_lam, Expr.wscopedB, Bool.and_eq_true] at hws0; exact hws0.2
        have hsr' : ∀ s ∈ a :: sr, NbEExprOk env lts s ∧ (expandLets lts s.toExpr).wscopedB d = true := fun s hs => by
          rcases List.mem_cons.mp hs with rfl | hm; exact har s (List.mem_cons_self ..); exact hsr s hm
        cases rs with
        | nil => exact ⟨⟨he0.1.inv_lam.2, he0.2.1.2, hbCr⟩, hbWs, hsr', fun _ hx => nomatch hx⟩
        | cons r0 rs' =>
          exact iha body (a :: sr) hsr' (fun x hx => har x (List.mem_cons_of_mem _ hx))
            ⟨he0.1.inv_lam.2, he0.2.1.2, hbCr⟩ hbWs
      · rw [ite_eq_right hnv]; exact ⟨he0, hws0, hsr, har⟩
    | _ => unfold hPeelBetaNever; dsimp only; exact ⟨he0, hws0, hsr, har⟩

private theorem hGetAppArgsAcc_letsBelow {n : Nat} :
    ∀ (e : HExpr .anon) (acc : List (HExpr .anon)),
      e.toExpr.letsBelow n → (∀ a ∈ acc, a.toExpr.letsBelow n) →
      ∀ a ∈ Ix.Kernel.hGetAppArgsAcc e acc, a.toExpr.letsBelow n
  | .app _ _ f x, acc, hfx, hacc =>
    hGetAppArgsAcc_letsBelow f (x :: acc) hfx.1 (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hm; exact hfx.2; exact hacc y hm)
  | .bvar _ _ _, _, _, hacc | .fvar _ _ _ _, _, _, hacc | .sort _ _ _, _, _, hacc
  | .const _ _ _ _, _, _, hacc | .lam _ _ _ _ _, _, _, hacc | .forallE _ _ _ _ _, _, _, hacc
  | .letE _ _ _ _ _ _, _, _, hacc | .lit _ _ _, _, _, hacc | .proj _ _ _ _ _, _, _, hacc => hacc

/-! ### 19. `nbeIotaRec` -/

private theorem nbeIotaRec_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (h : HIotaRecHead .anon) (st : NbEWorkerState) :
    nbeIotaRec (fuel + 1) ctx depth h st =
    let rawMajor := h.args.getD h.majorIdx HExpr.dummy
    let prepHit : NbEIotaPrepRes :=
      if hRecRuleK h.rules then
        match hIotaMajorRule ctx h.rules rawMajor with
        | some mr => .ok (some ⟨rawMajor, mr⟩) st
        | none =>
          match nbeMajorToCtor fuel ctx depth h.rules rawMajor st with
          | .err st1 => .err st1
          | .ok majorK st1 =>
            if hexprEqFO majorK rawMajor then .ok none st1
            else
              match hIotaMajorRule ctx h.rules majorK with
              | some mr => .ok (some ⟨majorK, mr⟩) st1
              | none => .ok none st1
      else
        match hNatAddSuccStep ctx rawMajor with
        | some majorS =>
          match hIotaMajorRule ctx h.rules majorS with
          | some mr => .ok (some ⟨majorS, mr⟩) st
          | none => .ok none st
        | none =>
          match nbeWhnf fuel ctx depth rawMajor st with
          | .err st1 => .err st1
          | .ok major₀ st1 =>
            match hNatAddSuccStep ctx major₀ with
            | some majorS =>
              match hIotaMajorRule ctx h.rules majorS with
              | some mr => .ok (some ⟨majorS, mr⟩) st1
              | none => .ok none st1
            | none =>
              let litRes : NbEExprRes :=
                match hClassifyLit major₀ with
                | .strExpand s =>
                  let (step, st2) := nbeStrLitWhnfStep ctx s st1
                  match step with
                  | .cont eStr' => nbeWhnf fuel ctx depth eStr' st2
                  | .done eStr => .ok eStr st2
                | .natCtor n => .ok (hLitToCtorIfNat ctx (HExpr.mkLit (.natVal n))) st1
                | .keep => .ok major₀ st1
              match litRes with
              | .err st2 => .err st2
              | .ok major₁ st2 =>
                match hIotaMajorRule ctx h.rules major₁ with
                | some mr => .ok (some ⟨major₁, mr⟩) st2
                | none =>
                  match nbeMajorToCtor fuel ctx depth h.rules major₁ st2 with
                  | .err st3 => .err st3
                  | .ok major st3 =>
                    if hexprEqFO major major₁ then .ok none st3
                    else
                      match hIotaMajorRule ctx h.rules major with
                      | some mr => .ok (some ⟨major, mr⟩) st3
                      | none => .ok none st3
    match prepHit with
    | .err st1 => .err st1
    | .ok none st1 => .ok none st1
    | .ok (some hit) st1 =>
      let major := hit.major
      let mr := hit.mr
      if hRecRuleFireIsInert mr.rule.fire then .err st1
      else
        let comps := hRecFireComparands mr.rule h.cv.levelParams h.us
          mr.cvj.levelParams h.args h.ruleParams
        match nbeIsEquivLvlList fuel mr.usj comps.1 st1 with
        | .err st2 => .err st2
        | .ok false st2 => .ok none st2
        | .ok true st2 =>
          let paramStep : NbEBoolRes :=
            if mr.rule.compareParams then
              nbeDefEqList fuel ctx depth (mr.margs.take mr.rule.ctorParams) comps.2 st2
            else .ok true st2
          match paramStep with
          | .err st3 => .err st3
          | .ok false st3 => .ok none st3
          | .ok true st3 =>
            let recArity := h.majorIdx + 1
            let ok1Step : NbEBoolRes :=
              if hSlotsNever h.cv.type recArity then .ok true st3
              else
                let ⟨recTyInst, st3a⟩ := nbeConstTyAtCtx ctx h.cv h.us st3
                if hSlotsNever recTyInst recArity then .ok true st3a
                else nbeIotaCertsSpine fuel ctx depth true recTyInst []
                  (h.args.take h.majorIdx ++ [major]) st3a
            match ok1Step with
            | .err st4 => .err st4
            | .ok false st4 => .ok none st4
            | .ok true st4 =>
              let ctorArity := mr.rule.ctorParams + mr.rule.nfields
              let needIdx := !Nat.beq h.majorIdx h.ruleParams
              let ok2Step : NbEBoolRes :=
                if hSlotsNever mr.cvj.type ctorArity && !needIdx then .ok true st4
                else
                  let ⟨ctorTyInst, st4a⟩ := nbeConstTyAtCtx ctx mr.cvj mr.usj st4
                  let step2 : NbEBoolRes :=
                    if hSlotsNever mr.cvj.type ctorArity || hSlotsNever ctorTyInst ctorArity then
                      .ok true st4a
                    else nbeIotaCertsSpine fuel ctx depth true ctorTyInst [] mr.margs st4a
                  match step2 with
                  | .err st5 => .err st5
                  | .ok false st5 => .ok false st5
                  | .ok true st5 =>
                    if !needIdx then .ok true st5
                    else
                      match hPiResidual ctorTyInst mr.margs with
                      | some residual =>
                        match nbeLetHead? st5.lets residual with
                        | some _ => .ok false st5
                        | none =>
                          nbeDefEqList fuel ctx depth
                            ((hGetAppArgs residual).drop mr.rule.ctorParams)
                            ((h.args.take h.majorIdx).drop h.ruleParams) st5
                      | none => .ok false st5
              match ok2Step with
              | .err st5 => .err st5
              | .ok false st5 => .ok none st5
              | .ok true st5 =>
                let ⟨rhsInst, st6⟩ := st5.instLevelParamsS h.cv.levelParams h.us mr.rule.rhs
                let rhsArgs := h.args.take h.ruleParams ++ mr.margs.drop mr.rule.ctorParams
                if hExprIsLam rhsInst && hAllBVarClosed rhsArgs then
                  let bp := hPeelBetaNever rhsInst [] rhsArgs
                  let ⟨body', st7⟩ := st6.instListClosedS bp.expr bp.subsRev 0
                  match bp.rest with
                  | [] => .ok (some body') st7
                  | _ :: _ =>
                    let ⟨appR, st8⟩ := st7.mkAppNS body' bp.rest
                    .ok (some appR) st8
                else
                  let ⟨appR, st7⟩ := st6.mkAppNS rhsInst rhsArgs
                  .ok (some appR) st7 := rfl

theorem step_nbeIotaRec (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d (h : HIotaRecHead .anon) st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEIotaRecHeadOk (envAt st.taskLimit) st.lets h →
      (∀ a ∈ h.args, (expandLets st.lets a.toExpr).wscopedB d = true) →
      (∀ opt st', nbeIotaRec (fuel + 1) taskCtx d h st = .ok opt st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        ∀ out, opt = some out →
          NbEExprOk (envAt st.taskLimit) st.lets out ∧
          (expandLets st.lets out.toExpr).wscopedB d = true ∧
          Red (envAt st.taskLimit) d
            (Expr.mkAppN (.const h.recName h.us) (h.args.map (fun a => expandLets st.lets a.toExpr)))
            (expandLets st.lets out.toExpr)) ∧
      (∀ st', nbeIotaRec (fuel + 1) taskCtx d h st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d hd st hdLe hinv hlim hok hwsArgs
  obtain ⟨hokFind, hokCvWf, hokRulesWf, hokArgsLen, hokUsLen, hokArgsOk⟩ := hok
  have htc' := htc st hlim
  rw [nbeIotaRec_succ]; dsimp only
  let eFull := Expr.mkAppN (.const hd.recName hd.us) (hd.args.map (fun a => expandLets st.lets a.toExpr))
  have hfnFull : eFull.getAppFn = .const hd.recName hd.us := getAppFn_mkAppN_const_nbe _ _ _
  have hargsFull : eFull.getAppArgs = hd.args.map (fun a => expandLets st.lets a.toExpr) :=
    getAppArgs_mkAppN_const_nbe _ _ _
  have halenFull : eFull.getAppArgs.length = hd.majorIdx + 1 := by
    rw [hargsFull, List.length_map, hokArgsLen]
  let rawMajor := hd.args.getD hd.majorIdx HExpr.dummy
  have hrawLt : hd.majorIdx < hd.args.length := by rw [hokArgsLen]; omega
  have hrawMem : rawMajor ∈ hd.args := by
    dsimp only [rawMajor]
    have heq : hd.args.getD hd.majorIdx HExpr.dummy = hd.args[hd.majorIdx]'hrawLt := by
      simp [List.getD, List.getElem?_eq_getElem hrawLt]
    rw [heq]; exact List.getElem_mem hrawLt
  have hrawOk : NbEExprOk (envAt st.taskLimit) st.lets rawMajor := hokArgsOk rawMajor hrawMem
  have hrawWs : (expandLets st.lets rawMajor.toExpr).wscopedB d = true := hwsArgs rawMajor hrawMem
  have hrawGetD : eFull.getAppArgs.getD hd.majorIdx (Expr.bvar 0) = expandLets st.lets rawMajor.toExpr := by
    rw [hargsFull]; exact list_getD_map_eq _ hd.args hd.majorIdx HExpr.dummy (Expr.bvar 0) hrawLt
  have hprepSpec :
      let prepHit : NbEIotaPrepRes :=
        if hRecRuleK hd.rules then
          match hIotaMajorRule taskCtx hd.rules rawMajor with
          | some mr => NbEIotaPrepRes.ok (some ⟨rawMajor, mr⟩) st
          | none =>
            match nbeMajorToCtor fuel taskCtx d hd.rules rawMajor st with
            | NbEExprRes.err st1 => NbEIotaPrepRes.err st1
            | NbEExprRes.ok majorK st1 =>
              if hexprEqFO majorK rawMajor then NbEIotaPrepRes.ok none st1
              else
                match hIotaMajorRule taskCtx hd.rules majorK with
                | some mr => NbEIotaPrepRes.ok (some ⟨majorK, mr⟩) st1
                | none => NbEIotaPrepRes.ok none st1
        else
          match hNatAddSuccStep taskCtx rawMajor with
          | some majorS =>
            match hIotaMajorRule taskCtx hd.rules majorS with
            | some mr => NbEIotaPrepRes.ok (some ⟨majorS, mr⟩) st
            | none => NbEIotaPrepRes.ok none st
          | none =>
            match nbeWhnf fuel taskCtx d rawMajor st with
            | NbEExprRes.err st1 => NbEIotaPrepRes.err st1
            | NbEExprRes.ok major₀ st1 =>
              match hNatAddSuccStep taskCtx major₀ with
              | some majorS =>
                match hIotaMajorRule taskCtx hd.rules majorS with
                | some mr => NbEIotaPrepRes.ok (some ⟨majorS, mr⟩) st1
                | none => NbEIotaPrepRes.ok none st1
              | none =>
                let litRes : NbEExprRes :=
                  match hClassifyLit major₀ with
                  | .strExpand s =>
                    let (step, st2) := nbeStrLitWhnfStep taskCtx s st1
                    match step with
                    | .cont eStr' => nbeWhnf fuel taskCtx d eStr' st2
                    | .done eStr => NbEExprRes.ok eStr st2
                  | .natCtor n => NbEExprRes.ok (hLitToCtorIfNat taskCtx (HExpr.mkLit (.natVal n))) st1
                  | .keep => NbEExprRes.ok major₀ st1
                match litRes with
                | NbEExprRes.err st2 => NbEIotaPrepRes.err st2
                | NbEExprRes.ok major₁ st2 =>
                  match hIotaMajorRule taskCtx hd.rules major₁ with
                  | some mr => NbEIotaPrepRes.ok (some ⟨major₁, mr⟩) st2
                  | none =>
                    match nbeMajorToCtor fuel taskCtx d hd.rules major₁ st2 with
                    | NbEExprRes.err st3 => NbEIotaPrepRes.err st3
                    | NbEExprRes.ok major st3 =>
                      if hexprEqFO major major₁ then NbEIotaPrepRes.ok none st3
                      else
                        match hIotaMajorRule taskCtx hd.rules major with
                        | some mr => NbEIotaPrepRes.ok (some ⟨major, mr⟩) st3
                        | none => NbEIotaPrepRes.ok none st3
      (∀ opt st1, prepHit = .ok opt st1 →
        NbEWorkerInv ctxF envAt lps st1 ∧ NbERedStep st st1 ∧
        ∀ hit, opt = some hit →
          NbEExprOk (envAt st.taskLimit) st.lets hit.major ∧
          (expandLets st.lets hit.major.toExpr).wscopedB d = true ∧
          Red (envAt st.taskLimit) d (expandLets st.lets rawMajor.toExpr) (expandLets st.lets hit.major.toExpr) ∧
          hIotaMajorRule taskCtx hd.rules hit.major = some hit.mr) ∧
      (∀ st1, prepHit = .err st1 → NbEWorkerInv ctxF envAt lps st1 ∧ NbERedStep st st1) := by
    dsimp only
    by_cases hk : hRecRuleK hd.rules = true
    · rw [ite_eq_left hk]
      cases hmr : hIotaMajorRule taskCtx hd.rules rawMajor with
      | some mr =>
        dsimp only
        exact ⟨fun opt st1 h => by
          obtain ⟨rfl, rfl⟩ := NbEIotaPrepRes.ok.inj h.symm
          exact ⟨hinv, .refl _, fun hit ho => by obtain rfl := Option.some.inj ho; exact ⟨hrawOk, hrawWs, .refl, hmr⟩⟩,
          fun _ h => nomatch h⟩
      | none =>
        dsimp only
        have hm := ih.majorToCtor d hd.recName hd.cv.toConstantVal hd.majorIdx hd.ruleParams hd.rules rawMajor st
          hdLe hinv hlim hokFind hrawOk hrawWs
        cases hrm : nbeMajorToCtor fuel taskCtx d hd.rules rawMajor st with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hm.2 st1 hrm
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEIotaPrepRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
        | ok majorK st1 =>
          dsimp only; obtain ⟨hi1, hs1, hmkOk, hmkWs, hredK⟩ := hm.1 majorK st1 hrm
          by_cases heq : hexprEqFO majorK rawMajor = true
          · rw [ite_eq_left heq]
            exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEIotaPrepRes.ok.inj h.symm; exact ⟨hi1, hs1, fun _ ho => nomatch ho⟩,
                   fun _ h => nomatch h⟩
          · rw [ite_eq_right heq]
            cases hmr2 : hIotaMajorRule taskCtx hd.rules majorK with
            | some mr =>
              dsimp only
              exact ⟨fun opt st' h => by
                obtain ⟨rfl, rfl⟩ := NbEIotaPrepRes.ok.inj h.symm
                exact ⟨hi1, hs1, fun hit ho => by obtain rfl := Option.some.inj ho; exact ⟨hmkOk, hmkWs, hredK, hmr2⟩⟩,
                fun _ h => nomatch h⟩
            | none =>
              dsimp only
              exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEIotaPrepRes.ok.inj h.symm; exact ⟨hi1, hs1, fun _ ho => nomatch ho⟩,
                     fun _ h => nomatch h⟩
    · rw [ite_eq_right hk]
      cases hns : hNatAddSuccStep taskCtx rawMajor with
      | some majorS =>
        dsimp only
        obtain ⟨hmsOk, hmsWs, hredS⟩ := nbeNatAddSuccStep_sound htc'.agree hrawOk hrawWs hns
        cases hmr : hIotaMajorRule taskCtx hd.rules majorS with
        | some mr =>
          dsimp only
          exact ⟨fun opt st' h => by
            obtain ⟨rfl, rfl⟩ := NbEIotaPrepRes.ok.inj h.symm
            exact ⟨hinv, .refl _, fun hit ho => by obtain rfl := Option.some.inj ho; exact ⟨hmsOk, hmsWs, hredS, hmr⟩⟩,
            fun _ h => nomatch h⟩
        | none =>
          dsimp only
          exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEIotaPrepRes.ok.inj h.symm; exact ⟨hinv, .refl _, fun _ ho => nomatch ho⟩,
                 fun _ h => nomatch h⟩
      | none =>
        dsimp only
        have hw := ih.whnf d rawMajor st hdLe hinv hlim hrawOk hrawWs
        cases hrw : nbeWhnf fuel taskCtx d rawMajor st with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hw.2 st1 hrw
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEIotaPrepRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
        | ok major₀ st1 =>
          dsimp only; obtain ⟨hi1, hs1, hm0Ok, hm0Ws, hred0⟩ := hw.1 major₀ st1 hrw
          cases hns2 : hNatAddSuccStep taskCtx major₀ with
          | some majorS =>
            dsimp only
            obtain ⟨hmsOk, hmsWs, hredS⟩ := nbeNatAddSuccStep_sound htc'.agree hm0Ok hm0Ws hns2
            cases hmr : hIotaMajorRule taskCtx hd.rules majorS with
            | some mr =>
              dsimp only
              exact ⟨fun opt st' h => by
                obtain ⟨rfl, rfl⟩ := NbEIotaPrepRes.ok.inj h.symm
                exact ⟨hi1, hs1, fun hit ho => by obtain rfl := Option.some.inj ho; exact ⟨hmsOk, hmsWs, hred0.trans hredS, hmr⟩⟩,
                fun _ h => nomatch h⟩
            | none =>
              dsimp only
              exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEIotaPrepRes.ok.inj h.symm; exact ⟨hi1, hs1, fun _ ho => nomatch ho⟩,
                     fun _ h => nomatch h⟩
          | none =>
            dsimp only
            have hlitSpec :
                let litRes : NbEExprRes :=
                  match hClassifyLit major₀ with
                  | .strExpand s =>
                    let (step, st2) := nbeStrLitWhnfStep taskCtx s st1
                    match step with
                    | .cont eStr' => nbeWhnf fuel taskCtx d eStr' st2
                    | .done eStr => NbEExprRes.ok eStr st2
                  | .natCtor n => NbEExprRes.ok (hLitToCtorIfNat taskCtx (HExpr.mkLit (.natVal n))) st1
                  | .keep => NbEExprRes.ok major₀ st1
                (∀ major₁ st2, litRes = .ok major₁ st2 →
                  NbEWorkerInv ctxF envAt lps st2 ∧ NbERedStep st1 st2 ∧
                  NbEExprOk (envAt st.taskLimit) st.lets major₁ ∧
                  (expandLets st.lets major₁.toExpr).wscopedB d = true ∧
                  Red (envAt st.taskLimit) d (expandLets st.lets major₀.toExpr) (expandLets st.lets major₁.toExpr)) ∧
                (∀ st2, litRes = .err st2 → NbEWorkerInv ctxF envAt lps st2 ∧ NbERedStep st1 st2) := by
              dsimp only
              cases hcl : hClassifyLit major₀ with
              | keep =>
                dsimp only
                exact ⟨fun m1 st2 h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hi1, .refl _, hm0Ok, hm0Ws, .refl⟩,
                       fun _ h => nomatch h⟩
              | natCtor n =>
                dsimp only
                obtain ⟨hh, mm, rfl⟩ := hClassifyLit_natCtor hcl
                have hmkOk : NbEExprOk (envAt st.taskLimit) st.lets (HExpr.mkLit (.natVal n)) :=
                  ⟨.lit _, trivial, by rw [HExpr.toExpr_mkLit, expandLets_lit]; exact hm0Ok.2.2⟩
                have hmkWs : (expandLets st.lets (HExpr.mkLit (.natVal n)).toExpr).wscopedB d = true := by
                  rw [HExpr.toExpr_mkLit, expandLets_lit]; simp only [Expr.wscopedB]
                have hlit := nbeLitToCtorIfNat_spec (d := d) htc'.agree hmkOk hmkWs
                exact ⟨fun m1 st2 h => by
                  obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
                  refine ⟨hi1, .refl _, hlit.1, hlit.2.1, ?_⟩
                  have hredL := hlit.2.2; rw [HExpr.toExpr_mkLit] at hredL; exact hredL,
                  fun _ h => nomatch h⟩
              | strExpand s =>
                dsimp only
                obtain ⟨hh, mm, rfl⟩ := hClassifyLit_strExpand hcl
                have hcrLit : (Expr.lit (.strVal s)).constsResolve (envAt st1.taskLimit) = true := by
                  have h0 := hm0Ok.2.2; rw [HExpr.toExpr, expandLets_lit, ← hs1.limEq] at h0; exact h0
                have hstr := nbeStrLitWhnfStep_spec (d := d) htl (htc st1 (hs1.limEq.trans hlim)) hi1 s hcrLit
                cases hsp : nbeStrLitWhnfStep taskCtx s st1 with
                | mk step st2 =>
                  rw [hsp] at hstr; dsimp only at hstr ⊢
                  obtain ⟨hi2, hs2, hstep⟩ := hstr
                  cases step with
                  | done eStr =>
                    dsimp only at hstep ⊢
                    exact ⟨fun m1 st' h => by
                      obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
                      refine ⟨hi2, hs2, hs1.limEq ▸ hs1.letsEq ▸ hstep.1, hs1.letsEq ▸ hstep.2.1, ?_⟩
                      rw [HExpr.toExpr, expandLets_lit]; exact hs1.limEq ▸ hs1.letsEq ▸ hstep.2.2,
                      fun _ h => nomatch h⟩
                  | cont eStr' =>
                    dsimp only at hstep ⊢
                    have hw2 := ih.whnf d eStr' st2 hdLe hi2 ((hs1.trans hs2).limEq.trans hlim)
                      (hs2.limEq ▸ hs2.letsEq ▸ hstep.1) (hs2.letsEq ▸ hstep.2.1)
                    exact ⟨fun m1 st' h => by
                      obtain ⟨hi3, hs3, hm1Ok, hm1Ws, hredS⟩ := hw2.1 m1 st' h
                      refine ⟨hi3, hs2.trans hs3,
                        (hs1.trans hs2).limEq ▸ (hs1.trans hs2).letsEq ▸ hm1Ok,
                        (hs1.trans hs2).letsEq ▸ hm1Ws, ?_⟩
                      rw [HExpr.toExpr, expandLets_lit]
                      exact (hs1.limEq ▸ hs1.letsEq ▸ hstep.2.2).trans
                        ((hs1.trans hs2).limEq ▸ (hs1.trans hs2).letsEq ▸ hredS),
                      fun st' h => by obtain ⟨hi3, hs3⟩ := hw2.2 st' h; exact ⟨hi3, hs2.trans hs3⟩⟩
            have hpostLit : ∀ (litVal : NbEExprRes),
                (∀ major₁ st2, litVal = .ok major₁ st2 →
                  NbEWorkerInv ctxF envAt lps st2 ∧ NbERedStep st1 st2 ∧
                  NbEExprOk (envAt st.taskLimit) st.lets major₁ ∧
                  (expandLets st.lets major₁.toExpr).wscopedB d = true ∧
                  Red (envAt st.taskLimit) d (expandLets st.lets major₀.toExpr) (expandLets st.lets major₁.toExpr)) →
                (∀ st2, litVal = .err st2 → NbEWorkerInv ctxF envAt lps st2 ∧ NbERedStep st1 st2) →
                (∀ opt st',
                  (match litVal with
                    | NbEExprRes.err st2 => NbEIotaPrepRes.err st2
                    | NbEExprRes.ok major₁ st2 =>
                      match hIotaMajorRule taskCtx hd.rules major₁ with
                      | some mr => NbEIotaPrepRes.ok (some ⟨major₁, mr⟩) st2
                      | none =>
                        match nbeMajorToCtor fuel taskCtx d hd.rules major₁ st2 with
                        | NbEExprRes.err st3 => NbEIotaPrepRes.err st3
                        | NbEExprRes.ok major st3 =>
                          if hexprEqFO major major₁ then NbEIotaPrepRes.ok none st3
                          else
                            match hIotaMajorRule taskCtx hd.rules major with
                            | some mr => NbEIotaPrepRes.ok (some ⟨major, mr⟩) st3
                            | none => NbEIotaPrepRes.ok none st3) = NbEIotaPrepRes.ok opt st' →
                  NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
                  ∀ hit, opt = some hit →
                    NbEExprOk (envAt st.taskLimit) st.lets hit.major ∧
                    (expandLets st.lets hit.major.toExpr).wscopedB d = true ∧
                    Red (envAt st.taskLimit) d (expandLets st.lets rawMajor.toExpr) (expandLets st.lets hit.major.toExpr) ∧
                    hIotaMajorRule taskCtx hd.rules hit.major = some hit.mr) ∧
                (∀ st',
                  (match litVal with
                    | NbEExprRes.err st2 => NbEIotaPrepRes.err st2
                    | NbEExprRes.ok major₁ st2 =>
                      match hIotaMajorRule taskCtx hd.rules major₁ with
                      | some mr => NbEIotaPrepRes.ok (some ⟨major₁, mr⟩) st2
                      | none =>
                        match nbeMajorToCtor fuel taskCtx d hd.rules major₁ st2 with
                        | NbEExprRes.err st3 => NbEIotaPrepRes.err st3
                        | NbEExprRes.ok major st3 =>
                          if hexprEqFO major major₁ then NbEIotaPrepRes.ok none st3
                          else
                            match hIotaMajorRule taskCtx hd.rules major with
                            | some mr => NbEIotaPrepRes.ok (some ⟨major, mr⟩) st3
                            | none => NbEIotaPrepRes.ok none st3) = NbEIotaPrepRes.err st' →
                  NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
              intro litVal hokL herrL
              cases litVal with
              | err st2 =>
                dsimp only; obtain ⟨hi2, hs2⟩ := herrL st2 rfl
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEIotaPrepRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
              | ok major₁ st2 =>
                dsimp only; obtain ⟨hi2, hs2, hm1Ok, hm1Ws, hred1⟩ := hokL major₁ st2 rfl
                have hs02 := hs1.trans hs2
                cases hmr1 : hIotaMajorRule taskCtx hd.rules major₁ with
                | some mr =>
                  dsimp only
                  exact ⟨fun opt st' h => by
                    obtain ⟨rfl, rfl⟩ := NbEIotaPrepRes.ok.inj h.symm
                    exact ⟨hi2, hs02, fun hit ho => by obtain rfl := Option.some.inj ho; exact ⟨hm1Ok, hm1Ws, hred0.trans hred1, hmr1⟩⟩,
                    fun _ h => nomatch h⟩
                | none =>
                  dsimp only
                  have hmt := ih.majorToCtor d hd.recName hd.cv.toConstantVal hd.majorIdx hd.ruleParams hd.rules major₁ st2
                    hdLe hi2 (hs02.limEq.trans hlim) (hs02.limEq ▸ hokFind)
                    (hs02.limEq ▸ hs02.letsEq ▸ hm1Ok) (hs02.letsEq ▸ hm1Ws)
                  cases hrm : nbeMajorToCtor fuel taskCtx d hd.rules major₁ st2 with
                  | err st3 =>
                    dsimp only; obtain ⟨hi3, hs3⟩ := hmt.2 st3 hrm
                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEIotaPrepRes.err.inj h.symm; exact ⟨hi3, hs02.trans hs3⟩⟩
                  | ok major st3 =>
                    dsimp only; obtain ⟨hi3, hs3, hmOk0, hmWs0, hredM0⟩ := hmt.1 major st3 hrm
                    have hs03 := hs02.trans hs3
                    have hmOk := hs02.limEq ▸ hs02.letsEq ▸ hmOk0
                    have hmWs := hs02.letsEq ▸ hmWs0
                    have hredM := hs02.limEq ▸ hs02.letsEq ▸ hredM0
                    by_cases heq : hexprEqFO major major₁ = true
                    · rw [ite_eq_left heq]
                      exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEIotaPrepRes.ok.inj h.symm; exact ⟨hi3, hs03, fun _ ho => nomatch ho⟩,
                             fun _ h => nomatch h⟩
                    · rw [ite_eq_right heq]
                      cases hmr2 : hIotaMajorRule taskCtx hd.rules major with
                      | some mr =>
                        dsimp only
                        exact ⟨fun opt st' h => by
                          obtain ⟨rfl, rfl⟩ := NbEIotaPrepRes.ok.inj h.symm
                          exact ⟨hi3, hs03, fun hit ho => by
                            obtain rfl := Option.some.inj ho
                            exact ⟨hmOk, hmWs, (hred0.trans hred1).trans hredM, hmr2⟩⟩,
                          fun _ h => nomatch h⟩
                      | none =>
                        dsimp only
                        exact ⟨fun opt st' h => by obtain ⟨rfl, rfl⟩ := NbEIotaPrepRes.ok.inj h.symm; exact ⟨hi3, hs03, fun _ ho => nomatch ho⟩,
                               fun _ h => nomatch h⟩
            exact hpostLit _ hlitSpec.1 hlitSpec.2
  have hpostPrep : ∀ (prepVal : NbEIotaPrepRes),
      (∀ opt st1, prepVal = .ok opt st1 →
        NbEWorkerInv ctxF envAt lps st1 ∧ NbERedStep st st1 ∧
        ∀ hit, opt = some hit →
          NbEExprOk (envAt st.taskLimit) st.lets hit.major ∧
          (expandLets st.lets hit.major.toExpr).wscopedB d = true ∧
          Red (envAt st.taskLimit) d (expandLets st.lets rawMajor.toExpr) (expandLets st.lets hit.major.toExpr) ∧
          hIotaMajorRule taskCtx hd.rules hit.major = some hit.mr) →
      (∀ st1, prepVal = .err st1 → NbEWorkerInv ctxF envAt lps st1 ∧ NbERedStep st st1) →
      (∀ opt st',
        (match prepVal with
          | NbEIotaPrepRes.err st1 => NbEOptRes.err st1
          | NbEIotaPrepRes.ok none st1 => NbEOptRes.ok none st1
          | NbEIotaPrepRes.ok (some hit) st1 =>
            let major := hit.major
            let mr := hit.mr
            if hRecRuleFireIsInert mr.rule.fire then NbEOptRes.err st1
            else
              let comps := hRecFireComparands mr.rule hd.cv.levelParams hd.us
                mr.cvj.levelParams hd.args hd.ruleParams
              match nbeIsEquivLvlList fuel mr.usj comps.1 st1 with
              | NbEBoolRes.err st2 => NbEOptRes.err st2
              | NbEBoolRes.ok false st2 => NbEOptRes.ok none st2
              | NbEBoolRes.ok true st2 =>
                let paramStep : NbEBoolRes :=
                  if mr.rule.compareParams then
                    nbeDefEqList fuel taskCtx d (mr.margs.take mr.rule.ctorParams) comps.2 st2
                  else NbEBoolRes.ok true st2
                match paramStep with
                | NbEBoolRes.err st3 => NbEOptRes.err st3
                | NbEBoolRes.ok false st3 => NbEOptRes.ok none st3
                | NbEBoolRes.ok true st3 =>
                  let recArity := hd.majorIdx + 1
                  let ok1Step : NbEBoolRes :=
                    if hSlotsNever hd.cv.type recArity then NbEBoolRes.ok true st3
                    else
                      let ⟨recTyInst, st3a⟩ := nbeConstTyAtCtx taskCtx hd.cv hd.us st3
                      if hSlotsNever recTyInst recArity then NbEBoolRes.ok true st3a
                      else nbeIotaCertsSpine fuel taskCtx d true recTyInst []
                        (hd.args.take hd.majorIdx ++ [major]) st3a
                  match ok1Step with
                  | NbEBoolRes.err st4 => NbEOptRes.err st4
                  | NbEBoolRes.ok false st4 => NbEOptRes.ok none st4
                  | NbEBoolRes.ok true st4 =>
                    let ctorArity := mr.rule.ctorParams + mr.rule.nfields
                    let needIdx := !Nat.beq hd.majorIdx hd.ruleParams
                    let ok2Step : NbEBoolRes :=
                      if hSlotsNever mr.cvj.type ctorArity && !needIdx then NbEBoolRes.ok true st4
                      else
                        let ⟨ctorTyInst, st4a⟩ := nbeConstTyAtCtx taskCtx mr.cvj mr.usj st4
                        let step2 : NbEBoolRes :=
                          if hSlotsNever mr.cvj.type ctorArity || hSlotsNever ctorTyInst ctorArity then
                            NbEBoolRes.ok true st4a
                          else nbeIotaCertsSpine fuel taskCtx d true ctorTyInst [] mr.margs st4a
                        match step2 with
                        | NbEBoolRes.err st5 => NbEBoolRes.err st5
                        | NbEBoolRes.ok false st5 => NbEBoolRes.ok false st5
                        | NbEBoolRes.ok true st5 =>
                          if !needIdx then NbEBoolRes.ok true st5
                          else
                            match hPiResidual ctorTyInst mr.margs with
                            | some residual =>
                              match nbeLetHead? st5.lets residual with
                              | some _ => NbEBoolRes.ok false st5
                              | none =>
                                nbeDefEqList fuel taskCtx d
                                  ((hGetAppArgs residual).drop mr.rule.ctorParams)
                                  ((hd.args.take hd.majorIdx).drop hd.ruleParams) st5
                            | none => NbEBoolRes.ok false st5
                    match ok2Step with
                    | NbEBoolRes.err st5 => NbEOptRes.err st5
                    | NbEBoolRes.ok false st5 => NbEOptRes.ok none st5
                    | NbEBoolRes.ok true st5 =>
                      let ⟨rhsInst, st6⟩ := st5.instLevelParamsS hd.cv.levelParams hd.us mr.rule.rhs
                      let rhsArgs := hd.args.take hd.ruleParams ++ mr.margs.drop mr.rule.ctorParams
                      if hExprIsLam rhsInst && hAllBVarClosed rhsArgs then
                        let bp := hPeelBetaNever rhsInst [] rhsArgs
                        let ⟨body', st7⟩ := st6.instListClosedS bp.expr bp.subsRev 0
                        match bp.rest with
                        | [] => NbEOptRes.ok (some body') st7
                        | _ :: _ =>
                          let ⟨appR, st8⟩ := st7.mkAppNS body' bp.rest
                          NbEOptRes.ok (some appR) st8
                      else
                        let ⟨appR, st7⟩ := st6.mkAppNS rhsInst rhsArgs
                        NbEOptRes.ok (some appR) st7) = NbEOptRes.ok opt st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        ∀ out, opt = some out →
          NbEExprOk (envAt st.taskLimit) st.lets out ∧
          (expandLets st.lets out.toExpr).wscopedB d = true ∧
          Red (envAt st.taskLimit) d eFull (expandLets st.lets out.toExpr)) ∧
      (∀ st',
        (match prepVal with
          | NbEIotaPrepRes.err st1 => NbEOptRes.err st1
          | NbEIotaPrepRes.ok none st1 => NbEOptRes.ok none st1
          | NbEIotaPrepRes.ok (some hit) st1 =>
            let major := hit.major
            let mr := hit.mr
            if hRecRuleFireIsInert mr.rule.fire then NbEOptRes.err st1
            else
              let comps := hRecFireComparands mr.rule hd.cv.levelParams hd.us
                mr.cvj.levelParams hd.args hd.ruleParams
              match nbeIsEquivLvlList fuel mr.usj comps.1 st1 with
              | NbEBoolRes.err st2 => NbEOptRes.err st2
              | NbEBoolRes.ok false st2 => NbEOptRes.ok none st2
              | NbEBoolRes.ok true st2 =>
                let paramStep : NbEBoolRes :=
                  if mr.rule.compareParams then
                    nbeDefEqList fuel taskCtx d (mr.margs.take mr.rule.ctorParams) comps.2 st2
                  else NbEBoolRes.ok true st2
                match paramStep with
                | NbEBoolRes.err st3 => NbEOptRes.err st3
                | NbEBoolRes.ok false st3 => NbEOptRes.ok none st3
                | NbEBoolRes.ok true st3 =>
                  let recArity := hd.majorIdx + 1
                  let ok1Step : NbEBoolRes :=
                    if hSlotsNever hd.cv.type recArity then NbEBoolRes.ok true st3
                    else
                      let ⟨recTyInst, st3a⟩ := nbeConstTyAtCtx taskCtx hd.cv hd.us st3
                      if hSlotsNever recTyInst recArity then NbEBoolRes.ok true st3a
                      else nbeIotaCertsSpine fuel taskCtx d true recTyInst []
                        (hd.args.take hd.majorIdx ++ [major]) st3a
                  match ok1Step with
                  | NbEBoolRes.err st4 => NbEOptRes.err st4
                  | NbEBoolRes.ok false st4 => NbEOptRes.ok none st4
                  | NbEBoolRes.ok true st4 =>
                    let ctorArity := mr.rule.ctorParams + mr.rule.nfields
                    let needIdx := !Nat.beq hd.majorIdx hd.ruleParams
                    let ok2Step : NbEBoolRes :=
                      if hSlotsNever mr.cvj.type ctorArity && !needIdx then NbEBoolRes.ok true st4
                      else
                        let ⟨ctorTyInst, st4a⟩ := nbeConstTyAtCtx taskCtx mr.cvj mr.usj st4
                        let step2 : NbEBoolRes :=
                          if hSlotsNever mr.cvj.type ctorArity || hSlotsNever ctorTyInst ctorArity then
                            NbEBoolRes.ok true st4a
                          else nbeIotaCertsSpine fuel taskCtx d true ctorTyInst [] mr.margs st4a
                        match step2 with
                        | NbEBoolRes.err st5 => NbEBoolRes.err st5
                        | NbEBoolRes.ok false st5 => NbEBoolRes.ok false st5
                        | NbEBoolRes.ok true st5 =>
                          if !needIdx then NbEBoolRes.ok true st5
                          else
                            match hPiResidual ctorTyInst mr.margs with
                            | some residual =>
                              match nbeLetHead? st5.lets residual with
                              | some _ => NbEBoolRes.ok false st5
                              | none =>
                                nbeDefEqList fuel taskCtx d
                                  ((hGetAppArgs residual).drop mr.rule.ctorParams)
                                  ((hd.args.take hd.majorIdx).drop hd.ruleParams) st5
                            | none => NbEBoolRes.ok false st5
                    match ok2Step with
                    | NbEBoolRes.err st5 => NbEOptRes.err st5
                    | NbEBoolRes.ok false st5 => NbEOptRes.ok none st5
                    | NbEBoolRes.ok true st5 =>
                      let ⟨rhsInst, st6⟩ := st5.instLevelParamsS hd.cv.levelParams hd.us mr.rule.rhs
                      let rhsArgs := hd.args.take hd.ruleParams ++ mr.margs.drop mr.rule.ctorParams
                      if hExprIsLam rhsInst && hAllBVarClosed rhsArgs then
                        let bp := hPeelBetaNever rhsInst [] rhsArgs
                        let ⟨body', st7⟩ := st6.instListClosedS bp.expr bp.subsRev 0
                        match bp.rest with
                        | [] => NbEOptRes.ok (some body') st7
                        | _ :: _ =>
                          let ⟨appR, st8⟩ := st7.mkAppNS body' bp.rest
                          NbEOptRes.ok (some appR) st8
                      else
                        let ⟨appR, st7⟩ := st6.mkAppNS rhsInst rhsArgs
                        NbEOptRes.ok (some appR) st7) = NbEOptRes.err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
    intro prepVal hokP herrP
    cases prepVal with
    | err st1 =>
      dsimp only; obtain ⟨hi1, hs1⟩ := herrP st1 rfl
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEOptRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
    | ok opt st1 =>
      obtain ⟨hi1, hs1, hhit⟩ := hokP opt st1 rfl
      cases opt with
      | none =>
        dsimp only
        exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hi1, hs1, fun _ ho => nomatch ho⟩,
               fun _ h => nomatch h⟩
      | some hit =>
        dsimp only
        obtain ⟨hmajOk, hmajWs, hredMaj, hmrEq⟩ := hhit hit rfl
        obtain ⟨cnP, cnF, hmfn, hmargsE, hfcj, hcvjW, hrlFind, hrlMem, hmlen, hmargsOk⟩ :=
          nbeIotaMajorRule_sound htc'.agree hmajOk hmajWs hmrEq
        have hrlW : hit.mr.rule.Wf := hokRulesWf hit.mr.rule hrlMem
        by_cases hinert : hRecRuleFireIsInert hit.mr.rule.fire = true
        · rw [ite_eq_left hinert]
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEOptRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
        · rw [ite_eq_right hinert]
          have hneInertH : hit.mr.rule.fire ≠ .inert := fun heq => by
            rw [heq] at hinert; exact hinert rfl
          have hneInert : hit.mr.rule.toRecRule.fire ≠ .inert := by
            unfold HRecRule.toRecRule
            cases hf : hit.mr.rule.fire with
            | inert => exact absurd hf hneInertH
            | plain => intro hc; exact nomatch hc
            | nested _ _ => intro hc; exact nomatch hc
          have hcompSpec := nbeRecFireComparands_spec htc'.envWF hinv.letsInv hokFind hrlMem hrlW
            hneInertH hd.cv.levelParams hd.us hit.mr.cvj.levelParams
            (fun a ha => ⟨hokArgsOk a ha, hwsArgs a ha⟩)
          have hlvl := nbeIsEquivLvlList_sound hi1 (fuel := fuel) (us := hit.mr.usj)
            (vs := (hRecFireComparands hit.mr.rule hd.cv.levelParams hd.us hit.mr.cvj.levelParams hd.args hd.ruleParams).1)
          cases hrlv : nbeIsEquivLvlList fuel hit.mr.usj
              (hRecFireComparands hit.mr.rule hd.cv.levelParams hd.us hit.mr.cvj.levelParams hd.args hd.ruleParams).1 st1 with
          | err st2 =>
            dsimp only; obtain ⟨hi2, hs2⟩ := hlvl.2 st2 hrlv
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEOptRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
          | ok okL st2 =>
            obtain ⟨hi2, hs2, hlvlSem⟩ := hlvl.1 okL st2 hrlv
            have hs02 := hs1.trans hs2
            cases okL with
            | false =>
              dsimp only
              exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hi2, hs02, fun _ ho => nomatch ho⟩,
                     fun _ h => nomatch h⟩
            | true =>
              dsimp only
              have hlevE : ∀ φ, Ix.Kernel.Level.EvalEqList φ hit.mr.usj
                  (recFireComparands hit.mr.rule.toRecRule hd.cv.levelParams hd.us hit.mr.cvj.levelParams
                    eFull.getAppArgs hd.ruleParams).1 := by
                rw [hargsFull, ← hcompSpec.2.1]; exact hlvlSem rfl
              have hparamSpec :
                  let paramStep : NbEBoolRes :=
                    if hit.mr.rule.compareParams then
                      nbeDefEqList fuel taskCtx d (hit.mr.margs.take hit.mr.rule.ctorParams)
                        (hRecFireComparands hit.mr.rule hd.cv.levelParams hd.us hit.mr.cvj.levelParams hd.args hd.ruleParams).2 st2
                    else NbEBoolRes.ok true st2
                  (∀ okP st3, paramStep = .ok okP st3 →
                    NbEWorkerInv ctxF envAt lps st3 ∧ NbERedStep st2 st3 ∧
                    (okP = true → hit.mr.rule.toRecRule.compareParams = true →
                      DefEqList (envAt st.taskLimit) d
                        ((expandLets st.lets hit.major.toExpr).getAppArgs.take hit.mr.rule.toRecRule.ctorParams)
                        (recFireComparands hit.mr.rule.toRecRule hd.cv.toConstantVal.levelParams hd.us
                          hit.mr.cvj.toConstantVal.levelParams eFull.getAppArgs hd.ruleParams).2)) ∧
                  (∀ st3, paramStep = .err st3 → NbEWorkerInv ctxF envAt lps st3 ∧ NbERedStep st2 st3) := by
                dsimp only
                by_cases hcp : hit.mr.rule.compareParams = true
                · rw [ite_eq_left hcp]
                  have hdl := ih.defEqList d
                    (hit.mr.margs.take hit.mr.rule.ctorParams)
                    (hRecFireComparands hit.mr.rule hd.cv.levelParams hd.us hit.mr.cvj.levelParams hd.args hd.ruleParams).2
                    st2 hdLe hi2 (hs02.limEq.trans hlim)
                    (fun a ha => hs02.limEq ▸ hs02.letsEq ▸ hmargsOk a (List.mem_of_mem_take ha))
                    (fun b hb => hs02.limEq ▸ hs02.letsEq ▸ hcompSpec.1 b hb)
                  exact ⟨fun okP st3 hr => by
                    obtain ⟨hi3, hs3, hde⟩ := hdl.1 okP st3 hr
                    refine ⟨hi3, hs3, fun hokP _ => ?_⟩
                    have hde' := hs02.limEq ▸ hs02.letsEq ▸ hde hokP
                    rw [List.map_take, ← hmargsE, hcompSpec.2.2, ← hargsFull] at hde'
                    exact hde', hdl.2⟩
                · rw [ite_eq_right hcp]
                  exact ⟨fun okP st3 hr => by
                    obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj hr.symm
                    exact ⟨hi2, .refl _, fun _ hcp' => absurd (hRecRule_compareParams_eq_nbe hit.mr.rule ▸ hcp') hcp⟩,
                    fun _ hr => nomatch hr⟩
              cases hrp : (if hit.mr.rule.compareParams = true then
                    nbeDefEqList fuel taskCtx d (hit.mr.margs.take hit.mr.rule.ctorParams)
                      (hRecFireComparands hit.mr.rule hd.cv.levelParams hd.us hit.mr.cvj.levelParams hd.args hd.ruleParams).2 st2
                  else NbEBoolRes.ok true st2) with
              | err st3 =>
                dsimp only; obtain ⟨hi3, hs3⟩ := hparamSpec.2 st3 hrp
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEOptRes.err.inj h.symm; exact ⟨hi3, hs02.trans hs3⟩⟩
              | ok okP st3 =>
                obtain ⟨hi3, hs3, hparamOk⟩ := hparamSpec.1 okP st3 hrp
                have hs03 := hs02.trans hs3
                cases okP with
                | false =>
                  dsimp only
                  exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hi3, hs03, fun _ ho => nomatch ho⟩,
                         fun _ h => nomatch h⟩
                | true =>
                  dsimp only
                  have hparamOk' := hparamOk rfl
                  have hlen1 : (eFull.getAppArgs.take hd.majorIdx ++ [expandLets st.lets hit.major.toExpr]).length = hd.majorIdx + 1 := by
                    rw [List.length_append, List.length_take, hargsFull, List.length_map, hokArgsLen]
                    simp [Nat.min_eq_left (Nat.le_succ _)]
                  have hok1Spec :
                      let ok1Step : NbEBoolRes :=
                        if hSlotsNever hd.cv.type (hd.majorIdx + 1) then NbEBoolRes.ok true st3
                        else
                          let ⟨recTyInst, st3a⟩ := nbeConstTyAtCtx taskCtx hd.cv hd.us st3
                          if hSlotsNever recTyInst (hd.majorIdx + 1) then NbEBoolRes.ok true st3a
                          else nbeIotaCertsSpine fuel taskCtx d true recTyInst []
                            (hd.args.take hd.majorIdx ++ [hit.major]) st3a
                      (∀ ok1 st4, ok1Step = .ok ok1 st4 →
                        NbEWorkerInv ctxF envAt lps st4 ∧ NbERedStep st3 st4 ∧
                        (ok1 = true → Certs (envAt st.taskLimit) d true
                          (hd.cv.toConstantVal.type.instantiateLevelParams hd.cv.levelParams hd.us)
                          (eFull.getAppArgs.take hd.majorIdx ++ [expandLets st.lets hit.major.toExpr]))) ∧
                      (∀ st4, ok1Step = .err st4 → NbEWorkerInv ctxF envAt lps st4 ∧ NbERedStep st3 st4) := by
                    dsimp only
                    by_cases hs1a : hSlotsNever hd.cv.type (hd.majorIdx + 1) = true
                    · rw [ite_eq_left hs1a]
                      exact ⟨fun ok1 st4 hr => by
                        obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj hr.symm
                        exact ⟨hi3, .refl _, fun _ => certs_of_hSlotsNever_instLevelParams (by rw [hlen1]; exact hs1a)⟩,
                        fun _ hr => nomatch hr⟩
                    · rw [ite_eq_right hs1a]
                      have hct1 := nbeConstTyAtCtx_of_find htl (htc st3 (hs03.limEq.trans hlim)) hi3
                        (hs03.limEq ▸ hokFind) (fun _ h => by cases h) rfl hokCvWf (us := hd.us)
                      cases hr1 : nbeConstTyAtCtx taskCtx hd.cv hd.us st3 with
                      | mk recTyInst st3a =>
                        rw [hr1] at hct1; dsimp only at hct1 ⊢
                        have hs3a := hct1.2.2.2.2.2.2
                        have hs03a := hs03.trans hs3a
                        by_cases hs1b : hSlotsNever recTyInst (hd.majorIdx + 1) = true
                        · rw [ite_eq_left hs1b]
                          exact ⟨fun ok1 st4 hr => by
                            obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj hr.symm
                            refine ⟨hct1.2.2.2.2.2.1, hs3a, fun _ => ?_⟩
                            have hc0 := certs_of_hSlotsNever (env := envAt st.taskLimit) (d := d)
                              (T := recTyInst)
                              (args := eFull.getAppArgs.take hd.majorIdx ++ [expandLets st.lets hit.major.toExpr])
                              (by rw [hlen1]; exact hs1b)
                            rw [hct1.2.2.1] at hc0; exact hc0,
                            fun _ hr => nomatch hr⟩
                        · rw [ite_eq_right hs1b]
                          have hrtOk : NbEExprOk (envAt st3a.taskLimit) st3a.lets recTyInst :=
                            hs3a.limEq ▸ hs3a.letsEq ▸ NbEExprOk.of_noLet hct1.1 hct1.2.1 hct1.2.2.2.1
                          have hrtWs : (expandLets st3a.lets recTyInst.toExpr).wscopedB d = true := by
                            rw [hs3a.letsEq, expandLets_of_hHasNoLetFVar _ hct1.1 hct1.2.1]
                            exact wscopedB_of_fvarBoundDeep_zero d hct1.2.2.2.2.1
                          have hsp1 : ∀ a ∈ hd.args.take hd.majorIdx ++ [hit.major],
                              NbEExprOk (envAt st3a.taskLimit) st3a.lets a ∧
                              (expandLets st3a.lets a.toExpr).wscopedB d = true := fun a ha => by
                            rw [hs03a.limEq, hs03a.letsEq]
                            rcases List.mem_append.mp ha with h1 | h2
                            · exact ⟨hokArgsOk a (List.mem_of_mem_take h1), hwsArgs a (List.mem_of_mem_take h1)⟩
                            · rw [List.mem_singleton] at h2; subst h2; exact ⟨hmajOk, hmajWs⟩
                          have hic := ih.iotaCertsSpine d true recTyInst []
                            (hd.args.take hd.majorIdx ++ [hit.major]) st3a hdLe hct1.2.2.2.2.2.1
                            (hs03a.limEq.trans hlim) hrtOk hrtWs (fun _ hx => nomatch hx) hsp1 rfl
                          exact ⟨fun ok1 st4 hr => by
                            obtain ⟨hi4, hs4, hcs⟩ := hic.1 ok1 st4 hr
                            refine ⟨hi4, hs3a.trans hs4, fun hok1 => ?_⟩
                            have hcs' := hs03a.limEq ▸ hs03a.letsEq ▸ hcs hok1
                            rw [List.map_nil, Expr.instantiateList_nil,
                                expandLets_of_hHasNoLetFVar _ hct1.1 hct1.2.1, hct1.2.2.1,
                                List.map_append, List.map_take, List.map_cons, List.map_nil, ← hargsFull] at hcs'
                            exact hcs',
                            fun st4 hr => by obtain ⟨hi4, hs4⟩ := hic.2 st4 hr; exact ⟨hi4, hs3a.trans hs4⟩⟩
                  cases hro1 : (if hSlotsNever hd.cv.type (hd.majorIdx + 1) = true then NbEBoolRes.ok true st3
                      else
                        let ⟨recTyInst, st3a⟩ := nbeConstTyAtCtx taskCtx hd.cv hd.us st3
                        if hSlotsNever recTyInst (hd.majorIdx + 1) = true then NbEBoolRes.ok true st3a
                        else nbeIotaCertsSpine fuel taskCtx d true recTyInst []
                          (hd.args.take hd.majorIdx ++ [hit.major]) st3a) with
                  | err st4 =>
                    dsimp only; obtain ⟨hi4, hs4⟩ := hok1Spec.2 st4 hro1
                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEOptRes.err.inj h.symm; exact ⟨hi4, hs03.trans hs4⟩⟩
                  | ok ok1 st4 =>
                    obtain ⟨hi4, hs4, hcerts1P⟩ := hok1Spec.1 ok1 st4 hro1
                    have hs04 := hs03.trans hs4
                    cases ok1 with
                    | false =>
                      dsimp only
                      exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hi4, hs04, fun _ ho => nomatch ho⟩,
                             fun _ h => nomatch h⟩
                    | true =>
                      dsimp only
                      have hcerts1 := hcerts1P rfl
                      have hmlenE : (expandLets st.lets hit.major.toExpr).getAppArgs.length =
                          hit.mr.rule.ctorParams + hit.mr.rule.nfields := by
                        rw [hmargsE, List.length_map]; exact hmlen
                      let ctorArity := hit.mr.rule.ctorParams + hit.mr.rule.nfields
                      let needIdx := !Nat.beq hd.majorIdx hd.ruleParams
                      have hok2Spec :
                          let ok2Step : NbEBoolRes :=
                            if hSlotsNever hit.mr.cvj.type ctorArity && !needIdx then NbEBoolRes.ok true st4
                            else
                              let ⟨ctorTyInst, st4a⟩ := nbeConstTyAtCtx taskCtx hit.mr.cvj hit.mr.usj st4
                              let step2 : NbEBoolRes :=
                                if hSlotsNever hit.mr.cvj.type ctorArity || hSlotsNever ctorTyInst ctorArity then
                                  NbEBoolRes.ok true st4a
                                else nbeIotaCertsSpine fuel taskCtx d true ctorTyInst [] hit.mr.margs st4a
                              match step2 with
                              | NbEBoolRes.err st5 => NbEBoolRes.err st5
                              | NbEBoolRes.ok false st5 => NbEBoolRes.ok false st5
                              | NbEBoolRes.ok true st5 =>
                                if !needIdx then NbEBoolRes.ok true st5
                                else
                                  match hPiResidual ctorTyInst hit.mr.margs with
                                  | some residual =>
                                    match nbeLetHead? st5.lets residual with
                                    | some _ => NbEBoolRes.ok false st5
                                    | none =>
                                      nbeDefEqList fuel taskCtx d
                                        ((hGetAppArgs residual).drop hit.mr.rule.ctorParams)
                                        ((hd.args.take hd.majorIdx).drop hd.ruleParams) st5
                                  | none => NbEBoolRes.ok false st5
                          (∀ ok2 st5, ok2Step = .ok ok2 st5 →
                            NbEWorkerInv ctxF envAt lps st5 ∧ NbERedStep st4 st5 ∧
                            (ok2 = true →
                              Certs (envAt st.taskLimit) d true
                                (hit.mr.cvj.toConstantVal.type.instantiateLevelParams hit.mr.cvj.levelParams hit.mr.usj)
                                (expandLets st.lets hit.major.toExpr).getAppArgs ∧
                              ∃ residual,
                                (hd.majorIdx ≠ hd.ruleParams →
                                  piResidual
                                    (hit.mr.cvj.toConstantVal.type.instantiateLevelParams hit.mr.cvj.levelParams hit.mr.usj)
                                    (expandLets st.lets hit.major.toExpr).getAppArgs = some residual) ∧
                                (hd.majorIdx ≠ hd.ruleParams →
                                  DefEqList (envAt st.taskLimit) d
                                    (residual.getAppArgs.drop hit.mr.rule.toRecRule.ctorParams)
                                    ((eFull.getAppArgs.take hd.majorIdx).drop hd.ruleParams)))) ∧
                          (∀ st5, ok2Step = .err st5 → NbEWorkerInv ctxF envAt lps st5 ∧ NbERedStep st4 st5) := by
                        dsimp only
                        by_cases hfast2 : (hSlotsNever hit.mr.cvj.type ctorArity && !needIdx) = true
                        · rw [ite_eq_left hfast2]
                          simp only [Bool.and_eq_true, needIdx, Bool.not_not] at hfast2
                          have heqmr : hd.majorIdx = hd.ruleParams := Nat.eq_of_beq_eq_true hfast2.2
                          exact ⟨fun ok2 st5 hr => by
                            obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj hr.symm
                            exact ⟨hi4, .refl _, fun _ =>
                              ⟨certs_of_hSlotsNever_instLevelParams (by rw [hmlenE]; exact hfast2.1),
                               .bvar 0, fun hne => absurd heqmr hne, fun hne => absurd heqmr hne⟩⟩,
                            fun _ hr => nomatch hr⟩
                        · rw [ite_eq_right hfast2]
                          have hct2 := nbeConstTyAtCtx_of_find htl (htc st4 (hs04.limEq.trans hlim)) hi4
                            (hs04.limEq ▸ hfcj) (fun _ h => by cases h) rfl hcvjW (us := hit.mr.usj)
                          cases hr2 : nbeConstTyAtCtx taskCtx hit.mr.cvj hit.mr.usj st4 with
                          | mk ctorTyInst st4a =>
                            rw [hr2] at hct2; dsimp only at hct2 ⊢
                            have hs4a := hct2.2.2.2.2.2.2
                            have hs04a := hs04.trans hs4a
                            have hct2Ok : NbEExprOk (envAt st4a.taskLimit) st4a.lets ctorTyInst :=
                              hs4a.limEq ▸ hs4a.letsEq ▸ NbEExprOk.of_noLet hct2.1 hct2.2.1 hct2.2.2.2.1
                            have hct2Ws : (expandLets st4a.lets ctorTyInst.toExpr).wscopedB d = true := by
                              rw [hs4a.letsEq, expandLets_of_hHasNoLetFVar _ hct2.1 hct2.2.1]
                              exact wscopedB_of_fvarBoundDeep_zero d hct2.2.2.2.2.1
                            have hstep2Spec :
                                let step2 : NbEBoolRes :=
                                  if hSlotsNever hit.mr.cvj.type ctorArity || hSlotsNever ctorTyInst ctorArity then
                                    NbEBoolRes.ok true st4a
                                  else nbeIotaCertsSpine fuel taskCtx d true ctorTyInst [] hit.mr.margs st4a
                                (∀ okS st5, step2 = .ok okS st5 →
                                  NbEWorkerInv ctxF envAt lps st5 ∧ NbERedStep st4a st5 ∧
                                  (okS = true → Certs (envAt st.taskLimit) d true
                                    (hit.mr.cvj.toConstantVal.type.instantiateLevelParams hit.mr.cvj.levelParams hit.mr.usj)
                                    (expandLets st.lets hit.major.toExpr).getAppArgs)) ∧
                                (∀ st5, step2 = .err st5 → NbEWorkerInv ctxF envAt lps st5 ∧ NbERedStep st4a st5) := by
                              dsimp only
                              by_cases hsc : (hSlotsNever hit.mr.cvj.type ctorArity || hSlotsNever ctorTyInst ctorArity) = true
                              · rw [ite_eq_left hsc]
                                exact ⟨fun okS st5 hr => by
                                  obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj hr.symm
                                  refine ⟨hct2.2.2.2.2.2.1, .refl _, fun _ => ?_⟩
                                  rcases (Bool.or_eq_true _ _).mp hsc with hsC1 | hsC2
                                  · exact certs_of_hSlotsNever_instLevelParams (by rw [hmlenE]; exact hsC1)
                                  · have hc0 := certs_of_hSlotsNever (env := envAt st.taskLimit) (d := d)
                                      (T := ctorTyInst) (args := (expandLets st.lets hit.major.toExpr).getAppArgs)
                                      (by rw [hmlenE]; exact hsC2)
                                    rw [hct2.2.2.1] at hc0; exact hc0,
                                  fun _ hr => nomatch hr⟩
                              · rw [ite_eq_right hsc]
                                have hic := ih.iotaCertsSpine d true ctorTyInst [] hit.mr.margs st4a hdLe
                                  hct2.2.2.2.2.2.1 (hs04a.limEq.trans hlim) hct2Ok hct2Ws
                                  (fun _ hx => nomatch hx)
                                  (fun a ha => hs04a.limEq ▸ hs04a.letsEq ▸ hmargsOk a ha) rfl
                                exact ⟨fun okS st5 hr => by
                                  obtain ⟨hi5, hs5, hcs⟩ := hic.1 okS st5 hr
                                  refine ⟨hi5, hs5, fun hokS => ?_⟩
                                  have hcs' := hs04a.limEq ▸ hs04a.letsEq ▸ hcs hokS
                                  rw [List.map_nil, Expr.instantiateList_nil,
                                      expandLets_of_hHasNoLetFVar _ hct2.1 hct2.2.1, hct2.2.2.1, ← hmargsE] at hcs'
                                  exact hcs', hic.2⟩
                            cases hrS2 : (if (hSlotsNever hit.mr.cvj.type ctorArity || hSlotsNever ctorTyInst ctorArity) = true then
                                  NbEBoolRes.ok true st4a
                                else nbeIotaCertsSpine fuel taskCtx d true ctorTyInst [] hit.mr.margs st4a) with
                            | err st5 =>
                              dsimp only; obtain ⟨hi5, hs5⟩ := hstep2Spec.2 st5 hrS2
                              exact ⟨(fun _ _ hr => nomatch hr), fun st' hr => by obtain rfl := NbEBoolRes.err.inj hr.symm; exact ⟨hi5, hs4a.trans hs5⟩⟩
                            | ok okS st5 =>
                              obtain ⟨hi5, hs5, hcerts2P⟩ := hstep2Spec.1 okS st5 hrS2
                              have hs45 := hs4a.trans hs5
                              have hs05 := hs04.trans hs45
                              cases okS with
                              | false =>
                                dsimp only
                                exact ⟨fun ok2 st' hr => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj hr.symm; exact ⟨hi5, hs45, fun hf => nomatch hf⟩,
                                       fun _ hr => nomatch hr⟩
                              | true =>
                                dsimp only
                                have hcerts2 := hcerts2P rfl
                                by_cases hni : (!needIdx) = true
                                · rw [ite_eq_left hni]
                                  simp only [needIdx, Bool.not_not] at hni
                                  have heqmr : hd.majorIdx = hd.ruleParams := Nat.eq_of_beq_eq_true hni
                                  exact ⟨fun ok2 st' hr => by
                                    obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj hr.symm
                                    exact ⟨hi5, hs45, fun _ => ⟨hcerts2, .bvar 0, fun hne => absurd heqmr hne, fun hne => absurd heqmr hne⟩⟩,
                                    fun _ hr => nomatch hr⟩
                                · rw [ite_eq_right hni]
                                  cases hres : hPiResidual ctorTyInst hit.mr.margs with
                                  | none =>
                                    dsimp only
                                    exact ⟨fun ok2 st' hr => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj hr.symm; exact ⟨hi5, hs45, fun hf => nomatch hf⟩,
                                           fun _ hr => nomatch hr⟩
                                  | some residual =>
                                    dsimp only
                                    cases hlhr : nbeLetHead? st5.lets residual with
                                    | some _ =>
                                      dsimp only
                                      exact ⟨fun ok2 st' hr => by obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj hr.symm; exact ⟨hi5, hs45, fun hf => nomatch hf⟩,
                                             fun _ hr => nomatch hr⟩
                                    | none =>
                                      dsimp only
                                      obtain ⟨hresW, hresE⟩ := hPiResidual_spec hct2.1 (fun a ha => (hmargsOk a ha).1.1) hres
                                      have hresExp0 := expandLets_piResidual hinv.letsInv hresE
                                      rw [expandLets_of_hHasNoLetFVar _ hct2.1 hct2.2.1, hct2.2.2.1, List.map_map] at hresExp0
                                      have hresExp : piResidual
                                          (hit.mr.cvj.toConstantVal.type.instantiateLevelParams hit.mr.cvj.levelParams hit.mr.usj)
                                          (expandLets st.lets hit.major.toExpr).getAppArgs =
                                          some (expandLets st.lets residual.toExpr) := by
                                        rw [hmargsE]; exact hresExp0
                                      have hresBel : residual.toExpr.letsBelow st.lets.count.toNat :=
                                        piResidual_letsBelow
                                          ((letsBelow_zero_of_hHasNoLetFVar hct2.1 hct2.2.1).mono (Nat.zero_le _))
                                          (fun y hy => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hmargsOk a ha).1.2.1) hresE
                                      have hresCr : (expandLets st.lets residual.toExpr).constsResolve (envAt st.taskLimit) = true :=
                                        constsResolve_piResidual _ _ _
                                          (by dsimp only [HConstantVal.toConstantVal]; rw [← hct2.2.2.1]; exact hs04.limEq ▸ hct2.2.2.2.1)
                                          (fun y hy => by
                                            rw [hmargsE] at hy
                                            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hmargsOk a ha).1.2.2) hresExp
                                      have hresWs : (expandLets st.lets residual.toExpr).wscopedB d = true :=
                                        wscopedB_piResidual
                                          (by dsimp only [HConstantVal.toConstantVal]; rw [← hct2.2.2.1]; exact wscopedB_of_fvarBoundDeep_zero d hct2.2.2.2.2.1)
                                          (fun y hy => by
                                            rw [hmargsE] at hy
                                            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hmargsOk a ha).2) hresExp
                                      obtain ⟨hgaW, hgaE⟩ := hGetAppArgs_spec hresW
                                      have hgaExp := expandLets_getApp_of_nonLetFn st.lets residual.toExpr
                                        (nbeLetHead?_none_getAppFn hresW (hs05.letsEq ▸ hlhr))
                                      have hgaMap : (hGetAppArgs residual).map (fun a => expandLets st.lets a.toExpr) =
                                          (expandLets st.lets residual.toExpr).getAppArgs := by
                                        rw [hgaExp.2, ← hgaE, List.map_map]; rfl
                                      have hgaBel : ∀ a ∈ hGetAppArgs residual, a.toExpr.letsBelow st.lets.count.toNat :=
                                        hGetAppArgsAcc_letsBelow residual [] hresBel (fun _ hx => nomatch hx)
                                      have hdl := ih.defEqList d
                                        ((hGetAppArgs residual).drop hit.mr.rule.ctorParams)
                                        ((hd.args.take hd.majorIdx).drop hd.ruleParams) st5 hdLe hi5
                                        (hs05.limEq.trans hlim)
                                        (fun a ha => by
                                          have ham := List.mem_of_mem_drop ha
                                          rw [hs05.limEq, hs05.letsEq]
                                          exact ⟨⟨hgaW a ham, hgaBel a ham,
                                            constsResolve_getAppArgs hresCr _ (hgaMap ▸ List.mem_map_of_mem ham)⟩,
                                            wscopedB_getAppArgs hresWs _ (hgaMap ▸ List.mem_map_of_mem ham)⟩)
                                        (fun a ha => by
                                          have ham := List.mem_of_mem_take (List.mem_of_mem_drop ha)
                                          rw [hs05.limEq, hs05.letsEq]
                                          exact ⟨hokArgsOk a ham, hwsArgs a ham⟩)
                                      exact ⟨fun ok2 st' hr => by
                                        obtain ⟨hi6, hs6, hde⟩ := hdl.1 ok2 st' hr
                                        refine ⟨hi6, hs45.trans hs6, fun hok2 => ?_⟩
                                        have hde' := hs05.limEq ▸ hs05.letsEq ▸ hde hok2
                                        rw [List.map_drop, hgaMap, List.map_drop, List.map_take, ← hargsFull] at hde'
                                        exact ⟨hcerts2, expandLets st.lets residual.toExpr, fun _ => hresExp, fun _ => hde'⟩,
                                        fun st' hr => by obtain ⟨hi6, hs6⟩ := hdl.2 st' hr; exact ⟨hi6, hs45.trans hs6⟩⟩
                      have hpostOk2 : ∀ (ok2Val : NbEBoolRes),
                          (∀ ok2 st5, ok2Val = .ok ok2 st5 →
                            NbEWorkerInv ctxF envAt lps st5 ∧ NbERedStep st4 st5 ∧
                            (ok2 = true →
                              Certs (envAt st.taskLimit) d true
                                (hit.mr.cvj.toConstantVal.type.instantiateLevelParams hit.mr.cvj.levelParams hit.mr.usj)
                                (expandLets st.lets hit.major.toExpr).getAppArgs ∧
                              ∃ residual,
                                (hd.majorIdx ≠ hd.ruleParams →
                                  piResidual
                                    (hit.mr.cvj.toConstantVal.type.instantiateLevelParams hit.mr.cvj.levelParams hit.mr.usj)
                                    (expandLets st.lets hit.major.toExpr).getAppArgs = some residual) ∧
                                (hd.majorIdx ≠ hd.ruleParams →
                                  DefEqList (envAt st.taskLimit) d
                                    (residual.getAppArgs.drop hit.mr.rule.toRecRule.ctorParams)
                                    ((eFull.getAppArgs.take hd.majorIdx).drop hd.ruleParams)))) →
                          (∀ st5, ok2Val = .err st5 → NbEWorkerInv ctxF envAt lps st5 ∧ NbERedStep st4 st5) →
                          (∀ opt st',
                            (match ok2Val with
                              | NbEBoolRes.err st5 => NbEOptRes.err st5
                              | NbEBoolRes.ok false st5 => NbEOptRes.ok none st5
                              | NbEBoolRes.ok true st5 =>
                                let ⟨rhsInst, st6⟩ := st5.instLevelParamsS hd.cv.levelParams hd.us hit.mr.rule.rhs
                                let rhsArgs := hd.args.take hd.ruleParams ++ hit.mr.margs.drop hit.mr.rule.ctorParams
                                if hExprIsLam rhsInst && hAllBVarClosed rhsArgs then
                                  let bp := hPeelBetaNever rhsInst [] rhsArgs
                                  let ⟨body', st7⟩ := st6.instListClosedS bp.expr bp.subsRev 0
                                  match bp.rest with
                                  | [] => NbEOptRes.ok (some body') st7
                                  | _ :: _ =>
                                    let ⟨appR, st8⟩ := st7.mkAppNS body' bp.rest
                                    NbEOptRes.ok (some appR) st8
                                else
                                  let ⟨appR, st7⟩ := st6.mkAppNS rhsInst rhsArgs
                                  NbEOptRes.ok (some appR) st7) = NbEOptRes.ok opt st' →
                            NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
                            ∀ out, opt = some out →
                              NbEExprOk (envAt st.taskLimit) st.lets out ∧
                              (expandLets st.lets out.toExpr).wscopedB d = true ∧
                              Red (envAt st.taskLimit) d eFull (expandLets st.lets out.toExpr)) ∧
                          (∀ st',
                            (match ok2Val with
                              | NbEBoolRes.err st5 => NbEOptRes.err st5
                              | NbEBoolRes.ok false st5 => NbEOptRes.ok none st5
                              | NbEBoolRes.ok true st5 =>
                                let ⟨rhsInst, st6⟩ := st5.instLevelParamsS hd.cv.levelParams hd.us hit.mr.rule.rhs
                                let rhsArgs := hd.args.take hd.ruleParams ++ hit.mr.margs.drop hit.mr.rule.ctorParams
                                if hExprIsLam rhsInst && hAllBVarClosed rhsArgs then
                                  let bp := hPeelBetaNever rhsInst [] rhsArgs
                                  let ⟨body', st7⟩ := st6.instListClosedS bp.expr bp.subsRev 0
                                  match bp.rest with
                                  | [] => NbEOptRes.ok (some body') st7
                                  | _ :: _ =>
                                    let ⟨appR, st8⟩ := st7.mkAppNS body' bp.rest
                                    NbEOptRes.ok (some appR) st8
                                else
                                  let ⟨appR, st7⟩ := st6.mkAppNS rhsInst rhsArgs
                                  NbEOptRes.ok (some appR) st7) = NbEOptRes.err st' →
                            NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
                        intro ok2Val hok2P herr2P
                        cases ok2Val with
                        | err st5 =>
                          dsimp only; obtain ⟨hi5, hs5⟩ := herr2P st5 rfl
                          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEOptRes.err.inj h.symm; exact ⟨hi5, hs04.trans hs5⟩⟩
                        | ok ok2 st5 =>
                          obtain ⟨hi5, hs5, hok2Sem⟩ := hok2P ok2 st5 rfl
                          have hs05 := hs04.trans hs5
                          cases ok2 with
                          | false =>
                            dsimp only
                            exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm; exact ⟨hi5, hs05, fun _ ho => nomatch ho⟩,
                                   fun _ h => nomatch h⟩
                          | true =>
                            dsimp only
                            obtain ⟨hcerts2, residual, hresP, hidxP⟩ := hok2Sem rfl
                            have hredMajE : Red (envAt st.taskLimit) d (eFull.getAppArgs.getD hd.majorIdx (.bvar 0))
                                (expandLets st.lets hit.major.toExpr) := by
                              rw [hrawGetD]; exact hredMaj
                            have hrlFind' : (hd.rules.map HRecRule.toRecRule).find? (fun r' => r'.ctor == hit.mr.ctorName) =
                                some hit.mr.rule.toRecRule := findRecRuleByCtor_eq_find?_nbe _ _ ▸ hrlFind
                            have hiota : Red (envAt st.taskLimit) d eFull
                                (Expr.mkAppN (hit.mr.rule.rhs.toExpr.instantiateLevelParams hd.cv.levelParams hd.us)
                                  (eFull.getAppArgs.take hd.ruleParams ++
                                    (expandLets st.lets hit.major.toExpr).getAppArgs.drop hit.mr.rule.ctorParams)) :=
                              Red.iota hfnFull hokFind halenFull hokUsLen hredMajE hmfn hfcj hrlFind'
                                hmlenE hneInert hlevE hparamOk' hcerts1 hcerts2 hresP hidxP
                            have hrhsSp := NbEWorkerState.instLevelParamsS_spec hi5 hd.cv.levelParams hd.us hrlW.2
                            have hrhsLets := st5.instLevelParamsS_letsEq hd.cv.levelParams hd.us hit.mr.rule.rhs
                            cases hrI : st5.instLevelParamsS hd.cv.levelParams hd.us hit.mr.rule.rhs with
                            | mk rhsInst st6 =>
                              rw [hrI] at hrhsSp hrhsLets; dsimp only at hrhsSp hrhsLets ⊢
                              have hs6 := NbERedStep.ofLetsEq hrhsSp.2.2.2 hrhsLets
                              have hs06 := hs05.trans hs6
                              have hrhsNoFv : hit.mr.rule.rhs.toExpr.hasFvar = false :=
                                ((htl.storeClosed st.taskLimit).rhs hokFind _ (List.mem_map_of_mem hrlMem)).1
                              have hrhsFv0 : fvarBoundDeep rhsInst.toExpr = 0 := by
                                rw [hrhsSp.2.1, fvarBoundDeep_instLevelParams, fvarBoundDeep_of_hasFvar_false _ hrhsNoFv]
                              have hrhsNoLet : hHasNoLetFVar rhsInst = true := by
                                unfold hHasNoLetFVar; rw [hrhsSp.1.fvarBound_eq, hrhsFv0]; decide
                              have hrhsExp : expandLets st.lets rhsInst.toExpr =
                                  hit.mr.rule.rhs.toExpr.instantiateLevelParams hd.cv.levelParams hd.us := by
                                rw [expandLets_of_hHasNoLetFVar _ hrhsSp.1 hrhsNoLet, hrhsSp.2.1]
                              have hrhsCr0 : hit.mr.rule.rhs.toExpr.constsResolve (envAt st.taskLimit) = true :=
                                ((htc'.envWF _ (List.mem_of_find?_eq_some hokFind)).2.2.2.2.2.1 _ _ _ _ rfl
                                  hit.mr.rule.toRecRule (List.mem_map_of_mem hrlMem)).2.2.1
                              have hrhsCr : (expandLets st.lets rhsInst.toExpr).constsResolve (envAt st.taskLimit) = true := by
                                rw [hrhsExp, Expr.constsResolve_instantiateLevelParams]; exact hrhsCr0
                              have hrhsWs : (expandLets st.lets rhsInst.toExpr).wscopedB d = true := by
                                rw [expandLets_of_hHasNoLetFVar _ hrhsSp.1 hrhsNoLet]
                                exact wscopedB_of_fvarBoundDeep_zero d hrhsFv0
                              have hrhsOk : NbEExprOk (envAt st.taskLimit) st.lets rhsInst :=
                                ⟨hrhsSp.1, (letsBelow_zero_of_hHasNoLetFVar hrhsSp.1 hrhsNoLet).mono (Nat.zero_le _), hrhsCr⟩
                              let rhsArgs := hd.args.take hd.ruleParams ++ hit.mr.margs.drop hit.mr.rule.ctorParams
                              have hrhsArgsOk : ∀ a ∈ rhsArgs,
                                  NbEExprOk (envAt st.taskLimit) st.lets a ∧
                                  (expandLets st.lets a.toExpr).wscopedB d = true := fun a ha => by
                                rcases List.mem_append.mp ha with h1 | h2
                                · exact ⟨hokArgsOk a (List.mem_of_mem_take h1), hwsArgs a (List.mem_of_mem_take h1)⟩
                                · exact hmargsOk a (List.mem_of_mem_drop h2)
                              have hrhsArgsExp : rhsArgs.map (fun a => expandLets st.lets a.toExpr) =
                                  eFull.getAppArgs.take hd.ruleParams ++
                                    (expandLets st.lets hit.major.toExpr).getAppArgs.drop hit.mr.rule.ctorParams := by
                                simp only [rhsArgs, List.map_append, List.map_take, List.map_drop, hargsFull, hmargsE]
                              by_cases hbeta : (hExprIsLam rhsInst && hAllBVarClosed rhsArgs) = true
                              · rw [ite_eq_left hbeta]
                                have hclA : hAllBVarClosed rhsArgs = true := (Bool.and_eq_true _ _).mp hbeta |>.2
                                have hcl0 : ∀ a ∈ rhsArgs, a.Wf ∧ a.toExpr.letsBelow st.lets.count.toNat ∧ a.toExpr.bvarBound = 0 :=
                                  fun a ha => ⟨(hrhsArgsOk a ha).1.1, (hrhsArgsOk a ha).1.2.1,
                                    (hAllBVarClosed_iff (fun x hx => (hrhsArgsOk x hx).1.1)).mp hclA a ha⟩
                                have hbp := nbePeelBetaNever_red (d := d) hinv.letsInv rhsInst [] rhsArgs
                                  hrhsOk.1 hrhsOk.2.1 (fun _ hx => nomatch hx) hcl0
                                dsimp only at hbp
                                rw [List.map_nil, Expr.instantiateList_nil, hrhsExp, hrhsArgsExp] at hbp
                                have hbpAll := hPeelBetaNever_exprOk_ws (d := d) rhsInst [] rhsArgs
                                  (fun _ hx => nomatch hx) hrhsArgsOk hrhsOk hrhsWs
                                dsimp only at hbpAll
                                have hbpOk := hbpAll.2.2.1
                                have hbpFull :
                                    NbEExprOk (envAt st.taskLimit) st.lets (hPeelBetaNever rhsInst [] rhsArgs).expr ∧
                                    (expandLets st.lets (hPeelBetaNever rhsInst [] rhsArgs).expr.toExpr).wscopedB d = true ∧
                                    (∀ a ∈ (hPeelBetaNever rhsInst [] rhsArgs).rest,
                                      NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true) :=
                                  ⟨hbpAll.1, hbpAll.2.1, hbpAll.2.2.2⟩
                                have hilSp := NbEWorkerState.instListClosedS_spec hrhsSp.2.2.1 (d := 0) hbp.1
                                  (fun s hs => ⟨(hbp.2.2.1 s hs).1, (hbp.2.2.1 s hs).2.2⟩)
                                have hilLets := st6.instListClosedS_letsEq (hPeelBetaNever rhsInst [] rhsArgs).expr
                                  (hPeelBetaNever rhsInst [] rhsArgs).subsRev 0
                                cases hrIL : st6.instListClosedS (hPeelBetaNever rhsInst [] rhsArgs).expr
                                    (hPeelBetaNever rhsInst [] rhsArgs).subsRev 0 with
                                | mk body' st7 =>
                                  rw [hrIL] at hilSp hilLets; dsimp only at hilSp hilLets ⊢
                                  have hs7 := NbERedStep.ofLetsEq hilSp.2.2.2 hilLets
                                  have hs07 := hs06.trans hs7
                                  have hbdExp : expandLets st.lets body'.toExpr =
                                      (expandLets st.lets (hPeelBetaNever rhsInst [] rhsArgs).expr.toExpr).instantiateList
                                        ((hPeelBetaNever rhsInst [] rhsArgs).subsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
                                    rw [hilSp.2.1]
                                    exact expandLets_instList_closed hinv.letsInv
                                      (fun s hs => ⟨(hbp.2.2.1 s hs).2.1, (hbp.2.2.1 s hs).2.2⟩) _ 0
                                  have hbdBel : body'.toExpr.letsBelow st.lets.count.toNat := by
                                    rw [hilSp.2.1]
                                    exact instantiateList_letsBelow
                                      (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbp.2.2.1 s hs).2.1)
                                      (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbp.2.2.1 s hs).2.2)
                                      0 hbp.2.1
                                  have hbdCr : (expandLets st.lets body'.toExpr).constsResolve (envAt st.taskLimit) = true := by
                                    rw [hbdExp]
                                    exact constsResolve_instantiateList _ _ 0 hbpFull.1.2.2 (fun y hy => by
                                      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpOk s hs).1.2.2)
                                  have hbdWs : (expandLets st.lets body'.toExpr).wscopedB d = true := by
                                    rw [hbdExp]
                                    exact wscopedB_instantiateList 0 hbpFull.2.1 (fun y hy => by
                                      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpOk s hs).2)
                                  cases hrest : (hPeelBetaNever rhsInst [] rhsArgs).rest with
                                  | nil =>
                                    dsimp only
                                    rw [hrest, List.map_nil] at hbp
                                    exact ⟨fun o st' h => by
                                      obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm
                                      refine ⟨hilSp.2.2.1, hs07, fun out ho => ?_⟩
                                      obtain rfl := Option.some.inj ho
                                      exact ⟨⟨hilSp.1, hbdBel, hbdCr⟩, hbdWs,
                                        hiota.trans (by rw [hbdExp]; exact hbp.2.2.2.2)⟩,
                                      fun _ h => nomatch h⟩
                                  | cons r0 rs =>
                                    dsimp only
                                    have hmkSp := NbEWorkerState.mkAppNS_spec hilSp.2.2.1 hilSp.1
                                      (fun a ha => (hbpFull.2.2 a (hrest ▸ ha)).1.1)
                                    have hmkLets := st7.mkAppNS_letsEq body' (r0 :: rs)
                                    cases hrM : st7.mkAppNS body' (r0 :: rs) with
                                    | mk appR st8 =>
                                      rw [hrM] at hmkSp hmkLets; dsimp only at hmkSp hmkLets ⊢
                                      have hs8 := NbERedStep.ofLetsEq hmkSp.2.2.2 hmkLets
                                      have hs08 := hs07.trans hs8
                                      have happExp : expandLets st.lets appR.toExpr =
                                          Expr.mkAppN (expandLets st.lets body'.toExpr)
                                            ((r0 :: rs).map (fun a => expandLets st.lets a.toExpr)) := by
                                        rw [hmkSp.2.1, expandLets_mkAppN, List.map_map]; rfl
                                      have happBel : appR.toExpr.letsBelow st.lets.count.toNat := by
                                        rw [hmkSp.2.1]
                                        exact mkAppN_letsBelow_nbe _ _ hbdBel (fun y hy => by
                                          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
                                          exact (hbpFull.2.2 a (hrest ▸ ha)).1.2.1)
                                      have happCr : (expandLets st.lets appR.toExpr).constsResolve (envAt st.taskLimit) = true := by
                                        rw [happExp]
                                        exact constsResolve_mkAppN _ _ hbdCr (fun y hy => by
                                          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
                                          exact (hbpFull.2.2 a (hrest ▸ ha)).1.2.2)
                                      have happWs : (expandLets st.lets appR.toExpr).wscopedB d = true := by
                                        rw [happExp]
                                        exact wscopedB_mkAppN hbdWs (fun y hy => by
                                          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
                                          exact (hbpFull.2.2 a (hrest ▸ ha)).2)
                                      exact ⟨fun o st' h => by
                                        obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm
                                        refine ⟨hmkSp.2.2.1, hs08, fun out ho => ?_⟩
                                        obtain rfl := Option.some.inj ho
                                        refine ⟨⟨hmkSp.1, happBel, happCr⟩, happWs, hiota.trans ?_⟩
                                        rw [happExp, hbdExp, ← hrest]; exact hbp.2.2.2.2,
                                        fun _ h => nomatch h⟩
                              · rw [ite_eq_right hbeta]
                                have hmkSp := NbEWorkerState.mkAppNS_spec hrhsSp.2.2.1 hrhsOk.1
                                  (fun a ha => (hrhsArgsOk a ha).1.1)
                                have hmkLets := st6.mkAppNS_letsEq rhsInst rhsArgs
                                cases hrM : st6.mkAppNS rhsInst rhsArgs with
                                | mk appR st7 =>
                                  rw [hrM] at hmkSp hmkLets; dsimp only at hmkSp hmkLets ⊢
                                  have hs7 := NbERedStep.ofLetsEq hmkSp.2.2.2 hmkLets
                                  have hs07 := hs06.trans hs7
                                  have happExp : expandLets st.lets appR.toExpr =
                                      Expr.mkAppN (hit.mr.rule.rhs.toExpr.instantiateLevelParams hd.cv.levelParams hd.us)
                                        (eFull.getAppArgs.take hd.ruleParams ++
                                          (expandLets st.lets hit.major.toExpr).getAppArgs.drop hit.mr.rule.ctorParams) := by
                                    rw [hmkSp.2.1, expandLets_mkAppN, hrhsExp, List.map_map]; exact congrArg _ hrhsArgsExp
                                  have happBel : appR.toExpr.letsBelow st.lets.count.toNat := by
                                    rw [hmkSp.2.1]
                                    exact mkAppN_letsBelow_nbe _ _ hrhsOk.2.1 (fun y hy => by
                                      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hrhsArgsOk a ha).1.2.1)
                                  have happCr : (expandLets st.lets appR.toExpr).constsResolve (envAt st.taskLimit) = true := by
                                    rw [hmkSp.2.1, expandLets_mkAppN, List.map_map]
                                    exact constsResolve_mkAppN _ _ hrhsCr (fun y hy => by
                                      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hrhsArgsOk a ha).1.2.2)
                                  have happWs : (expandLets st.lets appR.toExpr).wscopedB d = true := by
                                    rw [hmkSp.2.1, expandLets_mkAppN, List.map_map]
                                    exact wscopedB_mkAppN hrhsWs (fun y hy => by
                                      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hrhsArgsOk a ha).2)
                                  exact ⟨fun o st' h => by
                                    obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj h.symm
                                    refine ⟨hmkSp.2.2.1, hs07, fun out ho => ?_⟩
                                    obtain rfl := Option.some.inj ho
                                    exact ⟨⟨hmkSp.1, happBel, happCr⟩, happWs, by rw [happExp]; exact hiota⟩,
                                    fun _ h => nomatch h⟩
                      exact hpostOk2 _ hok2Spec.1 hok2Spec.2
  exact hpostPrep _ hprepSpec.1 hprepSpec.2

/-! ### 20. `nbeWhnfBetaSpine` -/

private theorem nbeWhnfBetaSpine_succ (ctx : FinalHEnv .anon) (cheap : Bool) (depth : Nat)
    (e : HExpr .anon) (subsRev args : List (HExpr .anon)) (st : NbEWorkerState) :
    nbeWhnfBetaSpine (fuel + 1) ctx cheap depth e subsRev args st =
    match args with
    | [] =>
      let ⟨e', st0⟩ := st.instListClosedS e subsRev 0
      match hExprAsLam? e' with
      | some _ => .ok e' st0
      | none => nbeWhnfCoreStep fuel ctx cheap depth e' st0
    | arg :: rest =>
      match hExprAsLam? e with
      | none =>
        let ⟨e', st0⟩ := st.instListClosedS e subsRev 0
        let ⟨appE, st1⟩ := st0.mkAppNS e' (arg :: rest)
        nbeWhnfCoreStep fuel ctx cheap depth appE st1
      | some p =>
        if Nat.beq (HExpr.bvarBound arg) 0 then
          if p.bmeta.pw.isNever then
            nbeWhnfBetaSpine fuel ctx cheap depth p.body (arg :: subsRev) rest st
          else
            match nbeInferIO fuel ctx depth arg st with
            | .err st1 => .err st1
            | .ok ta st1 =>
              if hEqInstListClosed ta p.ty subsRev 0 then
                nbeWhnfBetaSpine fuel ctx cheap depth p.body (arg :: subsRev) rest st1
              else
                let ⟨pty, st1a⟩ := st1.instListClosedS p.ty subsRev 0
                match nbeDefEq fuel ctx depth true ta pty st1a with
                | .err st2 => .err st2
                | .ok true st2 =>
                  nbeWhnfBetaSpine fuel ctx cheap depth p.body (arg :: subsRev) rest st2
                | .ok false st2 =>
                  let ⟨e', st3⟩ := st2.instListClosedS e subsRev 0
                  let ⟨appE, st4⟩ := st3.mkAppNS e' (arg :: rest)
                  .ok appE st4
        else
          let ⟨e', st0⟩ := st.instListClosedS e subsRev 0
          let ⟨appE, st1⟩ := st0.mkAppNS e' (arg :: rest)
          .ok appE st1 := rfl

theorem step_nbeWhnfBetaSpine (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ cheap d e subsRev args st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets e →
      (expandLets st.lets e.toExpr).wscopedB d = true →
      (∀ s ∈ subsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧ (expandLets st.lets s.toExpr).wscopedB d = true) →
      (∀ a ∈ args, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true) →
      hAllBVarClosed subsRev = true →
      (∀ out st', nbeWhnfBetaSpine (fuel + 1) taskCtx cheap d e subsRev args st = .ok out st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        (expandLets st.lets out.toExpr).wscopedB d = true ∧
        Red (envAt st.taskLimit) d
          (Expr.mkAppN ((expandLets st.lets e.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
                       (args.map (fun a => expandLets st.lets a.toExpr)))
          (expandLets st.lets out.toExpr)) ∧
      (∀ st', nbeWhnfBetaSpine (fuel + 1) taskCtx cheap d e subsRev args st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro cheap d e subsRev args st hdLe hinv hlim he hwsE hsubs hargs hsubsCl
  rw [nbeWhnfBetaSpine_succ]; dsimp only
  have hsubsC0 : ∀ s ∈ subsRev, s.Wf ∧ s.toExpr.bvarBound = 0 := fun s hs =>
    ⟨(hsubs s hs).1.1, (hAllBVarClosed_iff (fun x hx => (hsubs x hx).1.1)).mp hsubsCl s hs⟩
  have hmkFallback : ∀ (stX : NbEWorkerState),
      NbEWorkerInv ctxF envAt lps stX → NbERedStep st stX →
      let r1 := stX.instListClosedS e subsRev 0
      let r2 := r1.st.mkAppNS r1.val args
      NbEWorkerInv ctxF envAt lps r2.st ∧ NbERedStep st r2.st ∧
      NbEExprOk (envAt st.taskLimit) st.lets r2.val ∧
      (expandLets st.lets r2.val.toExpr).wscopedB d = true ∧
      expandLets st.lets r2.val.toExpr =
        Expr.mkAppN ((expandLets st.lets e.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
                    (args.map (fun a => expandLets st.lets a.toExpr)) := by
    intro stX hiX hsX
    have hilSp := NbEWorkerState.instListClosedS_spec hiX (d := 0) he.1 hsubsC0
    have hilLets := stX.instListClosedS_letsEq e subsRev 0
    cases hr1 : stX.instListClosedS e subsRev 0 with
    | mk e' st0 =>
      rw [hr1] at hilSp hilLets; dsimp only at hilSp hilLets ⊢
      have hs0 := NbERedStep.ofLetsEq hilSp.2.2.2 hilLets
      have hmkSp := NbEWorkerState.mkAppNS_spec hilSp.2.2.1 hilSp.1 (fun a ha => (hargs a ha).1.1)
      have hmkLets := st0.mkAppNS_letsEq e' args
      cases hr2 : st0.mkAppNS e' args with
      | mk appE st1 =>
        rw [hr2] at hmkSp hmkLets; dsimp only at hmkSp hmkLets ⊢
        have hs1 := NbERedStep.ofLetsEq hmkSp.2.2.2 hmkLets
        have he'Exp : expandLets st.lets e'.toExpr =
            (expandLets st.lets e.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
          rw [hilSp.2.1]
          exact expandLets_instList_closed hinv.letsInv
            (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubsC0 s hs).2⟩) _ 0
        have happExp : expandLets st.lets appE.toExpr =
            Expr.mkAppN ((expandLets st.lets e.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
                        (args.map (fun a => expandLets st.lets a.toExpr)) := by
          rw [hmkSp.2.1, expandLets_mkAppN, he'Exp, List.map_map]; rfl
        have he'Bel : e'.toExpr.letsBelow st.lets.count.toNat := by
          rw [hilSp.2.1]
          exact instantiateList_letsBelow
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1)
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubsC0 s hs).2)
            0 he.2.1
        have happBel : appE.toExpr.letsBelow st.lets.count.toNat := by
          rw [hmkSp.2.1]
          exact mkAppN_letsBelow_nbe _ _ he'Bel (fun y hy => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hargs a ha).1.2.1)
        have he'Cr : (expandLets st.lets e'.toExpr).constsResolve (envAt st.taskLimit) = true := by
          rw [he'Exp]
          exact constsResolve_instantiateList _ _ 0 he.2.2 (fun y hy => by
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.2)
        have happCr : (expandLets st.lets appE.toExpr).constsResolve (envAt st.taskLimit) = true := by
          rw [happExp, ← he'Exp]
          exact constsResolve_mkAppN _ _ he'Cr (fun y hy => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hargs a ha).1.2.2)
        have he'Ws : (expandLets st.lets e'.toExpr).wscopedB d = true := by
          rw [he'Exp]
          exact wscopedB_instantiateList 0 hwsE (fun y hy => by
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2)
        have happWs : (expandLets st.lets appE.toExpr).wscopedB d = true := by
          rw [happExp, ← he'Exp]
          exact wscopedB_mkAppN he'Ws (fun y hy => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hargs a ha).2)
        exact ⟨hmkSp.2.2.1, hsX.trans (hs0.trans hs1), ⟨hmkSp.1, happBel, happCr⟩, happWs, happExp⟩
  cases args with
  | nil =>
    dsimp only
    have hilSp := NbEWorkerState.instListClosedS_spec hinv (d := 0) he.1 hsubsC0
    have hilLets := st.instListClosedS_letsEq e subsRev 0
    cases hr1 : st.instListClosedS e subsRev 0 with
    | mk e' st0 =>
      rw [hr1] at hilSp hilLets; dsimp only at hilSp hilLets ⊢
      have hs0 := NbERedStep.ofLetsEq hilSp.2.2.2 hilLets
      have he'Exp : expandLets st.lets e'.toExpr =
          (expandLets st.lets e.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
        rw [hilSp.2.1]
        exact expandLets_instList_closed hinv.letsInv
          (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubsC0 s hs).2⟩) _ 0
      have he'Bel : e'.toExpr.letsBelow st.lets.count.toNat := by
        rw [hilSp.2.1]
        exact instantiateList_letsBelow
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1)
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubsC0 s hs).2)
          0 he.2.1
      have he'Cr : (expandLets st.lets e'.toExpr).constsResolve (envAt st.taskLimit) = true := by
        rw [he'Exp]
        exact constsResolve_instantiateList _ _ 0 he.2.2 (fun y hy => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.2)
      have he'Ws : (expandLets st.lets e'.toExpr).wscopedB d = true := by
        rw [he'Exp]
        exact wscopedB_instantiateList 0 hwsE (fun y hy => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2)
      have he'Ok : NbEExprOk (envAt st.taskLimit) st.lets e' := ⟨hilSp.1, he'Bel, he'Cr⟩
      cases hlam : hExprAsLam? e' with
      | some _ =>
        dsimp only
        exact ⟨fun out st' h => by
          obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
          exact ⟨hilSp.2.2.1, hs0, he'Ok, he'Ws, by rw [List.map_nil, Expr.mkAppN, ← he'Exp]; exact .refl⟩,
          fun _ h => nomatch h⟩
      | none =>
        dsimp only
        have hwc := ih.whnfCoreStep cheap d e' st0 hdLe hilSp.2.2.1 (hs0.limEq.trans hlim)
          (hs0.limEq ▸ hs0.letsEq ▸ he'Ok) (hs0.letsEq ▸ he'Ws)
        exact ⟨fun out st' h => by
          obtain ⟨hi', hs', hoOk, hoWs, hred⟩ := hwc.1 out st' h
          exact ⟨hi', hs0.trans hs', hs0.limEq ▸ hs0.letsEq ▸ hoOk, hs0.letsEq ▸ hoWs,
            by rw [List.map_nil, Expr.mkAppN, ← he'Exp]; exact hs0.limEq ▸ hs0.letsEq ▸ hred⟩,
          fun st' h => by obtain ⟨hi', hs'⟩ := hwc.2 st' h; exact ⟨hi', hs0.trans hs'⟩⟩
  | cons arg rest =>
    dsimp only
    cases hlam : hExprAsLam? e with
    | none =>
      dsimp only
      have hfb := hmkFallback st hinv (.refl _)
      cases hr1 : st.instListClosedS e subsRev 0 with
      | mk e' st0 =>
        rw [hr1] at hfb; dsimp only at hfb ⊢
        cases hr2 : st0.mkAppNS e' (arg :: rest) with
        | mk appE st1 =>
          rw [hr2] at hfb; dsimp only at hfb ⊢
          obtain ⟨hi1, hs1, happOk, happWs, happExp⟩ := hfb
          have hwc := ih.whnfCoreStep cheap d appE st1 hdLe hi1 (hs1.limEq.trans hlim)
            (hs1.limEq ▸ hs1.letsEq ▸ happOk) (hs1.letsEq ▸ happWs)
          exact ⟨fun out st' h => by
            obtain ⟨hi', hs', hoOk, hoWs, hred⟩ := hwc.1 out st' h
            exact ⟨hi', hs1.trans hs', hs1.limEq ▸ hs1.letsEq ▸ hoOk, hs1.letsEq ▸ hoWs,
              by rw [← happExp]; exact hs1.limEq ▸ hs1.letsEq ▸ hred⟩,
            fun st' h => by obtain ⟨hi', hs'⟩ := hwc.2 st' h; exact ⟨hi', hs1.trans hs'⟩⟩
    | some p =>
      dsimp only
      obtain ⟨hh, mm, rfl⟩ := hExprAsLam?_eq_some_nbe hlam
      by_cases hbb : Nat.beq (HExpr.bvarBound arg) 0 = true
      · rw [ite_eq_left hbb]
        have hargOk := hargs arg (List.mem_cons_self ..)
        have hrestOk : ∀ a ∈ rest, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true :=
          fun a ha => hargs a (List.mem_cons_of_mem _ ha)
        have hsubs'Ok : ∀ s ∈ arg :: subsRev,
            NbEExprOk (envAt st.taskLimit) st.lets s ∧ (expandLets st.lets s.toExpr).wscopedB d = true := fun s hs => by
          rcases List.mem_cons.mp hs with rfl | hm; exact hargOk; exact hsubs s hm
        have hsubs'Cl : hAllBVarClosed (arg :: subsRev) = true := by
          unfold hAllBVarClosed; simp [hbb, hsubsCl]
        have htyCr : (expandLets st.lets p.ty.toExpr).constsResolve (envAt st.taskLimit) = true := by
          have h0 := he.2.2; rw [HExpr.toExpr, expandLets_lam, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.1
        have hbdCr : (expandLets st.lets p.body.toExpr).constsResolve (envAt st.taskLimit) = true := by
          have h0 := he.2.2; rw [HExpr.toExpr, expandLets_lam, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.2
        have htyWs : (expandLets st.lets p.ty.toExpr).wscopedB d = true := by
          rw [HExpr.toExpr, expandLets_lam, Expr.wscopedB, Bool.and_eq_true] at hwsE; exact hwsE.1
        have hbdWs : (expandLets st.lets p.body.toExpr).wscopedB d = true := by
          rw [HExpr.toExpr, expandLets_lam, Expr.wscopedB, Bool.and_eq_true] at hwsE; exact hwsE.2
        have htyOk : NbEExprOk (envAt st.taskLimit) st.lets p.ty := ⟨he.1.inv_lam.1, he.2.1.1, htyCr⟩
        have hbdOk : NbEExprOk (envAt st.taskLimit) st.lets p.body := ⟨he.1.inv_lam.2, he.2.1.2, hbdCr⟩
        have hinstCons : ((expandLets st.lets p.body.toExpr).instantiateList
            (subsRev.map (fun s => expandLets st.lets s.toExpr)) 1).instantiate1 (expandLets st.lets arg.toExpr) 0 =
            (expandLets st.lets p.body.toExpr).instantiateList
              (expandLets st.lets arg.toExpr :: subsRev.map (fun s => expandLets st.lets s.toExpr)) 0 :=
          (Ix.Kernel.Expr.instantiateList_cons (subsRev.map (fun s => expandLets st.lets s.toExpr))
            (expandLets st.lets p.body.toExpr) (expandLets st.lets arg.toExpr) 0).symm
        by_cases hnev : p.bmeta.pw.isNever = true
        · rw [ite_eq_left hnev]
          have hnext := ih.whnfBetaSpine cheap d p.body (arg :: subsRev) rest st hdLe hinv hlim
            hbdOk hbdWs hsubs'Ok hrestOk hsubs'Cl
          exact ⟨fun out st' h => by
            obtain ⟨hi', hs', hoOk, hoWs, hred⟩ := hnext.1 out st' h
            refine ⟨hi', hs', hoOk, hoWs, .trans ?_ hred⟩
            simp only [List.map_cons, Expr.mkAppN, HExpr.toExpr, expandLets_lam]
            rw [Expr.instantiateList.eq_def]; dsimp only; rw [← hinstCons]
            exact red_mkAppN_fn_nbe (.betaGate hnev) _,
            hnext.2⟩
        · rw [ite_eq_right hnev]
          have hinf := ih.inferIO d arg st hdLe hinv hlim hargOk.1 hargOk.2
          cases hri : nbeInferIO fuel taskCtx d arg st with
          | err st1 =>
            dsimp only; obtain ⟨hi1, hs1⟩ := hinf.2 st1 hri
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
          | ok ta st1 =>
            dsimp only; obtain ⟨hi1, hs1, htaOk, htaWs, hinfA⟩ := hinf.1 ta st1 hri
            by_cases heqi : hEqInstListClosed ta p.ty subsRev 0 = true
            · rw [ite_eq_left heqi]
              have htaEq0 : ta.toExpr = p.ty.toExpr.instantiateList (subsRev.map HExpr.toExpr) 0 :=
                Ix.Kernel.hEqInstListClosed_sound (fun s hs => (hsubsC0 s hs).2) htyOk.1 heqi
              have htaEq : expandLets st.lets ta.toExpr =
                  (expandLets st.lets p.ty.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
                rw [htaEq0]
                exact expandLets_instList_closed hinv.letsInv
                  (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubsC0 s hs).2⟩) _ 0
              have hnext := ih.whnfBetaSpine cheap d p.body (arg :: subsRev) rest st1 hdLe hi1
                (hs1.limEq.trans hlim) (hs1.limEq ▸ hs1.letsEq ▸ hbdOk) (hs1.letsEq ▸ hbdWs)
                (fun s hs => hs1.limEq ▸ hs1.letsEq ▸ hsubs'Ok s hs)
                (fun a ha => hs1.limEq ▸ hs1.letsEq ▸ hrestOk a ha) hsubs'Cl
              exact ⟨fun out st' h => by
                obtain ⟨hi', hs', hoOk, hoWs, hred⟩ := hnext.1 out st' h
                refine ⟨hi', hs1.trans hs', hs1.limEq ▸ hs1.letsEq ▸ hoOk, hs1.letsEq ▸ hoWs, .trans ?_ (hs1.limEq ▸ hs1.letsEq ▸ hred)⟩
                simp only [List.map_cons, Expr.mkAppN, HExpr.toExpr, expandLets_lam]
                rw [Expr.instantiateList.eq_def]; dsimp only; rw [← hinstCons]
                exact red_mkAppN_fn_nbe (.beta hinfA (htaEq ▸ .refl)) _,
                fun st' h => by obtain ⟨hi', hs'⟩ := hnext.2 st' h; exact ⟨hi', hs1.trans hs'⟩⟩
            · rw [ite_eq_right heqi]
              have hilSp := NbEWorkerState.instListClosedS_spec hi1 (d := 0) htyOk.1 hsubsC0
              have hilLets := st1.instListClosedS_letsEq p.ty subsRev 0
              cases hrP : st1.instListClosedS p.ty subsRev 0 with
              | mk pty st1a =>
                rw [hrP] at hilSp hilLets; dsimp only at hilSp hilLets ⊢
                have hs1a := NbERedStep.ofLetsEq hilSp.2.2.2 hilLets
                have hs01a := hs1.trans hs1a
                have hptyExp : expandLets st.lets pty.toExpr =
                    (expandLets st.lets p.ty.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
                  rw [hilSp.2.1]
                  exact expandLets_instList_closed hinv.letsInv
                    (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubsC0 s hs).2⟩) _ 0
                have hptyBel : pty.toExpr.letsBelow st.lets.count.toNat := by
                  rw [hilSp.2.1]
                  exact instantiateList_letsBelow
                    (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1)
                    (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubsC0 s hs).2)
                    0 htyOk.2.1
                have hptyCr : (expandLets st.lets pty.toExpr).constsResolve (envAt st.taskLimit) = true := by
                  rw [hptyExp]
                  exact constsResolve_instantiateList _ _ 0 htyCr (fun y hy => by
                    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.2)
                have hptyWs : (expandLets st.lets pty.toExpr).wscopedB d = true := by
                  rw [hptyExp]
                  exact wscopedB_instantiateList 0 htyWs (fun y hy => by
                    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2)
                have hptyOk : NbEExprOk (envAt st.taskLimit) st.lets pty := ⟨hilSp.1, hptyBel, hptyCr⟩
                have hde := ih.defeq d true ta pty st1a hdLe hilSp.2.2.1 (hs01a.limEq.trans hlim)
                  (hs01a.limEq ▸ hs01a.letsEq ▸ htaOk) (hs01a.limEq ▸ hs01a.letsEq ▸ hptyOk)
                  (hs01a.letsEq ▸ htaWs) (hs01a.letsEq ▸ hptyWs)
                cases hrd : nbeDefEq fuel taskCtx d true ta pty st1a with
                | err st2 =>
                  dsimp only; obtain ⟨hi2, hs2⟩ := hde.2 st2 hrd
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs01a.trans hs2⟩⟩
                | ok okD st2 =>
                  obtain ⟨hi2, hs2, hdeSem⟩ := hde.1 okD st2 hrd
                  have hs02 := hs01a.trans hs2
                  cases okD with
                  | true =>
                    dsimp only
                    have hdeE := hptyExp ▸ hs01a.limEq ▸ hs01a.letsEq ▸ hdeSem rfl
                    have hnext := ih.whnfBetaSpine cheap d p.body (arg :: subsRev) rest st2 hdLe hi2
                      (hs02.limEq.trans hlim) (hs02.limEq ▸ hs02.letsEq ▸ hbdOk) (hs02.letsEq ▸ hbdWs)
                      (fun s hs => hs02.limEq ▸ hs02.letsEq ▸ hsubs'Ok s hs)
                      (fun a ha => hs02.limEq ▸ hs02.letsEq ▸ hrestOk a ha) hsubs'Cl
                    exact ⟨fun out st' h => by
                      obtain ⟨hi', hs', hoOk, hoWs, hred⟩ := hnext.1 out st' h
                      refine ⟨hi', hs02.trans hs', hs02.limEq ▸ hs02.letsEq ▸ hoOk, hs02.letsEq ▸ hoWs,
                        .trans ?_ (hs02.limEq ▸ hs02.letsEq ▸ hred)⟩
                      simp only [List.map_cons, Expr.mkAppN, HExpr.toExpr, expandLets_lam]
                      rw [Expr.instantiateList.eq_def]; dsimp only; rw [← hinstCons]
                      exact red_mkAppN_fn_nbe (.beta hinfA hdeE) _,
                      fun st' h => by obtain ⟨hi', hs'⟩ := hnext.2 st' h; exact ⟨hi', hs02.trans hs'⟩⟩
                  | false =>
                    dsimp only
                    have hfb := hmkFallback st2 hi2 hs02
                    cases hr1 : st2.instListClosedS (HExpr.lam hh mm p.ty p.body p.bmeta) subsRev 0 with
                    | mk e' st3 =>
                      rw [hr1] at hfb; dsimp only at hfb ⊢
                      cases hr2 : st3.mkAppNS e' (arg :: rest) with
                      | mk appE st4 =>
                        rw [hr2] at hfb; dsimp only at hfb ⊢
                        obtain ⟨hi4, hs4, happOk, happWs, happExp⟩ := hfb
                        exact ⟨fun out st' h => by
                          obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
                          exact ⟨hi4, hs4, happOk, happWs, by rw [happExp]; exact .refl⟩,
                          fun _ h => nomatch h⟩
      · rw [ite_eq_right hbb]
        have hfb := hmkFallback st hinv (.refl _)
        cases hr1 : st.instListClosedS (HExpr.lam hh mm p.ty p.body p.bmeta) subsRev 0 with
        | mk e' st0 =>
          rw [hr1] at hfb; dsimp only at hfb ⊢
          cases hr2 : st0.mkAppNS e' (arg :: rest) with
          | mk appE st1 =>
            rw [hr2] at hfb; dsimp only at hfb ⊢
            obtain ⟨hi1, hs1, happOk, happWs, happExp⟩ := hfb
            exact ⟨fun out st' h => by
              obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
              exact ⟨hi1, hs1, happOk, happWs, by rw [happExp]; exact .refl⟩,
              fun _ h => nomatch h⟩

/-! ### 21. `nbeWhnfCoreStep` -/

private theorem nbeWhnfCoreStep_succ (ctx : FinalHEnv .anon) (cheap : Bool) (depth : Nat)
    (e : HExpr .anon) (st : NbEWorkerState) :
    nbeWhnfCoreStep (fuel + 1) ctx cheap depth e st =
    match e with
    | .sort _ _ _ | .fvar _ _ _ _ | .forallE _ _ _ _ _ | .lam _ _ _ _ _
    | .const _ _ _ _ | .lit _ _ _ => .ok e st
    | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err st
    | .app _ _ _ _ =>
      let k := HExpr.clampDepth depth e
      if Nat.blt k depth then
        match nbeWhnfCoreStep fuel ctx cheap k e st with
        | .ok out st1 => if HExpr.fvarBoundLe k out then .ok out st1 else .err st1
        | .err st1 => .err st1
      else
        let sp := hCollectAppSpineArr e
        match sp.fn with
        | .lam _ _ _ _ _ =>
          if Nat.beq (HExpr.bvarBound e) 0 then
            let bp := hPeelBetaNeverArr sp.fn sp.argsRev.size
            let rem := sp.argsRev.size - bp.consumed
            if Nat.beq rem 0 then
              let ⟨e', st1⟩ := st.instArrRevRangeS bp.expr sp.argsRev 0 bp.consumed 0
              if hExprIsLam e' then .ok e' st1
              else if hExprNeedsWhnfCore e' then nbeWhnfCoreStep fuel ctx cheap depth e' st1
              else .ok e' st1
            else if hExprIsLam bp.expr then
              let subsRev := hArrSliceToList sp.argsRev rem bp.consumed
              let rest := hArrRevDropFwdToList sp.argsRev bp.consumed
              nbeWhnfBetaSpine fuel ctx cheap depth bp.expr subsRev rest st
            else
              let ⟨h', st1⟩ := st.instArrRevRangeS bp.expr sp.argsRev rem bp.consumed 0
              let ⟨e', st2⟩ := st1.mkAppNArrRevDropS h' sp.argsRev bp.consumed
              if hExprNeedsWhnfCore e' then nbeWhnfCoreStep fuel ctx cheap depth e' st2
              else .ok e' st2
          else nbeWhnfBetaSpine fuel ctx cheap depth sp.fn [] (hArrRevToList sp.argsRev) st
        | .const _ _ n us =>
          match hRecHeadArr ctx n us sp.argsRev with
          | none => .ok e st
          | some h =>
            match nbeIotaRec fuel ctx depth h st with
            | .err st1 => .err st1
            | .ok none st1 => .ok e st1
            | .ok (some r) st1 =>
              let need := h.majorIdx + 1
              if Nat.beq sp.argsRev.size need then
                if hExprNeedsWhnfCore r then nbeWhnfCore fuel ctx cheap depth r st1 else .ok r st1
              else
                let ⟨e', st2⟩ := st1.mkAppNArrRevDropS r sp.argsRev need
                nbeWhnfCore fuel ctx cheap depth e' st2
        | .proj _ _ _ _ _ =>
          match nbeWhnfCore fuel ctx cheap depth sp.fn st with
          | .err st1 => .err st1
          | .ok fn' st1 =>
            if hexprEqFO fn' sp.fn then .ok e st1
            else match hClassifyProjHead fn' sp.argsRev.toList with
            | .beta lamFn bArgs =>
              if Nat.beq (HExpr.bvarBound e) 0 then
                let bp := hPeelBetaNever lamFn [] bArgs
                match bp.rest with
                | [] =>
                  let ⟨e', st2⟩ := st1.instListClosedS bp.expr bp.subsRev 0
                  if hExprIsLam e' then .ok e' st2
                  else if hExprNeedsWhnfCore e' then nbeWhnfCoreStep fuel ctx cheap depth e' st2
                  else .ok e' st2
                | _ :: _ =>
                  if hExprIsLam bp.expr then
                    nbeWhnfBetaSpine fuel ctx cheap depth bp.expr bp.subsRev bp.rest st1
                  else
                    let ⟨h', st2⟩ := st1.instListClosedS bp.expr bp.subsRev 0
                    let ⟨e', st3⟩ := st2.mkAppNS h' bp.rest
                    if hExprNeedsWhnfCore e' then nbeWhnfCoreStep fuel ctx cheap depth e' st3
                    else .ok e' st3
              else nbeWhnfBetaSpine fuel ctx cheap depth lamFn [] bArgs st1
            | .constSpine n us cArgsRev =>
              match hRecHead ctx n us cArgsRev with
              | none =>
                let ⟨e', st2⟩ := st1.mkAppNArrRevS fn' sp.argsRev
                .ok e' st2
              | some h =>
                match nbeIotaRec fuel ctx depth h st1 with
                | .err st2 => .err st2
                | .ok none st2 =>
                  let ⟨e', st3⟩ := st2.mkAppNArrRevS fn' sp.argsRev
                  .ok e' st3
                | .ok (some r) st2 =>
                  let need := h.majorIdx + 1
                  if Nat.beq cArgsRev.length need then
                    if hExprNeedsWhnfCore r then nbeWhnfCore fuel ctx cheap depth r st2 else .ok r st2
                  else
                    let ⟨e', st3⟩ := st2.mkAppNS r ((hListRevFast cArgsRev).drop need)
                    nbeWhnfCoreStep fuel ctx cheap depth e' st3
            | .stuck =>
              let ⟨e', st2⟩ := st1.mkAppNArrRevS fn' sp.argsRev
              .ok e' st2
        | .fvar _ _ _ _ | .sort _ _ _ | .forallE _ _ _ _ _ | .lit _ _ _ | .app _ _ _ _ =>
          .ok e st
        | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err st
    | .proj _ _ sn i pe =>
      let k := HExpr.clampDepth depth e
      if Nat.blt k depth then
        match nbeWhnfCoreStep fuel ctx cheap k e st with
        | .ok out st1 => if HExpr.fvarBoundLe k out then .ok out st1 else .err st1
        | .err st1 => .err st1
      else
        let scrutStep : NbEExprRes :=
          if cheap then nbeWhnfCore fuel ctx true depth pe st
          else nbeWhnf fuel ctx depth pe st
        match scrutStep with
        | .err st1 => .err st1
        | .ok e₀ st1 =>
          let litStep : NbEExprRes :=
            if cheap then .ok e₀ st1
            else
              match hExprAsStrLit? e₀ with
              | some s =>
                let (step, st1a) := nbeStrLitWhnfStep ctx s st1
                match step with
                | .cont eStr' => nbeWhnf fuel ctx depth eStr' st1a
                | .done eStr => .ok eStr st1a
              | none => .ok e₀ st1
          match litStep with
          | .err st2 => .err st2
          | .ok e' st2 =>
            match ctx.findProj? sn i with
            | none => .ok e st2
            | some entry =>
              let sp := hCollectAppSpineArr e'
              match hExprAsConst? sp.fn with
              | none => .ok e st2
              | some hd =>
                if keyEqArr hd.name entry.ctor && Nat.blt i entry.numFields &&
                    Nat.beq sp.argsRev.size (entry.numParams + entry.numFields) &&
                    Nat.beq hd.levels.length entry.levelParams.length &&
                    entry.fireOk hd.levels then
                  match ctx.find? hd.name with
                  | some (.ctorInfo cvC nP nF _ snFlag) =>
                    let ctorArity := entry.numParams + entry.numFields
                    let okicStep : NbEBoolRes :=
                      if snFlag && Nat.beq (nP + nF) ctorArity then .ok true st2
                      else
                        let ⟨ctorTyInst, st2a⟩ := nbeConstTyAtCtx ctx cvC hd.levels st2
                        if hSlotsNever ctorTyInst ctorArity then .ok true st2a
                        else nbeIotaCertsSpine fuel ctx depth true ctorTyInst []
                          (hArrRevToList sp.argsRev) st2a
                    match okicStep with
                    | .err st3 => .err st3
                    | .ok true st3 =>
                      let projOut := sp.argsRev.getD (entry.numFields - 1 - i) HExpr.dummy
                      if hExprNeedsWhnfCore projOut then nbeWhnfCore fuel ctx cheap depth projOut st3
                      else .ok projOut st3
                    | .ok false st3 => .ok e st3
                  | _ => .ok e st2
                else .ok e st2 := rfl

private theorem bvarBound_mkAppN_inv {md : Mode} :
    ∀ (f : Expr md) (xs : List (Expr md)),
      (Expr.mkAppN f xs).bvarBound = 0 → f.bvarBound = 0 ∧ ∀ x ∈ xs, x.bvarBound = 0
  | f, [], h => ⟨h, fun _ hx => nomatch hx⟩
  | f, x :: xs, h => by
    obtain ⟨hfa, hxs⟩ := bvarBound_mkAppN_inv (.app f x) xs h
    simp only [Expr.bvarBound, Nat.max_eq_zero_iff] at hfa
    exact ⟨hfa.1, fun y hy => by rcases List.mem_cons.mp hy with rfl | hm; exact hfa.2; exact hxs y hm⟩

theorem step_nbeWhnfCoreStep (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ cheap d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets e →
      (expandLets st.lets e.toExpr).wscopedB d = true →
      (∀ out st', nbeWhnfCoreStep (fuel + 1) taskCtx cheap d e st = .ok out st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        (expandLets st.lets out.toExpr).wscopedB d = true ∧
        Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
      (∀ st', nbeWhnfCoreStep (fuel + 1) taskCtx cheap d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro cheap d e st hdLe hinv hlim he hwsE
  have htc' := htc st hlim
  rw [nbeWhnfCoreStep_succ]; dsimp only
  have hclamp : Nat.blt (HExpr.clampDepth d e) d = true →
      (∀ out st',
        (match nbeWhnfCoreStep fuel taskCtx cheap (HExpr.clampDepth d e) e st with
          | NbEExprRes.ok out st1 => if HExpr.fvarBoundLe (HExpr.clampDepth d e) out then NbEExprRes.ok out st1 else NbEExprRes.err st1
          | NbEExprRes.err st1 => NbEExprRes.err st1) = NbEExprRes.ok out st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        (expandLets st.lets out.toExpr).wscopedB d = true ∧
        Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
      (∀ st',
        (match nbeWhnfCoreStep fuel taskCtx cheap (HExpr.clampDepth d e) e st with
          | NbEExprRes.ok out st1 => if HExpr.fvarBoundLe (HExpr.clampDepth d e) out then NbEExprRes.ok out st1 else NbEExprRes.err st1
          | NbEExprRes.err st1 => NbEExprRes.err st1) = NbEExprRes.err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
    intro hlt
    obtain ⟨hlt', hkLeB, _, _, _, hwsK⟩ := clampDepth_lt_spec_nbe hdLe he.1 hwsE hlt
    have hwc := ih.whnfCoreStep cheap (HExpr.clampDepth d e) e st hkLeB hinv hlim he hwsK
    cases hr : nbeWhnfCoreStep fuel taskCtx cheap (HExpr.clampDepth d e) e st with
    | err st1 =>
      dsimp only; obtain ⟨hi1, hs1⟩ := hwc.2 st1 hr
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
    | ok out st1 =>
      dsimp only; obtain ⟨hi1, hs1, hoOk, hoWs, hred⟩ := hwc.1 out st1 hr
      by_cases hfb : HExpr.fvarBoundLe (HExpr.clampDepth d e) out = true
      · rw [ite_eq_left hfb]
        exact ⟨fun o st' h => by
          obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
          exact ⟨hi1, hs1, hoOk, wscopedB_mono (Nat.le_of_lt hlt') hoWs,
            Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) (Nat.le_of_lt hlt')
              (fvarBoundDeep_le_of_wscopedB hwsK) (fvarBoundDeep_le_of_wscopedB hoWs) hred⟩,
          fun _ h => nomatch h⟩
      · rw [ite_eq_right hfb]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
  cases e with
  | sort _ _ _ | fvar _ _ _ _ | forallE _ _ _ _ _ | lam _ _ _ _ _ | const _ _ _ _ | lit _ _ _ =>
    dsimp only
    exact ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hinv, .refl _, he, hwsE, .refl⟩,
           fun _ h => nomatch h⟩
  | letE _ _ _ _ _ _ | bvar _ _ _ =>
    dsimp only
    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
  | app hh mm f0 a0 =>
    dsimp only
    by_cases hlt : Nat.blt (HExpr.clampDepth d (HExpr.app hh mm f0 a0)) d = true
    · rw [ite_eq_left hlt]; exact hclamp hlt
    · rw [ite_eq_right hlt]
      have hspOk := hCollectAppSpineArr_exprOk he
      have hspSpec := hCollectAppSpineArr_spec he.1
      have hspMk := expandLets_eq_mkAppN_spineArr st.lets he.1
      have hspWs := wscopedB_mkAppN_inv (hspMk ▸ hwsE)
      dsimp only at hspOk hspSpec hspMk hspWs
      have hargsOk : ∀ a ∈ (hCollectAppSpineArr (HExpr.app hh mm f0 a0)).argsRev.toList,
          NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true := fun a ha =>
        ⟨hspOk.2 a ha, hspWs.2 _ (List.mem_map_of_mem (List.mem_reverse.mpr ha))⟩
      have hrevOk : ∀ a ∈ (hCollectAppSpineArr (HExpr.app hh mm f0 a0)).argsRev.toList.reverse,
          NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true := fun a ha =>
        hargsOk a (List.mem_reverse.mp ha)
      have hkeep : ∀ (stX : NbEWorkerState), NbEWorkerInv ctxF envAt lps stX → NbERedStep st stX →
          (∀ out st', NbEExprRes.ok (HExpr.app hh mm f0 a0) stX = NbEExprRes.ok out st' →
            NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
            NbEExprOk (envAt st.taskLimit) st.lets out ∧
            (expandLets st.lets out.toExpr).wscopedB d = true ∧
            Red (envAt st.taskLimit) d (expandLets st.lets (HExpr.app hh mm f0 a0).toExpr) (expandLets st.lets out.toExpr)) ∧
          (∀ st', NbEExprRes.ok (HExpr.app hh mm f0 a0) stX = NbEExprRes.err st' →
            NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := fun stX hiX hsX =>
        ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hiX, hsX, he, hwsE, .refl⟩,
         fun _ h => nomatch h⟩
      cases hfn : (hCollectAppSpineArr (HExpr.app hh mm f0 a0)).fn with
      | fvar _ _ _ _ | sort _ _ _ | forallE _ _ _ _ _ | lit _ _ _ | app _ _ _ _ =>
        dsimp only; exact hkeep st hinv (.refl _)
      | letE _ _ _ _ _ _ | bvar _ _ _ =>
        dsimp only
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
      | lam hl ml tyl bodyl mbl =>
        dsimp only
        rw [hfn] at hspOk hspSpec hspMk hspWs
        by_cases hbb : Nat.beq (HExpr.bvarBound (HExpr.app hh mm f0 a0)) 0 = true
        · rw [ite_eq_left hbb]
          have hbb0 : (HExpr.app hh mm f0 a0).toExpr.bvarBound = 0 :=
            he.1.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hbb
          have hmkRaw : (HExpr.app hh mm f0 a0).toExpr =
              Expr.mkAppN (HExpr.lam hl ml tyl bodyl mbl).toExpr
                ((hCollectAppSpineArr (HExpr.app hh mm f0 a0)).argsRev.toList.reverse.map HExpr.toExpr) := by
            have h0 := expr_mkAppN_getApp (HExpr.app hh mm f0 a0).toExpr
            rw [← h0, ← hspSpec.2.2.1, List.map_reverse, hspSpec.2.2.2, List.reverse_reverse]
          have hargsCl : ∀ a ∈ (hCollectAppSpineArr (HExpr.app hh mm f0 a0)).argsRev.toList, a.toExpr.bvarBound = 0 := by
            intro a ha
            have h1 := (bvarBound_mkAppN_inv _ _ (hmkRaw ▸ hbb0)).2 a.toExpr
              (List.mem_map_of_mem (List.mem_reverse.mpr ha))
            exact h1
          have hbpArr := hPeelBetaNeverArr_eq (HExpr.lam hl ml tyl bodyl mbl)
            (hCollectAppSpineArr (HExpr.app hh mm f0 a0)).argsRev
          dsimp only at hbpArr
          obtain ⟨hbpExprEq, _, hbpConLe, hbpSubEq, hbpRestEq⟩ := hbpArr
          let arr := (hCollectAppSpineArr (HExpr.app hh mm f0 a0)).argsRev
          let bp := hPeelBetaNever (HExpr.lam hl ml tyl bodyl mbl) [] arr.toList.reverse
          have hbpRed := nbePeelBetaNever_red (d := d) hinv.letsInv (HExpr.lam hl ml tyl bodyl mbl) [] arr.toList.reverse
            hspOk.1.1 hspOk.1.2.1 (fun _ hx => nomatch hx)
            (fun a ha => ⟨(hrevOk a ha).1.1, (hrevOk a ha).1.2.1, hargsCl a (List.mem_reverse.mp ha)⟩)
          have hbpOk := hPeelBetaNever_exprOk_ws (d := d) (HExpr.lam hl ml tyl bodyl mbl) [] arr.toList.reverse
            (fun _ hx => nomatch hx) hrevOk hspOk.1 hspWs.1
          dsimp only at hbpRed hbpOk
          rw [List.map_nil, Expr.instantiateList_nil, ← hspMk] at hbpRed
          let ba := hPeelBetaNeverArr (HExpr.lam hl ml tyl bodyl mbl) arr.size
          let rem := arr.size - ba.consumed
          have hremBound : rem + ba.consumed ≤ arr.size := by dsimp only [rem, ba, arr]; omega
          by_cases hrem0 : Nat.beq rem 0 = true
          · rw [ite_eq_left hrem0]
            have hr0 : rem = 0 := Nat.eq_of_beq_eq_true hrem0
            have hconEq : ba.consumed = arr.size := by dsimp only [rem, ba, arr] at hr0 ⊢; omega
            have hrestNil : bp.rest = [] := by
              rw [hbpRestEq, hconEq]
              exact List.drop_of_length_le (by rw [List.length_reverse, Array.length_toList]; exact Nat.le_refl _)
            have hsubEq0 : (arr.toList.drop 0).take ba.consumed = bp.subsRev := by
              rw [hbpSubEq, ← hr0]
            have hilSp := NbEWorkerState.instArrRevRangeS_spec hinv (e := ba.expr) (argsRev := arr)
              (base := 0) (count := ba.consumed) (d := 0)
              (by omega) (hbpExprEq ▸ hbpRed.1) (fun v hv => (hargsOk v hv).1.1) hargsCl
            have hilLets := st.instArrRevRangeS_letsEq ba.expr arr 0 ba.consumed 0
            cases hrI : st.instArrRevRangeS ba.expr arr 0 ba.consumed 0 with
            | mk e' st1 =>
              rw [hrI] at hilSp hilLets; dsimp only at hilSp hilLets ⊢
              have hs1 := NbERedStep.ofLetsEq hilSp.2.2.2 hilLets
              have he'Exp : expandLets st.lets e'.toExpr =
                  (expandLets st.lets bp.expr.toExpr).instantiateList (bp.subsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
                rw [hilSp.2.1, hbpExprEq, hsubEq0]
                exact expandLets_instList_closed hinv.letsInv
                  (fun s hs => ⟨(hbpRed.2.2.1 s hs).2.1, (hbpRed.2.2.1 s hs).2.2⟩) _ 0
              have he'Bel : e'.toExpr.letsBelow st.lets.count.toNat := by
                rw [hilSp.2.1, hbpExprEq, hsubEq0]
                exact instantiateList_letsBelow
                  (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpRed.2.2.1 s hs).2.1)
                  (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpRed.2.2.1 s hs).2.2)
                  0 hbpRed.2.1
              have he'Cr : (expandLets st.lets e'.toExpr).constsResolve (envAt st.taskLimit) = true := by
                rw [he'Exp]
                exact constsResolve_instantiateList _ _ 0 hbpOk.1.2.2 (fun y hy => by
                  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpOk.2.2.1 s hs).1.2.2)
              have he'Ws : (expandLets st.lets e'.toExpr).wscopedB d = true := by
                rw [he'Exp]
                exact wscopedB_instantiateList 0 hbpOk.2.1 (fun y hy => by
                  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpOk.2.2.1 s hs).2)
              have he'Ok : NbEExprOk (envAt st.taskLimit) st.lets e' := ⟨hilSp.1, he'Bel, he'Cr⟩
              have hred1 : Red (envAt st.taskLimit) d (expandLets st.lets (HExpr.app hh mm f0 a0).toExpr)
                  (expandLets st.lets e'.toExpr) := by
                rw [he'Exp]; have h0 := hbpRed.2.2.2.2; rw [hrestNil, List.map_nil] at h0; exact h0
              by_cases hlam' : hExprIsLam e' = true
              · rw [ite_eq_left hlam']
                exact ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hilSp.2.2.1, hs1, he'Ok, he'Ws, hred1⟩,
                       fun _ h => nomatch h⟩
              · rw [ite_eq_right hlam']
                by_cases hnw : hExprNeedsWhnfCore e' = true
                · rw [ite_eq_left hnw]
                  have hwc := ih.whnfCoreStep cheap d e' st1 hdLe hilSp.2.2.1 (hs1.limEq.trans hlim)
                    (hs1.limEq ▸ hs1.letsEq ▸ he'Ok) (hs1.letsEq ▸ he'Ws)
                  exact ⟨fun out st' h => by
                    obtain ⟨hi', hs', hoOk, hoWs, hred2⟩ := hwc.1 out st' h
                    exact ⟨hi', hs1.trans hs', hs1.limEq ▸ hs1.letsEq ▸ hoOk, hs1.letsEq ▸ hoWs,
                      hred1.trans (hs1.limEq ▸ hs1.letsEq ▸ hred2)⟩,
                    fun st' h => by obtain ⟨hi', hs'⟩ := hwc.2 st' h; exact ⟨hi', hs1.trans hs'⟩⟩
                · rw [ite_eq_right hnw]
                  exact ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hilSp.2.2.1, hs1, he'Ok, he'Ws, hred1⟩,
                         fun _ h => nomatch h⟩
          · rw [ite_eq_right hrem0]
            by_cases hlamB : hExprIsLam ba.expr = true
            · rw [ite_eq_left hlamB]
              have hsubL : hArrSliceToList arr rem ba.consumed = bp.subsRev := by
                rw [hArrSliceToList_eq arr rem ba.consumed hremBound, hbpSubEq]
              have hrestL : hArrRevDropFwdToList arr ba.consumed = bp.rest := by
                rw [hArrRevDropFwdToList_eq arr ba.consumed, hbpRestEq]
              have hsubCl : hAllBVarClosed bp.subsRev = true :=
                (hAllBVarClosed_iff (fun s hs => (hbpRed.2.2.1 s hs).1)).mpr (fun s hs => (hbpRed.2.2.1 s hs).2.2)
              have hwb := ih.whnfBetaSpine cheap d ba.expr (hArrSliceToList arr rem ba.consumed)
                (hArrRevDropFwdToList arr ba.consumed) st hdLe hinv hlim
                (hbpExprEq ▸ hbpOk.1) (hbpExprEq ▸ hbpOk.2.1)
                (by rw [hsubL]; exact hbpOk.2.2.1) (by rw [hrestL]; exact hbpOk.2.2.2)
                (by rw [hsubL]; exact hsubCl)
              exact ⟨fun out st' h => by
                obtain ⟨hi', hs', hoOk, hoWs, hred2⟩ := hwb.1 out st' h
                rw [hbpExprEq, hsubL, hrestL] at hred2
                exact ⟨hi', hs', hoOk, hoWs, hbpRed.2.2.2.2.trans hred2⟩, hwb.2⟩
            · rw [ite_eq_right hlamB]
              have hilSp := NbEWorkerState.instArrRevRangeS_spec hinv (e := ba.expr) (argsRev := arr)
                (base := rem) (count := ba.consumed) (d := 0) hremBound
                (hbpExprEq ▸ hbpRed.1) (fun v hv => (hargsOk v hv).1.1) hargsCl
              have hilLets := st.instArrRevRangeS_letsEq ba.expr arr rem ba.consumed 0
              cases hrI : st.instArrRevRangeS ba.expr arr rem ba.consumed 0 with
              | mk h' st1 =>
                rw [hrI] at hilSp hilLets; dsimp only at hilSp hilLets ⊢
                have hs1 := NbERedStep.ofLetsEq hilSp.2.2.2 hilLets
                have hmkSp := NbEWorkerState.mkAppNArrRevDropS_spec hilSp.2.2.1 ba.consumed hilSp.1
                  (fun v hv => (hargsOk v hv).1.1)
                have hmkLets := st1.mkAppNArrRevDropS_letsEq h' arr ba.consumed
                cases hrM : st1.mkAppNArrRevDropS h' arr ba.consumed with
                | mk e' st2 =>
                  rw [hrM] at hmkSp hmkLets; dsimp only at hmkSp hmkLets ⊢
                  have hs2 := NbERedStep.ofLetsEq hmkSp.2.2.2 hmkLets
                  have hs02 := hs1.trans hs2
                  have hh'Exp : expandLets st.lets h'.toExpr =
                      (expandLets st.lets bp.expr.toExpr).instantiateList (bp.subsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
                    rw [hilSp.2.1, hbpExprEq, ← hbpSubEq]
                    exact expandLets_instList_closed hinv.letsInv
                      (fun s hs => ⟨(hbpRed.2.2.1 s hs).2.1, (hbpRed.2.2.1 s hs).2.2⟩) _ 0
                  have he'Exp : expandLets st.lets e'.toExpr =
                      Expr.mkAppN ((expandLets st.lets bp.expr.toExpr).instantiateList (bp.subsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
                                  (bp.rest.map (fun a => expandLets st.lets a.toExpr)) := by
                    rw [hmkSp.2.1, expandLets_mkAppN, hh'Exp, List.map_map, ← hbpRestEq]; rfl
                  have hh'Bel : h'.toExpr.letsBelow st.lets.count.toNat := by
                    rw [hilSp.2.1, hbpExprEq, ← hbpSubEq]
                    exact instantiateList_letsBelow
                      (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpRed.2.2.1 s hs).2.1)
                      (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpRed.2.2.1 s hs).2.2)
                      0 hbpRed.2.1
                  have he'Bel : e'.toExpr.letsBelow st.lets.count.toNat := by
                    rw [hmkSp.2.1]
                    exact mkAppN_letsBelow_nbe _ _ hh'Bel (fun y hy => by
                      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
                      exact (hrevOk a (List.mem_of_mem_drop ha)).1.2.1)
                  have hh'Cr : (expandLets st.lets h'.toExpr).constsResolve (envAt st.taskLimit) = true := by
                    rw [hh'Exp]
                    exact constsResolve_instantiateList _ _ 0 hbpOk.1.2.2 (fun y hy => by
                      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpOk.2.2.1 s hs).1.2.2)
                  have he'Cr : (expandLets st.lets e'.toExpr).constsResolve (envAt st.taskLimit) = true := by
                    rw [he'Exp, ← hh'Exp]
                    exact constsResolve_mkAppN _ _ hh'Cr (fun y hy => by
                      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hbpOk.2.2.2 a ha).1.2.2)
                  have hh'Ws : (expandLets st.lets h'.toExpr).wscopedB d = true := by
                    rw [hh'Exp]
                    exact wscopedB_instantiateList 0 hbpOk.2.1 (fun y hy => by
                      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpOk.2.2.1 s hs).2)
                  have he'Ws : (expandLets st.lets e'.toExpr).wscopedB d = true := by
                    rw [he'Exp, ← hh'Exp]
                    exact wscopedB_mkAppN hh'Ws (fun y hy => by
                      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hbpOk.2.2.2 a ha).2)
                  have he'Ok : NbEExprOk (envAt st.taskLimit) st.lets e' := ⟨hmkSp.1, he'Bel, he'Cr⟩
                  have hred1 : Red (envAt st.taskLimit) d (expandLets st.lets (HExpr.app hh mm f0 a0).toExpr)
                      (expandLets st.lets e'.toExpr) := by rw [he'Exp]; exact hbpRed.2.2.2.2
                  by_cases hnw : hExprNeedsWhnfCore e' = true
                  · rw [ite_eq_left hnw]
                    have hwc := ih.whnfCoreStep cheap d e' st2 hdLe hmkSp.2.2.1 (hs02.limEq.trans hlim)
                      (hs02.limEq ▸ hs02.letsEq ▸ he'Ok) (hs02.letsEq ▸ he'Ws)
                    exact ⟨fun out st' h => by
                      obtain ⟨hi', hs', hoOk, hoWs, hred2⟩ := hwc.1 out st' h
                      exact ⟨hi', hs02.trans hs', hs02.limEq ▸ hs02.letsEq ▸ hoOk, hs02.letsEq ▸ hoWs,
                        hred1.trans (hs02.limEq ▸ hs02.letsEq ▸ hred2)⟩,
                      fun st' h => by obtain ⟨hi', hs'⟩ := hwc.2 st' h; exact ⟨hi', hs02.trans hs'⟩⟩
                  · rw [ite_eq_right hnw]
                    exact ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hmkSp.2.2.1, hs02, he'Ok, he'Ws, hred1⟩,
                           fun _ h => nomatch h⟩
        · rw [ite_eq_right hbb]
          have hwb := ih.whnfBetaSpine cheap d (HExpr.lam hl ml tyl bodyl mbl) []
            (hArrRevToList (hCollectAppSpineArr (HExpr.app hh mm f0 a0)).argsRev) st hdLe hinv hlim
            hspOk.1 hspWs.1 (fun _ hx => nomatch hx) (by rw [hArrRevToList_eq]; exact hrevOk) rfl
          exact ⟨fun out st' h => by
            obtain ⟨hi', hs', hoOk, hoWs, hred⟩ := hwb.1 out st' h
            rw [List.map_nil, Expr.instantiateList_nil, hArrRevToList_eq, ← hspMk] at hred
            exact ⟨hi', hs', hoOk, hoWs, hred⟩, hwb.2⟩
      | const hc mc n us =>
        dsimp only
        rw [hfn] at hspOk hspSpec hspMk hspWs
        have hn : ((envAt st.taskLimit).find? n).isSome = true := by
          have h0 := hspOk.1.2.2; rw [HExpr.toExpr, expandLets_const] at h0; exact h0
        cases hrh : hRecHeadArr taskCtx n us (hCollectAppSpineArr (HExpr.app hh mm f0 a0)).argsRev with
        | none => dsimp only; exact hkeep st hinv (.refl _)
        | some rh =>
          dsimp only
          obtain ⟨hrhOk, hrhWs, rfl, rfl, hrhArgs, hrhLe⟩ := nbeRecHeadArr_sound htc'.agree hn hargsOk hrh
          have hir := ih.iotaRec d rh st hdLe hinv hlim hrhOk hrhWs
          cases hri : nbeIotaRec fuel taskCtx d rh st with
          | err st1 =>
            dsimp only; obtain ⟨hi1, hs1⟩ := hir.2 st1 hri
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
          | ok opt st1 =>
            obtain ⟨hi1, hs1, hopt⟩ := hir.1 opt st1 hri
            cases opt with
            | none => dsimp only; exact hkeep st1 hi1 hs1
            | some r =>
              dsimp only
              obtain ⟨hrOk, hrWs, hredR⟩ := hopt r rfl
              let arr := (hCollectAppSpineArr (HExpr.app hh mm f0 a0)).argsRev
              have hsplit : expandLets st.lets (HExpr.app hh mm f0 a0).toExpr =
                  Expr.mkAppN
                    (Expr.mkAppN (.const rh.recName rh.us) (rh.args.map (fun a => expandLets st.lets a.toExpr)))
                    ((arr.toList.reverse.drop (rh.majorIdx + 1)).map (fun a => expandLets st.lets a.toExpr)) := by
                rw [hspMk, HExpr.toExpr, expandLets_const, ← expr_mkAppN_append, ← List.map_append, hrhArgs,
                    List.take_append_drop]
              by_cases hsz : Nat.beq arr.size (rh.majorIdx + 1) = true
              · rw [ite_eq_left hsz]
                have hszE := Nat.eq_of_beq_eq_true hsz
                have hdropNil : arr.toList.reverse.drop (rh.majorIdx + 1) = [] :=
                  List.drop_of_length_le (by rw [List.length_reverse, Array.length_toList, hszE]; exact Nat.le_refl _)
                rw [hdropNil, List.map_nil] at hsplit
                have hred1 : Red (envAt st.taskLimit) d (expandLets st.lets (HExpr.app hh mm f0 a0).toExpr)
                    (expandLets st.lets r.toExpr) := by rw [hsplit]; exact hredR
                by_cases hnw : hExprNeedsWhnfCore r = true
                · rw [ite_eq_left hnw]
                  have hwc := ih.whnfCore cheap d r st1 hdLe hi1 (hs1.limEq.trans hlim)
                    (hs1.limEq ▸ hs1.letsEq ▸ hrOk) (hs1.letsEq ▸ hrWs)
                  exact ⟨fun out st' h => by
                    obtain ⟨hi', hs', hoOk, hoWs, hred2⟩ := hwc.1 out st' h
                    exact ⟨hi', hs1.trans hs', hs1.limEq ▸ hs1.letsEq ▸ hoOk, hs1.letsEq ▸ hoWs,
                      hred1.trans (hs1.limEq ▸ hs1.letsEq ▸ hred2)⟩,
                    fun st' h => by obtain ⟨hi', hs'⟩ := hwc.2 st' h; exact ⟨hi', hs1.trans hs'⟩⟩
                · rw [ite_eq_right hnw]
                  exact ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hi1, hs1, hrOk, hrWs, hred1⟩,
                         fun _ h => nomatch h⟩
              · rw [ite_eq_right hsz]
                have hmkSp := NbEWorkerState.mkAppNArrRevDropS_spec hi1 (rh.majorIdx + 1) hrOk.1
                  (fun a ha => (hargsOk a ha).1.1)
                have hmkLets := st1.mkAppNArrRevDropS_letsEq r arr (rh.majorIdx + 1)
                cases hrM : st1.mkAppNArrRevDropS r arr (rh.majorIdx + 1) with
                | mk e' st2 =>
                  rw [hrM] at hmkSp hmkLets; dsimp only at hmkSp hmkLets ⊢
                  have hs2 := NbERedStep.ofLetsEq hmkSp.2.2.2 hmkLets
                  have hs02 := hs1.trans hs2
                  have he'Exp : expandLets st.lets e'.toExpr =
                      Expr.mkAppN (expandLets st.lets r.toExpr)
                        ((arr.toList.reverse.drop (rh.majorIdx + 1)).map (fun a => expandLets st.lets a.toExpr)) := by
                    rw [hmkSp.2.1, expandLets_mkAppN, List.map_map]; rfl
                  have he'Bel : e'.toExpr.letsBelow st.lets.count.toNat := by
                    rw [hmkSp.2.1]
                    exact mkAppN_letsBelow_nbe _ _ hrOk.2.1 (fun y hy => by
                      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hrevOk a (List.mem_of_mem_drop ha)).1.2.1)
                  have he'Cr : (expandLets st.lets e'.toExpr).constsResolve (envAt st.taskLimit) = true := by
                    rw [he'Exp]
                    exact constsResolve_mkAppN _ _ hrOk.2.2 (fun y hy => by
                      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hrevOk a (List.mem_of_mem_drop ha)).1.2.2)
                  have he'Ws : (expandLets st.lets e'.toExpr).wscopedB d = true := by
                    rw [he'Exp]
                    exact wscopedB_mkAppN hrWs (fun y hy => by
                      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hrevOk a (List.mem_of_mem_drop ha)).2)
                  have he'Ok : NbEExprOk (envAt st.taskLimit) st.lets e' := ⟨hmkSp.1, he'Bel, he'Cr⟩
                  have hred1 : Red (envAt st.taskLimit) d (expandLets st.lets (HExpr.app hh mm f0 a0).toExpr)
                      (expandLets st.lets e'.toExpr) := by
                    rw [hsplit, he'Exp]; exact red_mkAppN_fn_nbe hredR _
                  have hwc := ih.whnfCore cheap d e' st2 hdLe hmkSp.2.2.1 (hs02.limEq.trans hlim)
                    (hs02.limEq ▸ hs02.letsEq ▸ he'Ok) (hs02.letsEq ▸ he'Ws)
                  exact ⟨fun out st' h => by
                    obtain ⟨hi', hs', hoOk, hoWs, hred2⟩ := hwc.1 out st' h
                    exact ⟨hi', hs02.trans hs', hs02.limEq ▸ hs02.letsEq ▸ hoOk, hs02.letsEq ▸ hoWs,
                      hred1.trans (hs02.limEq ▸ hs02.letsEq ▸ hred2)⟩,
                    fun st' h => by obtain ⟨hi', hs'⟩ := hwc.2 st' h; exact ⟨hi', hs02.trans hs'⟩⟩
      | proj hp mp snp ip ep =>
        dsimp only
        rw [hfn] at hspOk hspSpec hspMk hspWs
        let arr := (hCollectAppSpineArr (HExpr.app hh mm f0 a0)).argsRev
        have hwcFn := ih.whnfCore cheap d (HExpr.proj hp mp snp ip ep) st hdLe hinv hlim hspOk.1 hspWs.1
        cases hrFn : nbeWhnfCore fuel taskCtx cheap d (HExpr.proj hp mp snp ip ep) st with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hwcFn.2 st1 hrFn
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
        | ok fn' st1 =>
          dsimp only; obtain ⟨hi1, hs1, hfn'Ok, hfn'Ws, hredFn⟩ := hwcFn.1 fn' st1 hrFn
          by_cases heqFn : hexprEqFO fn' (HExpr.proj hp mp snp ip ep) = true
          · rw [ite_eq_left heqFn]; exact hkeep st1 hi1 hs1
          · rw [ite_eq_right heqFn]
            have hredApp : Red (envAt st.taskLimit) d (expandLets st.lets (HExpr.app hh mm f0 a0).toExpr)
                (Expr.mkAppN (expandLets st.lets fn'.toExpr)
                  (arr.toList.reverse.map (fun a => expandLets st.lets a.toExpr))) := by
              rw [hspMk]; exact red_mkAppN_fn_nbe hredFn _
            have hmkReb : ∀ (stX : NbEWorkerState), NbEWorkerInv ctxF envAt lps stX → NbERedStep st stX →
                let r := stX.mkAppNArrRevS fn' arr
                (∀ out st', NbEExprRes.ok r.val r.st = NbEExprRes.ok out st' →
                  NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
                  NbEExprOk (envAt st.taskLimit) st.lets out ∧
                  (expandLets st.lets out.toExpr).wscopedB d = true ∧
                  Red (envAt st.taskLimit) d (expandLets st.lets (HExpr.app hh mm f0 a0).toExpr) (expandLets st.lets out.toExpr)) ∧
                (∀ st', NbEExprRes.ok r.val r.st = NbEExprRes.err st' →
                  NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
              intro stX hiX hsX
              have hmkSp := NbEWorkerState.mkAppNArrRevS_spec hiX hfn'Ok.1 (fun a ha => (hargsOk a ha).1.1)
              have hmkLets := stX.mkAppNArrRevS_letsEq fn' arr
              cases hrM : stX.mkAppNArrRevS fn' arr with
              | mk e' st2 =>
                rw [hrM] at hmkSp hmkLets; dsimp only at hmkSp hmkLets ⊢
                have hs2 := NbERedStep.ofLetsEq hmkSp.2.2.2 hmkLets
                have he'Exp : expandLets st.lets e'.toExpr =
                    Expr.mkAppN (expandLets st.lets fn'.toExpr)
                      (arr.toList.reverse.map (fun a => expandLets st.lets a.toExpr)) := by
                  rw [hmkSp.2.1, expandLets_mkAppN, List.map_map]; rfl
                have he'Bel : e'.toExpr.letsBelow st.lets.count.toNat := by
                  rw [hmkSp.2.1]
                  exact mkAppN_letsBelow_nbe _ _ hfn'Ok.2.1 (fun y hy => by
                    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hrevOk a ha).1.2.1)
                have he'Cr : (expandLets st.lets e'.toExpr).constsResolve (envAt st.taskLimit) = true := by
                  rw [he'Exp]
                  exact constsResolve_mkAppN _ _ hfn'Ok.2.2 (fun y hy => by
                    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hrevOk a ha).1.2.2)
                have he'Ws : (expandLets st.lets e'.toExpr).wscopedB d = true := by
                  rw [he'Exp]
                  exact wscopedB_mkAppN hfn'Ws (fun y hy => by
                    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hrevOk a ha).2)
                exact ⟨fun out st' h => by
                  obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
                  exact ⟨hmkSp.2.2.1, hsX.trans hs2, ⟨hmkSp.1, he'Bel, he'Cr⟩, he'Ws, he'Exp ▸ hredApp⟩,
                  fun _ h => nomatch h⟩
            have hcp := nbeClassifyProjHead_spec hfn'Ok hfn'Ws hargsOk
            cases hcl : hClassifyProjHead fn' arr.toList with
            | stuck =>
              dsimp only
              have hrb := hmkReb st1 hi1 hs1
              cases hrM : st1.mkAppNArrRevS fn' arr with
              | mk e' st2 => rw [hrM] at hrb; exact hrb
            | beta lamFn bArgs =>
              rw [hcl] at hcp; dsimp only at hcp ⊢
              obtain ⟨hlamOk, hlamWs, hbArgsOk, hbEq⟩ := hcp
              by_cases hbb : Nat.beq (HExpr.bvarBound (HExpr.app hh mm f0 a0)) 0 = true
              · rw [ite_eq_left hbb]
                have hbb0 : (HExpr.app hh mm f0 a0).toExpr.bvarBound = 0 :=
                  he.1.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hbb
                have hmkRaw : (HExpr.app hh mm f0 a0).toExpr =
                    Expr.mkAppN (HExpr.proj hp mp snp ip ep).toExpr (arr.toList.reverse.map HExpr.toExpr) := by
                  have h0 := expr_mkAppN_getApp (HExpr.app hh mm f0 a0).toExpr
                  rw [← h0, ← hspSpec.2.2.1, List.map_reverse, hspSpec.2.2.2, List.reverse_reverse]
                have hargsCl : ∀ a ∈ arr.toList, a.toExpr.bvarBound = 0 := fun a ha =>
                  (bvarBound_mkAppN_inv _ _ (hmkRaw ▸ hbb0)).2 a.toExpr
                    (List.mem_map_of_mem (List.mem_reverse.mpr ha))
                have hbArgsEq : bArgs = arr.toList.reverse := by
                  unfold hClassifyProjHead at hcl
                  cases fn' with
                  | lam _ _ _ _ _ =>
                    dsimp only at hcl; obtain ⟨_, rfl⟩ := Ix.Kernel.HProjHeadAction.beta.inj hcl
                    exact hListRevFast_eq arr.toList
                  | app hh1 mm1 f1 a1 =>
                    dsimp only at hcl
                    cases hspF : (hCollectAppSpineRev (HExpr.app hh1 mm1 f1 a1)).fn <;>
                      rw [hspF] at hcl <;> exact nomatch hcl
                  | _ => exact nomatch hcl
                have hbArgsCl : ∀ a ∈ bArgs, a.Wf ∧ a.toExpr.letsBelow st.lets.count.toNat ∧ a.toExpr.bvarBound = 0 :=
                  fun a ha => ⟨(hbArgsOk a ha).1.1, (hbArgsOk a ha).1.2.1, hargsCl a (List.mem_reverse.mp (hbArgsEq ▸ ha))⟩
                have hbpRed := nbePeelBetaNever_red (d := d) hinv.letsInv lamFn [] bArgs
                  hlamOk.1 hlamOk.2.1 (fun _ hx => nomatch hx) hbArgsCl
                have hbpOk := hPeelBetaNever_exprOk_ws (d := d) lamFn [] bArgs
                  (fun _ hx => nomatch hx) hbArgsOk hlamOk hlamWs
                dsimp only at hbpRed hbpOk
                rw [List.map_nil, Expr.instantiateList_nil, ← hbEq] at hbpRed
                cases hrest : (hPeelBetaNever lamFn [] bArgs).rest with
                | nil =>
                  dsimp only
                  rw [hrest, List.map_nil] at hbpRed
                  have hilSp := NbEWorkerState.instListClosedS_spec hi1 (d := 0) hbpRed.1
                    (fun s hs => ⟨(hbpRed.2.2.1 s hs).1, (hbpRed.2.2.1 s hs).2.2⟩)
                  have hilLets := st1.instListClosedS_letsEq (hPeelBetaNever lamFn [] bArgs).expr
                    (hPeelBetaNever lamFn [] bArgs).subsRev 0
                  cases hrI : st1.instListClosedS (hPeelBetaNever lamFn [] bArgs).expr
                      (hPeelBetaNever lamFn [] bArgs).subsRev 0 with
                  | mk e' st2 =>
                    rw [hrI] at hilSp hilLets; dsimp only at hilSp hilLets ⊢
                    have hs2 := NbERedStep.ofLetsEq hilSp.2.2.2 hilLets
                    have hs02 := hs1.trans hs2
                    have he'Exp : expandLets st.lets e'.toExpr =
                        (expandLets st.lets (hPeelBetaNever lamFn [] bArgs).expr.toExpr).instantiateList
                          ((hPeelBetaNever lamFn [] bArgs).subsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
                      rw [hilSp.2.1]
                      exact expandLets_instList_closed hinv.letsInv
                        (fun s hs => ⟨(hbpRed.2.2.1 s hs).2.1, (hbpRed.2.2.1 s hs).2.2⟩) _ 0
                    have he'Bel : e'.toExpr.letsBelow st.lets.count.toNat := by
                      rw [hilSp.2.1]
                      exact instantiateList_letsBelow
                        (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpRed.2.2.1 s hs).2.1)
                        (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpRed.2.2.1 s hs).2.2)
                        0 hbpRed.2.1
                    have he'Cr : (expandLets st.lets e'.toExpr).constsResolve (envAt st.taskLimit) = true := by
                      rw [he'Exp]
                      exact constsResolve_instantiateList _ _ 0 hbpOk.1.2.2 (fun y hy => by
                        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpOk.2.2.1 s hs).1.2.2)
                    have he'Ws : (expandLets st.lets e'.toExpr).wscopedB d = true := by
                      rw [he'Exp]
                      exact wscopedB_instantiateList 0 hbpOk.2.1 (fun y hy => by
                        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpOk.2.2.1 s hs).2)
                    have he'Ok : NbEExprOk (envAt st.taskLimit) st.lets e' := ⟨hilSp.1, he'Bel, he'Cr⟩
                    have hred1 : Red (envAt st.taskLimit) d (expandLets st.lets (HExpr.app hh mm f0 a0).toExpr)
                        (expandLets st.lets e'.toExpr) :=
                      hredApp.trans (by rw [he'Exp]; exact hbpRed.2.2.2.2)
                    by_cases hlam' : hExprIsLam e' = true
                    · rw [ite_eq_left hlam']
                      exact ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hilSp.2.2.1, hs02, he'Ok, he'Ws, hred1⟩,
                             fun _ h => nomatch h⟩
                    · rw [ite_eq_right hlam']
                      by_cases hnw : hExprNeedsWhnfCore e' = true
                      · rw [ite_eq_left hnw]
                        have hwc := ih.whnfCoreStep cheap d e' st2 hdLe hilSp.2.2.1 (hs02.limEq.trans hlim)
                          (hs02.limEq ▸ hs02.letsEq ▸ he'Ok) (hs02.letsEq ▸ he'Ws)
                        exact ⟨fun out st' h => by
                          obtain ⟨hi', hs', hoOk, hoWs, hred2⟩ := hwc.1 out st' h
                          exact ⟨hi', hs02.trans hs', hs02.limEq ▸ hs02.letsEq ▸ hoOk, hs02.letsEq ▸ hoWs,
                            hred1.trans (hs02.limEq ▸ hs02.letsEq ▸ hred2)⟩,
                          fun st' h => by obtain ⟨hi', hs'⟩ := hwc.2 st' h; exact ⟨hi', hs02.trans hs'⟩⟩
                      · rw [ite_eq_right hnw]
                        exact ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hilSp.2.2.1, hs02, he'Ok, he'Ws, hred1⟩,
                               fun _ h => nomatch h⟩
                | cons r0 rs =>
                  dsimp only
                  by_cases hlamB : hExprIsLam (hPeelBetaNever lamFn [] bArgs).expr = true
                  · rw [ite_eq_left hlamB]
                    have hsubCl : hAllBVarClosed (hPeelBetaNever lamFn [] bArgs).subsRev = true :=
                      (hAllBVarClosed_iff (fun s hs => (hbpRed.2.2.1 s hs).1)).mpr (fun s hs => (hbpRed.2.2.1 s hs).2.2)
                    have hwb := ih.whnfBetaSpine cheap d (hPeelBetaNever lamFn [] bArgs).expr
                      (hPeelBetaNever lamFn [] bArgs).subsRev (r0 :: rs) st1 hdLe hi1
                      (hs1.limEq.trans hlim) (hs1.limEq ▸ hs1.letsEq ▸ hbpOk.1) (hs1.letsEq ▸ hbpOk.2.1)
                      (fun s hs => hs1.limEq ▸ hs1.letsEq ▸ hbpOk.2.2.1 s hs)
                      (fun a ha => hs1.limEq ▸ hs1.letsEq ▸ hbpOk.2.2.2 a (hrest ▸ ha)) hsubCl
                    exact ⟨fun out st' h => by
                      obtain ⟨hi', hs', hoOk, hoWs, hred2⟩ := hwb.1 out st' h
                      refine ⟨hi', hs1.trans hs', hs1.limEq ▸ hs1.letsEq ▸ hoOk, hs1.letsEq ▸ hoWs,
                        hredApp.trans ((hrest ▸ hbpRed.2.2.2.2).trans (hs1.limEq ▸ hs1.letsEq ▸ hred2))⟩,
                      fun st' h => by obtain ⟨hi', hs'⟩ := hwb.2 st' h; exact ⟨hi', hs1.trans hs'⟩⟩
                  · rw [ite_eq_right hlamB]
                    have hilSp := NbEWorkerState.instListClosedS_spec hi1 (d := 0) hbpRed.1
                      (fun s hs => ⟨(hbpRed.2.2.1 s hs).1, (hbpRed.2.2.1 s hs).2.2⟩)
                    have hilLets := st1.instListClosedS_letsEq (hPeelBetaNever lamFn [] bArgs).expr
                      (hPeelBetaNever lamFn [] bArgs).subsRev 0
                    cases hrI : st1.instListClosedS (hPeelBetaNever lamFn [] bArgs).expr
                        (hPeelBetaNever lamFn [] bArgs).subsRev 0 with
                    | mk h' st2 =>
                      rw [hrI] at hilSp hilLets; dsimp only at hilSp hilLets ⊢
                      have hs2 := NbERedStep.ofLetsEq hilSp.2.2.2 hilLets
                      have hs02 := hs1.trans hs2
                      have hmkSp := NbEWorkerState.mkAppNS_spec hilSp.2.2.1 (args := r0 :: rs) hilSp.1
                        (fun a ha => (hbpOk.2.2.2 a (hrest ▸ ha)).1.1)
                      have hmkLets := st2.mkAppNS_letsEq h' (r0 :: rs)
                      cases hrM : st2.mkAppNS h' (r0 :: rs) with
                      | mk e' st3 =>
                        rw [hrM] at hmkSp hmkLets; dsimp only at hmkSp hmkLets ⊢
                        have hs3 := NbERedStep.ofLetsEq hmkSp.2.2.2 hmkLets
                        have hs03 := hs02.trans hs3
                        have hh'Exp : expandLets st.lets h'.toExpr =
                            (expandLets st.lets (hPeelBetaNever lamFn [] bArgs).expr.toExpr).instantiateList
                              ((hPeelBetaNever lamFn [] bArgs).subsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
                          rw [hilSp.2.1]
                          exact expandLets_instList_closed hinv.letsInv
                            (fun s hs => ⟨(hbpRed.2.2.1 s hs).2.1, (hbpRed.2.2.1 s hs).2.2⟩) _ 0
                        have he'Exp : expandLets st.lets e'.toExpr =
                            Expr.mkAppN (expandLets st.lets h'.toExpr)
                              ((r0 :: rs).map (fun a => expandLets st.lets a.toExpr)) := by
                          rw [hmkSp.2.1, expandLets_mkAppN, List.map_map]; rfl
                        have hh'Bel : h'.toExpr.letsBelow st.lets.count.toNat := by
                          rw [hilSp.2.1]
                          exact instantiateList_letsBelow
                            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpRed.2.2.1 s hs).2.1)
                            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpRed.2.2.1 s hs).2.2)
                            0 hbpRed.2.1
                        have he'Bel : e'.toExpr.letsBelow st.lets.count.toNat := by
                          rw [hmkSp.2.1]
                          exact mkAppN_letsBelow_nbe _ _ hh'Bel (fun y hy => by
                            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hbpOk.2.2.2 a (hrest ▸ ha)).1.2.1)
                        have hh'Cr : (expandLets st.lets h'.toExpr).constsResolve (envAt st.taskLimit) = true := by
                          rw [hh'Exp]
                          exact constsResolve_instantiateList _ _ 0 hbpOk.1.2.2 (fun y hy => by
                            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpOk.2.2.1 s hs).1.2.2)
                        have he'Cr : (expandLets st.lets e'.toExpr).constsResolve (envAt st.taskLimit) = true := by
                          rw [he'Exp]
                          exact constsResolve_mkAppN _ _ hh'Cr (fun y hy => by
                            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hbpOk.2.2.2 a (hrest ▸ ha)).1.2.2)
                        have hh'Ws : (expandLets st.lets h'.toExpr).wscopedB d = true := by
                          rw [hh'Exp]
                          exact wscopedB_instantiateList 0 hbpOk.2.1 (fun y hy => by
                            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hbpOk.2.2.1 s hs).2)
                        have he'Ws : (expandLets st.lets e'.toExpr).wscopedB d = true := by
                          rw [he'Exp]
                          exact wscopedB_mkAppN hh'Ws (fun y hy => by
                            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact (hbpOk.2.2.2 a (hrest ▸ ha)).2)
                        have he'Ok : NbEExprOk (envAt st.taskLimit) st.lets e' := ⟨hmkSp.1, he'Bel, he'Cr⟩
                        have hred1 : Red (envAt st.taskLimit) d (expandLets st.lets (HExpr.app hh mm f0 a0).toExpr)
                            (expandLets st.lets e'.toExpr) :=
                          hredApp.trans (by rw [he'Exp, hh'Exp, ← hrest]; exact hbpRed.2.2.2.2)
                        by_cases hnw : hExprNeedsWhnfCore e' = true
                        · rw [ite_eq_left hnw]
                          have hwc := ih.whnfCoreStep cheap d e' st3 hdLe hmkSp.2.2.1 (hs03.limEq.trans hlim)
                            (hs03.limEq ▸ hs03.letsEq ▸ he'Ok) (hs03.letsEq ▸ he'Ws)
                          exact ⟨fun out st' h => by
                            obtain ⟨hi', hs', hoOk, hoWs, hred2⟩ := hwc.1 out st' h
                            exact ⟨hi', hs03.trans hs', hs03.limEq ▸ hs03.letsEq ▸ hoOk, hs03.letsEq ▸ hoWs,
                              hred1.trans (hs03.limEq ▸ hs03.letsEq ▸ hred2)⟩,
                            fun st' h => by obtain ⟨hi', hs'⟩ := hwc.2 st' h; exact ⟨hi', hs03.trans hs'⟩⟩
                        · rw [ite_eq_right hnw]
                          exact ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hmkSp.2.2.1, hs03, he'Ok, he'Ws, hred1⟩,
                                 fun _ h => nomatch h⟩
              · rw [ite_eq_right hbb]
                have hwb := ih.whnfBetaSpine cheap d lamFn [] bArgs st1 hdLe hi1 (hs1.limEq.trans hlim)
                  (hs1.limEq ▸ hs1.letsEq ▸ hlamOk) (hs1.letsEq ▸ hlamWs)
                  (fun _ hx => nomatch hx) (fun a ha => hs1.limEq ▸ hs1.letsEq ▸ hbArgsOk a ha) rfl
                exact ⟨fun out st' h => by
                  obtain ⟨hi', hs', hoOk, hoWs, hred2⟩ := hwb.1 out st' h
                  have hred2' := hs1.limEq ▸ hs1.letsEq ▸ hred2
                  rw [List.map_nil, Expr.instantiateList_nil, ← hbEq] at hred2'
                  exact ⟨hi', hs1.trans hs', hs1.limEq ▸ hs1.letsEq ▸ hoOk, hs1.letsEq ▸ hoWs, hredApp.trans hred2'⟩,
                  fun st' h => by obtain ⟨hi', hs'⟩ := hwb.2 st' h; exact ⟨hi', hs1.trans hs'⟩⟩
            | constSpine n us cArgsRev =>
              rw [hcl] at hcp; dsimp only at hcp ⊢
              obtain ⟨hn, hcArgsOk, hcEq⟩ := hcp
              cases hrh : hRecHead taskCtx n us cArgsRev with
              | none =>
                dsimp only
                have hrb := hmkReb st1 hi1 hs1
                cases hrM : st1.mkAppNArrRevS fn' arr with
                | mk e' st2 => rw [hrM] at hrb; exact hrb
              | some rh =>
                dsimp only
                obtain ⟨hrhOk, hrhWs, rfl, rfl, hrhArgs, hrhLe⟩ := nbeRecHead_sound htc'.agree hn hcArgsOk hrh
                have hir := ih.iotaRec d rh st1 hdLe hi1 (hs1.limEq.trans hlim)
                  (hs1.limEq ▸ hs1.letsEq ▸ hrhOk) (fun a ha => hs1.letsEq ▸ hrhWs a ha)
                cases hri : nbeIotaRec fuel taskCtx d rh st1 with
                | err st2 =>
                  dsimp only; obtain ⟨hi2, hs2⟩ := hir.2 st2 hri
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
                | ok opt st2 =>
                  obtain ⟨hi2, hs2, hopt⟩ := hir.1 opt st2 hri
                  have hs02 := hs1.trans hs2
                  cases opt with
                  | none =>
                    dsimp only
                    have hrb := hmkReb st2 hi2 hs02
                    cases hrM : st2.mkAppNArrRevS fn' arr with
                    | mk e' st3 => rw [hrM] at hrb; exact hrb
                  | some r =>
                    dsimp only
                    obtain ⟨hrOk0, hrWs0, hredR0⟩ := hopt r rfl
                    have hrOk := hs1.limEq ▸ hs1.letsEq ▸ hrOk0
                    have hrWs := hs1.letsEq ▸ hrWs0
                    have hredR := hs1.limEq ▸ hs1.letsEq ▸ hredR0
                    have hsplit : Expr.mkAppN (expandLets st.lets fn'.toExpr)
                          (arr.toList.reverse.map (fun a => expandLets st.lets a.toExpr)) =
                        Expr.mkAppN
                          (Expr.mkAppN (.const rh.recName rh.us) (rh.args.map (fun a => expandLets st.lets a.toExpr)))
                          ((cArgsRev.reverse.drop (rh.majorIdx + 1)).map (fun a => expandLets st.lets a.toExpr)) := by
                      rw [hcEq, ← expr_mkAppN_append, ← List.map_append, hrhArgs, List.take_append_drop]
                    by_cases hsz : Nat.beq cArgsRev.length (rh.majorIdx + 1) = true
                    · rw [ite_eq_left hsz]
                      have hszE := Nat.eq_of_beq_eq_true hsz
                      have hdropNil : cArgsRev.reverse.drop (rh.majorIdx + 1) = [] :=
                        List.drop_of_length_le (by rw [List.length_reverse, hszE]; exact Nat.le_refl _)
                      rw [hdropNil, List.map_nil] at hsplit
                      have hred1 := hredApp.trans (hsplit ▸ hredR)
                      by_cases hnw : hExprNeedsWhnfCore r = true
                      · rw [ite_eq_left hnw]
                        have hwc := ih.whnfCore cheap d r st2 hdLe hi2 (hs02.limEq.trans hlim)
                          (hs02.limEq ▸ hs02.letsEq ▸ hrOk) (hs02.letsEq ▸ hrWs)
                        exact ⟨fun out st' h => by
                          obtain ⟨hi', hs', hoOk, hoWs, hred2⟩ := hwc.1 out st' h
                          exact ⟨hi', hs02.trans hs', hs02.limEq ▸ hs02.letsEq ▸ hoOk, hs02.letsEq ▸ hoWs,
                            hred1.trans (hs02.limEq ▸ hs02.letsEq ▸ hred2)⟩,
                          fun st' h => by obtain ⟨hi', hs'⟩ := hwc.2 st' h; exact ⟨hi', hs02.trans hs'⟩⟩
                      · rw [ite_eq_right hnw]
                        exact ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hi2, hs02, hrOk, hrWs, hred1⟩,
                               fun _ h => nomatch h⟩
                    · rw [ite_eq_right hsz]
                      have hmkSp := NbEWorkerState.mkAppNS_spec hi2 (args := (hListRevFast cArgsRev).drop (rh.majorIdx + 1)) hrOk.1
                        (fun a ha => by rw [hListRevFast_eq] at ha; exact (hcArgsOk a (List.mem_reverse.mp (List.mem_of_mem_drop ha))).1.1)
                      have hmkLets := st2.mkAppNS_letsEq r ((hListRevFast cArgsRev).drop (rh.majorIdx + 1))
                      cases hrM : st2.mkAppNS r ((hListRevFast cArgsRev).drop (rh.majorIdx + 1)) with
                      | mk e' st3 =>
                        rw [hrM] at hmkSp hmkLets; dsimp only at hmkSp hmkLets ⊢
                        have hs3 := NbERedStep.ofLetsEq hmkSp.2.2.2 hmkLets
                        have hs03 := hs02.trans hs3
                        have he'Exp : expandLets st.lets e'.toExpr =
                            Expr.mkAppN (expandLets st.lets r.toExpr)
                              ((cArgsRev.reverse.drop (rh.majorIdx + 1)).map (fun a => expandLets st.lets a.toExpr)) := by
                          rw [hmkSp.2.1, expandLets_mkAppN, List.map_map, hListRevFast_eq]; rfl
                        have he'Bel : e'.toExpr.letsBelow st.lets.count.toNat := by
                          rw [hmkSp.2.1, hListRevFast_eq]
                          exact mkAppN_letsBelow_nbe _ _ hrOk.2.1 (fun y hy => by
                            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
                            exact (hcArgsOk a (List.mem_reverse.mp (List.mem_of_mem_drop ha))).1.2.1)
                        have he'Cr : (expandLets st.lets e'.toExpr).constsResolve (envAt st.taskLimit) = true := by
                          rw [he'Exp]
                          exact constsResolve_mkAppN _ _ hrOk.2.2 (fun y hy => by
                            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
                            exact (hcArgsOk a (List.mem_reverse.mp (List.mem_of_mem_drop ha))).1.2.2)
                        have he'Ws : (expandLets st.lets e'.toExpr).wscopedB d = true := by
                          rw [he'Exp]
                          exact wscopedB_mkAppN hrWs (fun y hy => by
                            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
                            exact (hcArgsOk a (List.mem_reverse.mp (List.mem_of_mem_drop ha))).2)
                        have he'Ok : NbEExprOk (envAt st.taskLimit) st.lets e' := ⟨hmkSp.1, he'Bel, he'Cr⟩
                        have hred1 : Red (envAt st.taskLimit) d (expandLets st.lets (HExpr.app hh mm f0 a0).toExpr)
                            (expandLets st.lets e'.toExpr) :=
                          hredApp.trans (by rw [hsplit, he'Exp]; exact red_mkAppN_fn_nbe hredR _)
                        have hwc := ih.whnfCoreStep cheap d e' st3 hdLe hmkSp.2.2.1 (hs03.limEq.trans hlim)
                          (hs03.limEq ▸ hs03.letsEq ▸ he'Ok) (hs03.letsEq ▸ he'Ws)
                        exact ⟨fun out st' h => by
                          obtain ⟨hi', hs', hoOk, hoWs, hred2⟩ := hwc.1 out st' h
                          exact ⟨hi', hs03.trans hs', hs03.limEq ▸ hs03.letsEq ▸ hoOk, hs03.letsEq ▸ hoWs,
                            hred1.trans (hs03.limEq ▸ hs03.letsEq ▸ hred2)⟩,
                          fun st' h => by obtain ⟨hi', hs'⟩ := hwc.2 st' h; exact ⟨hi', hs03.trans hs'⟩⟩
  | proj hh mm sn i pe =>
    dsimp only
    by_cases hlt : Nat.blt (HExpr.clampDepth d (HExpr.proj hh mm sn i pe)) d = true
    · rw [ite_eq_left hlt]; exact hclamp hlt
    · rw [ite_eq_right hlt]
      have hsnIs : ((envAt st.taskLimit).find? sn).isSome = true := by
        have h0 := he.2.2; rw [HExpr.toExpr, expandLets_proj, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.1
      have hpeCr : (expandLets st.lets pe.toExpr).constsResolve (envAt st.taskLimit) = true := by
        have h0 := he.2.2; rw [HExpr.toExpr, expandLets_proj, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.2
      have hpeWs : (expandLets st.lets pe.toExpr).wscopedB d = true := by
        rw [HExpr.toExpr, expandLets_proj, Expr.wscopedB] at hwsE; exact hwsE
      have hpeOk : NbEExprOk (envAt st.taskLimit) st.lets pe := ⟨he.1.inv_proj, he.2.1, hpeCr⟩
      have hkeep : ∀ (stX : NbEWorkerState), NbEWorkerInv ctxF envAt lps stX → NbERedStep st stX →
          (∀ out st', NbEExprRes.ok (HExpr.proj hh mm sn i pe) stX = NbEExprRes.ok out st' →
            NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
            NbEExprOk (envAt st.taskLimit) st.lets out ∧
            (expandLets st.lets out.toExpr).wscopedB d = true ∧
            Red (envAt st.taskLimit) d (expandLets st.lets (HExpr.proj hh mm sn i pe).toExpr) (expandLets st.lets out.toExpr)) ∧
          (∀ st', NbEExprRes.ok (HExpr.proj hh mm sn i pe) stX = NbEExprRes.err st' →
            NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := fun stX hiX hsX =>
        ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hiX, hsX, he, hwsE, .refl⟩,
         fun _ h => nomatch h⟩
      have hscrutSpec :
          let scrutStep : NbEExprRes :=
            if cheap then nbeWhnfCore fuel taskCtx true d pe st else nbeWhnf fuel taskCtx d pe st
          (∀ e₀ st1, scrutStep = .ok e₀ st1 →
            NbEWorkerInv ctxF envAt lps st1 ∧ NbERedStep st st1 ∧
            NbEExprOk (envAt st.taskLimit) st.lets e₀ ∧
            (expandLets st.lets e₀.toExpr).wscopedB d = true ∧
            Red (envAt st.taskLimit) d (expandLets st.lets pe.toExpr) (expandLets st.lets e₀.toExpr)) ∧
          (∀ st1, scrutStep = .err st1 → NbEWorkerInv ctxF envAt lps st1 ∧ NbERedStep st st1) := by
        dsimp only
        by_cases hc : cheap = true
        · rw [ite_eq_left hc]; exact ih.whnfCore true d pe st hdLe hinv hlim hpeOk hpeWs
        · rw [ite_eq_right hc]; exact ih.whnf d pe st hdLe hinv hlim hpeOk hpeWs
      cases hrS : (if cheap = true then nbeWhnfCore fuel taskCtx true d pe st else nbeWhnf fuel taskCtx d pe st) with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hscrutSpec.2 st1 hrS
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
      | ok e₀ st1 =>
        dsimp only; obtain ⟨hi1, hs1, he0Ok, he0Ws, hred0⟩ := hscrutSpec.1 e₀ st1 hrS
        have hlitSpec :
            let litStep : NbEExprRes :=
              if cheap then NbEExprRes.ok e₀ st1
              else
                match hExprAsStrLit? e₀ with
                | some s =>
                  let (step, st1a) := nbeStrLitWhnfStep taskCtx s st1
                  match step with
                  | .cont eStr' => nbeWhnf fuel taskCtx d eStr' st1a
                  | .done eStr => NbEExprRes.ok eStr st1a
                | none => NbEExprRes.ok e₀ st1
            (∀ e' st2, litStep = .ok e' st2 →
              NbEWorkerInv ctxF envAt lps st2 ∧ NbERedStep st1 st2 ∧
              NbEExprOk (envAt st.taskLimit) st.lets e' ∧
              (expandLets st.lets e'.toExpr).wscopedB d = true ∧
              Red (envAt st.taskLimit) d (expandLets st.lets e₀.toExpr) (expandLets st.lets e'.toExpr)) ∧
            (∀ st2, litStep = .err st2 → NbEWorkerInv ctxF envAt lps st2 ∧ NbERedStep st1 st2) := by
          dsimp only
          by_cases hc : cheap = true
          · rw [ite_eq_left hc]
            exact ⟨fun e' st2 h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hi1, .refl _, he0Ok, he0Ws, .refl⟩,
                   fun _ h => nomatch h⟩
          · rw [ite_eq_right hc]
            cases hsl : hExprAsStrLit? e₀ with
            | none =>
              dsimp only
              exact ⟨fun e' st2 h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hi1, .refl _, he0Ok, he0Ws, .refl⟩,
                     fun _ h => nomatch h⟩
            | some s =>
              dsimp only
              obtain ⟨hhl, mml, rfl⟩ := hExprAsStrLit?_eq_some_nbe hsl
              have hcrLit : (Expr.lit (.strVal s)).constsResolve (envAt st1.taskLimit) = true := by
                have h0 := he0Ok.2.2; rw [HExpr.toExpr, expandLets_lit, ← hs1.limEq] at h0; exact h0
              have hstr := nbeStrLitWhnfStep_spec (d := d) htl (htc st1 (hs1.limEq.trans hlim)) hi1 s hcrLit
              cases hsp : nbeStrLitWhnfStep taskCtx s st1 with
              | mk step st1a =>
                rw [hsp] at hstr; dsimp only at hstr ⊢
                obtain ⟨hi1a, hs1a, hstep⟩ := hstr
                cases step with
                | done eStr =>
                  dsimp only at hstep ⊢
                  exact ⟨fun e' st2 h => by
                    obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
                    refine ⟨hi1a, hs1a, hs1.limEq ▸ hs1.letsEq ▸ hstep.1, hs1.letsEq ▸ hstep.2.1, ?_⟩
                    rw [HExpr.toExpr, expandLets_lit]; exact hs1.limEq ▸ hs1.letsEq ▸ hstep.2.2,
                    fun _ h => nomatch h⟩
                | cont eStr' =>
                  dsimp only at hstep ⊢
                  have hw2 := ih.whnf d eStr' st1a hdLe hi1a ((hs1.trans hs1a).limEq.trans hlim)
                    (hs1a.limEq ▸ hs1a.letsEq ▸ hstep.1) (hs1a.letsEq ▸ hstep.2.1)
                  exact ⟨fun e' st2 h => by
                    obtain ⟨hi2, hs2, he'Ok, he'Ws, hredS⟩ := hw2.1 e' st2 h
                    refine ⟨hi2, hs1a.trans hs2,
                      (hs1.trans hs1a).limEq ▸ (hs1.trans hs1a).letsEq ▸ he'Ok,
                      (hs1.trans hs1a).letsEq ▸ he'Ws, ?_⟩
                    rw [HExpr.toExpr, expandLets_lit]
                    exact (hs1.limEq ▸ hs1.letsEq ▸ hstep.2.2).trans
                      ((hs1.trans hs1a).limEq ▸ (hs1.trans hs1a).letsEq ▸ hredS),
                    fun st2 h => by obtain ⟨hi2, hs2⟩ := hw2.2 st2 h; exact ⟨hi2, hs1a.trans hs2⟩⟩
        have hpostLit : ∀ (litVal : NbEExprRes),
            (∀ e' st2, litVal = .ok e' st2 →
              NbEWorkerInv ctxF envAt lps st2 ∧ NbERedStep st1 st2 ∧
              NbEExprOk (envAt st.taskLimit) st.lets e' ∧
              (expandLets st.lets e'.toExpr).wscopedB d = true ∧
              Red (envAt st.taskLimit) d (expandLets st.lets e₀.toExpr) (expandLets st.lets e'.toExpr)) →
            (∀ st2, litVal = .err st2 → NbEWorkerInv ctxF envAt lps st2 ∧ NbERedStep st1 st2) →
            (∀ out st',
              (match litVal with
                | NbEExprRes.err st2 => NbEExprRes.err st2
                | NbEExprRes.ok e' st2 =>
                  match taskCtx.findProj? sn i with
                  | none => NbEExprRes.ok (HExpr.proj hh mm sn i pe) st2
                  | some entry =>
                    let sp := hCollectAppSpineArr e'
                    match hExprAsConst? sp.fn with
                    | none => NbEExprRes.ok (HExpr.proj hh mm sn i pe) st2
                    | some hd =>
                      if keyEqArr hd.name entry.ctor && Nat.blt i entry.numFields &&
                          Nat.beq sp.argsRev.size (entry.numParams + entry.numFields) &&
                          Nat.beq hd.levels.length entry.levelParams.length &&
                          entry.fireOk hd.levels then
                        match taskCtx.find? hd.name with
                        | some (.ctorInfo cvC nP nF _ snFlag) =>
                          let ctorArity := entry.numParams + entry.numFields
                          let okicStep : NbEBoolRes :=
                            if snFlag && Nat.beq (nP + nF) ctorArity then NbEBoolRes.ok true st2
                            else
                              let ⟨ctorTyInst, st2a⟩ := nbeConstTyAtCtx taskCtx cvC hd.levels st2
                              if hSlotsNever ctorTyInst ctorArity then NbEBoolRes.ok true st2a
                              else nbeIotaCertsSpine fuel taskCtx d true ctorTyInst []
                                (hArrRevToList sp.argsRev) st2a
                          match okicStep with
                          | NbEBoolRes.err st3 => NbEExprRes.err st3
                          | NbEBoolRes.ok true st3 =>
                            let projOut := sp.argsRev.getD (entry.numFields - 1 - i) HExpr.dummy
                            if hExprNeedsWhnfCore projOut then nbeWhnfCore fuel taskCtx cheap d projOut st3
                            else NbEExprRes.ok projOut st3
                          | NbEBoolRes.ok false st3 => NbEExprRes.ok (HExpr.proj hh mm sn i pe) st3
                        | _ => NbEExprRes.ok (HExpr.proj hh mm sn i pe) st2
                      else NbEExprRes.ok (HExpr.proj hh mm sn i pe) st2) = NbEExprRes.ok out st' →
              NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
              NbEExprOk (envAt st.taskLimit) st.lets out ∧
              (expandLets st.lets out.toExpr).wscopedB d = true ∧
              Red (envAt st.taskLimit) d (expandLets st.lets (HExpr.proj hh mm sn i pe).toExpr) (expandLets st.lets out.toExpr)) ∧
            (∀ st',
              (match litVal with
                | NbEExprRes.err st2 => NbEExprRes.err st2
                | NbEExprRes.ok e' st2 =>
                  match taskCtx.findProj? sn i with
                  | none => NbEExprRes.ok (HExpr.proj hh mm sn i pe) st2
                  | some entry =>
                    let sp := hCollectAppSpineArr e'
                    match hExprAsConst? sp.fn with
                    | none => NbEExprRes.ok (HExpr.proj hh mm sn i pe) st2
                    | some hd =>
                      if keyEqArr hd.name entry.ctor && Nat.blt i entry.numFields &&
                          Nat.beq sp.argsRev.size (entry.numParams + entry.numFields) &&
                          Nat.beq hd.levels.length entry.levelParams.length &&
                          entry.fireOk hd.levels then
                        match taskCtx.find? hd.name with
                        | some (.ctorInfo cvC nP nF _ snFlag) =>
                          let ctorArity := entry.numParams + entry.numFields
                          let okicStep : NbEBoolRes :=
                            if snFlag && Nat.beq (nP + nF) ctorArity then NbEBoolRes.ok true st2
                            else
                              let ⟨ctorTyInst, st2a⟩ := nbeConstTyAtCtx taskCtx cvC hd.levels st2
                              if hSlotsNever ctorTyInst ctorArity then NbEBoolRes.ok true st2a
                              else nbeIotaCertsSpine fuel taskCtx d true ctorTyInst []
                                (hArrRevToList sp.argsRev) st2a
                          match okicStep with
                          | NbEBoolRes.err st3 => NbEExprRes.err st3
                          | NbEBoolRes.ok true st3 =>
                            let projOut := sp.argsRev.getD (entry.numFields - 1 - i) HExpr.dummy
                            if hExprNeedsWhnfCore projOut then nbeWhnfCore fuel taskCtx cheap d projOut st3
                            else NbEExprRes.ok projOut st3
                          | NbEBoolRes.ok false st3 => NbEExprRes.ok (HExpr.proj hh mm sn i pe) st3
                        | _ => NbEExprRes.ok (HExpr.proj hh mm sn i pe) st2
                      else NbEExprRes.ok (HExpr.proj hh mm sn i pe) st2) = NbEExprRes.err st' →
              NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
          intro litVal hokL herrL
          cases litVal with
          | err st2 =>
            dsimp only; obtain ⟨hi2, hs2⟩ := herrL st2 rfl
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
          | ok e' st2 =>
            dsimp only; obtain ⟨hi2, hs2, he'Ok, he'Ws, hred1⟩ := hokL e' st2 rfl
            have hs02 := hs1.trans hs2
            cases hfp : taskCtx.findProj? sn i with
            | none => dsimp only; exact hkeep st2 hi2 hs02
            | some entry =>
              dsimp only
              have hspOk := hCollectAppSpineArr_exprOk he'Ok
              have hspSpec := hCollectAppSpineArr_spec he'Ok.1
              have hspMk := expandLets_eq_mkAppN_spineArr st.lets he'Ok.1
              have hspWs := wscopedB_mkAppN_inv (hspMk ▸ he'Ws)
              dsimp only at hspOk hspSpec hspMk hspWs
              cases hhd : hExprAsConst? (hCollectAppSpineArr e').fn with
              | none => dsimp only; exact hkeep st2 hi2 hs02
              | some hd =>
                dsimp only
                by_cases hcond : (keyEqArr hd.name entry.ctor && Nat.blt i entry.numFields &&
                    Nat.beq (hCollectAppSpineArr e').argsRev.size (entry.numParams + entry.numFields) &&
                    Nat.beq hd.levels.length entry.levelParams.length &&
                    entry.fireOk hd.levels) = true
                · rw [ite_eq_left hcond]
                  simp only [Bool.and_eq_true] at hcond
                  obtain ⟨⟨⟨⟨hctEq0, hilt0⟩, halen0⟩, hulen0⟩, hfire0⟩ := hcond
                  have hctEq : hd.name = entry.ctor := keyEqArr_sound hctEq0
                  have hilt : i < entry.numFields := nat_lt_of_blt_eq_true_nbe hilt0
                  have halen : (hCollectAppSpineArr e').argsRev.toList.length = entry.numParams + entry.numFields := by
                    rw [Array.length_toList]; exact Nat.eq_of_beq_eq_true halen0
                  have hulen : hd.levels.length = entry.levelParams.length := Nat.eq_of_beq_eq_true hulen0
                  have hfire : FireSem entry.toProjEntry hd.levels := HProjEntry.fireOk_sound hfire0
                  have hfpE : (envAt st.taskLimit).findProj? sn i = some entry.toProjEntry := by
                    have h1 := htc'.agree.findProj_of_isSome i hsnIs; rw [hfp] at h1; exact h1.symm
                  have hfnRaw : (hCollectAppSpineArr e').fn.toExpr = .const hd.name hd.levels :=
                    hExprAsConst?_eq_some_nbe hhd
                  have hga := expandLets_getApp_of_nonLetFn st.lets e'.toExpr
                    (fun _ _ hfv => by rw [← hspSpec.2.2.1, hfnRaw] at hfv; exact nomatch hfv)
                  have hfnEq : (expandLets st.lets e'.toExpr).getAppFn = .const entry.ctor hd.levels := by
                    rw [hga.1, ← hspSpec.2.2.1, hfnRaw, expandLets_const, hctEq]
                  have hargsE : (hCollectAppSpineArr e').argsRev.toList.reverse.map (fun a => expandLets st.lets a.toExpr) =
                      (expandLets st.lets e'.toExpr).getAppArgs := by
                    have h1 : (hCollectAppSpineArr e').argsRev.toList.map (fun a => expandLets st.lets a.toExpr) =
                        ((hCollectAppSpineArr e').argsRev.toList.map HExpr.toExpr).map (expandLets st.lets) := by
                      rw [List.map_map]; rfl
                    rw [hga.2, List.map_reverse, h1, hspSpec.2.2.2, ← List.map_reverse, List.reverse_reverse]
                  have halenE : (expandLets st.lets e'.toExpr).getAppArgs.length = entry.numParams + entry.numFields := by
                    rw [← hargsE, List.length_map, List.length_reverse]; exact halen
                  have hhdIs : ((envAt st.taskLimit).find? hd.name).isSome = true := by
                    have h0 := constsResolve_getAppFn he'Ok.2.2
                    rw [hfnEq, ← hctEq] at h0; exact h0
                  cases hcf : taskCtx.find? hd.name with
                  | none => dsimp only; exact hkeep st2 hi2 hs02
                  | some hci =>
                    cases hci with
                    | ctorInfo cvC nP nF _ snFlag =>
                      dsimp only
                      obtain ⟨hci0, hcf0, hwf0, hto0⟩ := htc'.agree.find_of_isSome hhdIs
                      rw [hcf] at hcf0; obtain rfl := Option.some.inj hcf0
                      have hfeE : (envAt st.taskLimit).find? hd.name = some (.ctorInfo cvC.toConstantVal nP nF) := by
                        cases hf0 : (envAt st.taskLimit).find? hd.name with
                        | none => rw [hf0] at hhdIs; exact nomatch hhdIs
                        | some ci0 => rw [hf0] at hto0; exact congrArg some hto0.symm
                      have hcvCW : cvC.type.Wf := hwf0.1
                      have hsnEq : snFlag = hSlotsNever cvC.type (nP + nF) := hwf0.2.2
                      have hfcCtor : (envAt st.taskLimit).find? entry.ctor = some (.ctorInfo cvC.toConstantVal nP nF) := by
                        rw [← hctEq]; exact hfeE
                      have hspArrOk : ∀ a ∈ hArrRevToList (hCollectAppSpineArr e').argsRev,
                          NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true := fun a ha => by
                        rw [hArrRevToList_eq] at ha
                        exact ⟨hspOk.2 a (List.mem_reverse.mp ha), hspWs.2 _ (List.mem_map_of_mem ha)⟩
                      let ctorArity := entry.numParams + entry.numFields
                      have hokicSpec :
                          let okicStep : NbEBoolRes :=
                            if snFlag && Nat.beq (nP + nF) ctorArity then NbEBoolRes.ok true st2
                            else
                              let ⟨ctorTyInst, st2a⟩ := nbeConstTyAtCtx taskCtx cvC hd.levels st2
                              if hSlotsNever ctorTyInst ctorArity then NbEBoolRes.ok true st2a
                              else nbeIotaCertsSpine fuel taskCtx d true ctorTyInst []
                                (hArrRevToList (hCollectAppSpineArr e').argsRev) st2a
                          (∀ okc st3, okicStep = .ok okc st3 →
                            NbEWorkerInv ctxF envAt lps st3 ∧ NbERedStep st2 st3 ∧
                            (okc = true → Certs (envAt st.taskLimit) d true
                              (cvC.toConstantVal.type.instantiateLevelParams cvC.toConstantVal.levelParams hd.levels)
                              (expandLets st.lets e'.toExpr).getAppArgs)) ∧
                          (∀ st3, okicStep = .err st3 → NbEWorkerInv ctxF envAt lps st3 ∧ NbERedStep st2 st3) := by
                        dsimp only
                        by_cases hs1 : (snFlag && Nat.beq (nP + nF) ctorArity) = true
                        · rw [ite_eq_left hs1]
                          have hsnT : hSlotsNever cvC.type ctorArity = true := by
                            simp only [Bool.and_eq_true] at hs1
                            rw [← Nat.eq_of_beq_eq_true hs1.2, ← hsnEq]; exact hs1.1
                          exact ⟨fun okc st3 hr => by
                            obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj hr.symm
                            exact ⟨hi2, .refl _, fun _ => certs_of_hSlotsNever_instLevelParams (by rw [halenE]; exact hsnT)⟩,
                            fun _ hr => nomatch hr⟩
                        · rw [ite_eq_right hs1]
                          have hct := nbeConstTyAtCtx_of_find htl (htc st2 (hs02.limEq.trans hlim)) hi2
                            (hs02.limEq ▸ hfeE) (fun _ h => by cases h) rfl hcvCW (us := hd.levels)
                          cases hrC : nbeConstTyAtCtx taskCtx cvC hd.levels st2 with
                          | mk ctorTyInst st2a =>
                            rw [hrC] at hct; dsimp only at hct ⊢
                            have hs2a := hct.2.2.2.2.2.2
                            have hs02a := hs02.trans hs2a
                            by_cases hs2b : hSlotsNever ctorTyInst ctorArity = true
                            · rw [ite_eq_left hs2b]
                              exact ⟨fun okc st3 hr => by
                                obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj hr.symm
                                refine ⟨hct.2.2.2.2.2.1, hs2a, fun _ => ?_⟩
                                have hc0 := certs_of_hSlotsNever (env := envAt st.taskLimit) (d := d)
                                  (T := ctorTyInst) (args := (expandLets st.lets e'.toExpr).getAppArgs)
                                  (by rw [halenE]; exact hs2b)
                                rw [hct.2.2.1] at hc0; exact hc0,
                                fun _ hr => nomatch hr⟩
                            · rw [ite_eq_right hs2b]
                              have hctOk : NbEExprOk (envAt st2a.taskLimit) st2a.lets ctorTyInst :=
                                hs2a.limEq ▸ hs2a.letsEq ▸ NbEExprOk.of_noLet hct.1 hct.2.1 hct.2.2.2.1
                              have hctWs : (expandLets st2a.lets ctorTyInst.toExpr).wscopedB d = true := by
                                rw [hs2a.letsEq, expandLets_of_hHasNoLetFVar _ hct.1 hct.2.1]
                                exact wscopedB_of_fvarBoundDeep_zero d hct.2.2.2.2.1
                              have hic := ih.iotaCertsSpine d true ctorTyInst []
                                (hArrRevToList (hCollectAppSpineArr e').argsRev) st2a hdLe hct.2.2.2.2.2.1
                                (hs02a.limEq.trans hlim) hctOk hctWs (fun _ hx => nomatch hx)
                                (fun a ha => hs02a.limEq ▸ hs02a.letsEq ▸ hspArrOk a ha) rfl
                              exact ⟨fun okc st3 hr => by
                                obtain ⟨hi3, hs3, hcs⟩ := hic.1 okc st3 hr
                                refine ⟨hi3, hs2a.trans hs3, fun hokc => ?_⟩
                                have hcs' := hs02a.limEq ▸ hs02a.letsEq ▸ hcs hokc
                                rw [List.map_nil, Expr.instantiateList_nil,
                                    expandLets_of_hHasNoLetFVar _ hct.1 hct.2.1, hct.2.2.1,
                                    hArrRevToList_eq, hargsE] at hcs'
                                exact hcs',
                                fun st3 hr => by obtain ⟨hi3, hs3⟩ := hic.2 st3 hr; exact ⟨hi3, hs2a.trans hs3⟩⟩
                      cases hrok : (if (snFlag && Nat.beq (nP + nF) ctorArity) = true then NbEBoolRes.ok true st2
                          else
                            let ⟨ctorTyInst, st2a⟩ := nbeConstTyAtCtx taskCtx cvC hd.levels st2
                            if hSlotsNever ctorTyInst ctorArity = true then NbEBoolRes.ok true st2a
                            else nbeIotaCertsSpine fuel taskCtx d true ctorTyInst []
                              (hArrRevToList (hCollectAppSpineArr e').argsRev) st2a) with
                      | err st3 =>
                        dsimp only; obtain ⟨hi3, hs3⟩ := hokicSpec.2 st3 hrok
                        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs02.trans hs3⟩⟩
                      | ok okc st3 =>
                        obtain ⟨hi3, hs3, hcertsP⟩ := hokicSpec.1 okc st3 hrok
                        have hs03 := hs02.trans hs3
                        cases okc with
                        | false => dsimp only; exact hkeep st3 hi3 hs03
                        | true =>
                          dsimp only
                          have hcerts := hcertsP rfl
                          have hgdArr : (hCollectAppSpineArr e').argsRev.getD (entry.numFields - 1 - i) HExpr.dummy =
                              (hCollectAppSpineArr e').argsRev.toList.getD (entry.numFields - 1 - i) HExpr.dummy := by
                            by_cases hltG : entry.numFields - 1 - i < (hCollectAppSpineArr e').argsRev.size
                            · simp [Array.getD, hltG, List.getD]
                            · simp [Array.getD, hltG, List.getD]
                          obtain ⟨hpMem, hpExp⟩ := expandLets_getD_reverse_projH (lts := st.lets) halen hilt
                          rw [hargsE] at hpExp
                          let projOut := (hCollectAppSpineArr e').argsRev.getD (entry.numFields - 1 - i) HExpr.dummy
                          have hpoOk : NbEExprOk (envAt st.taskLimit) st.lets projOut := by
                            dsimp only [projOut]; rw [hgdArr]; exact hspOk.2 _ hpMem
                          have hpoWs : (expandLets st.lets projOut.toExpr).wscopedB d = true := by
                            dsimp only [projOut]; rw [hgdArr]
                            exact hspWs.2 _ (List.mem_map_of_mem (List.mem_reverse.mpr hpMem))
                          have hredProj : Red (envAt st.taskLimit) d
                              (expandLets st.lets (HExpr.proj hh mm sn i pe).toExpr)
                              (expandLets st.lets projOut.toExpr) := by
                            dsimp only [projOut]
                            rw [HExpr.toExpr, expandLets_proj, hgdArr, hpExp]
                            exact .trans (.projArg (hred0.trans hred1))
                              (.proj hfpE hfnEq hilt halenE hulen hfire hfcCtor hcerts)
                          by_cases hnw : hExprNeedsWhnfCore projOut = true
                          · rw [ite_eq_left hnw]
                            have hwc := ih.whnfCore cheap d projOut st3 hdLe hi3 (hs03.limEq.trans hlim)
                              (hs03.limEq ▸ hs03.letsEq ▸ hpoOk) (hs03.letsEq ▸ hpoWs)
                            exact ⟨fun out st' h => by
                              obtain ⟨hi', hs', hoOk, hoWs, hred2⟩ := hwc.1 out st' h
                              exact ⟨hi', hs03.trans hs', hs03.limEq ▸ hs03.letsEq ▸ hoOk, hs03.letsEq ▸ hoWs,
                                hredProj.trans (hs03.limEq ▸ hs03.letsEq ▸ hred2)⟩,
                              fun st' h => by obtain ⟨hi', hs'⟩ := hwc.2 st' h; exact ⟨hi', hs03.trans hs'⟩⟩
                          · rw [ite_eq_right hnw]
                            exact ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hi3, hs03, hpoOk, hpoWs, hredProj⟩,
                                   fun _ h => nomatch h⟩
                    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ _ | projInfo _ =>
                      dsimp only; exact hkeep st2 hi2 hs02
                · rw [ite_eq_right hcond]; exact hkeep st2 hi2 hs02
        exact hpostLit _ hlitSpec.1 hlitSpec.2

/-! ### 22. `nbeWhnfCore` -/

private theorem nbeWhnfCore_succ (ctx : FinalHEnv .anon) (cheap : Bool) (depth : Nat)
    (e : HExpr .anon) (st : NbEWorkerState) :
    nbeWhnfCore (fuel + 1) ctx cheap depth e st =
    match e with
    | .sort _ _ _ | .fvar _ _ _ _ | .forallE _ _ _ _ _ | .lam _ _ _ _ _
    | .const _ _ _ _ | .lit _ _ _ => .ok e st
    | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err st
    | .app _ _ _ _ =>
      let canStep : Bool :=
        match hGetAppFn e with
        | .lam _ _ _ _ _ | .proj _ _ _ _ _ | .letE _ _ _ _ _ _ | .bvar _ _ _ => true
        | .const _ _ n _ =>
          match ctx.find? n with
          | some (.recInfo _ mI _ _ _) => Nat.ble (mI + 1) (hNumArgs e)
          | _ => false
        | _ => false
      if !canStep then .ok e st
      else
        let effCheap := cheap && hHeadIsProj e
        let k := HExpr.fvarBound e
        if hHasNoLetFVar e && Nat.ble k depth then
          let hit? : Option (HExpr .anon) :=
            match st.whnfCoreC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
            | some hit => some hit
            | none =>
              if effCheap then st.whnfCoreCheapC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
              else none
          match hit? with
          | some hit => .ok hit st
          | none =>
            match nbeWhnfCoreStep fuel ctx effCheap k e st with
            | .err st1 => .err st1
            | .ok out st1 =>
              if hHasNoLetFVar out && HExpr.fvarBoundLe k out then
                if effCheap then .ok out (st1.setWhnfCoreCheap e out k)
                else if hexprEqFO e out then .ok out st1
                else .ok out (st1.setWhnfCore e out k)
              else if HExpr.fvarBoundLe k out then .ok out st1
              else .err st1
        else if !hHasNoLetFVar e then
          let hit? : Option (HExpr .anon) :=
            match st.whnfCoreC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
            | some hit => some hit
            | none =>
              if effCheap then st.whnfCoreCheapC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
              else none
          match hit? with
          | some hit => .ok hit st
          | none =>
            match nbeWhnfCoreStep fuel ctx effCheap depth e st with
            | .err st1 => .err st1
            | .ok out st1 =>
              if effCheap then .ok out (st1.setWhnfCoreCheap e out depth)
              else if hexprEqFO e out then .ok out st1
              else .ok out (st1.setWhnfCore e out depth)
        else nbeWhnfCoreStep fuel ctx effCheap depth e st
    | .proj _ _ _ _ _ =>
      let k := HExpr.fvarBound e
      if hHasNoLetFVar e && Nat.ble k depth then
        let hit? : Option (HExpr .anon) :=
          match st.whnfCoreC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
          | some hit => some hit
          | none =>
            if cheap then st.whnfCoreCheapC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
            else none
        match hit? with
        | some hit => .ok hit st
        | none =>
          match nbeWhnfCoreStep fuel ctx cheap k e st with
          | .err st1 => .err st1
          | .ok out st1 =>
            if hHasNoLetFVar out && HExpr.fvarBoundLe k out then
              if cheap then .ok out (st1.setWhnfCoreCheap e out k)
              else .ok out (st1.setWhnfCore e out k)
            else if HExpr.fvarBoundLe k out then .ok out st1
            else .err st1
      else if !hHasNoLetFVar e then
        let hit? : Option (HExpr .anon) :=
          match st.whnfCoreC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
          | some hit => some hit
          | none =>
            if cheap then st.whnfCoreCheapC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
            else none
        match hit? with
        | some hit => .ok hit st
        | none =>
          match nbeWhnfCoreStep fuel ctx cheap depth e st with
          | .err st1 => .err st1
          | .ok out st1 =>
            if cheap then .ok out (st1.setWhnfCoreCheap e out depth)
            else .ok out (st1.setWhnfCore e out depth)
      else nbeWhnfCoreStep fuel ctx cheap depth e st := rfl

private theorem nbeWhnfCore_cached_body_sound
    (htl : NbETimeline ctxF envAt)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel)
    (skipEq : Bool) (effCheap : Bool) (d : Nat) (e : HExpr .anon) (st : NbEWorkerState)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    (hlim : st.taskLimit = UInt32.ofNat tLim)
    (he : NbEExprOk (envAt st.taskLimit) st.lets e)
    (hwsE : (expandLets st.lets e.toExpr).wscopedB d = true) :
    let k := HExpr.fvarBound e
    let body : NbEExprRes :=
      if hHasNoLetFVar e && Nat.ble k d then
        let hit? : Option (HExpr .anon) :=
          match st.whnfCoreC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
          | some hit => some hit
          | none =>
            if effCheap then st.whnfCoreCheapC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
            else none
        match hit? with
        | some hit => .ok hit st
        | none =>
          match nbeWhnfCoreStep fuel taskCtx effCheap k e st with
          | .err st1 => .err st1
          | .ok out st1 =>
            if hHasNoLetFVar out && HExpr.fvarBoundLe k out then
              if effCheap then .ok out (st1.setWhnfCoreCheap e out k)
              else if skipEq && hexprEqFO e out then .ok out st1
              else .ok out (st1.setWhnfCore e out k)
            else if HExpr.fvarBoundLe k out then .ok out st1
            else .err st1
      else if !hHasNoLetFVar e then
        let hit? : Option (HExpr .anon) :=
          match st.whnfCoreC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
          | some hit => some hit
          | none =>
            if effCheap then st.whnfCoreCheapC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
            else none
        match hit? with
        | some hit => .ok hit st
        | none =>
          match nbeWhnfCoreStep fuel taskCtx effCheap d e st with
          | .err st1 => .err st1
          | .ok out st1 =>
            if effCheap then .ok out (st1.setWhnfCoreCheap e out d)
            else if skipEq && hexprEqFO e out then .ok out st1
            else .ok out (st1.setWhnfCore e out d)
      else nbeWhnfCoreStep fuel taskCtx effCheap d e st
    (∀ out st', body = .ok out st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
    (∀ st', body = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  dsimp only
  let k := HExpr.fvarBound e
  have hkEq : k = fvarBoundDeep e.toExpr := he.1.fvarBound_eq
  have hdLt64 : d < 2 ^ 64 := Nat.lt_of_le_of_lt hdLe (by decide)
  by_cases hc1 : (hHasNoLetFVar e && Nat.ble k d) = true
  · rw [ite_eq_left hc1]
    obtain ⟨hnoE, hkd0⟩ := (Bool.and_eq_true _ _).mp hc1
    have hkd : k ≤ d := Nat.le_of_ble_eq_true hkd0
    have hkLeB : k ≤ nbeLetFVarBase := Nat.le_trans hkd hdLe
    have hkLt64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hkLeB (by decide)
    have hexpE : expandLets st.lets e.toExpr = e.toExpr := expandLets_of_hHasNoLetFVar st.lets he.1 hnoE
    have hwsK : (expandLets st.lets e.toExpr).wscopedB k = true := by
      rw [hexpE]; rw [hexpE] at hwsE; exact wscopedB_of_fvarBoundDeep_le hwsE (hkEq ▸ Nat.le_refl _)
    have hfvK : fvarBoundDeep (expandLets st.lets e.toExpr) ≤ k := by rw [hexpE, hkEq]; exact Nat.le_refl _
    have hhitSpec : ∀ hit,
        (match st.whnfCoreC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
          | some hit => some hit
          | none =>
            if effCheap then st.whnfCoreCheapC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
            else none) = some hit →
        NbEExprOk (envAt st.taskLimit) st.lets hit ∧
        (expandLets st.lets hit.toExpr).wscopedB d = true ∧
        Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets hit.toExpr) := by
      intro hit hget
      have hres : hit.Wf ∧ hit.toExpr.letsBelow st.lets.count.toNat ∧
          Red (envAt st.taskLimit) k (expandLets st.lets e.toExpr) (expandLets st.lets hit.toExpr) ∧
          fvarBoundDeep (expandLets st.lets hit.toExpr) ≤ k ∧
          (expandLets st.lets hit.toExpr).wscopedB k = true ∧
          (expandLets st.lets hit.toExpr).constsResolve (envAt st.taskLimit) = true := by
        cases h1 : st.whnfCoreC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some v =>
          rw [h1] at hget; obtain rfl := Option.some.inj hget
          exact NbEWorkerInv.redCache_hit htl hinv hinv.whnfCoreOk he.1 hkLt64 hfvK h1
        | none =>
          rw [h1] at hget; dsimp only at hget
          by_cases hec : effCheap = true
          · rw [ite_eq_left hec] at hget
            exact NbEWorkerInv.redCache_hit htl hinv hinv.whnfCheapOk he.1 hkLt64 hfvK hget
          · rw [ite_eq_right hec] at hget; exact nomatch hget
      obtain ⟨hW, hBel, hRed, hFv, hWs, hCr⟩ := hres
      exact ⟨⟨hW, hBel, hCr⟩, wscopedB_mono hkd hWs,
        Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) hkd hfvK hFv hRed⟩
    cases hget : (match st.whnfCoreC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => some hit
        | none =>
          if effCheap = true then st.whnfCoreCheapC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
          else none) with
    | some hit =>
      dsimp only
      obtain ⟨hOk, hWs, hRed⟩ := hhitSpec hit hget
      exact ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hinv, .refl _, hOk, hWs, hRed⟩,
             fun _ h => nomatch h⟩
    | none =>
      dsimp only
      have hwc := ih.whnfCoreStep effCheap k e st hkLeB hinv hlim he hwsK
      cases hr : nbeWhnfCoreStep fuel taskCtx effCheap k e st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hwc.2 st1 hr
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
      | ok out st1 =>
        dsimp only; obtain ⟨hi1, hs1, hoOk, hoWs, hredK⟩ := hwc.1 out st1 hr
        have hfvOutK := fvarBoundDeep_le_of_wscopedB hoWs
        have hredD : Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr) :=
          Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) hkd hfvK hfvOutK hredK
        have hoWsD : (expandLets st.lets out.toExpr).wscopedB d = true := wscopedB_mono hkd hoWs
        by_cases hstC : (hHasNoLetFVar out && HExpr.fvarBoundLe k out) = true
        · rw [ite_eq_left hstC]
          obtain ⟨hnoOut, _⟩ := (Bool.and_eq_true _ _).mp hstC
          have hexpOut := expandLets_of_hHasNoLetFVar st.lets hoOk.1 hnoOut
          have hC : (hIsCrossCacheSize e.metaW && hHasNoLetFVar e) = true →
              NbERedCrossRel envAt st1.taskLimit st1.taskCaps e out := fun _ => by
            refine ⟨he.1, hoOk.1, hnoE, hnoOut, ?_, ?_, ?_, ?_⟩
            · rw [hs1.limEq, ← hkEq, ← hexpE, ← hexpOut]; exact hredK
            · rw [← hkEq, ← hexpOut]; exact hfvOutK
            · rw [← hkEq, ← hexpOut]; exact hoWs
            · rw [hs1.limEq, ← hexpOut]; exact hoOk.2.2
          have hT : (hIsCrossCacheSize e.metaW && hHasNoLetFVar e) = false →
              NbERedTaskRel (envAt st1.taskLimit) st1.lets k e out := fun _ => by
            rw [hs1.limEq, hs1.letsEq]
            exact ⟨he.1, hoOk.1, he.2.1, hoOk.2.1, hredK, hfvK, hfvOutK, hoWs, hoOk.2.2⟩
          by_cases hec : effCheap = true
          · rw [ite_eq_left hec]
            obtain ⟨hi', hst'⟩ := NbEWorkerInv.setWhnfCoreCheap hi1 hkLt64 hC hT
            exact ⟨fun o st' h => by
              obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
              exact ⟨hi', hs1.trans (NbERedStep.ofLetsEq hst' (st1.setWhnfCoreCheap_letsEq e out k)), hoOk, hoWsD, hredD⟩,
              fun _ h => nomatch h⟩
          · rw [ite_eq_right hec]
            by_cases hsq : (skipEq && hexprEqFO e out) = true
            · rw [ite_eq_left hsq]
              exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h; exact ⟨hi1, hs1, hoOk, hoWsD, hredD⟩,
                     fun _ h => nomatch h⟩
            · rw [ite_eq_right hsq]
              obtain ⟨hi', hst'⟩ := NbEWorkerInv.setWhnfCore hi1 hkLt64 hC hT
              exact ⟨fun o st' h => by
                obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                exact ⟨hi', hs1.trans (NbERedStep.ofLetsEq hst' (st1.setWhnfCore_letsEq e out k)), hoOk, hoWsD, hredD⟩,
                fun _ h => nomatch h⟩
        · rw [ite_eq_right hstC]
          by_cases hfb : HExpr.fvarBoundLe k out = true
          · rw [ite_eq_left hfb]
            exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hi1, hs1, hoOk, hoWsD, hredD⟩,
                   fun _ h => nomatch h⟩
          · rw [ite_eq_right hfb]
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
  · rw [ite_eq_right hc1]
    by_cases hhasLet : (!hHasNoLetFVar e) = true
    · rw [ite_eq_left hhasLet]
      have hnoF : hHasNoLetFVar e = false := by cases h0 : hHasNoLetFVar e <;> simp [h0] at hhasLet ⊢
      have hfvD : fvarBoundDeep (expandLets st.lets e.toExpr) ≤ d := fvarBoundDeep_le_of_wscopedB hwsE
      have hhitSpec : ∀ hit,
          (match st.whnfCoreC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
            | some hit => some hit
            | none =>
              if effCheap then st.whnfCoreCheapC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
              else none) = some hit →
          NbEExprOk (envAt st.taskLimit) st.lets hit ∧
          (expandLets st.lets hit.toExpr).wscopedB d = true ∧
          Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets hit.toExpr) := by
        intro hit hget
        have hres : hit.Wf ∧ hit.toExpr.letsBelow st.lets.count.toNat ∧
            Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets hit.toExpr) ∧
            fvarBoundDeep (expandLets st.lets hit.toExpr) ≤ d ∧
            (expandLets st.lets hit.toExpr).wscopedB d = true ∧
            (expandLets st.lets hit.toExpr).constsResolve (envAt st.taskLimit) = true := by
          cases h1 : st.whnfCoreC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
          | some v =>
            rw [h1] at hget; obtain rfl := Option.some.inj hget
            exact NbEWorkerInv.redCache_hit htl hinv hinv.whnfCoreOk he.1 hdLt64 hfvD h1
          | none =>
            rw [h1] at hget; dsimp only at hget
            by_cases hec : effCheap = true
            · rw [ite_eq_left hec] at hget
              exact NbEWorkerInv.redCache_hit htl hinv hinv.whnfCheapOk he.1 hdLt64 hfvD hget
            · rw [ite_eq_right hec] at hget; exact nomatch hget
        obtain ⟨hW, hBel, hRed, _, hWs, hCr⟩ := hres
        exact ⟨⟨hW, hBel, hCr⟩, hWs, hRed⟩
      cases hget : (match st.whnfCoreC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
          | some hit => some hit
          | none =>
            if effCheap = true then st.whnfCoreCheapC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
            else none) with
      | some hit =>
        dsimp only
        obtain ⟨hOk, hWs, hRed⟩ := hhitSpec hit hget
        exact ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hinv, .refl _, hOk, hWs, hRed⟩,
               fun _ h => nomatch h⟩
      | none =>
        dsimp only
        have hwc := ih.whnfCoreStep effCheap d e st hdLe hinv hlim he hwsE
        cases hr : nbeWhnfCoreStep fuel taskCtx effCheap d e st with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hwc.2 st1 hr
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
        | ok out st1 =>
          dsimp only; obtain ⟨hi1, hs1, hoOk, hoWs, hredD⟩ := hwc.1 out st1 hr
          have hC : (hIsCrossCacheSize e.metaW && hHasNoLetFVar e) = true →
              NbERedCrossRel envAt st1.taskLimit st1.taskCaps e out := fun hc => by
            rw [hnoF, Bool.and_false] at hc; exact nomatch hc
          have hT : (hIsCrossCacheSize e.metaW && hHasNoLetFVar e) = false →
              NbERedTaskRel (envAt st1.taskLimit) st1.lets d e out := fun _ => by
            rw [hs1.limEq, hs1.letsEq]
            exact ⟨he.1, hoOk.1, he.2.1, hoOk.2.1, hredD, hfvD, fvarBoundDeep_le_of_wscopedB hoWs, hoWs, hoOk.2.2⟩
          by_cases hec : effCheap = true
          · rw [ite_eq_left hec]
            obtain ⟨hi', hst'⟩ := NbEWorkerInv.setWhnfCoreCheap hi1 hdLt64 hC hT
            exact ⟨fun o st' h => by
              obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
              exact ⟨hi', hs1.trans (NbERedStep.ofLetsEq hst' (st1.setWhnfCoreCheap_letsEq e out d)), hoOk, hoWs, hredD⟩,
              fun _ h => nomatch h⟩
          · rw [ite_eq_right hec]
            by_cases hsq : (skipEq && hexprEqFO e out) = true
            · rw [ite_eq_left hsq]
              exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h; exact ⟨hi1, hs1, hoOk, hoWs, hredD⟩,
                     fun _ h => nomatch h⟩
            · rw [ite_eq_right hsq]
              obtain ⟨hi', hst'⟩ := NbEWorkerInv.setWhnfCore hi1 hdLt64 hC hT
              exact ⟨fun o st' h => by
                obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                exact ⟨hi', hs1.trans (NbERedStep.ofLetsEq hst' (st1.setWhnfCore_letsEq e out d)), hoOk, hoWs, hredD⟩,
                fun _ h => nomatch h⟩
    · rw [ite_eq_right hhasLet]
      exact ih.whnfCoreStep effCheap d e st hdLe hinv hlim he hwsE

theorem step_nbeWhnfCore (htl : NbETimeline ctxF envAt)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ cheap d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets e →
      (expandLets st.lets e.toExpr).wscopedB d = true →
      (∀ out st', nbeWhnfCore (fuel + 1) taskCtx cheap d e st = .ok out st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        (expandLets st.lets out.toExpr).wscopedB d = true ∧
        Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
      (∀ st', nbeWhnfCore (fuel + 1) taskCtx cheap d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro cheap d e st hdLe hinv hlim he hwsE
  rw [nbeWhnfCore_succ]; dsimp only
  cases e with
  | sort _ _ _ | fvar _ _ _ _ | forallE _ _ _ _ _ | lam _ _ _ _ _ | const _ _ _ _ | lit _ _ _ =>
    dsimp only
    exact ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hinv, .refl _, he, hwsE, .refl⟩,
           fun _ h => nomatch h⟩
  | letE _ _ _ _ _ _ | bvar _ _ _ =>
    dsimp only
    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
  | app hh mm f0 a0 =>
    dsimp only
    by_cases hns : (!(match hGetAppFn (HExpr.app hh mm f0 a0) with
        | .lam _ _ _ _ _ | .proj _ _ _ _ _ | .letE _ _ _ _ _ _ | .bvar _ _ _ => true
        | .const _ _ n _ =>
          match taskCtx.find? n with
          | some (.recInfo _ mI _ _ _) => Nat.ble (mI + 1) (Ix.Kernel.hNumArgs (HExpr.app hh mm f0 a0))
          | _ => false
        | _ => false)) = true
    · rw [ite_eq_left hns]
      exact ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hinv, .refl _, he, hwsE, .refl⟩,
             fun _ h => nomatch h⟩
    · rw [ite_eq_right hns]
      have hcb := nbeWhnfCore_cached_body_sound htl ih true (cheap && hHeadIsProj (HExpr.app hh mm f0 a0))
        d (HExpr.app hh mm f0 a0) st hdLe hinv hlim he hwsE
      simpa only [Bool.true_and] using hcb
  | proj hh mm sn i pe =>
    dsimp only
    have hcb := nbeWhnfCore_cached_body_sound htl ih false cheap d (HExpr.proj hh mm sn i pe) st hdLe hinv hlim he hwsE
    simpa only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] using hcb

end MutualSteps2b

end Ix.ConIx.Verify

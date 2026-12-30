module

public import IxCK.ConIx.Verify.NbERedSound2b
import all IxCK.Kernel.Verify.NativeTypes
import all IxCK.Kernel.Verify.Level

@[expose] public section

/-!
# Master Soundness of the Direct NbE + Proof-Blanking Reduction Engine (`IxCK.ConIx.Verify.NbERedSound`)

Layer 3d (final layer of Layer 3) of the formal ZFC model soundness proof for the
zero-translation `Ix 0.7` NbE + Proof-Blanking engine (`NbERed.lean`):
1. Final 7 mutual step lemmas (23–29):
   - `step_nbeWhnfLoop`
   - `step_nbeWhnf`
   - `step_nbeInferIOAppSpine`
   - `step_nbeInferIOForallTele`
   - `step_nbeInferIOLamTele`
   - `step_nbeInferIOStep`
   - `step_nbeInferIO`
2. Master fuel induction `nbeRedCore_sound` combining all 29 step lemmas from
   `NbERedSound1` (1–14), `NbERedSound2a` (15–18), `NbERedSound2b` (19–22), and `NbERedSound` (23–29).
3. Public entrypoints for `NbESound.lean`:
   `nbeWhnf_sound`, `nbeWhnfCore_sound`, `nbeDefEq_sound`, `nbeInferIO_sound`,
   `nbeTypeSortPW_sound`, `nbeEnsureSort_sound`, `nbeDefEqConstSpineMasked_sound`.
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.Kernel (Mode Key Role Level LevelParam Literal BinderMeta PropWhen ReducibilityHint
  Expr ConstantVal ConstantInfo IndCaps RecRule RecRuleFire ProjEntry ProjTable
  Env EnvExt StoreClosed EnvWF
  HExpr HConstantVal HConstInfo HRecRule HRecRuleFire HProjEntry HProjTable FinalHEnv
  HIotaRecHead HIotaMajorRule HAppSpine HAppSpineRev HAppSpineArr HConstHead
  FinalHEnvAgree HEnvAgree RecCtorsResolved NatOpGuardInv
  hexprEqFO levelEqFO levelListEqFO keyEqArr keyEqFO pwEqFO
  fvarBoundDeep natName stringName
  hIsSmallMeta hAllBVarClosed hEqInstListClosed hExprIsLit
  hCollectAppSpineAcc hCollectAppSpineRev hExprAsConst? hExprAsForall? hExprAsLam?
  hExprAsSort? hIsNatRedCandidate hLamPw hTypeSortPW
  hexprEqFO_toExpr keyEqArr_sound pwEqFO_eq
  hAllBVarClosed_iff hEqInstListClosed_sound
  hCollectAppSpineAcc_spec hCollectAppSpineRev_spec
  hLamPw_eq hTypeSortPW_sound
  constsResolve_getAppFn constsResolve_getAppArgs constsResolve_mkAppN
  constsResolve_instantiateList constsResolve_abstract1 constsResolve_abstractRange
  abstractRange_zero abstractRange_succ abstractRange_eq_self
  abstractRange_instantiateList_fvarChain
  lamPw_instantiateList_fvarChain
  fvarRange_le_fvarBoundDeep fvarsBelow_of_fvarRange_le)
open Ix.Kernel.Rules (Grade Red DefEq DefEqList Infer Certs FireSem)
open Ix.ConIx

local instance (priority := high) instBEqU8NbER3 : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32NbER3 : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64NbER3 : BEq UInt64 := ⟨beqU64⟩

section MutualSteps3

variable {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
  {lps : List LevelParam} {tLim fuel : Nat}

/-! ## Section 1: Small Helpers for `whnfLoop` / `whnf` / `inferIO*` -/

private theorem hExprAsLam?_eq_some_3 {e : HExpr .anon} {p : Ix.Kernel.HBinderParts .anon}
    (h : hExprAsLam? e = some p) :
    ∃ hh mm, e = .lam hh mm p.ty p.body p.bmeta := by
  cases e with
  | lam hh mm ty body mb =>
    dsimp only [hExprAsLam?] at h; obtain rfl := Option.some.inj h; exact ⟨hh, mm, rfl⟩
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact nomatch h

private theorem hExprAsForall?_eq_some_3 {e : HExpr .anon} {p : Ix.Kernel.HBinderParts .anon}
    (h : hExprAsForall? e = some p) :
    ∃ hh mm, e = .forallE hh mm p.ty p.body p.bmeta := by
  cases e with
  | forallE hh mm ty body mb =>
    dsimp only [hExprAsForall?] at h; obtain rfl := Option.some.inj h; exact ⟨hh, mm, rfl⟩
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
  | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact nomatch h

private theorem hExprAsSort?_eq_some_3 {e : HExpr .anon} {u : Level}
    (h : hExprAsSort? e = some u) : e.toExpr = .sort u := by
  cases e with
  | sort _ _ v =>
    dsimp only [hExprAsSort?] at h; obtain rfl := Option.some.inj h; rfl
  | bvar _ _ _ | fvar _ _ _ _ | const _ _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact nomatch h

private theorem hExprAsConst?_eq_some_3 {e : HExpr .anon} {hd : HConstHead .anon}
    (h : hExprAsConst? e = some hd) : e.toExpr = .const hd.name hd.levels := by
  cases e with
  | const _ _ n us =>
    dsimp only [hExprAsConst?] at h; obtain rfl := Option.some.inj h; rfl
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact nomatch h

private theorem nbeLetGetVal?_some_inv {lts : NbELetStore} (hw : lts.Wf) {idx : Nat} {v : HExpr .anon}
    (h : lts.getVal? idx = some v) :
    nbeLetFVarBase ≤ idx ∧ idx - nbeLetFVarBase < lts.count.toNat ∧
    v = lts.vals.getD (idx - nbeLetFVarBase) HExpr.dummy ∧
    v.Wf ∧ v.toExpr.letsBelow (idx - nbeLetFVarBase) := by
  unfold NbELetStore.getVal? at h
  by_cases hlt : Nat.blt idx nbeLetFVarBase = true
  · rw [ite_eq_left hlt] at h; exact nomatch h
  · rw [ite_eq_right hlt] at h; dsimp only at h
    have hge : nbeLetFVarBase ≤ idx := by
      by_cases h0 : idx < nbeLetFVarBase
      · exact absurd (Nat.ble_eq_true_of_le h0) hlt
      · omega
    by_cases hc : (Nat.blt (idx - nbeLetFVarBase) lts.count.toNat &&
        Nat.blt (idx - nbeLetFVarBase) lts.vals.size) = true
    · rw [ite_eq_left hc] at h
      have hk : idx - nbeLetFVarBase < lts.count.toNat :=
        nat_lt_of_blt_eq_true_nbe ((Bool.and_eq_true _ _).mp hc).1
      have heq : v = lts.vals.getD (idx - nbeLetFVarBase) HExpr.dummy := (Option.some.inj h).symm
      exact ⟨hge, hk, heq, heq ▸ (hw.entryWf _ hk).1, heq ▸ (hw.entryWf _ hk).2.2.2.1⟩
    · rw [ite_eq_right hc] at h; exact nomatch h

private theorem nbeLamPwFuel_eq {lts : NbELetStore} (hw : lts.Wf) :
    ∀ (k : Nat) (e : HExpr .anon), k ≤ lts.count.toNat → e.toExpr.letsBelow k →
      nbeLamPwFuel k lts e = (expandLetsFuel k lts e.toExpr).lamPw
  | 0, e, _, _ => by
    unfold nbeLamPwFuel expandLetsFuel; exact hLamPw_eq e
  | k + 1, e, hkLe, hbel => by
    unfold nbeLamPwFuel expandLetsFuel expandLetsStep
    cases e with
    | lam _ _ _ _ mb => rfl
    | fvar _ _ idx ty =>
      dsimp only [HExpr.toExpr]
      cases hgv : lts.getVal? idx with
      | none => rfl
      | some v =>
        dsimp only
        obtain ⟨hge, _, _, _, hvBel0⟩ := nbeLetGetVal?_some_inv hw hgv
        have hltK : idx - nbeLetFVarBase < k + 1 := hbel.1 hge
        have hvBel : v.toExpr.letsBelow k := hvBel0.mono (by omega)
        exact nbeLamPwFuel_eq hw k v (by omega) hvBel
    | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
    | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => rfl

theorem nbeLamPw_eq {lts : NbELetStore} (hw : lts.Wf) {e : HExpr .anon}
    (hbel : e.toExpr.letsBelow lts.count.toNat) :
    nbeLamPw lts e = (expandLets lts e.toExpr).lamPw := by
  unfold nbeLamPw expandLets
  cases e with
  | lam _ _ _ _ mb => unfold expandLetsFuel expandLetsStep; rfl
  | fvar _ _ idx ty =>
    unfold expandLetsFuel expandLetsStep; dsimp only [HExpr.toExpr]
    cases hgv : lts.getVal? idx with
    | none => rfl
    | some v =>
      dsimp only
      obtain ⟨_, hltC, _, _, hvBel0⟩ := nbeLetGetVal?_some_inv hw hgv
      have hvBel : v.toExpr.letsBelow lts.count.toNat := hvBel0.mono (Nat.le_of_lt hltC)
      exact nbeLamPwFuel_eq hw lts.count.toNat v (Nat.le_refl _) hvBel
  | bvar _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    unfold expandLetsFuel expandLetsStep; rfl

private theorem expandLets_instList_closed_3 {env : Env .anon} {lps : List LevelParam}
    {lts : NbELetStore} (hli : NbELetInv env lps lts) {vs : List (HExpr .anon)}
    (hvs : ∀ v ∈ vs, v.toExpr.letsBelow lts.count.toNat ∧ v.toExpr.bvarBound = 0)
    (e : Expr .anon) (k : Nat) :
    expandLets lts (e.instantiateList (vs.map HExpr.toExpr) k) =
      (expandLets lts e).instantiateList (vs.map (fun v => expandLets lts v.toExpr)) k := by
  rw [expandLets_instantiateList hli (fun y hy => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    exact ⟨expandLets_bvarBound_zero hli (hvs v hv).1 (hvs v hv).2, (hvs v hv).2⟩), List.map_map]; rfl

private theorem fvarBoundDeep_le_of_fvarBoundLe {e : HExpr .anon} {k : Nat}
    (he : e.Wf) (h : HExpr.fvarBoundLe k e = true) : fvarBoundDeep e.toExpr ≤ k := by
  rw [← he.fvarBound_eq]
  unfold HExpr.fvarBoundLe at h; dsimp only at h
  by_cases h0 : Nat.beq e.fvarBound 0 = true
  · have := Nat.eq_of_beq_eq_true h0; omega
  · rw [ite_eq_right h0] at h; exact Nat.le_of_ble_eq_true h

private theorem fvarBoundDeep_zero_of_hasFvar_false {e : HExpr .anon}
    (he : e.Wf) (h : (!HExpr.hasFvar e) = true) : fvarBoundDeep e.toExpr = 0 := by
  have hhf : HExpr.hasFvar e = false := by cases h0 : HExpr.hasFvar e <;> simp [h0] at h ⊢
  rw [he.hasFvar_eq] at hhf
  exact fvarBoundDeep_of_hasFvar_false _ hhf

private theorem abstractRange_eq_self_of_fvarBoundDeep_le_3 {md : Mode} {d k : Nat}
    (e : Expr md) (c : Nat) (h : fvarBoundDeep e ≤ d) :
    e.abstractRange d k c = e :=
  abstractRange_eq_self (fvarsBelow_of_fvarRange_le (Nat.le_trans (fvarRange_le_fvarBoundDeep e) h))

private theorem bvarBound_zero_of_isFvarChain {lts : NbELetStore} {baseDepth : Nat} :
    ∀ {fvsRev : List (HExpr .anon)},
      Ix.Kernel.IsFvarChain baseDepth (fvsRev.map (fun s => expandLets lts s.toExpr)) →
      (∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.letsBelow lts.count.toNat) →
      ∀ s ∈ fvsRev, s.toExpr.bvarBound = 0 := by
  intro fvsRev hchain hwf
  have hall := hchain.allBVarClosed
  induction fvsRev with
  | nil => intro _ hm; exact nomatch hm
  | cons x xs ihx =>
    simp only [List.map_cons, Ix.Kernel.allBVarClosedFO, Bool.and_eq_true] at hall
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hm
    · have hfv : ∃ ty, expandLets lts s.toExpr = .fvar (baseDepth + (xs.map (fun y => expandLets lts y.toExpr)).length) ty :=
        hchain.1
      cases s with
      | fvar _ _ _ _ => rfl
      | bvar _ _ _ => rw [HExpr.toExpr, expandLets_bvar] at hfv; obtain ⟨_, h0⟩ := hfv; exact nomatch h0
      | sort _ _ _ => rw [HExpr.toExpr, expandLets_sort] at hfv; obtain ⟨_, h0⟩ := hfv; exact nomatch h0
      | const _ _ _ _ => rw [HExpr.toExpr, expandLets_const] at hfv; obtain ⟨_, h0⟩ := hfv; exact nomatch h0
      | app _ _ _ _ => rw [HExpr.toExpr, expandLets_app] at hfv; obtain ⟨_, h0⟩ := hfv; exact nomatch h0
      | lam _ _ _ _ _ => rw [HExpr.toExpr, expandLets_lam] at hfv; obtain ⟨_, h0⟩ := hfv; exact nomatch h0
      | forallE _ _ _ _ _ => rw [HExpr.toExpr, expandLets_forallE] at hfv; obtain ⟨_, h0⟩ := hfv; exact nomatch h0
      | letE _ _ _ _ _ _ => rw [HExpr.toExpr, expandLets_letE] at hfv; obtain ⟨_, h0⟩ := hfv; exact nomatch h0
      | lit _ _ _ => rw [HExpr.toExpr, expandLets_lit] at hfv; obtain ⟨_, h0⟩ := hfv; exact nomatch h0
      | proj _ _ _ _ _ => rw [HExpr.toExpr, expandLets_proj] at hfv; obtain ⟨_, h0⟩ := hfv; exact nomatch h0
    · exact ihx hchain.2 (fun y hy => hwf y (List.mem_cons_of_mem _ hy)) hall.2 s hm

private theorem instantiateList_of_bvarBound_zero_3 {md : Mode} {e : Expr md}
    (vs : List (Expr md)) (k : Nat) (h : e.bvarBound = 0) :
    e.instantiateList vs k = e :=
  Expr.instantiateList_of_bvarBound_le e vs k (by omega)

/-! ### 23. `nbeWhnfLoop` -/

private theorem nbeWhnfLoop_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (pend : List (HExpr .anon)) (e : HExpr .anon) (st : NbEWorkerState) :
    nbeWhnfLoop (fuel + 1) ctx depth pend e st =
    match e with
    | .sort _ _ _ | .forallE _ _ _ _ _ | .lam _ _ _ _ _ | .lit _ _ _ =>
      nbeFlushWhnfPend depth pend e st
    | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err st
    | .fvar _ _ idx _ =>
      match st.lets.getVal? idx with
      | some v => nbeWhnfLoop fuel ctx depth pend v st
      | none => nbeFlushWhnfPend depth pend e st
    | .const _ _ _ _ =>
      match st.whnfC.get? e 0 st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
      | some hit => nbeFlushWhnfPend depth pend hit st
      | none =>
        match nbeUnfoldConstHead ctx e st with
        | .err st1 => .err st1
        | .ok (some e₂) st1 => nbeWhnfLoop fuel ctx 0 (e :: pend) e₂ st1
        | .ok none st1 => nbeFlushWhnfPend depth pend e st1
    | .app _ _ _ _ | .proj _ _ _ _ _ =>
      let k := HExpr.fvarBound e
      let canCache := hHasNoLetFVar e && Nat.ble k depth
      let effDepth := if canCache then k else depth
      let hit? : Option (HExpr .anon) :=
        if canCache || !hHasNoLetFVar e then
          st.whnfC.get? e effDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
        else none
      match hit? with
      | some hit => nbeFlushWhnfPend depth pend hit st
      | none =>
        match nbeWhnfCore fuel ctx false effDepth e st with
        | .err st1 => .err st1
        | .ok e₁ st1 =>
          let natStep : NbEOptRes :=
            if hIsNatRedCandidate e₁ then nbeReduceNat fuel ctx effDepth e₁ st1
            else .ok none st1
          match natStep with
          | .err st2 => .err st2
          | .ok (some e₂) st2 =>
            let pend' := if canCache then e :: pend else pend
            if hExprIsLit e₂ then nbeFlushWhnfPend effDepth pend' e₂ st2
            else nbeWhnfLoop fuel ctx effDepth pend' e₂ st2
          | .ok none st2 =>
            match nbeLetHead? st2.lets e₁ with
            | some lh =>
              let ⟨e₂, st2a⟩ := nbeApplyHeadVal lh.val e₁ st2
              nbeWhnfLoop fuel ctx effDepth pend e₂ st2a
            | none =>
              match nbeUnfoldDefinition ctx e₁ st2 with
              | .err st2a => .err st2a
              | .ok (some e₂) st2a =>
                let pend' := if canCache then e :: pend else pend
                nbeWhnfLoop fuel ctx effDepth pend' e₂ st2a
              | .ok none st2a =>
                let pend' := if canCache && !hexprEqFO e e₁ then e :: pend else pend
                nbeFlushWhnfPend effDepth pend' e₁ st2a := rfl

private theorem nbeWhnfLoop_appOrProj_sound
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel)
    (d : Nat) (pend : List (HExpr .anon)) (e : HExpr .anon) (st : NbEWorkerState)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    (hlim : st.taskLimit = UInt32.ofNat tLim)
    (he : NbEExprOk (envAt st.taskLimit) st.lets e)
    (hwsE : (expandLets st.lets e.toExpr).wscopedB d = true)
    (hpend : ∀ p ∈ pend, p.Wf ∧ hHasNoLetFVar p = true ∧ d ≤ fvarBoundDeep p.toExpr ∧
      Red (envAt st.taskLimit) (fvarBoundDeep p.toExpr) p.toExpr (expandLets st.lets e.toExpr)) :
    let k := HExpr.fvarBound e
    let canCache := hHasNoLetFVar e && Nat.ble k d
    let effDepth := if canCache then k else d
    let hit? : Option (HExpr .anon) :=
      if canCache || !hHasNoLetFVar e then
        st.whnfC.get? e effDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
      else none
    let body : NbEExprRes :=
      match hit? with
      | some hit => nbeFlushWhnfPend d pend hit st
      | none =>
        match nbeWhnfCore fuel taskCtx false effDepth e st with
        | .err st1 => .err st1
        | .ok e₁ st1 =>
          let natStep : NbEOptRes :=
            if hIsNatRedCandidate e₁ then nbeReduceNat fuel taskCtx effDepth e₁ st1
            else .ok none st1
          match natStep with
          | .err st2 => .err st2
          | .ok (some e₂) st2 =>
            let pend' := if canCache then e :: pend else pend
            if hExprIsLit e₂ then nbeFlushWhnfPend effDepth pend' e₂ st2
            else nbeWhnfLoop fuel taskCtx effDepth pend' e₂ st2
          | .ok none st2 =>
            match nbeLetHead? st2.lets e₁ with
            | some lh =>
              let ⟨e₂, st2a⟩ := nbeApplyHeadVal lh.val e₁ st2
              nbeWhnfLoop fuel taskCtx effDepth pend e₂ st2a
            | none =>
              match nbeUnfoldDefinition taskCtx e₁ st2 with
              | .err st2a => .err st2a
              | .ok (some e₂) st2a =>
                let pend' := if canCache then e :: pend else pend
                nbeWhnfLoop fuel taskCtx effDepth pend' e₂ st2a
              | .ok none st2a =>
                let pend' := if canCache && !hexprEqFO e e₁ then e :: pend else pend
                nbeFlushWhnfPend effDepth pend' e₁ st2a
    (∀ out st', body = .ok out st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
    (∀ st', body = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  dsimp only
  let k := HExpr.fvarBound e
  let canCache := hHasNoLetFVar e && Nat.ble k d
  let effDepth := if canCache then k else d
  have hkEq : k = fvarBoundDeep e.toExpr := he.1.fvarBound_eq
  have heffLeD : effDepth ≤ d := by
    dsimp only [effDepth, canCache]
    by_cases hc : (hHasNoLetFVar e && Nat.ble k d) = true
    · rw [ite_eq_left hc]; exact Nat.le_of_ble_eq_true ((Bool.and_eq_true _ _).mp hc).2
    · rw [ite_eq_right hc]; exact Nat.le_refl d
  have heffLeB : effDepth ≤ nbeLetFVarBase := Nat.le_trans heffLeD hdLe
  have heffLt64 : effDepth < 2 ^ 64 := Nat.lt_of_le_of_lt heffLeB (by decide)
  have hwsEff : (expandLets st.lets e.toExpr).wscopedB effDepth = true := by
    dsimp only [effDepth, canCache]
    by_cases hc : (hHasNoLetFVar e && Nat.ble k d) = true
    · rw [ite_eq_left hc]
      have hnoE := ((Bool.and_eq_true _ _).mp hc).1
      have hexp := expandLets_of_hHasNoLetFVar st.lets he.1 hnoE
      rw [hexp]; rw [hexp] at hwsE; exact wscopedB_of_fvarBoundDeep_le hwsE (hkEq ▸ Nat.le_refl _)
    · rw [ite_eq_right hc]; exact hwsE
  have hfvEff : fvarBoundDeep (expandLets st.lets e.toExpr) ≤ effDepth :=
    fvarBoundDeep_le_of_wscopedB hwsEff
  have hpendLift : ∀ (e2 : HExpr .anon),
      (expandLets st.lets e2.toExpr).wscopedB effDepth = true →
      Red (envAt st.taskLimit) effDepth (expandLets st.lets e.toExpr) (expandLets st.lets e2.toExpr) →
      ∀ p ∈ pend, p.Wf ∧ hHasNoLetFVar p = true ∧ effDepth ≤ fvarBoundDeep p.toExpr ∧
        Red (envAt st.taskLimit) (fvarBoundDeep p.toExpr) p.toExpr (expandLets st.lets e2.toExpr) := by
    intro e2 hws2 hred2 p hp
    obtain ⟨hpW, hpNo, hdp, hredP⟩ := hpend p hp
    have hep : effDepth ≤ fvarBoundDeep p.toExpr := Nat.le_trans heffLeD hdp
    exact ⟨hpW, hpNo, hep, hredP.trans
      (Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) hep hfvEff
        (fvarBoundDeep_le_of_wscopedB hws2) hred2)⟩
  have hpendCons : ∀ (cond : Bool) (e2 : HExpr .anon),
      (cond = true → canCache = true) →
      (expandLets st.lets e2.toExpr).wscopedB effDepth = true →
      Red (envAt st.taskLimit) effDepth (expandLets st.lets e.toExpr) (expandLets st.lets e2.toExpr) →
      ∀ p ∈ (if cond then e :: pend else pend),
        p.Wf ∧ hHasNoLetFVar p = true ∧ effDepth ≤ fvarBoundDeep p.toExpr ∧
        Red (envAt st.taskLimit) (fvarBoundDeep p.toExpr) p.toExpr (expandLets st.lets e2.toExpr) := by
    intro cond e2 hcond hws2 hred2 p hp
    by_cases hc : cond = true
    · rw [ite_eq_left hc] at hp
      rcases List.mem_cons.mp hp with rfl | hm
      · have hcc := hcond hc
        have hnoE := ((Bool.and_eq_true _ _).mp hcc).1
        have heffK : effDepth = fvarBoundDeep p.toExpr := by simp only [effDepth, ite_eq_left hcc, hkEq]
        refine ⟨he.1, hnoE, by rw [heffK]; exact Nat.le_refl _, ?_⟩
        rw [← heffK, ← expandLets_of_hHasNoLetFVar st.lets he.1 hnoE]; exact hred2
      · exact hpendLift e2 hws2 hred2 p hm
    · rw [ite_eq_right hc] at hp; exact hpendLift e2 hws2 hred2 p hp
  cases hhit : (if (canCache || !hHasNoLetFVar e) = true then
      st.whnfC.get? e effDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
    else none) with
  | some hit =>
    dsimp only
    have hget : st.whnfC.get? e effDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps = some hit := by
      by_cases h0 : (canCache || !hHasNoLetFVar e) = true
      · rw [ite_eq_left h0] at hhit; exact hhit
      · rw [ite_eq_right h0] at hhit; exact nomatch hhit
    obtain ⟨hW, hBel, hRed, hFv, hWs, hCr⟩ :=
      NbEWorkerInv.redCache_hit htl hinv hinv.whnfOk he.1 heffLt64 hfvEff hget
    have hredD : Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets hit.toExpr) :=
      Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) heffLeD hfvEff hFv hRed
    have hfl := nbeFlushWhnfPend_spec htl hinv hdLe ⟨hW, hBel, hCr⟩ (wscopedB_mono heffLeD hWs)
      (fun p hp => by
        obtain ⟨hpW, hpNo, hdp, hredP⟩ := hpend p hp
        exact ⟨hpW, hpNo, hdp, hredP.trans
          (Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) (Nat.le_trans heffLeD hdp) hfvEff hFv hRed)⟩)
    exact ⟨fun out st' h => by
      obtain ⟨rfl, hi', hs'⟩ := hfl.1 out st' h
      exact ⟨hi', hs', ⟨hW, hBel, hCr⟩, wscopedB_mono heffLeD hWs, hredD⟩,
      fun st' h => absurd h (hfl.2 st')⟩
  | none =>
    dsimp only
    have hwc := ih.whnfCore false effDepth e st heffLeB hinv hlim he hwsEff
    cases hr1 : nbeWhnfCore fuel taskCtx false effDepth e st with
    | err st1 =>
      dsimp only; obtain ⟨hi1, hs1⟩ := hwc.2 st1 hr1
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
    | ok e₁ st1 =>
      dsimp only; obtain ⟨hi1, hs1, he1Ok, he1Ws, hred1⟩ := hwc.1 e₁ st1 hr1
      have hnatSpec :
          let natStep : NbEOptRes :=
            if hIsNatRedCandidate e₁ then nbeReduceNat fuel taskCtx effDepth e₁ st1
            else NbEOptRes.ok none st1
          (∀ opt st2, natStep = .ok opt st2 →
            NbEWorkerInv ctxF envAt lps st2 ∧ NbERedStep st1 st2 ∧
            ∀ e₂, opt = some e₂ →
              NbEExprOk (envAt st.taskLimit) st.lets e₂ ∧
              (expandLets st.lets e₂.toExpr).wscopedB effDepth = true ∧
              Red (envAt st.taskLimit) effDepth (expandLets st.lets e₁.toExpr) (expandLets st.lets e₂.toExpr)) ∧
          (∀ st2, natStep = .err st2 → NbEWorkerInv ctxF envAt lps st2 ∧ NbERedStep st1 st2) := by
        dsimp only
        by_cases hnr : hIsNatRedCandidate e₁ = true
        · rw [ite_eq_left hnr]
          have hrn := ih.reduceNat effDepth e₁ st1 heffLeB hi1 (hs1.limEq.trans hlim)
            (hs1.limEq ▸ hs1.letsEq ▸ he1Ok) (hs1.letsEq ▸ he1Ws)
          exact ⟨fun opt st2 hr => by
            obtain ⟨hi2, hs2, hopt⟩ := hrn.1 opt st2 hr
            exact ⟨hi2, hs2, fun e₂ ho => by
              obtain ⟨h1, h2, h3⟩ := hopt e₂ ho
              exact ⟨hs1.limEq ▸ hs1.letsEq ▸ h1, hs1.letsEq ▸ h2, hs1.limEq ▸ hs1.letsEq ▸ h3⟩⟩, hrn.2⟩
        · rw [ite_eq_right hnr]
          exact ⟨fun opt st2 hr => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj hr.symm; exact ⟨hi1, .refl _, fun _ ho => nomatch ho⟩,
                 fun _ hr => nomatch hr⟩
      cases hrN : (if hIsNatRedCandidate e₁ = true then nbeReduceNat fuel taskCtx effDepth e₁ st1
          else NbEOptRes.ok none st1) with
      | err st2 =>
        dsimp only; obtain ⟨hi2, hs2⟩ := hnatSpec.2 st2 hrN
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
      | ok opt st2 =>
        obtain ⟨hi2, hs2, hoptN⟩ := hnatSpec.1 opt st2 hrN
        have hs02 := hs1.trans hs2
        cases opt with
        | some e₂ =>
          dsimp only
          obtain ⟨he2Ok, he2Ws, hred2⟩ := hoptN e₂ rfl
          have hred02 := hred1.trans hred2
          have hpend2 := hpendCons canCache e₂ (fun h => h) he2Ws hred02
          by_cases hlit : hExprIsLit e₂ = true
          · rw [ite_eq_left hlit]
            have hfl := nbeFlushWhnfPend_spec htl hi2 heffLeB (hs02.limEq ▸ hs02.letsEq ▸ he2Ok)
              (hs02.letsEq ▸ he2Ws) (fun p hp => hs02.limEq ▸ hs02.letsEq ▸ hpend2 p hp)
            exact ⟨fun out st' h => by
              obtain ⟨rfl, hi', hs'⟩ := hfl.1 out st' h
              exact ⟨hi', hs02.trans hs', he2Ok, wscopedB_mono heffLeD he2Ws,
                Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) heffLeD hfvEff
                  (fvarBoundDeep_le_of_wscopedB he2Ws) hred02⟩,
              fun st' h => absurd h (hfl.2 st')⟩
          · rw [ite_eq_right hlit]
            have hwl := ih.whnfLoop effDepth (if canCache then e :: pend else pend) e₂ st2 heffLeB hi2
              (hs02.limEq.trans hlim) (hs02.limEq ▸ hs02.letsEq ▸ he2Ok) (hs02.letsEq ▸ he2Ws)
              (fun p hp => hs02.limEq ▸ hs02.letsEq ▸ hpend2 p hp)
            exact ⟨fun out st' h => by
              obtain ⟨hi', hs', hoOk0, hoWs0, hred30⟩ := hwl.1 out st' h
              have hoOk := hs02.limEq ▸ hs02.letsEq ▸ hoOk0
              have hoWs := hs02.letsEq ▸ hoWs0
              have hred03 := hred02.trans (hs02.limEq ▸ hs02.letsEq ▸ hred30)
              exact ⟨hi', hs02.trans hs', hoOk, wscopedB_mono heffLeD hoWs,
                Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) heffLeD hfvEff
                  (fvarBoundDeep_le_of_wscopedB hoWs) hred03⟩,
              fun st' h => by obtain ⟨hi', hs'⟩ := hwl.2 st' h; exact ⟨hi', hs02.trans hs'⟩⟩
        | none =>
          dsimp only
          cases hlh : nbeLetHead? st2.lets e₁ with
          | some lh =>
            dsimp only
            have hap := nbeApplyLetHead_spec hi2 (hs02.limEq ▸ hs02.letsEq ▸ he1Ok)
              (hs02.letsEq ▸ he1Ws) hlh
            cases hrA : nbeApplyHeadVal lh.val e₁ st2 with
            | mk e₂ st2a =>
              rw [hrA] at hap; dsimp only at hap ⊢
              obtain ⟨he2Ok0, he2Ws0, hred20, hi2a, hs2a⟩ := hap
              have hs02a := hs02.trans hs2a
              have he2Ok := hs02.limEq ▸ hs02.letsEq ▸ he2Ok0
              have he2Ws := hs02.letsEq ▸ he2Ws0
              have hred02 := hred1.trans (hs02.limEq ▸ hs02.letsEq ▸ hred20)
              have hpend2 := hpendLift e₂ he2Ws hred02
              have hwl := ih.whnfLoop effDepth pend e₂ st2a heffLeB hi2a (hs02a.limEq.trans hlim)
                (hs02a.limEq ▸ hs02a.letsEq ▸ he2Ok) (hs02a.letsEq ▸ he2Ws)
                (fun p hp => hs02a.limEq ▸ hs02a.letsEq ▸ hpend2 p hp)
              exact ⟨fun out st' h => by
                obtain ⟨hi', hs', hoOk0, hoWs0, hred30⟩ := hwl.1 out st' h
                have hoOk := hs02a.limEq ▸ hs02a.letsEq ▸ hoOk0
                have hoWs := hs02a.letsEq ▸ hoWs0
                have hred03 := hred02.trans (hs02a.limEq ▸ hs02a.letsEq ▸ hred30)
                exact ⟨hi', hs02a.trans hs', hoOk, wscopedB_mono heffLeD hoWs,
                  Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) heffLeD hfvEff
                    (fvarBoundDeep_le_of_wscopedB hoWs) hred03⟩,
                fun st' h => by obtain ⟨hi', hs'⟩ := hwl.2 st' h; exact ⟨hi', hs02a.trans hs'⟩⟩
          | none =>
            dsimp only
            have hunf := nbeUnfoldDefinition_spec htl (htc st2 (hs02.limEq.trans hlim)) hi2
              (hs02.limEq ▸ hs02.letsEq ▸ he1Ok) (hs02.letsEq ▸ he1Ws)
            cases hrU : nbeUnfoldDefinition taskCtx e₁ st2 with
            | err st2a => exact absurd hrU (hunf.2 st2a)
            | ok optU st2a =>
              obtain ⟨hi2a, hs2a, hoptU⟩ := hunf.1 optU st2a hrU
              have hs02a := hs02.trans hs2a
              cases optU with
              | some e₂ =>
                dsimp only
                obtain ⟨he2Ok0, he2Ws0, hred20⟩ := hoptU e₂ rfl
                have he2Ok := hs02.limEq ▸ hs02.letsEq ▸ he2Ok0
                have he2Ws := hs02.letsEq ▸ he2Ws0
                have hred02 := hred1.trans (hs02.limEq ▸ hs02.letsEq ▸ hred20)
                have hpend2 := hpendCons canCache e₂ (fun h => h) he2Ws hred02
                have hwl := ih.whnfLoop effDepth (if canCache then e :: pend else pend) e₂ st2a
                  heffLeB hi2a (hs02a.limEq.trans hlim) (hs02a.limEq ▸ hs02a.letsEq ▸ he2Ok)
                  (hs02a.letsEq ▸ he2Ws) (fun p hp => hs02a.limEq ▸ hs02a.letsEq ▸ hpend2 p hp)
                exact ⟨fun out st' h => by
                  obtain ⟨hi', hs', hoOk0, hoWs0, hred30⟩ := hwl.1 out st' h
                  have hoOk := hs02a.limEq ▸ hs02a.letsEq ▸ hoOk0
                  have hoWs := hs02a.letsEq ▸ hoWs0
                  have hred03 := hred02.trans (hs02a.limEq ▸ hs02a.letsEq ▸ hred30)
                  exact ⟨hi', hs02a.trans hs', hoOk, wscopedB_mono heffLeD hoWs,
                    Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) heffLeD hfvEff
                      (fvarBoundDeep_le_of_wscopedB hoWs) hred03⟩,
                  fun st' h => by obtain ⟨hi', hs'⟩ := hwl.2 st' h; exact ⟨hi', hs02a.trans hs'⟩⟩
              | none =>
                dsimp only
                have hpend1 := hpendCons (canCache && !hexprEqFO e e₁) e₁
                  (fun h => ((Bool.and_eq_true _ _).mp h).1) he1Ws hred1
                have hfl := nbeFlushWhnfPend_spec htl hi2a heffLeB (hs02a.limEq ▸ hs02a.letsEq ▸ he1Ok)
                  (hs02a.letsEq ▸ he1Ws) (fun p hp => hs02a.limEq ▸ hs02a.letsEq ▸ hpend1 p hp)
                exact ⟨fun out st' h => by
                  obtain ⟨rfl, hi', hs'⟩ := hfl.1 out st' h
                  exact ⟨hi', hs02a.trans hs', he1Ok, wscopedB_mono heffLeD he1Ws,
                    Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) heffLeD hfvEff
                      (fvarBoundDeep_le_of_wscopedB he1Ws) hred1⟩,
                  fun st' h => absurd h (hfl.2 st')⟩

theorem step_nbeWhnfLoop (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d pend e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets e →
      (expandLets st.lets e.toExpr).wscopedB d = true →
      (∀ p ∈ pend, p.Wf ∧ hHasNoLetFVar p = true ∧ d ≤ fvarBoundDeep p.toExpr ∧
        Red (envAt st.taskLimit) (fvarBoundDeep p.toExpr) p.toExpr (expandLets st.lets e.toExpr)) →
      (∀ out st', nbeWhnfLoop (fuel + 1) taskCtx d pend e st = .ok out st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        (expandLets st.lets out.toExpr).wscopedB d = true ∧
        Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
      (∀ st', nbeWhnfLoop (fuel + 1) taskCtx d pend e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d pend e st hdLe hinv hlim he hwsE hpend
  rw [nbeWhnfLoop_succ]; dsimp only
  cases e with
  | sort _ _ _ | forallE _ _ _ _ _ | lam _ _ _ _ _ | lit _ _ _ =>
    dsimp only
    have hfl := nbeFlushWhnfPend_spec htl hinv hdLe he hwsE hpend
    exact ⟨fun out st' h => by obtain ⟨rfl, hi', hs'⟩ := hfl.1 out st' h; exact ⟨hi', hs', he, hwsE, .refl⟩,
           fun st' h => absurd h (hfl.2 st')⟩
  | letE _ _ _ _ _ _ | bvar _ _ _ =>
    dsimp only
    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
  | fvar hh mm idx ty =>
    dsimp only
    cases hgv : st.lets.getVal? idx with
    | none =>
      dsimp only
      have hfl := nbeFlushWhnfPend_spec htl hinv hdLe he hwsE hpend
      exact ⟨fun out st' h => by obtain ⟨rfl, hi', hs'⟩ := hfl.1 out st' h; exact ⟨hi', hs', he, hwsE, .refl⟩,
             fun st' h => absurd h (hfl.2 st')⟩
    | some v =>
      dsimp only
      obtain ⟨_, hltC, _, hvWf, hvBel0⟩ := nbeLetGetVal?_some_inv hinv.letsInv.wf hgv
      have hvBel : v.toExpr.letsBelow st.lets.count.toNat := hvBel0.mono (Nat.le_of_lt hltC)
      have hexpEq : expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr = expandLets st.lets v.toExpr :=
        expandLets_fvar_of_getVal_some hinv.letsInv.wf hgv
      have hvOk : NbEExprOk (envAt st.taskLimit) st.lets v := ⟨hvWf, hvBel, hexpEq ▸ he.2.2⟩
      have hvWs : (expandLets st.lets v.toExpr).wscopedB d = true := hexpEq ▸ hwsE
      have hwl := ih.whnfLoop d pend v st hdLe hinv hlim hvOk hvWs (fun p hp => hexpEq ▸ hpend p hp)
      exact ⟨fun out st' h => by
        obtain ⟨hi', hs', hoOk, hoWs, hred⟩ := hwl.1 out st' h
        exact ⟨hi', hs', hoOk, hoWs, hexpEq.symm ▸ hred⟩, hwl.2⟩
  | const hh mm n us =>
    dsimp only
    have hfv0 : fvarBoundDeep (expandLets st.lets (HExpr.const hh mm n us).toExpr) ≤ 0 := by
      rw [HExpr.toExpr, expandLets_const]; exact Nat.le_refl 0
    cases hget : st.whnfC.get? (HExpr.const hh mm n us) 0 st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
    | some hit =>
      dsimp only
      obtain ⟨hW, hBel, hRed, hFv, hWs, hCr⟩ :=
        NbEWorkerInv.redCache_hit htl hinv hinv.whnfOk he.1 (by decide) hfv0 hget
      have hredD := Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) (Nat.zero_le d) hfv0 hFv hRed
      have hfl := nbeFlushWhnfPend_spec htl hinv hdLe ⟨hW, hBel, hCr⟩ (wscopedB_mono (Nat.zero_le d) hWs)
        (fun p hp => by
          obtain ⟨hpW, hpNo, hdp, hredP⟩ := hpend p hp
          exact ⟨hpW, hpNo, hdp, hredP.trans
            (Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) (Nat.zero_le _) hfv0 hFv hRed)⟩)
      exact ⟨fun out st' h => by
        obtain ⟨rfl, hi', hs'⟩ := hfl.1 out st' h
        exact ⟨hi', hs', ⟨hW, hBel, hCr⟩, wscopedB_mono (Nat.zero_le d) hWs, hredD⟩,
        fun st' h => absurd h (hfl.2 st')⟩
    | none =>
      dsimp only
      have hunf := nbeUnfoldConstHead_spec (d := 0) htl (htc st hlim) hinv he
      cases hrU : nbeUnfoldConstHead taskCtx (HExpr.const hh mm n us) st with
      | err st1 => exact absurd hrU (hunf.2 st1)
      | ok opt st1 =>
        obtain ⟨hi1, hs1, hopt⟩ := hunf.1 opt st1 hrU
        cases opt with
        | none =>
          dsimp only
          have hfl := nbeFlushWhnfPend_spec htl hi1 hdLe (hs1.limEq ▸ hs1.letsEq ▸ he)
            (hs1.letsEq ▸ hwsE) (fun p hp => hs1.limEq ▸ hs1.letsEq ▸ hpend p hp)
          exact ⟨fun out st' h => by
            obtain ⟨rfl, hi', hs'⟩ := hfl.1 out st' h
            exact ⟨hi', hs1.trans hs', he, hwsE, .refl⟩,
            fun st' h => absurd h (hfl.2 st')⟩
        | some e₂ =>
          dsimp only
          obtain ⟨he2Ok, he2No, he2Fv0, hred0⟩ := hopt e₂ rfl
          have he2Ws0 : (expandLets st.lets e₂.toExpr).wscopedB 0 = true := by
            rw [expandLets_of_hHasNoLetFVar _ he2Ok.1 he2No]; exact wscopedB_of_fvarBoundDeep_zero 0 he2Fv0
          have he2Fv : fvarBoundDeep (expandLets st.lets e₂.toExpr) ≤ 0 := by
            rw [expandLets_of_hHasNoLetFVar _ he2Ok.1 he2No, he2Fv0]; exact Nat.le_refl 0
          have hnoC : hHasNoLetFVar (HExpr.const hh mm n us) = true := by
            unfold hHasNoLetFVar; rw [he.1.fvarBound_eq, HExpr.toExpr]; simp only [fvarBoundDeep]; decide
          have hpend2 : ∀ p ∈ HExpr.const hh mm n us :: pend,
              p.Wf ∧ hHasNoLetFVar p = true ∧ 0 ≤ fvarBoundDeep p.toExpr ∧
              Red (envAt st1.taskLimit) (fvarBoundDeep p.toExpr) p.toExpr (expandLets st1.lets e₂.toExpr) := by
            intro p hp
            rw [hs1.limEq, hs1.letsEq]
            rcases List.mem_cons.mp hp with rfl | hm
            · refine ⟨he.1, hnoC, Nat.zero_le _, ?_⟩
              rw [HExpr.toExpr, fvarBoundDeep]
              rw [HExpr.toExpr, expandLets_const] at hred0; exact hred0
            · obtain ⟨hpW, hpNo, _, hredP⟩ := hpend p hm
              exact ⟨hpW, hpNo, Nat.zero_le _, hredP.trans
                (Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) (Nat.zero_le _) hfv0 he2Fv hred0)⟩
          have hwl := ih.whnfLoop 0 (HExpr.const hh mm n us :: pend) e₂ st1 (Nat.zero_le _) hi1
            (hs1.limEq.trans hlim) (hs1.limEq ▸ hs1.letsEq ▸ he2Ok) (hs1.letsEq ▸ he2Ws0) hpend2
          exact ⟨fun out st' h => by
            obtain ⟨hi', hs', hoOk0, hoWs0, hred20⟩ := hwl.1 out st' h
            have hoOk := hs1.limEq ▸ hs1.letsEq ▸ hoOk0
            have hoWs := hs1.letsEq ▸ hoWs0
            have hred02 := hred0.trans (hs1.limEq ▸ hs1.letsEq ▸ hred20)
            exact ⟨hi', hs1.trans hs', hoOk, wscopedB_mono (Nat.zero_le d) hoWs,
              Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) (Nat.zero_le d) hfv0
                (fvarBoundDeep_le_of_wscopedB hoWs) hred02⟩,
            fun st' h => by obtain ⟨hi', hs'⟩ := hwl.2 st' h; exact ⟨hi', hs1.trans hs'⟩⟩
  | app hh mm f a =>
    exact nbeWhnfLoop_appOrProj_sound htl htc ih d pend (HExpr.app hh mm f a) st hdLe hinv hlim he hwsE hpend
  | proj hh mm sn i pe =>
    exact nbeWhnfLoop_appOrProj_sound htl htc ih d pend (HExpr.proj hh mm sn i pe) st hdLe hinv hlim he hwsE hpend

/-! ### 24. `nbeWhnf` -/

private theorem nbeWhnf_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (e : HExpr .anon) (st : NbEWorkerState) :
    nbeWhnf (fuel + 1) ctx depth e st =
    match e with
    | .sort _ _ _ | .forallE _ _ _ _ _ | .lam _ _ _ _ _ | .lit _ _ _ => .ok e st
    | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err st
    | .fvar _ _ idx _ =>
      match st.lets.getVal? idx with
      | some v =>
        match st.whnfC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match nbeWhnfLoop fuel ctx depth [] v st with
          | .err st1 => .err st1
          | .ok out st1 => .ok out (st1.setWhnf e out depth)
      | none => .ok e st
    | .const _ _ _ _ =>
      match st.whnfC.get? e 0 st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
      | some hit => .ok hit st
      | none =>
        match nbeUnfoldConstHead ctx e st with
        | .err st1 => .err st1
        | .ok (some e₂) st1 =>
          match nbeWhnfLoop fuel ctx 0 [] e₂ st1 with
          | .err st2 => .err st2
          | .ok out st2 =>
            if !HExpr.hasFvar out then .ok out (st2.setWhnf e out 0)
            else .err st2
        | .ok none st1 => .ok e st1
    | .app _ _ _ _ | .proj _ _ _ _ _ =>
      let k := HExpr.fvarBound e
      if hHasNoLetFVar e && Nat.ble k depth then
        match st.whnfC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match nbeWhnfCore fuel ctx false k e st with
          | .err st1 => .err st1
          | .ok e₁ st1 =>
            let natStep : NbEOptRes :=
              if hIsNatRedCandidate e₁ then nbeReduceNat fuel ctx k e₁ st1
              else .ok none st1
            match natStep with
            | .err st2 => .err st2
            | .ok (some e₂) st2 =>
              if hExprIsLit e₂ then
                if HExpr.fvarBoundLe k e₂ then .ok e₂ (st2.setWhnf e e₂ k) else .err st2
              else
                match nbeWhnfLoop fuel ctx k [] e₂ st2 with
                | .err st3 => .err st3
                | .ok out st3 =>
                  if hHasNoLetFVar out && HExpr.fvarBoundLe k out then .ok out (st3.setWhnf e out k)
                  else if HExpr.fvarBoundLe k out then .ok out st3
                  else .err st3
            | .ok none st2 =>
              match nbeLetHead? st2.lets e₁ with
              | some lh =>
                let ⟨e₂, st2a⟩ := nbeApplyHeadVal lh.val e₁ st2
                nbeWhnfLoop fuel ctx depth [] e₂ st2a
              | none =>
                match nbeUnfoldDefinition ctx e₁ st2 with
                | .err st2a => .err st2a
                | .ok (some e₂) st2a =>
                  match nbeWhnfLoop fuel ctx k [] e₂ st2a with
                  | .err st3 => .err st3
                  | .ok out st3 =>
                    if hHasNoLetFVar out && HExpr.fvarBoundLe k out then .ok out (st3.setWhnf e out k)
                    else if HExpr.fvarBoundLe k out then .ok out st3
                    else .err st3
                | .ok none st2a =>
                  if hHasNoLetFVar e₁ && HExpr.fvarBoundLe k e₁ then
                    if hexprEqFO e e₁ then .ok e₁ st2a
                    else .ok e₁ (st2a.setWhnf e e₁ k)
                  else if HExpr.fvarBoundLe k e₁ then .ok e₁ st2a
                  else .err st2a
      else if !hHasNoLetFVar e then
        match st.whnfC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match nbeWhnfLoop fuel ctx depth [] e st with
          | .err st1 => .err st1
          | .ok out st1 =>
            if hexprEqFO e out then .ok out st1
            else .ok out (st1.setWhnf e out depth)
      else nbeWhnfLoop fuel ctx depth [] e st := rfl

private theorem nbeWhnf_appOrProj_sound
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel)
    (d : Nat) (e : HExpr .anon) (st : NbEWorkerState)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    (hlim : st.taskLimit = UInt32.ofNat tLim)
    (he : NbEExprOk (envAt st.taskLimit) st.lets e)
    (hwsE : (expandLets st.lets e.toExpr).wscopedB d = true) :
    let k := HExpr.fvarBound e
    let body : NbEExprRes :=
      if hHasNoLetFVar e && Nat.ble k d then
        match st.whnfC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match nbeWhnfCore fuel taskCtx false k e st with
          | .err st1 => .err st1
          | .ok e₁ st1 =>
            let natStep : NbEOptRes :=
              if hIsNatRedCandidate e₁ then nbeReduceNat fuel taskCtx k e₁ st1
              else .ok none st1
            match natStep with
            | .err st2 => .err st2
            | .ok (some e₂) st2 =>
              if hExprIsLit e₂ then
                if HExpr.fvarBoundLe k e₂ then .ok e₂ (st2.setWhnf e e₂ k) else .err st2
              else
                match nbeWhnfLoop fuel taskCtx k [] e₂ st2 with
                | .err st3 => .err st3
                | .ok out st3 =>
                  if hHasNoLetFVar out && HExpr.fvarBoundLe k out then .ok out (st3.setWhnf e out k)
                  else if HExpr.fvarBoundLe k out then .ok out st3
                  else .err st3
            | .ok none st2 =>
              match nbeLetHead? st2.lets e₁ with
              | some lh =>
                let ⟨e₂, st2a⟩ := nbeApplyHeadVal lh.val e₁ st2
                nbeWhnfLoop fuel taskCtx d [] e₂ st2a
              | none =>
                match nbeUnfoldDefinition taskCtx e₁ st2 with
                | .err st2a => .err st2a
                | .ok (some e₂) st2a =>
                  match nbeWhnfLoop fuel taskCtx k [] e₂ st2a with
                  | .err st3 => .err st3
                  | .ok out st3 =>
                    if hHasNoLetFVar out && HExpr.fvarBoundLe k out then .ok out (st3.setWhnf e out k)
                    else if HExpr.fvarBoundLe k out then .ok out st3
                    else .err st3
                | .ok none st2a =>
                  if hHasNoLetFVar e₁ && HExpr.fvarBoundLe k e₁ then
                    if hexprEqFO e e₁ then .ok e₁ st2a
                    else .ok e₁ (st2a.setWhnf e e₁ k)
                  else if HExpr.fvarBoundLe k e₁ then .ok e₁ st2a
                  else .err st2a
      else if !hHasNoLetFVar e then
        match st.whnfC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match nbeWhnfLoop fuel taskCtx d [] e st with
          | .err st1 => .err st1
          | .ok out st1 =>
            if hexprEqFO e out then .ok out st1
            else .ok out (st1.setWhnf e out d)
      else nbeWhnfLoop fuel taskCtx d [] e st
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
    have hstoreK : ∀ (out : HExpr .anon) (stX : NbEWorkerState),
        NbEWorkerInv ctxF envAt lps stX → NbERedStep st stX →
        NbEExprOk (envAt st.taskLimit) st.lets out →
        (expandLets st.lets out.toExpr).wscopedB k = true →
        Red (envAt st.taskLimit) k (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr) →
        hHasNoLetFVar out = true →
        NbEWorkerInv ctxF envAt lps (stX.setWhnf e out k) ∧ NbERedStep st (stX.setWhnf e out k) := by
      intro out stX hiX hsX hoOk hoWs hredK hnoOut
      have hexpOut := expandLets_of_hHasNoLetFVar st.lets hoOk.1 hnoOut
      have hfvOutK := fvarBoundDeep_le_of_wscopedB hoWs
      have hC : (hIsCrossCacheSize e.metaW && hHasNoLetFVar e) = true →
          NbERedCrossRel envAt stX.taskLimit stX.taskCaps e out := fun _ => by
        refine ⟨he.1, hoOk.1, hnoE, hnoOut, ?_, ?_, ?_, ?_⟩
        · rw [hsX.limEq, ← hkEq, ← hexpE, ← hexpOut]; exact hredK
        · rw [← hkEq, ← hexpOut]; exact hfvOutK
        · rw [← hkEq, ← hexpOut]; exact hoWs
        · rw [hsX.limEq, ← hexpOut]; exact hoOk.2.2
      have hT : (hIsCrossCacheSize e.metaW && hHasNoLetFVar e) = false →
          NbERedTaskRel (envAt stX.taskLimit) stX.lets k e out := fun _ => by
        rw [hsX.limEq, hsX.letsEq]
        exact ⟨he.1, hoOk.1, he.2.1, hoOk.2.1, hredK, hfvK, hfvOutK, hoWs, hoOk.2.2⟩
      obtain ⟨hi', hst'⟩ := NbEWorkerInv.setWhnf hiX hkLt64 hC hT
      exact ⟨hi', hsX.trans (NbERedStep.ofLetsEq hst' (stX.setWhnf_letsEq e out k))⟩
    cases hget : st.whnfC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
    | some hit =>
      dsimp only
      obtain ⟨hW, hBel, hRed, hFv, hWs, hCr⟩ :=
        NbEWorkerInv.redCache_hit htl hinv hinv.whnfOk he.1 hkLt64 hfvK hget
      exact ⟨fun out st' h => by
        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
        exact ⟨hinv, .refl _, ⟨hW, hBel, hCr⟩, wscopedB_mono hkd hWs,
          Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) hkd hfvK hFv hRed⟩,
        fun _ h => nomatch h⟩
    | none =>
      dsimp only
      have hwc := ih.whnfCore false k e st hkLeB hinv hlim he hwsK
      cases hr1 : nbeWhnfCore fuel taskCtx false k e st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hwc.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
      | ok e₁ st1 =>
        dsimp only; obtain ⟨hi1, hs1, he1Ok, he1Ws, hred1⟩ := hwc.1 e₁ st1 hr1
        have hnatSpec :
            let natStep : NbEOptRes :=
              if hIsNatRedCandidate e₁ then nbeReduceNat fuel taskCtx k e₁ st1 else NbEOptRes.ok none st1
            (∀ opt st2, natStep = .ok opt st2 →
              NbEWorkerInv ctxF envAt lps st2 ∧ NbERedStep st1 st2 ∧
              ∀ e₂, opt = some e₂ →
                NbEExprOk (envAt st.taskLimit) st.lets e₂ ∧
                (expandLets st.lets e₂.toExpr).wscopedB k = true ∧
                Red (envAt st.taskLimit) k (expandLets st.lets e₁.toExpr) (expandLets st.lets e₂.toExpr)) ∧
            (∀ st2, natStep = .err st2 → NbEWorkerInv ctxF envAt lps st2 ∧ NbERedStep st1 st2) := by
          dsimp only
          by_cases hnr : hIsNatRedCandidate e₁ = true
          · rw [ite_eq_left hnr]
            have hrn := ih.reduceNat k e₁ st1 hkLeB hi1 (hs1.limEq.trans hlim)
              (hs1.limEq ▸ hs1.letsEq ▸ he1Ok) (hs1.letsEq ▸ he1Ws)
            exact ⟨fun opt st2 hr => by
              obtain ⟨hi2, hs2, hopt⟩ := hrn.1 opt st2 hr
              exact ⟨hi2, hs2, fun e₂ ho => by
                obtain ⟨h1, h2, h3⟩ := hopt e₂ ho
                exact ⟨hs1.limEq ▸ hs1.letsEq ▸ h1, hs1.letsEq ▸ h2, hs1.limEq ▸ hs1.letsEq ▸ h3⟩⟩, hrn.2⟩
          · rw [ite_eq_right hnr]
            exact ⟨fun opt st2 hr => by obtain ⟨rfl, rfl⟩ := NbEOptRes.ok.inj hr.symm; exact ⟨hi1, .refl _, fun _ ho => nomatch ho⟩,
                   fun _ hr => nomatch hr⟩
        cases hrN : (if hIsNatRedCandidate e₁ = true then nbeReduceNat fuel taskCtx k e₁ st1 else NbEOptRes.ok none st1) with
        | err st2 =>
          dsimp only; obtain ⟨hi2, hs2⟩ := hnatSpec.2 st2 hrN
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
        | ok opt st2 =>
          obtain ⟨hi2, hs2, hoptN⟩ := hnatSpec.1 opt st2 hrN
          have hs02 := hs1.trans hs2
          cases opt with
          | some e₂ =>
            dsimp only
            obtain ⟨he2Ok, he2Ws, hred2⟩ := hoptN e₂ rfl
            have hred02 := hred1.trans hred2
            by_cases hlit : hExprIsLit e₂ = true
            · rw [ite_eq_left hlit]
              by_cases hfb : HExpr.fvarBoundLe k e₂ = true
              · rw [ite_eq_left hfb]
                have hno2 : hHasNoLetFVar e₂ = true := by
                  unfold hHasNoLetFVar; rw [he2Ok.1.fvarBound_eq]
                  exact Nat.ble_eq_true_of_le (Nat.le_trans (fvarBoundDeep_le_of_fvarBoundLe he2Ok.1 hfb) hkLeB)
                obtain ⟨hi', hs'⟩ := hstoreK e₂ st2 hi2 hs02 he2Ok he2Ws hred02 hno2
                exact ⟨fun out st' h => by
                  obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
                  exact ⟨hi', hs', he2Ok, wscopedB_mono hkd he2Ws,
                    Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) hkd hfvK
                      (fvarBoundDeep_le_of_wscopedB he2Ws) hred02⟩,
                  fun _ h => nomatch h⟩
              · rw [ite_eq_right hfb]
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs02⟩⟩
            · rw [ite_eq_right hlit]
              have hwl := ih.whnfLoop k [] e₂ st2 hkLeB hi2 (hs02.limEq.trans hlim)
                (hs02.limEq ▸ hs02.letsEq ▸ he2Ok) (hs02.letsEq ▸ he2Ws) (fun _ hx => nomatch hx)
              cases hrL : nbeWhnfLoop fuel taskCtx k [] e₂ st2 with
              | err st3 =>
                dsimp only; obtain ⟨hi3, hs3⟩ := hwl.2 st3 hrL
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs02.trans hs3⟩⟩
              | ok out st3 =>
                dsimp only; obtain ⟨hi3, hs3, hoOk0, hoWs0, hred30⟩ := hwl.1 out st3 hrL
                have hs03 := hs02.trans hs3
                have hoOk := hs02.limEq ▸ hs02.letsEq ▸ hoOk0
                have hoWs := hs02.letsEq ▸ hoWs0
                have hred03 := hred02.trans (hs02.limEq ▸ hs02.letsEq ▸ hred30)
                have hredD := Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) hkd hfvK
                  (fvarBoundDeep_le_of_wscopedB hoWs) hred03
                by_cases hstC : (hHasNoLetFVar out && HExpr.fvarBoundLe k out) = true
                · rw [ite_eq_left hstC]
                  obtain ⟨hi', hs'⟩ := hstoreK out st3 hi3 hs03 hoOk hoWs hred03 ((Bool.and_eq_true _ _).mp hstC).1
                  exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h; exact ⟨hi', hs', hoOk, wscopedB_mono hkd hoWs, hredD⟩,
                         fun _ h => nomatch h⟩
                · rw [ite_eq_right hstC]
                  by_cases hfb : HExpr.fvarBoundLe k out = true
                  · rw [ite_eq_left hfb]
                    exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h; exact ⟨hi3, hs03, hoOk, wscopedB_mono hkd hoWs, hredD⟩,
                           fun _ h => nomatch h⟩
                  · rw [ite_eq_right hfb]
                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs03⟩⟩
          | none =>
            dsimp only
            cases hlh : nbeLetHead? st2.lets e₁ with
            | some lh =>
              dsimp only
              have hap := nbeApplyLetHead_spec hi2 (hs02.limEq ▸ hs02.letsEq ▸ he1Ok)
                (hs02.letsEq ▸ wscopedB_mono hkd he1Ws) hlh
              cases hrA : nbeApplyHeadVal lh.val e₁ st2 with
              | mk e₂ st2a =>
                rw [hrA] at hap; dsimp only at hap ⊢
                obtain ⟨he2Ok0, he2Ws0, hred20, hi2a, hs2a⟩ := hap
                have hs02a := hs02.trans hs2a
                have he2Ok := hs02.limEq ▸ hs02.letsEq ▸ he2Ok0
                have he2Ws := hs02.letsEq ▸ he2Ws0
                have hred1D := Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) hkd hfvK
                  (fvarBoundDeep_le_of_wscopedB he1Ws) hred1
                have hred02 := hred1D.trans (hs02.limEq ▸ hs02.letsEq ▸ hred20)
                have hwl := ih.whnfLoop d [] e₂ st2a hdLe hi2a (hs02a.limEq.trans hlim)
                  (hs02a.limEq ▸ hs02a.letsEq ▸ he2Ok) (hs02a.letsEq ▸ he2Ws) (fun _ hx => nomatch hx)
                exact ⟨fun out st' h => by
                  obtain ⟨hi', hs', hoOk0, hoWs0, hred30⟩ := hwl.1 out st' h
                  exact ⟨hi', hs02a.trans hs', hs02a.limEq ▸ hs02a.letsEq ▸ hoOk0, hs02a.letsEq ▸ hoWs0,
                    hred02.trans (hs02a.limEq ▸ hs02a.letsEq ▸ hred30)⟩,
                  fun st' h => by obtain ⟨hi', hs'⟩ := hwl.2 st' h; exact ⟨hi', hs02a.trans hs'⟩⟩
            | none =>
              dsimp only
              have hunf := nbeUnfoldDefinition_spec htl (htc st2 (hs02.limEq.trans hlim)) hi2
                (hs02.limEq ▸ hs02.letsEq ▸ he1Ok) (hs02.letsEq ▸ he1Ws)
              cases hrU : nbeUnfoldDefinition taskCtx e₁ st2 with
              | err st2a => exact absurd hrU (hunf.2 st2a)
              | ok optU st2a =>
                obtain ⟨hi2a, hs2a, hoptU⟩ := hunf.1 optU st2a hrU
                have hs02a := hs02.trans hs2a
                cases optU with
                | some e₂ =>
                  dsimp only
                  obtain ⟨he2Ok0, he2Ws0, hred20⟩ := hoptU e₂ rfl
                  have he2Ok := hs02.limEq ▸ hs02.letsEq ▸ he2Ok0
                  have he2Ws := hs02.letsEq ▸ he2Ws0
                  have hred02 := hred1.trans (hs02.limEq ▸ hs02.letsEq ▸ hred20)
                  have hwl := ih.whnfLoop k [] e₂ st2a hkLeB hi2a (hs02a.limEq.trans hlim)
                    (hs02a.limEq ▸ hs02a.letsEq ▸ he2Ok) (hs02a.letsEq ▸ he2Ws) (fun _ hx => nomatch hx)
                  cases hrL : nbeWhnfLoop fuel taskCtx k [] e₂ st2a with
                  | err st3 =>
                    dsimp only; obtain ⟨hi3, hs3⟩ := hwl.2 st3 hrL
                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs02a.trans hs3⟩⟩
                  | ok out st3 =>
                    dsimp only; obtain ⟨hi3, hs3, hoOk0, hoWs0, hred30⟩ := hwl.1 out st3 hrL
                    have hs03 := hs02a.trans hs3
                    have hoOk := hs02a.limEq ▸ hs02a.letsEq ▸ hoOk0
                    have hoWs := hs02a.letsEq ▸ hoWs0
                    have hred03 := hred02.trans (hs02a.limEq ▸ hs02a.letsEq ▸ hred30)
                    have hredD := Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) hkd hfvK
                      (fvarBoundDeep_le_of_wscopedB hoWs) hred03
                    by_cases hstC : (hHasNoLetFVar out && HExpr.fvarBoundLe k out) = true
                    · rw [ite_eq_left hstC]
                      obtain ⟨hi', hs'⟩ := hstoreK out st3 hi3 hs03 hoOk hoWs hred03 ((Bool.and_eq_true _ _).mp hstC).1
                      exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h; exact ⟨hi', hs', hoOk, wscopedB_mono hkd hoWs, hredD⟩,
                             fun _ h => nomatch h⟩
                    · rw [ite_eq_right hstC]
                      by_cases hfb : HExpr.fvarBoundLe k out = true
                      · rw [ite_eq_left hfb]
                        exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h; exact ⟨hi3, hs03, hoOk, wscopedB_mono hkd hoWs, hredD⟩,
                               fun _ h => nomatch h⟩
                      · rw [ite_eq_right hfb]
                        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs03⟩⟩
                | none =>
                  dsimp only
                  have hredD := Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) hkd hfvK
                    (fvarBoundDeep_le_of_wscopedB he1Ws) hred1
                  by_cases hstC : (hHasNoLetFVar e₁ && HExpr.fvarBoundLe k e₁) = true
                  · rw [ite_eq_left hstC]
                    by_cases heq : hexprEqFO e e₁ = true
                    · rw [ite_eq_left heq]
                      exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h; exact ⟨hi2a, hs02a, he1Ok, wscopedB_mono hkd he1Ws, hredD⟩,
                             fun _ h => nomatch h⟩
                    · rw [ite_eq_right heq]
                      obtain ⟨hi', hs'⟩ := hstoreK e₁ st2a hi2a hs02a he1Ok he1Ws hred1 ((Bool.and_eq_true _ _).mp hstC).1
                      exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h; exact ⟨hi', hs', he1Ok, wscopedB_mono hkd he1Ws, hredD⟩,
                             fun _ h => nomatch h⟩
                  · rw [ite_eq_right hstC]
                    by_cases hfb : HExpr.fvarBoundLe k e₁ = true
                    · rw [ite_eq_left hfb]
                      exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h; exact ⟨hi2a, hs02a, he1Ok, wscopedB_mono hkd he1Ws, hredD⟩,
                             fun _ h => nomatch h⟩
                    · rw [ite_eq_right hfb]
                      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2a, hs02a⟩⟩
  · rw [ite_eq_right hc1]
    by_cases hhasLet : (!hHasNoLetFVar e) = true
    · rw [ite_eq_left hhasLet]
      have hnoF : hHasNoLetFVar e = false := by cases h0 : hHasNoLetFVar e <;> simp [h0] at hhasLet ⊢
      have hfvD := fvarBoundDeep_le_of_wscopedB hwsE
      cases hget : st.whnfC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
      | some hit =>
        dsimp only
        obtain ⟨hW, hBel, hRed, _, hWs, hCr⟩ :=
          NbEWorkerInv.redCache_hit htl hinv hinv.whnfOk he.1 hdLt64 hfvD hget
        exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hinv, .refl _, ⟨hW, hBel, hCr⟩, hWs, hRed⟩,
               fun _ h => nomatch h⟩
      | none =>
        dsimp only
        have hwl := ih.whnfLoop d [] e st hdLe hinv hlim he hwsE (fun _ hx => nomatch hx)
        cases hrL : nbeWhnfLoop fuel taskCtx d [] e st with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hwl.2 st1 hrL
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
        | ok out st1 =>
          dsimp only; obtain ⟨hi1, hs1, hoOk, hoWs, hredD⟩ := hwl.1 out st1 hrL
          by_cases heq : hexprEqFO e out = true
          · rw [ite_eq_left heq]
            exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h; exact ⟨hi1, hs1, hoOk, hoWs, hredD⟩,
                   fun _ h => nomatch h⟩
          · rw [ite_eq_right heq]
            have hC : (hIsCrossCacheSize e.metaW && hHasNoLetFVar e) = true →
                NbERedCrossRel envAt st1.taskLimit st1.taskCaps e out := fun hc => by
              rw [hnoF, Bool.and_false] at hc; exact nomatch hc
            have hT : (hIsCrossCacheSize e.metaW && hHasNoLetFVar e) = false →
                NbERedTaskRel (envAt st1.taskLimit) st1.lets d e out := fun _ => by
              rw [hs1.limEq, hs1.letsEq]
              exact ⟨he.1, hoOk.1, he.2.1, hoOk.2.1, hredD, hfvD, fvarBoundDeep_le_of_wscopedB hoWs, hoWs, hoOk.2.2⟩
            obtain ⟨hi', hst'⟩ := NbEWorkerInv.setWhnf hi1 hdLt64 hC hT
            exact ⟨fun o st' h => by
              obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
              exact ⟨hi', hs1.trans (NbERedStep.ofLetsEq hst' (st1.setWhnf_letsEq e out d)), hoOk, hoWs, hredD⟩,
              fun _ h => nomatch h⟩
    · rw [ite_eq_right hhasLet]
      exact ih.whnfLoop d [] e st hdLe hinv hlim he hwsE (fun _ hx => nomatch hx)

theorem step_nbeWhnf (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets e →
      (expandLets st.lets e.toExpr).wscopedB d = true →
      (∀ out st', nbeWhnf (fuel + 1) taskCtx d e st = .ok out st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        (expandLets st.lets out.toExpr).wscopedB d = true ∧
        Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
      (∀ st', nbeWhnf (fuel + 1) taskCtx d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d e st hdLe hinv hlim he hwsE
  rw [nbeWhnf_succ]; dsimp only
  have hdLt64 : d < 2 ^ 64 := Nat.lt_of_le_of_lt hdLe (by decide)
  cases e with
  | sort _ _ _ | forallE _ _ _ _ _ | lam _ _ _ _ _ | lit _ _ _ =>
    dsimp only
    exact ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hinv, .refl _, he, hwsE, .refl⟩,
           fun _ h => nomatch h⟩
  | letE _ _ _ _ _ _ | bvar _ _ _ =>
    dsimp only
    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
  | fvar hh mm idx ty =>
    dsimp only
    cases hgv : st.lets.getVal? idx with
    | none =>
      dsimp only
      exact ⟨fun out st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hinv, .refl _, he, hwsE, .refl⟩,
             fun _ h => nomatch h⟩
    | some v =>
      dsimp only
      obtain ⟨_, hltC, _, hvWf, hvBel0⟩ := nbeLetGetVal?_some_inv hinv.letsInv.wf hgv
      have hvBel : v.toExpr.letsBelow st.lets.count.toNat := hvBel0.mono (Nat.le_of_lt hltC)
      have hexpEq : expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr = expandLets st.lets v.toExpr :=
        expandLets_fvar_of_getVal_some hinv.letsInv.wf hgv
      have hnoF : hHasNoLetFVar (HExpr.fvar hh mm idx ty) = false := by
        unfold hHasNoLetFVar; rw [he.1.fvarBound_eq, HExpr.toExpr]; dsimp only [fvarBoundDeep]
        have : ¬ (max (idx + 1) (fvarBoundDeep ty.toExpr) ≤ nbeLetFVarBase) := by omega
        cases hb : Nat.ble (max (idx + 1) (fvarBoundDeep ty.toExpr)) nbeLetFVarBase with
        | false => rfl
        | true => exact absurd (Nat.le_of_ble_eq_true hb) this
      have hfvD := fvarBoundDeep_le_of_wscopedB hwsE
      cases hget : st.whnfC.get? (HExpr.fvar hh mm idx ty) d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
      | some hit =>
        dsimp only
        obtain ⟨hW, hBel, hRed, _, hWs, hCr⟩ :=
          NbEWorkerInv.redCache_hit htl hinv hinv.whnfOk he.1 hdLt64 hfvD hget
        exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hinv, .refl _, ⟨hW, hBel, hCr⟩, hWs, hRed⟩,
               fun _ h => nomatch h⟩
      | none =>
        dsimp only
        have hwl := ih.whnfLoop d [] v st hdLe hinv hlim ⟨hvWf, hvBel, hexpEq ▸ he.2.2⟩ (hexpEq ▸ hwsE)
          (fun _ hx => nomatch hx)
        cases hrL : nbeWhnfLoop fuel taskCtx d [] v st with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hwl.2 st1 hrL
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
        | ok out st1 =>
          dsimp only; obtain ⟨hi1, hs1, hoOk, hoWs, hredV⟩ := hwl.1 out st1 hrL
          have hredE : Red (envAt st.taskLimit) d (expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr)
              (expandLets st.lets out.toExpr) := hexpEq.symm ▸ hredV
          have hC : (hIsCrossCacheSize (HExpr.fvar hh mm idx ty).metaW && hHasNoLetFVar (HExpr.fvar hh mm idx ty)) = true →
              NbERedCrossRel envAt st1.taskLimit st1.taskCaps (HExpr.fvar hh mm idx ty) out := fun hc => by
            rw [hnoF, Bool.and_false] at hc; exact nomatch hc
          have hT : (hIsCrossCacheSize (HExpr.fvar hh mm idx ty).metaW && hHasNoLetFVar (HExpr.fvar hh mm idx ty)) = false →
              NbERedTaskRel (envAt st1.taskLimit) st1.lets d (HExpr.fvar hh mm idx ty) out := fun _ => by
            rw [hs1.limEq, hs1.letsEq]
            exact ⟨he.1, hoOk.1, he.2.1, hoOk.2.1, hredE, hfvD, fvarBoundDeep_le_of_wscopedB hoWs, hoWs, hoOk.2.2⟩
          obtain ⟨hi', hst'⟩ := NbEWorkerInv.setWhnf hi1 hdLt64 hC hT
          exact ⟨fun o st' h => by
            obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
            exact ⟨hi', hs1.trans (NbERedStep.ofLetsEq hst' (st1.setWhnf_letsEq _ out d)), hoOk, hoWs, hredE⟩,
            fun _ h => nomatch h⟩
  | const hh mm n us =>
    dsimp only
    have hfv0 : fvarBoundDeep (expandLets st.lets (HExpr.const hh mm n us).toExpr) ≤ 0 := by
      rw [HExpr.toExpr, expandLets_const]; exact Nat.le_refl 0
    have hnoC : hHasNoLetFVar (HExpr.const hh mm n us) = true := by
      unfold hHasNoLetFVar; rw [he.1.fvarBound_eq, HExpr.toExpr]; simp only [fvarBoundDeep]; decide
    cases hget : st.whnfC.get? (HExpr.const hh mm n us) 0 st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
    | some hit =>
      dsimp only
      obtain ⟨hW, hBel, hRed, hFv, hWs, hCr⟩ :=
        NbEWorkerInv.redCache_hit htl hinv hinv.whnfOk he.1 (by decide) hfv0 hget
      exact ⟨fun o st' h => by
        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
        exact ⟨hinv, .refl _, ⟨hW, hBel, hCr⟩, wscopedB_mono (Nat.zero_le d) hWs,
          Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) (Nat.zero_le d) hfv0 hFv hRed⟩,
        fun _ h => nomatch h⟩
    | none =>
      dsimp only
      have hunf := nbeUnfoldConstHead_spec (d := 0) htl (htc st hlim) hinv he
      cases hrU : nbeUnfoldConstHead taskCtx (HExpr.const hh mm n us) st with
      | err st1 => exact absurd hrU (hunf.2 st1)
      | ok opt st1 =>
        obtain ⟨hi1, hs1, hopt⟩ := hunf.1 opt st1 hrU
        cases opt with
        | none =>
          dsimp only
          exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hi1, hs1, he, hwsE, .refl⟩,
                 fun _ h => nomatch h⟩
        | some e₂ =>
          dsimp only
          obtain ⟨he2Ok, he2No, he2Fv0, hred0⟩ := hopt e₂ rfl
          have he2Ws0 : (expandLets st.lets e₂.toExpr).wscopedB 0 = true := by
            rw [expandLets_of_hHasNoLetFVar _ he2Ok.1 he2No]; exact wscopedB_of_fvarBoundDeep_zero 0 he2Fv0
          have hwl := ih.whnfLoop 0 [] e₂ st1 (Nat.zero_le _) hi1 (hs1.limEq.trans hlim)
            (hs1.limEq ▸ hs1.letsEq ▸ he2Ok) (hs1.letsEq ▸ he2Ws0) (fun _ hx => nomatch hx)
          cases hrL : nbeWhnfLoop fuel taskCtx 0 [] e₂ st1 with
          | err st2 =>
            dsimp only; obtain ⟨hi2, hs2⟩ := hwl.2 st2 hrL
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
          | ok out st2 =>
            dsimp only; obtain ⟨hi2, hs2, hoOk0, hoWs0, hred20⟩ := hwl.1 out st2 hrL
            have hs02 := hs1.trans hs2
            have hoOk := hs1.limEq ▸ hs1.letsEq ▸ hoOk0
            have hoWs := hs1.letsEq ▸ hoWs0
            have hred02 := hred0.trans (hs1.limEq ▸ hs1.letsEq ▸ hred20)
            by_cases hnf : (!HExpr.hasFvar out) = true
            · rw [ite_eq_left hnf]
              have hoFv0 := fvarBoundDeep_zero_of_hasFvar_false hoOk.1 hnf
              have hnoO : hHasNoLetFVar out = true := by
                unfold hHasNoLetFVar; rw [hoOk.1.fvarBound_eq, hoFv0]; decide
              have hexpO := expandLets_of_hHasNoLetFVar st.lets hoOk.1 hnoO
              have hC : (hIsCrossCacheSize (HExpr.const hh mm n us).metaW && hHasNoLetFVar (HExpr.const hh mm n us)) = true →
                  NbERedCrossRel envAt st2.taskLimit st2.taskCaps (HExpr.const hh mm n us) out := fun _ => by
                refine ⟨he.1, hoOk.1, hnoC, hnoO, ?_, ?_, ?_, ?_⟩
                · rw [hs02.limEq, HExpr.toExpr, fvarBoundDeep]
                  rw [HExpr.toExpr, expandLets_const, hexpO] at hred02; exact hred02
                · rw [HExpr.toExpr, fvarBoundDeep, hoFv0]; exact Nat.le_refl 0
                · rw [HExpr.toExpr, fvarBoundDeep]; exact wscopedB_of_fvarBoundDeep_zero 0 hoFv0
                · rw [hs02.limEq, ← hexpO]; exact hoOk.2.2
              have hT : (hIsCrossCacheSize (HExpr.const hh mm n us).metaW && hHasNoLetFVar (HExpr.const hh mm n us)) = false →
                  NbERedTaskRel (envAt st2.taskLimit) st2.lets 0 (HExpr.const hh mm n us) out := fun _ => by
                rw [hs02.limEq, hs02.letsEq]
                exact ⟨he.1, hoOk.1, he.2.1, hoOk.2.1, hred02, hfv0, fvarBoundDeep_le_of_wscopedB hoWs, hoWs, hoOk.2.2⟩
              obtain ⟨hi', hst'⟩ := NbEWorkerInv.setWhnf hi2 (by decide) hC hT
              exact ⟨fun o st' h => by
                obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                exact ⟨hi', hs02.trans (NbERedStep.ofLetsEq hst' (st2.setWhnf_letsEq _ out 0)), hoOk,
                  wscopedB_mono (Nat.zero_le d) hoWs,
                  Ix.Kernel.Red.lift_fvarBound (htl.storeClosed st.taskLimit) (Nat.zero_le d) hfv0
                    (fvarBoundDeep_le_of_wscopedB hoWs) hred02⟩,
                fun _ h => nomatch h⟩
            · rw [ite_eq_right hnf]
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs02⟩⟩
  | app hh mm f a =>
    exact nbeWhnf_appOrProj_sound htl htc ih d (HExpr.app hh mm f a) st hdLe hinv hlim he hwsE
  | proj hh mm sn i pe =>
    exact nbeWhnf_appOrProj_sound htl htc ih d (HExpr.proj hh mm sn i pe) st hdLe hinv hlim he hwsE

/-! ### 25. `nbeInferIOAppSpine` -/

private theorem nbeInferIOAppSpine_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (tySpine : HExpr .anon) (subsRev args : List (HExpr .anon)) (st : NbEWorkerState) :
    nbeInferIOAppSpine (fuel + 1) ctx depth tySpine subsRev args st =
    match args with
    | [] =>
      let ⟨v, st0⟩ := st.instListClosedS tySpine subsRev 0
      .ok v st0
    | arg :: rest =>
      if Nat.beq (HExpr.bvarBound arg) 0 then
        match hExprAsForall? tySpine with
        | some p =>
          if p.bmeta.pw.isNever then
            nbeInferIOAppSpine fuel ctx depth p.body (arg :: subsRev) rest st
          else
            match nbeInferIO fuel ctx depth arg st with
            | .err st1 => .err st1
            | .ok ta st1 =>
              if hEqInstListClosed ta p.ty subsRev 0 then
                nbeInferIOAppSpine fuel ctx depth p.body (arg :: subsRev) rest st1
              else
                let ⟨pty, st1a⟩ := st1.instListClosedS p.ty subsRev 0
                match nbeDefEq fuel ctx depth true ta pty st1a with
                | .err st2 => .err st2
                | .ok true st2 => nbeInferIOAppSpine fuel ctx depth p.body (arg :: subsRev) rest st2
                | .ok false st2 => .err st2
        | none =>
          let ⟨sp', st0⟩ := st.instListClosedS tySpine subsRev 0
          match nbeWhnf fuel ctx depth sp' st0 with
          | .err st1 => .err st1
          | .ok wf st1 =>
            match hExprAsForall? wf with
            | none => .err st1
            | some p =>
              if p.bmeta.pw.isNever then
                nbeInferIOAppSpine fuel ctx depth p.body [arg] rest st1
              else
                match nbeInferIO fuel ctx depth arg st1 with
                | .err st2 => .err st2
                | .ok ta st2 =>
                  match nbeDefEq fuel ctx depth true ta p.ty st2 with
                  | .err st3 => .err st3
                  | .ok true st3 => nbeInferIOAppSpine fuel ctx depth p.body [arg] rest st3
                  | .ok false st3 => .err st3
      else .err st := rfl

theorem step_nbeInferIOAppSpine (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d f tySpine subsRev args st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets tySpine →
      (expandLets st.lets tySpine.toExpr).wscopedB d = true →
      (∀ s ∈ subsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧ (expandLets st.lets s.toExpr).wscopedB d = true) →
      (∀ a ∈ args, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true) →
      hAllBVarClosed subsRev = true →
      Infer (envAt st.taskLimit) .io d f
        ((expandLets st.lets tySpine.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0) →
      (∀ out st', nbeInferIOAppSpine (fuel + 1) taskCtx d tySpine subsRev args st = .ok out st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        (expandLets st.lets out.toExpr).wscopedB d = true ∧
        Infer (envAt st.taskLimit) .io d
          (Expr.mkAppN f (args.map (fun a => expandLets st.lets a.toExpr)))
          (expandLets st.lets out.toExpr)) ∧
      (∀ st', nbeInferIOAppSpine (fuel + 1) taskCtx d tySpine subsRev args st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d f tySpine subsRev args st hdLe hinv hlim hty hwsTy hsubs hargs hsubsCl hinfF
  rw [nbeInferIOAppSpine_succ]; dsimp only
  have hsubsC0 : ∀ s ∈ subsRev, s.Wf ∧ s.toExpr.bvarBound = 0 := fun s hs =>
    ⟨(hsubs s hs).1.1, (hAllBVarClosed_iff (fun x hx => (hsubs x hx).1.1)).mp hsubsCl s hs⟩
  cases args with
  | nil =>
    dsimp only
    have hilSp := NbEWorkerState.instListClosedS_spec hinv (d := 0) hty.1 hsubsC0
    have hilLets := st.instListClosedS_letsEq tySpine subsRev 0
    cases hr : st.instListClosedS tySpine subsRev 0 with
    | mk v st0 =>
      rw [hr] at hilSp hilLets; dsimp only at hilSp hilLets ⊢
      have hs0 := NbERedStep.ofLetsEq hilSp.2.2.2 hilLets
      have hvExp : expandLets st.lets v.toExpr =
          (expandLets st.lets tySpine.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
        rw [hilSp.2.1]
        exact expandLets_instList_closed_3 hinv.letsInv
          (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubsC0 s hs).2⟩) _ 0
      have hvBel : v.toExpr.letsBelow st.lets.count.toNat := by
        rw [hilSp.2.1]
        exact instantiateList_letsBelow
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1)
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubsC0 s hs).2)
          0 hty.2.1
      have hvCr : (expandLets st.lets v.toExpr).constsResolve (envAt st.taskLimit) = true := by
        rw [hvExp]
        exact constsResolve_instantiateList _ _ 0 hty.2.2 (fun y hy => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.2)
      have hvWs : (expandLets st.lets v.toExpr).wscopedB d = true := by
        rw [hvExp]
        exact wscopedB_instantiateList 0 hwsTy (fun y hy => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2)
      exact ⟨fun out st' h => by
        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
        exact ⟨hilSp.2.2.1, hs0, ⟨hilSp.1, hvBel, hvCr⟩, hvWs, by rw [List.map_nil, Expr.mkAppN, hvExp]; exact hinfF⟩,
        fun _ h => nomatch h⟩
  | cons arg rest =>
    dsimp only
    by_cases hbb : Nat.beq (HExpr.bvarBound arg) 0 = true
    · rw [ite_eq_left hbb]
      have hargOk := hargs arg (List.mem_cons_self ..)
      have hrestOk : ∀ a ∈ rest, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true :=
        fun a ha => hargs a (List.mem_cons_of_mem _ ha)
      have hsubs'Ok : ∀ s ∈ arg :: subsRev,
          NbEExprOk (envAt st.taskLimit) st.lets s ∧ (expandLets st.lets s.toExpr).wscopedB d = true := fun s hs => by
        rcases List.mem_cons.mp hs with rfl | hm; exact hargOk; exact hsubs s hm
      have hsubs'Cl : hAllBVarClosed (arg :: subsRev) = true := by unfold hAllBVarClosed; simp [hbb, hsubsCl]
      have harg1Cl : hAllBVarClosed [arg] = true := by unfold hAllBVarClosed; simp [hbb]; rfl
      cases hfa : hExprAsForall? tySpine with
      | some p =>
        dsimp only
        obtain ⟨hh, mm, rfl⟩ := hExprAsForall?_eq_some_3 hfa
        have htyCr : (expandLets st.lets p.ty.toExpr).constsResolve (envAt st.taskLimit) = true := by
          have h0 := hty.2.2; rw [HExpr.toExpr, expandLets_forallE, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.1
        have hbdCr : (expandLets st.lets p.body.toExpr).constsResolve (envAt st.taskLimit) = true := by
          have h0 := hty.2.2; rw [HExpr.toExpr, expandLets_forallE, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.2
        have htyWs : (expandLets st.lets p.ty.toExpr).wscopedB d = true := by
          rw [HExpr.toExpr, expandLets_forallE, Expr.wscopedB, Bool.and_eq_true] at hwsTy; exact hwsTy.1
        have hbdWs : (expandLets st.lets p.body.toExpr).wscopedB d = true := by
          rw [HExpr.toExpr, expandLets_forallE, Expr.wscopedB, Bool.and_eq_true] at hwsTy; exact hwsTy.2
        have htyOk : NbEExprOk (envAt st.taskLimit) st.lets p.ty := ⟨hty.1.inv_forallE.1, hty.2.1.1, htyCr⟩
        have hbdOk : NbEExprOk (envAt st.taskLimit) st.lets p.body := ⟨hty.1.inv_forallE.2, hty.2.1.2, hbdCr⟩
        rw [HExpr.toExpr, expandLets_forallE, Expr.instantiateList.eq_def] at hinfF
        dsimp only at hinfF
        have hinstCons : ((expandLets st.lets p.body.toExpr).instantiateList
            (subsRev.map (fun s => expandLets st.lets s.toExpr)) 1).instantiate1 (expandLets st.lets arg.toExpr) 0 =
            (expandLets st.lets p.body.toExpr).instantiateList
              ((arg :: subsRev).map (fun s => expandLets st.lets s.toExpr)) 0 := by
          rw [List.map_cons]
          exact (Ix.Kernel.Expr.instantiateList_cons (subsRev.map (fun s => expandLets st.lets s.toExpr))
            (expandLets st.lets p.body.toExpr) (expandLets st.lets arg.toExpr) 0).symm
        by_cases hnev : p.bmeta.pw.isNever = true
        · rw [ite_eq_left hnev]
          have hfaInf : Infer (envAt st.taskLimit) .io d (.app f (expandLets st.lets arg.toExpr))
              ((expandLets st.lets p.body.toExpr).instantiateList ((arg :: subsRev).map (fun s => expandLets st.lets s.toExpr)) 0) := by
            rw [← hinstCons]
            exact .appSkip hinfF .refl hnev
          exact ih.inferIOAppSpine d (.app f (expandLets st.lets arg.toExpr)) p.body (arg :: subsRev) rest st
            hdLe hinv hlim hbdOk hbdWs hsubs'Ok hrestOk hsubs'Cl hfaInf
        · rw [ite_eq_right hnev]
          have hinfA := ih.inferIO d arg st hdLe hinv hlim hargOk.1 hargOk.2
          cases hri : nbeInferIO fuel taskCtx d arg st with
          | err st1 =>
            dsimp only; obtain ⟨hi1, hs1⟩ := hinfA.2 st1 hri
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
          | ok ta st1 =>
            dsimp only; obtain ⟨hi1, hs1, htaOk, htaWs, hinfArg⟩ := hinfA.1 ta st1 hri
            by_cases heqi : hEqInstListClosed ta p.ty subsRev 0 = true
            · rw [ite_eq_left heqi]
              have htaEq0 := hEqInstListClosed_sound (fun s hs => (hsubsC0 s hs).2) htyOk.1 heqi
              have htaEq : expandLets st.lets ta.toExpr =
                  (expandLets st.lets p.ty.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
                rw [htaEq0]
                exact expandLets_instList_closed_3 hinv.letsInv
                  (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubsC0 s hs).2⟩) _ 0
              have hfaInf : Infer (envAt st.taskLimit) .io d (.app f (expandLets st.lets arg.toExpr))
                  ((expandLets st.lets p.body.toExpr).instantiateList ((arg :: subsRev).map (fun s => expandLets st.lets s.toExpr)) 0) := by
                rw [← hinstCons]
                exact .app hinfF .refl hinfArg (by rw [htaEq]; exact .refl)
              have hrec := ih.inferIOAppSpine d (.app f (expandLets st.lets arg.toExpr)) p.body (arg :: subsRev) rest st1
                hdLe hi1 (hs1.limEq.trans hlim) (hs1.limEq ▸ hs1.letsEq ▸ hbdOk) (hs1.letsEq ▸ hbdWs)
                (fun s hs => hs1.limEq ▸ hs1.letsEq ▸ hsubs'Ok s hs)
                (fun a ha => hs1.limEq ▸ hs1.letsEq ▸ hrestOk a ha) hsubs'Cl
                (hs1.limEq ▸ hs1.letsEq ▸ hfaInf)
              exact ⟨fun out st' h => by
                obtain ⟨hi', hs', hoOk, hoWs, hinfOut⟩ := hrec.1 out st' h
                exact ⟨hi', hs1.trans hs', hs1.limEq ▸ hs1.letsEq ▸ hoOk, hs1.letsEq ▸ hoWs,
                  hs1.limEq ▸ hs1.letsEq ▸ hinfOut⟩,
                fun st' h => by obtain ⟨hi', hs'⟩ := hrec.2 st' h; exact ⟨hi', hs1.trans hs'⟩⟩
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
                  exact expandLets_instList_closed_3 hinv.letsInv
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
                  | false =>
                    dsimp only
                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs02⟩⟩
                  | true =>
                    dsimp only
                    have hdeE := hptyExp ▸ hs01a.limEq ▸ hs01a.letsEq ▸ hdeSem rfl
                    have hfaInf : Infer (envAt st.taskLimit) .io d (.app f (expandLets st.lets arg.toExpr))
                        ((expandLets st.lets p.body.toExpr).instantiateList ((arg :: subsRev).map (fun s => expandLets st.lets s.toExpr)) 0) := by
                      rw [← hinstCons]
                      exact .app hinfF .refl hinfArg hdeE
                    have hrec := ih.inferIOAppSpine d (.app f (expandLets st.lets arg.toExpr)) p.body (arg :: subsRev) rest st2
                      hdLe hi2 (hs02.limEq.trans hlim) (hs02.limEq ▸ hs02.letsEq ▸ hbdOk) (hs02.letsEq ▸ hbdWs)
                      (fun s hs => hs02.limEq ▸ hs02.letsEq ▸ hsubs'Ok s hs)
                      (fun a ha => hs02.limEq ▸ hs02.letsEq ▸ hrestOk a ha) hsubs'Cl
                      (hs02.limEq ▸ hs02.letsEq ▸ hfaInf)
                    exact ⟨fun out st' h => by
                      obtain ⟨hi', hs', hoOk, hoWs, hinfOut⟩ := hrec.1 out st' h
                      exact ⟨hi', hs02.trans hs', hs02.limEq ▸ hs02.letsEq ▸ hoOk, hs02.letsEq ▸ hoWs,
                        hs02.limEq ▸ hs02.letsEq ▸ hinfOut⟩,
                      fun st' h => by obtain ⟨hi', hs'⟩ := hrec.2 st' h; exact ⟨hi', hs02.trans hs'⟩⟩
      | none =>
        dsimp only
        have hilSp := NbEWorkerState.instListClosedS_spec hinv (d := 0) hty.1 hsubsC0
        have hilLets := st.instListClosedS_letsEq tySpine subsRev 0
        cases hr0 : st.instListClosedS tySpine subsRev 0 with
        | mk sp' st0 =>
          rw [hr0] at hilSp hilLets; dsimp only at hilSp hilLets ⊢
          have hs0 := NbERedStep.ofLetsEq hilSp.2.2.2 hilLets
          have hspExp : expandLets st.lets sp'.toExpr =
              (expandLets st.lets tySpine.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
            rw [hilSp.2.1]
            exact expandLets_instList_closed_3 hinv.letsInv
              (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubsC0 s hs).2⟩) _ 0
          have hspBel : sp'.toExpr.letsBelow st.lets.count.toNat := by
            rw [hilSp.2.1]
            exact instantiateList_letsBelow
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1)
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubsC0 s hs).2)
              0 hty.2.1
          have hspCr : (expandLets st.lets sp'.toExpr).constsResolve (envAt st.taskLimit) = true := by
            rw [hspExp]
            exact constsResolve_instantiateList _ _ 0 hty.2.2 (fun y hy => by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.2)
          have hspWs : (expandLets st.lets sp'.toExpr).wscopedB d = true := by
            rw [hspExp]
            exact wscopedB_instantiateList 0 hwsTy (fun y hy => by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2)
          have hspOk : NbEExprOk (envAt st.taskLimit) st.lets sp' := ⟨hilSp.1, hspBel, hspCr⟩
          have hw := ih.whnf d sp' st0 hdLe hilSp.2.2.1 (hs0.limEq.trans hlim)
            (hs0.limEq ▸ hs0.letsEq ▸ hspOk) (hs0.letsEq ▸ hspWs)
          cases hrw : nbeWhnf fuel taskCtx d sp' st0 with
          | err st1 =>
            dsimp only; obtain ⟨hi1, hs1⟩ := hw.2 st1 hrw
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs0.trans hs1⟩⟩
          | ok wf st1 =>
            dsimp only; obtain ⟨hi1, hs1, hwfOk0, hwfWs0, hredW0⟩ := hw.1 wf st1 hrw
            have hs01 := hs0.trans hs1
            have hwfOk := hs0.limEq ▸ hs0.letsEq ▸ hwfOk0
            have hwfWs := hs0.letsEq ▸ hwfWs0
            have hredW : Red (envAt st.taskLimit) d
                ((expandLets st.lets tySpine.toExpr).instantiateList (subsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
                (expandLets st.lets wf.toExpr) := hspExp ▸ hs0.limEq ▸ hs0.letsEq ▸ hredW0
            cases hfa2 : hExprAsForall? wf with
            | none =>
              dsimp only
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs01⟩⟩
            | some p =>
              dsimp only
              obtain ⟨hh2, mm2, rfl⟩ := hExprAsForall?_eq_some_3 hfa2
              rw [HExpr.toExpr, expandLets_forallE] at hredW
              have htyCr : (expandLets st.lets p.ty.toExpr).constsResolve (envAt st.taskLimit) = true := by
                have h0 := hwfOk.2.2; rw [HExpr.toExpr, expandLets_forallE, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.1
              have hbdCr : (expandLets st.lets p.body.toExpr).constsResolve (envAt st.taskLimit) = true := by
                have h0 := hwfOk.2.2; rw [HExpr.toExpr, expandLets_forallE, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.2
              have htyWs : (expandLets st.lets p.ty.toExpr).wscopedB d = true := by
                rw [HExpr.toExpr, expandLets_forallE, Expr.wscopedB, Bool.and_eq_true] at hwfWs; exact hwfWs.1
              have hbdWs : (expandLets st.lets p.body.toExpr).wscopedB d = true := by
                rw [HExpr.toExpr, expandLets_forallE, Expr.wscopedB, Bool.and_eq_true] at hwfWs; exact hwfWs.2
              have htyOk : NbEExprOk (envAt st.taskLimit) st.lets p.ty := ⟨hwfOk.1.inv_forallE.1, hwfOk.2.1.1, htyCr⟩
              have hbdOk : NbEExprOk (envAt st.taskLimit) st.lets p.body := ⟨hwfOk.1.inv_forallE.2, hwfOk.2.1.2, hbdCr⟩
              have hinst1 : (expandLets st.lets p.body.toExpr).instantiate1 (expandLets st.lets arg.toExpr) 0 =
                  (expandLets st.lets p.body.toExpr).instantiateList ([arg].map (fun s => expandLets st.lets s.toExpr)) 0 := by
                rw [List.map_singleton, Expr.instantiateList_cons, Expr.instantiateList_nil]
              have harg1Ok : ∀ s ∈ [arg], NbEExprOk (envAt st.taskLimit) st.lets s ∧ (expandLets st.lets s.toExpr).wscopedB d = true :=
                fun s hs => by rw [List.mem_singleton] at hs; subst hs; exact hargOk
              by_cases hnev : p.bmeta.pw.isNever = true
              · rw [ite_eq_left hnev]
                have hfaInf : Infer (envAt st.taskLimit) .io d (.app f (expandLets st.lets arg.toExpr))
                    ((expandLets st.lets p.body.toExpr).instantiateList ([arg].map (fun s => expandLets st.lets s.toExpr)) 0) := by
                  rw [← hinst1]
                  exact .appSkip hinfF hredW hnev
                have hrec := ih.inferIOAppSpine d (.app f (expandLets st.lets arg.toExpr)) p.body [arg] rest st1
                  hdLe hi1 (hs01.limEq.trans hlim) (hs01.limEq ▸ hs01.letsEq ▸ hbdOk) (hs01.letsEq ▸ hbdWs)
                  (fun s hs => hs01.limEq ▸ hs01.letsEq ▸ harg1Ok s hs)
                  (fun a ha => hs01.limEq ▸ hs01.letsEq ▸ hrestOk a ha) harg1Cl
                  (hs01.limEq ▸ hs01.letsEq ▸ hfaInf)
                exact ⟨fun out st' h => by
                  obtain ⟨hi', hs', hoOk, hoWs, hinfOut⟩ := hrec.1 out st' h
                  exact ⟨hi', hs01.trans hs', hs01.limEq ▸ hs01.letsEq ▸ hoOk, hs01.letsEq ▸ hoWs,
                    hs01.limEq ▸ hs01.letsEq ▸ hinfOut⟩,
                  fun st' h => by obtain ⟨hi', hs'⟩ := hrec.2 st' h; exact ⟨hi', hs01.trans hs'⟩⟩
              · rw [ite_eq_right hnev]
                have hinfA := ih.inferIO d arg st1 hdLe hi1 (hs01.limEq.trans hlim)
                  (hs01.limEq ▸ hs01.letsEq ▸ hargOk.1) (hs01.letsEq ▸ hargOk.2)
                cases hri : nbeInferIO fuel taskCtx d arg st1 with
                | err st2 =>
                  dsimp only; obtain ⟨hi2, hs2⟩ := hinfA.2 st2 hri
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs01.trans hs2⟩⟩
                | ok ta st2 =>
                  dsimp only; obtain ⟨hi2, hs2, htaOk0, htaWs0, hinfArg0⟩ := hinfA.1 ta st2 hri
                  have hs02 := hs01.trans hs2
                  have htaOk := hs01.limEq ▸ hs01.letsEq ▸ htaOk0
                  have htaWs := hs01.letsEq ▸ htaWs0
                  have hinfArg := hs01.limEq ▸ hs01.letsEq ▸ hinfArg0
                  have hde := ih.defeq d true ta p.ty st2 hdLe hi2 (hs02.limEq.trans hlim)
                    (hs02.limEq ▸ hs02.letsEq ▸ htaOk) (hs02.limEq ▸ hs02.letsEq ▸ htyOk)
                    (hs02.letsEq ▸ htaWs) (hs02.letsEq ▸ htyWs)
                  cases hrd : nbeDefEq fuel taskCtx d true ta p.ty st2 with
                  | err st3 =>
                    dsimp only; obtain ⟨hi3, hs3⟩ := hde.2 st3 hrd
                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs02.trans hs3⟩⟩
                  | ok okD st3 =>
                    obtain ⟨hi3, hs3, hdeSem⟩ := hde.1 okD st3 hrd
                    have hs03 := hs02.trans hs3
                    cases okD with
                    | false =>
                      dsimp only
                      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs03⟩⟩
                    | true =>
                      dsimp only
                      have hdeE := hs02.limEq ▸ hs02.letsEq ▸ hdeSem rfl
                      have hfaInf : Infer (envAt st.taskLimit) .io d (.app f (expandLets st.lets arg.toExpr))
                          ((expandLets st.lets p.body.toExpr).instantiateList ([arg].map (fun s => expandLets st.lets s.toExpr)) 0) := by
                        rw [← hinst1]
                        exact .app hinfF hredW hinfArg hdeE
                      have hrec := ih.inferIOAppSpine d (.app f (expandLets st.lets arg.toExpr)) p.body [arg] rest st3
                        hdLe hi3 (hs03.limEq.trans hlim) (hs03.limEq ▸ hs03.letsEq ▸ hbdOk) (hs03.letsEq ▸ hbdWs)
                        (fun s hs => hs03.limEq ▸ hs03.letsEq ▸ harg1Ok s hs)
                        (fun a ha => hs03.limEq ▸ hs03.letsEq ▸ hrestOk a ha) harg1Cl
                        (hs03.limEq ▸ hs03.letsEq ▸ hfaInf)
                      exact ⟨fun out st' h => by
                        obtain ⟨hi', hs', hoOk, hoWs, hinfOut⟩ := hrec.1 out st' h
                        exact ⟨hi', hs03.trans hs', hs03.limEq ▸ hs03.letsEq ▸ hoOk, hs03.letsEq ▸ hoWs,
                          hs03.limEq ▸ hs03.letsEq ▸ hinfOut⟩,
                        fun st' h => by obtain ⟨hi', hs'⟩ := hrec.2 st' h; exact ⟨hi', hs03.trans hs'⟩⟩
    · rw [ite_eq_right hbb]
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩

/-! ### 26. `nbeInferIOForallTele` -/

private theorem nbeInferIOForallTele_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (e : HExpr .anon) (fvsRev : List (HExpr .anon)) (st : NbEWorkerState) :
    nbeInferIOForallTele (fuel + 1) ctx depth e fvsRev st =
    let closedHit : Option Level :=
      if !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
          hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) depth then
        match st.inferIOC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some (.sort _ _ v) => some v
        | _ =>
          match st.inferC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
          | some (.sort _ _ v) => some v
          | _ => none
      else none
    match closedHit with
    | some v => .ok v (Level.zeronessOf v) st
    | none =>
      match hExprAsForall? e with
      | some p =>
        if !Nat.blt depth nbeLetFVarBase then .err st
        else
          let ⟨ty', st0⟩ := st.instListClosedS p.ty fvsRev 0
          match nbeInferIO fuel ctx depth ty' st0 with
          | .err st1 => .err st1
          | .ok sty st1 =>
            match nbeWhnf fuel ctx depth sty st1 with
            | .err st2 => .err st2
            | .ok wty st2 =>
              match hExprAsSort? wty with
              | none => .err st2
              | some u =>
                let ⟨fv, st2a⟩ := st2.internFVarS depth ty'
                match nbeInferIOForallTele fuel ctx (depth + 1) p.body (fv :: fvsRev) st2a with
                | .err st3 => .err st3
                | .ok v pv st3 =>
                  if pwEqFO pv p.bmeta.pw then .ok (.imax u v) pv st3 else .err st3
      | none =>
        let ⟨e', st0⟩ := st.instListClosedS e fvsRev 0
        match nbeInferIO fuel ctx depth e' st0 with
        | .err st1 => .err st1
        | .ok sb st1 =>
          match nbeWhnf fuel ctx depth sb st1 with
          | .err st2 => .err st2
          | .ok wb st2 =>
            match hExprAsSort? wb with
            | none => .err st2
            | some v => .ok v (Level.zeronessOf v) st2 := rfl

theorem step_nbeInferIOForallTele (htl : NbETimeline ctxF envAt)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d e fvsRev st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets e →
      (expandLets st.lets e.toExpr).wscopedB d = true →
      (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧ (expandLets st.lets s.toExpr).wscopedB d = true) →
      hAllBVarClosed fvsRev = true →
      (∀ u pw st', nbeInferIOForallTele (fuel + 1) taskCtx d e fvsRev st = .ok u pw st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        pw = Level.zeronessOf u ∧
        ∃ sb, Infer (envAt st.taskLimit) .io d
          ((expandLets st.lets e.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0) sb ∧
          Red (envAt st.taskLimit) d sb (.sort u)) ∧
      (∀ st', nbeInferIOForallTele (fuel + 1) taskCtx d e fvsRev st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d e fvsRev st hdLe hinv hlim he hwsE hfvs hfvsCl
  rw [nbeInferIOForallTele_succ]; dsimp only
  have hdLt64 : d < 2 ^ 64 := Nat.lt_of_le_of_lt hdLe (by decide)
  have hfvsC0 : ∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.bvarBound = 0 := fun s hs =>
    ⟨(hfvs s hs).1.1, (hAllBVarClosed_iff (fun x hx => (hfvs x hx).1.1)).mp hfvsCl s hs⟩
  have hhitCheck : ∀ v,
      (if (!hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
          hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) d) = true then
        match st.inferIOC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some (.sort _ _ v) => some v
        | _ =>
          match st.inferC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
          | some (.sort _ _ v) => some v
          | _ => none
      else none) = some v →
      ∃ sb, Infer (envAt st.taskLimit) .io d
        ((expandLets st.lets e.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0) sb ∧
        Red (envAt st.taskLimit) d sb (.sort v) := by
    intro v hget
    by_cases hcond : (!hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
        hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) d) = true
    · rw [ite_eq_left hcond] at hget
      simp only [Bool.and_eq_true] at hcond
      have hbb0 : e.toExpr.bvarBound = 0 := he.1.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hcond.1.1.2
      have hnoE := hcond.1.2
      have hexpE := expandLets_of_hHasNoLetFVar st.lets he.1 hnoE
      have hfvD : fvarBoundDeep (expandLets st.lets e.toExpr) ≤ d := by
        rw [hexpE, ← he.1.fvarBound_eq]; exact Nat.le_of_ble_eq_true hcond.2
      have hinstEq : (expandLets st.lets e.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0 =
          expandLets st.lets e.toExpr :=
        instantiateList_of_bvarBound_zero_3 _ 0 (by rw [hexpE]; exact hbb0)
      rw [hinstEq]
      have hfromC : (match st.inferC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
          | some (.sort _ _ v) => some v
          | _ => none) = some v →
          ∃ sb, Infer (envAt st.taskLimit) .io d (expandLets st.lets e.toExpr) sb ∧
            Red (envAt st.taskLimit) d sb (.sort v) := by
        intro hc
        cases h2 : st.inferC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | none => rw [h2] at hc; exact nomatch hc
        | some r2 =>
          rw [h2] at hc
          cases r2 with
          | sort _ _ u2 =>
            dsimp only at hc; obtain rfl := Option.some.inj hc
            have hinf := (NbEWorkerInv.inferCache_hit htl hinv hinv.inferOk he.1 hdLt64 hfvD h2).2.2.1.toIO
            rw [HExpr.toExpr, expandLets_sort] at hinf
            exact ⟨.sort u2, hinf, .refl⟩
          | _ => exact nomatch hc
      cases h1 : st.inferIOC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
      | none => rw [h1] at hget; exact hfromC hget
      | some r1 =>
        rw [h1] at hget
        cases r1 with
        | sort _ _ u1 =>
          dsimp only at hget; obtain rfl := Option.some.inj hget
          have hinf := (NbEWorkerInv.inferCache_hit htl hinv hinv.inferIOOk he.1 hdLt64 hfvD h1).2.2.1
          rw [HExpr.toExpr, expandLets_sort] at hinf
          exact ⟨.sort u1, hinf, .refl⟩
        | _ => exact hfromC hget
    · rw [ite_eq_right hcond] at hget; exact nomatch hget
  cases hhit : (if (!hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
      hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) d) = true then
      match st.inferIOC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
      | some (.sort _ _ v) => some v
      | _ =>
        match st.inferC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some (.sort _ _ v) => some v
        | _ => none
    else none) with
  | some v =>
    dsimp only
    have hsem := hhitCheck v hhit
    exact ⟨fun u pw st' h => by obtain ⟨rfl, rfl, rfl⟩ := NbELvlPwRes.ok.inj h.symm; exact ⟨hinv, .refl _, rfl, hsem⟩,
           fun _ h => nomatch h⟩
  | none =>
    dsimp only
    cases hfa : hExprAsForall? e with
    | some p =>
      dsimp only
      obtain ⟨hh, mm, rfl⟩ := hExprAsForall?_eq_some_3 hfa
      by_cases hdb : (!Nat.blt d nbeLetFVarBase) = true
      · rw [ite_eq_left hdb]
        exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
      · rw [ite_eq_right hdb]
        have hdLt : d < nbeLetFVarBase := by
          cases hb : Nat.blt d nbeLetFVarBase with
          | true => exact nat_lt_of_blt_eq_true_nbe hb
          | false => simp [hb] at hdb
        have htyCr : (expandLets st.lets p.ty.toExpr).constsResolve (envAt st.taskLimit) = true := by
          have h0 := he.2.2; rw [HExpr.toExpr, expandLets_forallE, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.1
        have hbdCr : (expandLets st.lets p.body.toExpr).constsResolve (envAt st.taskLimit) = true := by
          have h0 := he.2.2; rw [HExpr.toExpr, expandLets_forallE, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.2
        have htyWs : (expandLets st.lets p.ty.toExpr).wscopedB d = true := by
          rw [HExpr.toExpr, expandLets_forallE, Expr.wscopedB, Bool.and_eq_true] at hwsE; exact hwsE.1
        have hbdWs : (expandLets st.lets p.body.toExpr).wscopedB d = true := by
          rw [HExpr.toExpr, expandLets_forallE, Expr.wscopedB, Bool.and_eq_true] at hwsE; exact hwsE.2
        have htyOk : NbEExprOk (envAt st.taskLimit) st.lets p.ty := ⟨he.1.inv_forallE.1, he.2.1.1, htyCr⟩
        have hbdOk : NbEExprOk (envAt st.taskLimit) st.lets p.body := ⟨he.1.inv_forallE.2, he.2.1.2, hbdCr⟩
        have hilSp := NbEWorkerState.instListClosedS_spec hinv (d := 0) htyOk.1 hfvsC0
        have hilLets := st.instListClosedS_letsEq p.ty fvsRev 0
        cases hr0 : st.instListClosedS p.ty fvsRev 0 with
        | mk ty' st0 =>
          rw [hr0] at hilSp hilLets; dsimp only at hilSp hilLets ⊢
          have hs0 := NbERedStep.ofLetsEq hilSp.2.2.2 hilLets
          have hty'Exp : expandLets st.lets ty'.toExpr =
              (expandLets st.lets p.ty.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
            rw [hilSp.2.1]
            exact expandLets_instList_closed_3 hinv.letsInv
              (fun s hs => ⟨(hfvs s hs).1.2.1, (hfvsC0 s hs).2⟩) _ 0
          have hty'Bel : ty'.toExpr.letsBelow st.lets.count.toNat := by
            rw [hilSp.2.1]
            exact instantiateList_letsBelow
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1)
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvsC0 s hs).2)
              0 htyOk.2.1
          have hty'Cr : (expandLets st.lets ty'.toExpr).constsResolve (envAt st.taskLimit) = true := by
            rw [hty'Exp]
            exact constsResolve_instantiateList _ _ 0 htyCr (fun y hy => by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.2)
          have hty'Ws : (expandLets st.lets ty'.toExpr).wscopedB d = true := by
            rw [hty'Exp]
            exact wscopedB_instantiateList 0 htyWs (fun y hy => by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2)
          have hty'Ok : NbEExprOk (envAt st.taskLimit) st.lets ty' := ⟨hilSp.1, hty'Bel, hty'Cr⟩
          have hinfT := ih.inferIO d ty' st0 hdLe hilSp.2.2.1 (hs0.limEq.trans hlim)
            (hs0.limEq ▸ hs0.letsEq ▸ hty'Ok) (hs0.letsEq ▸ hty'Ws)
          cases hr1 : nbeInferIO fuel taskCtx d ty' st0 with
          | err st1 =>
            dsimp only; obtain ⟨hi1, hs1⟩ := hinfT.2 st1 hr1
            exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h.symm; exact ⟨hi1, hs0.trans hs1⟩⟩
          | ok sty st1 =>
            dsimp only; obtain ⟨hi1, hs1, hstyOk0, hstyWs0, hinfTy0⟩ := hinfT.1 sty st1 hr1
            have hs01 := hs0.trans hs1
            have hw := ih.whnf d sty st1 hdLe hi1 (hs01.limEq.trans hlim)
              (hs1.limEq ▸ hs1.letsEq ▸ hstyOk0) (hs1.letsEq ▸ hstyWs0)
            cases hr2 : nbeWhnf fuel taskCtx d sty st1 with
            | err st2 =>
              dsimp only; obtain ⟨hi2, hs2⟩ := hw.2 st2 hr2
              exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h.symm; exact ⟨hi2, hs01.trans hs2⟩⟩
            | ok wty st2 =>
              dsimp only; obtain ⟨hi2, hs2, _, _, hredTy0⟩ := hw.1 wty st2 hr2
              have hs02 := hs01.trans hs2
              cases hsu : hExprAsSort? wty with
              | none =>
                dsimp only
                exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h.symm; exact ⟨hi2, hs02⟩⟩
              | some u =>
                dsimp only
                have hwtyEq := hExprAsSort?_eq_some_3 hsu
                have hfvSp := NbEWorkerState.internFVarS_spec hi2 d hilSp.1
                have hfvLets := st2.internFVarS_letsEq d ty'
                cases hrF : st2.internFVarS d ty' with
                | mk fv st2a =>
                  rw [hrF] at hfvSp hfvLets; dsimp only at hfvSp hfvLets ⊢
                  have hs2a := NbERedStep.ofLetsEq hfvSp.2.2.2 hfvLets
                  have hs02a := hs02.trans hs2a
                  have hfvWf : fv.Wf := hfvSp.1
                  have hfvRaw : fv.toExpr = .fvar d ty'.toExpr := hfvSp.2.1
                  have hfvExp : expandLets st.lets fv.toExpr = .fvar d (expandLets st.lets ty'.toExpr) := by
                    rw [hfvRaw, expandLets_fvar_of_getVal_none st.lets (expandLets_getVal_none_of_lt_base st.lets hdLt)]
                  have hfvBel : fv.toExpr.letsBelow st.lets.count.toNat := by
                    rw [hfvRaw]; exact ⟨fun hge => absurd hdLt (Nat.not_lt_of_ge hge), hty'Bel⟩
                  have hfvCr : (expandLets st.lets fv.toExpr).constsResolve (envAt st.taskLimit) = true := by
                    rw [hfvExp]; exact hty'Cr
                  have hfvWs : (expandLets st.lets fv.toExpr).wscopedB (d + 1) = true := by
                    rw [hfvExp]; simp only [Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq]
                    exact ⟨Nat.lt_succ_self d, hty'Ws⟩
                  have hfvOk : NbEExprOk (envAt st.taskLimit) st.lets fv := ⟨hfvWf, hfvBel, hfvCr⟩
                  have hfvCl : hAllBVarClosed (fv :: fvsRev) = true := by
                    unfold hAllBVarClosed
                    have hbb0 : fv.bvarBound = 0 := by rw [hfvWf.bvarBound_eq, hfvRaw]; rfl
                    simp [hbb0, hfvsCl]
                  have hfvs' : ∀ s ∈ fv :: fvsRev,
                      NbEExprOk (envAt st2a.taskLimit) st2a.lets s ∧
                      (expandLets st2a.lets s.toExpr).wscopedB (d + 1) = true := fun s hs => by
                    rw [hs02a.limEq, hs02a.letsEq]
                    rcases List.mem_cons.mp hs with rfl | hm
                    · exact ⟨hfvOk, hfvWs⟩
                    · exact ⟨(hfvs s hm).1, wscopedB_mono (Nat.le_succ d) (hfvs s hm).2⟩
                  have hrec := ih.inferIOForallTele (d + 1) p.body (fv :: fvsRev) st2a hdLt
                    hfvSp.2.2.1 (hs02a.limEq.trans hlim) (hs02a.limEq ▸ hs02a.letsEq ▸ hbdOk)
                    (hs02a.letsEq ▸ wscopedB_mono (Nat.le_succ d) hbdWs) hfvs' hfvCl
                  cases hr3 : nbeInferIOForallTele fuel taskCtx (d + 1) p.body (fv :: fvsRev) st2a with
                  | err st3 =>
                    dsimp only; obtain ⟨hi3, hs3⟩ := hrec.2 st3 hr3
                    exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h.symm; exact ⟨hi3, hs02a.trans hs3⟩⟩
                  | ok v pv st3 =>
                    dsimp only; obtain ⟨hi3, hs3, hpvEq, sb, hinfSb0, hredSb0⟩ := hrec.1 v pv st3 hr3
                    have hs03 := hs02a.trans hs3
                    by_cases hpw : pwEqFO pv p.bmeta.pw = true
                    · rw [ite_eq_left hpw]
                      have hpvB : Level.zeronessOf v = p.bmeta.pw := by
                        rw [← hpvEq]; exact beq_iff_eq.mp (pwEqFO_eq pv p.bmeta.pw ▸ hpw)
                      have hinfTy : Infer (envAt st.taskLimit) .io d
                          ((expandLets st.lets p.ty.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
                          (expandLets st.lets sty.toExpr) := by
                        rw [← hty'Exp]; exact hs0.limEq ▸ hs0.letsEq ▸ hinfTy0
                      have hredTy : Red (envAt st.taskLimit) d (expandLets st.lets sty.toExpr) (.sort u) := by
                        have h0 := hs01.limEq ▸ hs01.letsEq ▸ hredTy0
                        rw [hwtyEq, expandLets_sort] at h0; exact h0
                      have hinfSb : Infer (envAt st.taskLimit) .io (d + 1)
                          (((expandLets st.lets p.body.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 1).instantiate1
                            (.fvar d ((expandLets st.lets p.ty.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0)) 0) sb := by
                        have h0 := hs02a.limEq ▸ hs02a.letsEq ▸ hinfSb0
                        rw [List.map_cons, hfvExp, hty'Exp, Expr.instantiateList_cons] at h0; exact h0
                      have hredSb : Red (envAt st.taskLimit) (d + 1) sb (.sort v) :=
                        hs02a.limEq ▸ hredSb0
                      exact ⟨fun u' pw' st' h => by
                        obtain ⟨rfl, rfl, rfl⟩ := NbELvlPwRes.ok.inj h.symm
                        refine ⟨hi3, hs03, by rw [hpvEq]; rfl, .sort (.imax u v), ?_, .refl⟩
                        rw [HExpr.toExpr, expandLets_forallE, Expr.instantiateList.eq_def]; dsimp only
                        exact .forallE hinfTy hredTy hinfSb hredSb hpvB,
                        fun _ h => nomatch h⟩
                    · rw [ite_eq_right hpw]
                      exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h.symm; exact ⟨hi3, hs03⟩⟩
    | none =>
      dsimp only
      have hilSp := NbEWorkerState.instListClosedS_spec hinv (d := 0) he.1 hfvsC0
      have hilLets := st.instListClosedS_letsEq e fvsRev 0
      cases hr0 : st.instListClosedS e fvsRev 0 with
      | mk e' st0 =>
        rw [hr0] at hilSp hilLets; dsimp only at hilSp hilLets ⊢
        have hs0 := NbERedStep.ofLetsEq hilSp.2.2.2 hilLets
        have he'Exp : expandLets st.lets e'.toExpr =
            (expandLets st.lets e.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
          rw [hilSp.2.1]
          exact expandLets_instList_closed_3 hinv.letsInv
            (fun s hs => ⟨(hfvs s hs).1.2.1, (hfvsC0 s hs).2⟩) _ 0
        have he'Bel : e'.toExpr.letsBelow st.lets.count.toNat := by
          rw [hilSp.2.1]
          exact instantiateList_letsBelow
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1)
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvsC0 s hs).2)
            0 he.2.1
        have he'Cr : (expandLets st.lets e'.toExpr).constsResolve (envAt st.taskLimit) = true := by
          rw [he'Exp]
          exact constsResolve_instantiateList _ _ 0 he.2.2 (fun y hy => by
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.2)
        have he'Ws : (expandLets st.lets e'.toExpr).wscopedB d = true := by
          rw [he'Exp]
          exact wscopedB_instantiateList 0 hwsE (fun y hy => by
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2)
        have he'Ok : NbEExprOk (envAt st.taskLimit) st.lets e' := ⟨hilSp.1, he'Bel, he'Cr⟩
        have hinfE := ih.inferIO d e' st0 hdLe hilSp.2.2.1 (hs0.limEq.trans hlim)
          (hs0.limEq ▸ hs0.letsEq ▸ he'Ok) (hs0.letsEq ▸ he'Ws)
        cases hr1 : nbeInferIO fuel taskCtx d e' st0 with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hinfE.2 st1 hr1
          exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h.symm; exact ⟨hi1, hs0.trans hs1⟩⟩
        | ok sb st1 =>
          dsimp only; obtain ⟨hi1, hs1, hsbOk0, hsbWs0, hinfSb0⟩ := hinfE.1 sb st1 hr1
          have hs01 := hs0.trans hs1
          have hw := ih.whnf d sb st1 hdLe hi1 (hs01.limEq.trans hlim)
            (hs1.limEq ▸ hs1.letsEq ▸ hsbOk0) (hs1.letsEq ▸ hsbWs0)
          cases hr2 : nbeWhnf fuel taskCtx d sb st1 with
          | err st2 =>
            dsimp only; obtain ⟨hi2, hs2⟩ := hw.2 st2 hr2
            exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h.symm; exact ⟨hi2, hs01.trans hs2⟩⟩
          | ok wb st2 =>
            dsimp only; obtain ⟨hi2, hs2, _, _, hredSb0⟩ := hw.1 wb st2 hr2
            have hs02 := hs01.trans hs2
            cases hsu : hExprAsSort? wb with
            | none =>
              dsimp only
              exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h.symm; exact ⟨hi2, hs02⟩⟩
            | some v =>
              dsimp only
              have hwbEq := hExprAsSort?_eq_some_3 hsu
              exact ⟨fun u' pw' st' h => by
                obtain ⟨rfl, rfl, rfl⟩ := NbELvlPwRes.ok.inj h.symm
                refine ⟨hi2, hs02, rfl, expandLets st.lets sb.toExpr, ?_, ?_⟩
                · rw [← he'Exp]; exact hs0.limEq ▸ hs0.letsEq ▸ hinfSb0
                · have h0 := hs01.limEq ▸ hs01.letsEq ▸ hredSb0
                  rw [hwbEq, expandLets_sort] at h0; exact h0,
                fun _ h => nomatch h⟩

/-! ### 27. `nbeInferIOLamTele` -/

private theorem nbeInferIOLamTele_succ (ctx : FinalHEnv .anon) (baseDepth k : Nat)
    (e : HExpr .anon) (fvsRev : List (HExpr .anon)) (st : NbEWorkerState) :
    nbeInferIOLamTele (fuel + 1) ctx baseDepth k e fvsRev st =
    let closedHit : Option (HExpr .anon) :=
      if !Nat.beq k 0 && !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
          hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) baseDepth then
        match st.inferIOC.get? e baseDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => some hit
        | none => st.inferC.get? e baseDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
      else none
    match closedHit with
    | some hit => .ok hit st
    | none =>
      match hExprAsLam? e with
      | none => .err st
      | some p =>
        let curDepth := baseDepth + k
        if !Nat.blt curDepth nbeLetFVarBase then .err st
        else
          let ⟨ty', st00⟩ := st.instListClosedS p.ty fvsRev 0
          let ⟨fv, st0⟩ := st00.internFVarS curDepth ty'
          let fvsRev' := fv :: fvsRev
          match hLamPw p.body with
          | some pwI =>
            if pwEqFO p.bmeta.pw pwI then
              match nbeInferIOLamTele fuel ctx baseDepth (k + 1) p.body fvsRev' st0 with
              | .err st1 => .err st1
              | .ok resBody st1 =>
                let ⟨res, st2⟩ := st1.internForallES p.ty resBody p.bmeta
                .ok res st2
            else .err st0
          | none =>
            let ⟨bOpen, st0a⟩ := st0.instListClosedS p.body fvsRev' 0
            match nbeInferIO fuel ctx (curDepth + 1) bOpen st0a with
            | .err st1 => .err st1
            | .ok bt st1 =>
              match (if hHasNoLetFVar bt then hTypeSortPW ctx bt else none) with
              | some pw =>
                if pwEqFO pw p.bmeta.pw then
                  let ⟨bAbs, st2⟩ := st1.abstractRangeS bt baseDepth (k + 1) 0
                  let ⟨res, st3⟩ := st2.internForallES p.ty bAbs p.bmeta
                  .ok res st3
                else .err st1
              | none =>
                match nbeInferIO fuel ctx (curDepth + 1) bt st1 with
                | .err st2 => .err st2
                | .ok btt st2 =>
                  match nbeWhnf fuel ctx (curDepth + 1) btt st2 with
                  | .err st3 => .err st3
                  | .ok wb st3 =>
                    match hExprAsSort? wb with
                    | none => .err st3
                    | some vb =>
                      if pwEqFO (Level.zeronessOf vb) p.bmeta.pw then
                        let ⟨bAbs, st4⟩ := st3.abstractRangeS bt baseDepth (k + 1) 0
                        let ⟨res, st5⟩ := st4.internForallES p.ty bAbs p.bmeta
                        .ok res st5
                      else .err st3 := rfl

theorem step_nbeInferIOLamTele (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ baseDepth k e fvsRev st, baseDepth + k ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets e →
      hHasNoLetFVar e = true →
      (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        (expandLets st.lets s.toExpr).wscopedB (baseDepth + k) = true) →
      fvsRev.length = k →
      Ix.Kernel.IsFvarChain baseDepth (fvsRev.map (fun s => expandLets st.lets s.toExpr)) →
      e.toExpr.wscopedB baseDepth = true → e.toExpr.bvarBound ≤ k →
      (∀ res st', nbeInferIOLamTele (fuel + 1) taskCtx baseDepth k e fvsRev st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st.lets res ∧
        (expandLets st.lets res.toExpr).wscopedB baseDepth = true ∧
        ∃ rawTy, Infer (envAt st.taskLimit) .io (baseDepth + k)
          (e.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0) rawTy ∧
          expandLets st.lets res.toExpr = rawTy.abstractRange baseDepth k 0) ∧
      (∀ st', nbeInferIOLamTele (fuel + 1) taskCtx baseDepth k e fvsRev st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro baseDepth k e fvsRev st hbkLe hinv hlim he hnoE hfvs hlen hchain hwsE hbbE
  have htc' := htc st hlim
  rw [nbeInferIOLamTele_succ]; dsimp only
  have hbaseLeB : baseDepth ≤ nbeLetFVarBase := by omega
  have hbaseLt64 : baseDepth < 2 ^ 64 := Nat.lt_of_le_of_lt hbaseLeB (by decide)
  have hexpE : expandLets st.lets e.toExpr = e.toExpr := expandLets_of_hHasNoLetFVar st.lets he.1 hnoE
  have hfvsC0 : ∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.bvarBound = 0 := fun s hs =>
    ⟨(hfvs s hs).1.1, bvarBound_zero_of_isFvarChain hchain (fun x hx => ⟨(hfvs x hx).1.1, (hfvs x hx).1.2.1⟩) s hs⟩
  have hhitCheck : ∀ hit,
      (if (!Nat.beq k 0 && !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
          hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) baseDepth) = true then
        match st.inferIOC.get? e baseDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => some hit
        | none => st.inferC.get? e baseDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
      else none) = some hit →
      NbEExprOk (envAt st.taskLimit) st.lets hit ∧
      (expandLets st.lets hit.toExpr).wscopedB baseDepth = true ∧
      ∃ rawTy, Infer (envAt st.taskLimit) .io (baseDepth + k)
        (e.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0) rawTy ∧
        expandLets st.lets hit.toExpr = rawTy.abstractRange baseDepth k 0 := by
    intro hit hget
    by_cases hcond : (!Nat.beq k 0 && !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
        hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) baseDepth) = true
    · rw [ite_eq_left hcond] at hget
      simp only [Bool.and_eq_true] at hcond
      have hbb0 : e.toExpr.bvarBound = 0 := he.1.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hcond.1.1.2
      have hfvB : fvarBoundDeep (expandLets st.lets e.toExpr) ≤ baseDepth := by
        rw [hexpE, ← he.1.fvarBound_eq]; exact Nat.le_of_ble_eq_true hcond.2
      have hinstEq : e.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0 = e.toExpr :=
        instantiateList_of_bvarBound_zero_3 _ 0 hbb0
      have hres : hit.Wf ∧ hit.toExpr.letsBelow st.lets.count.toNat ∧
          Infer (envAt st.taskLimit) .io baseDepth (expandLets st.lets e.toExpr) (expandLets st.lets hit.toExpr) ∧
          fvarBoundDeep (expandLets st.lets hit.toExpr) ≤ baseDepth ∧
          (expandLets st.lets hit.toExpr).wscopedB baseDepth = true ∧
          (expandLets st.lets hit.toExpr).constsResolve (envAt st.taskLimit) = true := by
        cases h1 : st.inferIOC.get? e baseDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some r1 =>
          rw [h1] at hget; obtain rfl := Option.some.inj hget
          have hr := NbEWorkerInv.inferCache_hit htl hinv hinv.inferIOOk he.1 hbaseLt64 hfvB h1
          exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.2⟩
        | none =>
          rw [h1] at hget
          have hr := NbEWorkerInv.inferCache_hit htl hinv hinv.inferOk he.1 hbaseLt64 hfvB hget
          exact ⟨hr.1, hr.2.1, hr.2.2.1.toIO, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.2⟩
      obtain ⟨hW, hBel, hInf, hFvH, hWsH, hCrH⟩ := hres
      have hinfLift : Infer (envAt st.taskLimit) .io (baseDepth + k) e.toExpr (expandLets st.lets hit.toExpr) := by
        rw [hexpE] at hInf hfvB
        exact Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed st.taskLimit) (Nat.le_add_right baseDepth k) hfvB hFvH hInf
      exact ⟨⟨hW, hBel, hCrH⟩, hWsH, expandLets st.lets hit.toExpr, by rw [hinstEq]; exact hinfLift,
        (abstractRange_eq_self_of_fvarBoundDeep_le_3 _ 0 hFvH).symm⟩
    · rw [ite_eq_right hcond] at hget; exact nomatch hget
  cases hhit : (if (!Nat.beq k 0 && !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
      hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) baseDepth) = true then
      match st.inferIOC.get? e baseDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
      | some hit => some hit
      | none => st.inferC.get? e baseDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
    else none) with
  | some hit =>
    dsimp only
    obtain ⟨hOk, hWs, hRaw⟩ := hhitCheck hit hhit
    exact ⟨fun res st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hinv, .refl _, hOk, hWs, hRaw⟩,
           fun _ h => nomatch h⟩
  | none =>
    dsimp only
    cases hlam : hExprAsLam? e with
    | none =>
      dsimp only
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
    | some p =>
      dsimp only
      obtain ⟨hh, mm, rfl⟩ := hExprAsLam?_eq_some_3 hlam
      by_cases hdb : (!Nat.blt (baseDepth + k) nbeLetFVarBase) = true
      · rw [ite_eq_left hdb]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
      · rw [ite_eq_right hdb]
        have hcurLt : baseDepth + k < nbeLetFVarBase := by
          cases hb : Nat.blt (baseDepth + k) nbeLetFVarBase with
          | true => exact nat_lt_of_blt_eq_true_nbe hb
          | false => simp [hb] at hdb
        have htyW := he.1.inv_lam.1
        have hbdW := he.1.inv_lam.2
        have hnoSub : hHasNoLetFVar p.ty = true ∧ hHasNoLetFVar p.body = true := by
          unfold hHasNoLetFVar at hnoE ⊢
          rw [he.1.fvarBound_eq, HExpr.toExpr, fvarBoundDeep] at hnoE
          have hle := Nat.le_of_ble_eq_true hnoE
          rw [htyW.fvarBound_eq, hbdW.fvarBound_eq]
          exact ⟨Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_max_left _ _) hle),
                 Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_max_right _ _) hle)⟩
        have hexpTy : expandLets st.lets p.ty.toExpr = p.ty.toExpr := expandLets_of_hHasNoLetFVar st.lets htyW hnoSub.1
        have hexpBd : expandLets st.lets p.body.toExpr = p.body.toExpr := expandLets_of_hHasNoLetFVar st.lets hbdW hnoSub.2
        have htyCr : (expandLets st.lets p.ty.toExpr).constsResolve (envAt st.taskLimit) = true := by
          have h0 := he.2.2; rw [HExpr.toExpr, expandLets_lam, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.1
        have hbdCr : (expandLets st.lets p.body.toExpr).constsResolve (envAt st.taskLimit) = true := by
          have h0 := he.2.2; rw [HExpr.toExpr, expandLets_lam, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.2
        simp only [HExpr.toExpr, Expr.wscopedB, Bool.and_eq_true] at hwsE
        simp only [HExpr.toExpr, Expr.bvarBound, Nat.max_le] at hbbE
        have htyOk : NbEExprOk (envAt st.taskLimit) st.lets p.ty := ⟨htyW, he.2.1.1, htyCr⟩
        have hbdOk : NbEExprOk (envAt st.taskLimit) st.lets p.body := ⟨hbdW, he.2.1.2, hbdCr⟩
        have hfvTyLe : p.ty.toExpr.fvarRange ≤ baseDepth :=
          Nat.le_trans (fvarRange_le_fvarBoundDeep _) (fvarBoundDeep_le_of_wscopedB hwsE.1)
        have hdom : (p.ty.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0).abstractRange baseDepth k 0 = p.ty.toExpr := by
          have hlm : (fvsRev.map (fun s => expandLets st.lets s.toExpr)).length = k := by rw [List.length_map, hlen]
          rw [← hlm]
          exact abstractRange_instantiateList_fvarChain hchain p.ty.toExpr 0 hfvTyLe (by omega)
        have hilSp := NbEWorkerState.instListClosedS_spec hinv (d := 0) htyW hfvsC0
        have hilLets := st.instListClosedS_letsEq p.ty fvsRev 0
        cases hr00 : st.instListClosedS p.ty fvsRev 0 with
        | mk ty' st00 =>
          rw [hr00] at hilSp hilLets; dsimp only at hilSp hilLets ⊢
          have hs00 := NbERedStep.ofLetsEq hilSp.2.2.2 hilLets
          have hty'Exp : expandLets st.lets ty'.toExpr =
              p.ty.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
            rw [hilSp.2.1, expandLets_instList_closed_3 hinv.letsInv
              (fun s hs => ⟨(hfvs s hs).1.2.1, (hfvsC0 s hs).2⟩) _ 0, hexpTy]
          have hty'Bel : ty'.toExpr.letsBelow st.lets.count.toNat := by
            rw [hilSp.2.1]
            exact instantiateList_letsBelow
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1)
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvsC0 s hs).2)
              0 htyOk.2.1
          have hty'Cr : (expandLets st.lets ty'.toExpr).constsResolve (envAt st.taskLimit) = true := by
            rw [hty'Exp, ← hexpTy]
            exact constsResolve_instantiateList _ _ 0 htyCr (fun y hy => by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.2)
          have hty'Ws : (expandLets st.lets ty'.toExpr).wscopedB (baseDepth + k) = true := by
            rw [hty'Exp]
            exact wscopedB_instantiateList 0 (wscopedB_mono (Nat.le_add_right baseDepth k) hwsE.1) (fun y hy => by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2)
          have hfvSp := NbEWorkerState.internFVarS_spec hilSp.2.2.1 (baseDepth + k) hilSp.1
          have hfvLets := st00.internFVarS_letsEq (baseDepth + k) ty'
          cases hr0 : st00.internFVarS (baseDepth + k) ty' with
          | mk fv st0 =>
            rw [hr0] at hfvSp hfvLets; dsimp only at hfvSp hfvLets ⊢
            have hs0a := NbERedStep.ofLetsEq hfvSp.2.2.2 hfvLets
            have hs0 := hs00.trans hs0a
            have hfvWf : fv.Wf := hfvSp.1
            have hfvRaw : fv.toExpr = .fvar (baseDepth + k) ty'.toExpr := hfvSp.2.1
            have hfvExp : expandLets st.lets fv.toExpr = .fvar (baseDepth + k) (expandLets st.lets ty'.toExpr) := by
              rw [hfvRaw, expandLets_fvar_of_getVal_none st.lets (expandLets_getVal_none_of_lt_base st.lets hcurLt)]
            have hfvBel : fv.toExpr.letsBelow st.lets.count.toNat := by
              rw [hfvRaw]; exact ⟨fun hge => absurd hcurLt (Nat.not_lt_of_ge hge), hty'Bel⟩
            have hfvCr : (expandLets st.lets fv.toExpr).constsResolve (envAt st.taskLimit) = true := by
              rw [hfvExp]; exact hty'Cr
            have hfvWs : (expandLets st.lets fv.toExpr).wscopedB (baseDepth + (k + 1)) = true := by
              rw [hfvExp]; simp only [Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by omega, hty'Ws⟩
            have hfvOk : NbEExprOk (envAt st.taskLimit) st.lets fv := ⟨hfvWf, hfvBel, hfvCr⟩
            have hfvs' : ∀ s ∈ fv :: fvsRev,
                NbEExprOk (envAt st.taskLimit) st.lets s ∧
                (expandLets st.lets s.toExpr).wscopedB (baseDepth + (k + 1)) = true := fun s hs => by
              rcases List.mem_cons.mp hs with rfl | hm
              · exact ⟨hfvOk, hfvWs⟩
              · exact ⟨(hfvs s hm).1, wscopedB_mono (by omega) (hfvs s hm).2⟩
            have hlen' : (fv :: fvsRev).length = k + 1 := by simp [hlen]
            have hchain' : Ix.Kernel.IsFvarChain baseDepth ((fv :: fvsRev).map (fun s => expandLets st.lets s.toExpr)) := by
              simp only [List.map_cons, hfvExp]
              exact ⟨⟨_, by rw [List.length_map, hlen]⟩, hchain⟩
            cases hlpw : hLamPw p.body with
            | some pwI =>
              dsimp only
              rw [hLamPw_eq] at hlpw
              have hlpw' : (p.body.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 1).lamPw = some pwI :=
                (lamPw_instantiateList_fvarChain hchain p.body.toExpr 1).trans hlpw
              by_cases hpw : pwEqFO p.bmeta.pw pwI = true
              · rw [ite_eq_left hpw]
                have hrec := ih.inferIOLamTele baseDepth (k + 1) p.body (fv :: fvsRev) st0
                  (by omega) hfvSp.2.2.1 (hs0.limEq.trans hlim)
                  (hs0.limEq ▸ hs0.letsEq ▸ hbdOk) hnoSub.2
                  (fun s hs => hs0.limEq ▸ hs0.letsEq ▸ hfvs' s hs)
                  hlen' (hs0.letsEq ▸ hchain') hwsE.2 (by omega)
                cases hr1 : nbeInferIOLamTele fuel taskCtx baseDepth (k + 1) p.body (fv :: fvsRev) st0 with
                | err st1 =>
                  dsimp only; obtain ⟨hi1, hs1⟩ := hrec.2 st1 hr1
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs0.trans hs1⟩⟩
                | ok resBody st1 =>
                  dsimp only; obtain ⟨hi1, hs1, hrbOk0, hrbWs0, bt, hbt0, hrbEq0⟩ := hrec.1 resBody st1 hr1
                  have hs01 := hs0.trans hs1
                  have hrbOk := hs0.limEq ▸ hs0.letsEq ▸ hrbOk0
                  have hrbWs := hs0.letsEq ▸ hrbWs0
                  have hbt := hs0.limEq ▸ hs0.letsEq ▸ hbt0
                  have hrbEq := hs0.letsEq ▸ hrbEq0
                  have hifSp := NbEWorkerState.internForallES_spec hi1 htyW hrbOk.1 p.bmeta
                  have hifLets := st1.internForallES_letsEq p.ty resBody p.bmeta
                  cases hr2 : st1.internForallES p.ty resBody p.bmeta with
                  | mk res st2 =>
                    rw [hr2] at hifSp hifLets; dsimp only at hifSp hifLets ⊢
                    have hs2 := NbERedStep.ofLetsEq hifSp.2.2.2 hifLets
                    have hs02 := hs01.trans hs2
                    have hresW : res.Wf := hifSp.1
                    have hresRaw : res.toExpr = .forallE p.ty.toExpr resBody.toExpr p.bmeta := hifSp.2.1
                    have hresExp : expandLets st.lets res.toExpr =
                        .forallE p.ty.toExpr (expandLets st.lets resBody.toExpr) p.bmeta := by
                      rw [hresRaw, expandLets_forallE, hexpTy]
                    have hresBel : res.toExpr.letsBelow st.lets.count.toNat := by
                      rw [hresRaw]; exact ⟨htyOk.2.1, hrbOk.2.1⟩
                    have hresCr : (expandLets st.lets res.toExpr).constsResolve (envAt st.taskLimit) = true := by
                      rw [hresExp, Expr.constsResolve, Bool.and_eq_true]; exact ⟨hexpTy ▸ htyCr, hrbOk.2.2⟩
                    have hresWs : (expandLets st.lets res.toExpr).wscopedB baseDepth = true := by
                      rw [hresExp, Expr.wscopedB, Bool.and_eq_true]; exact ⟨hwsE.1, hrbWs⟩
                    simp only [List.map_cons, hfvExp, hty'Exp, Expr.instantiateList_cons] at hbt
                    rw [← Nat.add_assoc] at hbt
                    exact ⟨fun out st' h => by
                      obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
                      refine ⟨hifSp.2.2.1, hs02, ⟨hresW, hresBel, hresCr⟩, hresWs,
                        .forallE (p.ty.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
                          (bt.abstract1 (baseDepth + k) 0) p.bmeta, ?_, ?_⟩
                      · rw [HExpr.toExpr, Expr.instantiateList.eq_def]; dsimp only
                        exact .lam (s := .bvar 0) (u := .zero) (btt := .bvar 0) (v := .zero)
                          (fun h' => nomatch h') (fun h' => nomatch h') hbt
                          (fun pw' h' => by rw [hlpw'] at h'; obtain rfl := Option.some.inj h'; exact beq_iff_eq.mp (pwEqFO_eq p.bmeta.pw pwI ▸ hpw))
                          (fun h' => by rw [hlpw'] at h'; exact nomatch h')
                          (fun h' => by rw [hlpw'] at h'; exact nomatch h')
                          (fun h' => by rw [hlpw'] at h'; exact nomatch h')
                      · rw [hresExp]
                        simp only [Expr.abstractRange, hdom, ← abstractRange_succ bt baseDepth k 0, ← hrbEq],
                      fun _ h => nomatch h⟩
              · rw [ite_eq_right hpw]
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hfvSp.2.2.1, hs0⟩⟩
            | none =>
              dsimp only
              rw [hLamPw_eq] at hlpw
              have hlpw' : (p.body.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 1).lamPw = none :=
                (lamPw_instantiateList_fvarChain hchain p.body.toExpr 1).trans hlpw
              have hfvs'C0 : ∀ s ∈ fv :: fvsRev, s.Wf ∧ s.toExpr.bvarBound = 0 := fun s hs => by
                rcases List.mem_cons.mp hs with rfl | hm
                · exact ⟨hfvWf, by rw [hfvRaw]; rfl⟩
                · exact hfvsC0 s hm
              have hilB := NbEWorkerState.instListClosedS_spec hfvSp.2.2.1 (d := 0) hbdW hfvs'C0
              have hilBLets := st0.instListClosedS_letsEq p.body (fv :: fvsRev) 0
              cases hr0a : st0.instListClosedS p.body (fv :: fvsRev) 0 with
              | mk bOpen st0a =>
                rw [hr0a] at hilB hilBLets; dsimp only at hilB hilBLets ⊢
                have hs0a' := NbERedStep.ofLetsEq hilB.2.2.2 hilBLets
                have hs00a := hs0.trans hs0a'
                have hboExp : expandLets st.lets bOpen.toExpr =
                    p.body.toExpr.instantiateList ((fv :: fvsRev).map (fun s => expandLets st.lets s.toExpr)) 0 := by
                  rw [hilB.2.1, expandLets_instList_closed_3 hinv.letsInv
                    (fun s hs => ⟨(hfvs' s hs).1.2.1, (hfvs'C0 s hs).2⟩) _ 0, hexpBd]
                have hboBel : bOpen.toExpr.letsBelow st.lets.count.toNat := by
                  rw [hilB.2.1]
                  exact instantiateList_letsBelow
                    (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs' s hs).1.2.1)
                    (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs'C0 s hs).2)
                    0 hbdOk.2.1
                have hboCr : (expandLets st.lets bOpen.toExpr).constsResolve (envAt st.taskLimit) = true := by
                  rw [hboExp, ← hexpBd]
                  exact constsResolve_instantiateList _ _ 0 hbdCr (fun y hy => by
                    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs' s hs).1.2.2)
                have hboWs : (expandLets st.lets bOpen.toExpr).wscopedB (baseDepth + k + 1) = true := by
                  rw [hboExp]
                  exact wscopedB_instantiateList 0 (wscopedB_mono (by omega) hwsE.2) (fun y hy => by
                    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs' s hs).2)
                have hboOk : NbEExprOk (envAt st.taskLimit) st.lets bOpen := ⟨hilB.1, hboBel, hboCr⟩
                have hinfB := ih.inferIO (baseDepth + k + 1) bOpen st0a (by omega) hilB.2.2.1
                  (hs00a.limEq.trans hlim) (hs00a.limEq ▸ hs00a.letsEq ▸ hboOk) (hs00a.letsEq ▸ hboWs)
                cases hr1 : nbeInferIO fuel taskCtx (baseDepth + k + 1) bOpen st0a with
                | err st1 =>
                  dsimp only; obtain ⟨hi1, hs1⟩ := hinfB.2 st1 hr1
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs00a.trans hs1⟩⟩
                | ok bt st1 =>
                  dsimp only; obtain ⟨hi1, hs1, hbtOk0, hbtWs0, hinfBt0⟩ := hinfB.1 bt st1 hr1
                  have hs01 := hs00a.trans hs1
                  have hbtOk := hs00a.limEq ▸ hs00a.letsEq ▸ hbtOk0
                  have hbtWs := hs00a.letsEq ▸ hbtWs0
                  have hinfBt : Infer (envAt st.taskLimit) .io (baseDepth + k + 1)
                      (((p.body.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 1).instantiate1
                        (.fvar (baseDepth + k) (p.ty.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0)) 0))
                      (expandLets st.lets bt.toExpr) := by
                    have h0 := hs00a.limEq ▸ hs00a.letsEq ▸ hinfBt0
                    rw [hboExp, List.map_cons, hfvExp, hty'Exp, Expr.instantiateList_cons] at h0; exact h0
                  have hfinish : ∀ (stX : NbEWorkerState),
                      NbEWorkerInv ctxF envAt lps stX → NbERedStep st stX →
                      (Ix.Kernel.typeSortPW (envAt st.taskLimit).find? (expandLets st.lets bt.toExpr) = some p.bmeta.pw ∨
                        ∃ bttE vb, Infer (envAt st.taskLimit) .io (baseDepth + k + 1) (expandLets st.lets bt.toExpr) bttE ∧
                          Red (envAt st.taskLimit) (baseDepth + k + 1) bttE (.sort vb) ∧
                          Level.zeronessOf vb = p.bmeta.pw) →
                      let rA := stX.abstractRangeS bt baseDepth (k + 1) 0
                      let rF := rA.st.internForallES p.ty rA.val p.bmeta
                      (∀ out st', NbEExprRes.ok rF.val rF.st = NbEExprRes.ok out st' →
                        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
                        NbEExprOk (envAt st.taskLimit) st.lets out ∧
                        (expandLets st.lets out.toExpr).wscopedB baseDepth = true ∧
                        ∃ rawTy, Infer (envAt st.taskLimit) .io (baseDepth + k)
                          ((HExpr.lam hh mm p.ty p.body p.bmeta).toExpr.instantiateList
                            (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0) rawTy ∧
                          expandLets st.lets out.toExpr = rawTy.abstractRange baseDepth k 0) ∧
                      (∀ st', NbEExprRes.ok rF.val rF.st = NbEExprRes.err st' →
                        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
                    intro stX hiX hsX hpwProof
                    have habSp := NbEWorkerState.abstractRangeS_spec hiX (d := baseDepth) (k := k + 1) (ch := 0)
                      hbtOk.1 (hsX.letsEq ▸ hbtOk.2.1)
                    have habLets := stX.abstractRangeS_letsEq bt baseDepth (k + 1) 0
                    cases hrA : stX.abstractRangeS bt baseDepth (k + 1) 0 with
                    | mk bAbs stA =>
                      rw [hrA] at habSp habLets; dsimp only at habSp habLets ⊢
                      have hsA := NbERedStep.ofLetsEq habSp.2.2.2.2 habLets
                      have hs0A := hsX.trans hsA
                      have hifSp := NbEWorkerState.internForallES_spec habSp.2.2.2.1 htyW habSp.1 p.bmeta
                      have hifLets := stA.internForallES_letsEq p.ty bAbs p.bmeta
                      cases hrF : stA.internForallES p.ty bAbs p.bmeta with
                      | mk res stF =>
                        rw [hrF] at hifSp hifLets; dsimp only at hifSp hifLets ⊢
                        have hsF := NbERedStep.ofLetsEq hifSp.2.2.2 hifLets
                        have hs0F := hs0A.trans hsF
                        have hbAbsNo := habSp.2.1 (Nat.succ_pos k)
                        have hbAbsExp : expandLets st.lets bAbs.toExpr = (expandLets st.lets bt.toExpr).abstractRange baseDepth (k + 1) 0 := by
                          have h0 := habSp.2.2.1; rw [hs0A.letsEq, hsX.letsEq] at h0; exact h0
                        have hresW : res.Wf := hifSp.1
                        have hresRaw : res.toExpr = .forallE p.ty.toExpr bAbs.toExpr p.bmeta := hifSp.2.1
                        have hresExp : expandLets st.lets res.toExpr =
                            .forallE p.ty.toExpr ((expandLets st.lets bt.toExpr).abstractRange baseDepth (k + 1) 0) p.bmeta := by
                          rw [hresRaw, expandLets_forallE, hexpTy, hbAbsExp]
                        have hresBel : res.toExpr.letsBelow st.lets.count.toNat := by
                          rw [hresRaw]
                          exact ⟨htyOk.2.1, (letsBelow_zero_of_hHasNoLetFVar habSp.1 hbAbsNo).mono (Nat.zero_le _)⟩
                        have hresCr : (expandLets st.lets res.toExpr).constsResolve (envAt st.taskLimit) = true := by
                          rw [hresExp, Expr.constsResolve, Bool.and_eq_true]
                          exact ⟨hexpTy ▸ htyCr, constsResolve_abstractRange baseDepth (k + 1) (expandLets st.lets bt.toExpr) 0 hbtOk.2.2⟩
                        have hresWs : (expandLets st.lets res.toExpr).wscopedB baseDepth = true := by
                          rw [hresExp, Expr.wscopedB, Bool.and_eq_true]
                          exact ⟨hwsE.1, wscopedB_abstractRange 0 (by rw [Nat.add_assoc] at hbtWs; exact hbtWs)⟩
                        exact ⟨fun out st' h => by
                          obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
                          refine ⟨hifSp.2.2.1, hs0F, ⟨hresW, hresBel, hresCr⟩, hresWs,
                            .forallE (p.ty.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
                              ((expandLets st.lets bt.toExpr).abstract1 (baseDepth + k) 0) p.bmeta, ?_, ?_⟩
                          · rw [HExpr.toExpr, Expr.instantiateList.eq_def]; dsimp only
                            rcases hpwProof with htsE | ⟨bttE, vb, hinfBtt, hredVb, hpwEq⟩
                            · exact .lamPW (s := .bvar 0) (u := .zero)
                                (fun h' => nomatch h') (fun h' => nomatch h') hinfBt hlpw' htsE
                            · exact .lam (s := .bvar 0) (u := .zero) (btt := bttE) (v := vb)
                                (fun h' => nomatch h') (fun h' => nomatch h') hinfBt
                                (fun _ h' => by rw [hlpw'] at h'; exact nomatch h')
                                (fun _ => hinfBtt) (fun _ => hredVb) (fun _ => hpwEq)
                          · rw [hresExp]
                            simp only [Expr.abstractRange, hdom, ← abstractRange_succ (expandLets st.lets bt.toExpr) baseDepth k 0],
                          fun _ h => nomatch h⟩
                  cases hts : (if hHasNoLetFVar bt = true then hTypeSortPW taskCtx bt else none) with
                  | some pw =>
                    dsimp only
                    have htsInfo : hHasNoLetFVar bt = true ∧ hTypeSortPW taskCtx bt = some pw := by
                      by_cases hno : hHasNoLetFVar bt = true
                      · rw [ite_eq_left hno] at hts; exact ⟨hno, hts⟩
                      · rw [ite_eq_right hno] at hts; exact nomatch hts
                    have hexpBt := expandLets_of_hHasNoLetFVar st.lets hbtOk.1 htsInfo.1
                    have htsE := hTypeSortPW_sound htc'.agree (hexpBt ▸ hbtOk.2.2) htsInfo.2
                    by_cases hpw : pwEqFO pw p.bmeta.pw = true
                    · rw [ite_eq_left hpw]
                      have hpwEq : pw = p.bmeta.pw := beq_iff_eq.mp (pwEqFO_eq pw p.bmeta.pw ▸ hpw)
                      have hfin := hfinish st1 hi1 hs01 (Or.inl (by rw [hexpBt, ← hpwEq]; exact htsE))
                      cases hrA : st1.abstractRangeS bt baseDepth (k + 1) 0 with
                      | mk bAbs st2 =>
                        rw [hrA] at hfin; dsimp only at hfin ⊢
                        cases hrF : st2.internForallES p.ty bAbs p.bmeta with
                        | mk res st3 => rw [hrF] at hfin; exact hfin
                    · rw [ite_eq_right hpw]
                      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs01⟩⟩
                  | none =>
                    dsimp only
                    have hinfBt2 := ih.inferIO (baseDepth + k + 1) bt st1 (by omega) hi1
                      (hs01.limEq.trans hlim) (hs01.limEq ▸ hs01.letsEq ▸ hbtOk) (hs01.letsEq ▸ hbtWs)
                    cases hr2 : nbeInferIO fuel taskCtx (baseDepth + k + 1) bt st1 with
                    | err st2 =>
                      dsimp only; obtain ⟨hi2, hs2⟩ := hinfBt2.2 st2 hr2
                      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs01.trans hs2⟩⟩
                    | ok btt st2 =>
                      dsimp only; obtain ⟨hi2, hs2, hbttOk0, hbttWs0, hinfBtt0⟩ := hinfBt2.1 btt st2 hr2
                      have hs02 := hs01.trans hs2
                      have hw := ih.whnf (baseDepth + k + 1) btt st2 (by omega) hi2
                        (hs02.limEq.trans hlim) (hs2.limEq ▸ hs2.letsEq ▸ hbttOk0) (hs2.letsEq ▸ hbttWs0)
                      cases hr3 : nbeWhnf fuel taskCtx (baseDepth + k + 1) btt st2 with
                      | err st3 =>
                        dsimp only; obtain ⟨hi3, hs3⟩ := hw.2 st3 hr3
                        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs02.trans hs3⟩⟩
                      | ok wb st3 =>
                        dsimp only; obtain ⟨hi3, hs3, _, _, hredWb0⟩ := hw.1 wb st3 hr3
                        have hs03 := hs02.trans hs3
                        cases hsu : hExprAsSort? wb with
                        | none =>
                          dsimp only
                          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs03⟩⟩
                        | some vb =>
                          dsimp only
                          have hwbEq := hExprAsSort?_eq_some_3 hsu
                          by_cases hpw : pwEqFO (Level.zeronessOf vb) p.bmeta.pw = true
                          · rw [ite_eq_left hpw]
                            have hpwEq : Level.zeronessOf vb = p.bmeta.pw :=
                              beq_iff_eq.mp (pwEqFO_eq _ _ ▸ hpw)
                            have hredVb : Red (envAt st.taskLimit) (baseDepth + k + 1) (expandLets st.lets btt.toExpr) (.sort vb) := by
                              have h0 := hs02.limEq ▸ hs02.letsEq ▸ hredWb0
                              rw [hwbEq, expandLets_sort] at h0; exact h0
                            have hfin := hfinish st3 hi3 hs03
                              (Or.inr ⟨expandLets st.lets btt.toExpr, vb,
                                hs01.limEq ▸ hs01.letsEq ▸ hinfBtt0, hredVb, hpwEq⟩)
                            cases hrA : st3.abstractRangeS bt baseDepth (k + 1) 0 with
                            | mk bAbs st4 =>
                              rw [hrA] at hfin; dsimp only at hfin ⊢
                              cases hrF : st4.internForallES p.ty bAbs p.bmeta with
                              | mk res st5 => rw [hrF] at hfin; exact hfin
                          · rw [ite_eq_right hpw]
                            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs03⟩⟩

/-! ### 28. `nbeInferIOStep` -/

private theorem nbeInferIOStep_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (e : HExpr .anon) (st : NbEWorkerState) :
    nbeInferIOStep (fuel + 1) ctx depth e st =
    match e with
    | .forallE _ _ ty body mb =>
      if !Nat.blt depth nbeLetFVarBase then .err st
      else
        match nbeInferIO fuel ctx depth ty st with
        | .err st1 => .err st1
        | .ok sty st1 =>
          match nbeWhnf fuel ctx depth sty st1 with
          | .err st2 => .err st2
          | .ok wty st2 =>
            match hExprAsSort? wty with
            | none => .err st2
            | some u =>
              let ⟨fv, st2a⟩ := st2.internFVarS depth ty
              match nbeInferIOForallTele fuel ctx (depth + 1) body [fv] st2a with
              | .err st3 => .err st3
              | .ok v pv st3 =>
                if pwEqFO pv mb.pw then .ok (HExpr.mkSort (.imax u v)) st3
                else .err st3
    | .lam _ _ ty body mb =>
      if Nat.beq (HExpr.bvarBound e) 0 && Nat.ble (HExpr.fvarBound e) depth then
        nbeInferIOLamTele fuel ctx depth 0 e [] st
      else if !Nat.blt depth nbeLetFVarBase then .err st
      else
        let ⟨fv, st00⟩ := st.internFVarS depth ty
        let ⟨bOpen, st0⟩ := st00.inst1S body fv 0
        match nbeInferIO fuel ctx (depth + 1) bOpen st0 with
        | .err st1 => .err st1
        | .ok bt st1 =>
          match nbeLamPw st1.lets body with
          | some pwI =>
            if pwEqFO mb.pw pwI then
              let ⟨bAbs, st2⟩ := st1.abstract1S bt depth 0
              let ⟨res, st3⟩ := st2.internForallES ty bAbs mb
              .ok res st3
            else .err st1
          | none =>
            match (if hHasNoLetFVar bt then hTypeSortPW ctx bt else none) with
            | some pw =>
              if pwEqFO pw mb.pw then
                let ⟨bAbs, st2⟩ := st1.abstract1S bt depth 0
                let ⟨res, st3⟩ := st2.internForallES ty bAbs mb
                .ok res st3
              else .err st1
            | none =>
              match nbeInferIO fuel ctx (depth + 1) bt st1 with
              | .err st2 => .err st2
              | .ok btt st2 =>
                match nbeWhnf fuel ctx (depth + 1) btt st2 with
                | .err st3 => .err st3
                | .ok wb st3 =>
                  match hExprAsSort? wb with
                  | none => .err st3
                  | some vb =>
                    if pwEqFO (Level.zeronessOf vb) mb.pw then
                      let ⟨bAbs, st4⟩ := st3.abstract1S bt depth 0
                      let ⟨res, st5⟩ := st4.internForallES ty bAbs mb
                      .ok res st5
                    else .err st3
    | .app _ _ _ _ =>
      let sp := hCollectAppSpineAcc e []
      match nbeInferIO fuel ctx depth sp.fn st with
      | .err st1 => .err st1
      | .ok tf st1 => nbeInferIOAppSpine fuel ctx depth tf [] sp.args st1
    | .proj _ _ sn i pe =>
      match nbeInferIO fuel ctx depth pe st with
      | .err st1 => .err st1
      | .ok tpe st1 =>
        match nbeWhnf fuel ctx depth tpe st1 with
        | .err st2 => .err st2
        | .ok te st2 =>
          let sp := hCollectAppSpineRev te
          match hExprAsConst? sp.fn with
          | none => .err st2
          | some hd =>
            match ctx.findProj? hd.name i with
            | some entry =>
              if keyEqArr hd.name sn && Nat.beq sp.argsRev.length entry.numParams &&
                  Nat.beq hd.levels.length entry.levelParams.length &&
                  entry.fireOk hd.levels then
                nbeProjEntryTypeAtClosedRevS entry hd.levels sp.argsRev pe st2
              else .err st2
            | none => .err st2
    | _ => nbeInferIO fuel ctx depth e st := rfl

theorem step_nbeInferIOStep (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets e →
      (expandLets st.lets e.toExpr).wscopedB d = true →
      (∀ out st', nbeInferIOStep (fuel + 1) taskCtx d e st = .ok out st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        (expandLets st.lets out.toExpr).wscopedB d = true ∧
        Infer (envAt st.taskLimit) .io d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
      (∀ st', nbeInferIOStep (fuel + 1) taskCtx d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d e st hdLe hinv hlim he hwsE
  have htc' := htc st hlim
  rw [nbeInferIOStep_succ]; dsimp only
  cases e with
  | sort _ _ _ | fvar _ _ _ _ | const _ _ _ _ | lit _ _ _ | letE _ _ _ _ _ _ | bvar _ _ _ =>
    exact ih.inferIO d _ st hdLe hinv hlim he hwsE
  | forallE hh mm ty body mb =>
    dsimp only
    by_cases hdb : (!Nat.blt d nbeLetFVarBase) = true
    · rw [ite_eq_left hdb]
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
    · rw [ite_eq_right hdb]
      have hdLt : d < nbeLetFVarBase := by
        cases hb : Nat.blt d nbeLetFVarBase with
        | true => exact nat_lt_of_blt_eq_true_nbe hb
        | false => simp [hb] at hdb
      have htyCr : (expandLets st.lets ty.toExpr).constsResolve (envAt st.taskLimit) = true := by
        have h0 := he.2.2; rw [HExpr.toExpr, expandLets_forallE, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.1
      have hbdCr : (expandLets st.lets body.toExpr).constsResolve (envAt st.taskLimit) = true := by
        have h0 := he.2.2; rw [HExpr.toExpr, expandLets_forallE, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.2
      have htyWs : (expandLets st.lets ty.toExpr).wscopedB d = true := by
        rw [HExpr.toExpr, expandLets_forallE, Expr.wscopedB, Bool.and_eq_true] at hwsE; exact hwsE.1
      have hbdWs : (expandLets st.lets body.toExpr).wscopedB d = true := by
        rw [HExpr.toExpr, expandLets_forallE, Expr.wscopedB, Bool.and_eq_true] at hwsE; exact hwsE.2
      have htyOk : NbEExprOk (envAt st.taskLimit) st.lets ty := ⟨he.1.inv_forallE.1, he.2.1.1, htyCr⟩
      have hbdOk : NbEExprOk (envAt st.taskLimit) st.lets body := ⟨he.1.inv_forallE.2, he.2.1.2, hbdCr⟩
      have hinfT := ih.inferIO d ty st hdLe hinv hlim htyOk htyWs
      cases hr1 : nbeInferIO fuel taskCtx d ty st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hinfT.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
      | ok sty st1 =>
        dsimp only; obtain ⟨hi1, hs1, hstyOk, hstyWs, hinfTy⟩ := hinfT.1 sty st1 hr1
        have hw := ih.whnf d sty st1 hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hs1.letsEq ▸ hstyOk) (hs1.letsEq ▸ hstyWs)
        cases hr2 : nbeWhnf fuel taskCtx d sty st1 with
        | err st2 =>
          dsimp only; obtain ⟨hi2, hs2⟩ := hw.2 st2 hr2
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
        | ok wty st2 =>
          dsimp only; obtain ⟨hi2, hs2, _, _, hredTy0⟩ := hw.1 wty st2 hr2
          have hs02 := hs1.trans hs2
          cases hsu : hExprAsSort? wty with
          | none =>
            dsimp only
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs02⟩⟩
          | some u =>
            dsimp only
            have hwtyEq := hExprAsSort?_eq_some_3 hsu
            have hfvSp := NbEWorkerState.internFVarS_spec hi2 d htyOk.1
            have hfvLets := st2.internFVarS_letsEq d ty
            cases hrF : st2.internFVarS d ty with
            | mk fv st2a =>
              rw [hrF] at hfvSp hfvLets; dsimp only at hfvSp hfvLets ⊢
              have hs2a := NbERedStep.ofLetsEq hfvSp.2.2.2 hfvLets
              have hs02a := hs02.trans hs2a
              have hfvWf : fv.Wf := hfvSp.1
              have hfvRaw : fv.toExpr = .fvar d ty.toExpr := hfvSp.2.1
              have hfvExp : expandLets st.lets fv.toExpr = .fvar d (expandLets st.lets ty.toExpr) := by
                rw [hfvRaw, expandLets_fvar_of_getVal_none st.lets (expandLets_getVal_none_of_lt_base st.lets hdLt)]
              have hfvBel : fv.toExpr.letsBelow st.lets.count.toNat := by
                rw [hfvRaw]; exact ⟨fun hge => absurd hdLt (Nat.not_lt_of_ge hge), htyOk.2.1⟩
              have hfvCr : (expandLets st.lets fv.toExpr).constsResolve (envAt st.taskLimit) = true := by
                rw [hfvExp]; exact htyCr
              have hfvWs : (expandLets st.lets fv.toExpr).wscopedB (d + 1) = true := by
                rw [hfvExp]; simp only [Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨Nat.lt_succ_self d, htyWs⟩
              have hfvCl : hAllBVarClosed [fv] = true := by
                unfold hAllBVarClosed
                have hbb0 : fv.bvarBound = 0 := by rw [hfvWf.bvarBound_eq, hfvRaw]; rfl
                simp [hbb0]; rfl
              have hrec := ih.inferIOForallTele (d + 1) body [fv] st2a hdLt hfvSp.2.2.1
                (hs02a.limEq.trans hlim) (hs02a.limEq ▸ hs02a.letsEq ▸ hbdOk)
                (hs02a.letsEq ▸ wscopedB_mono (Nat.le_succ d) hbdWs)
                (fun s hs => by rw [List.mem_singleton] at hs; subst hs; rw [hs02a.limEq, hs02a.letsEq]; exact ⟨⟨hfvWf, hfvBel, hfvCr⟩, hfvWs⟩)
                hfvCl
              cases hr3 : nbeInferIOForallTele fuel taskCtx (d + 1) body [fv] st2a with
              | err st3 =>
                dsimp only; obtain ⟨hi3, hs3⟩ := hrec.2 st3 hr3
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs02a.trans hs3⟩⟩
              | ok v pv st3 =>
                dsimp only; obtain ⟨hi3, hs3, hpvEq, sb, hinfSb0, hredSb0⟩ := hrec.1 v pv st3 hr3
                have hs03 := hs02a.trans hs3
                by_cases hpw : pwEqFO pv mb.pw = true
                · rw [ite_eq_left hpw]
                  have hpvB : Level.zeronessOf v = mb.pw := by
                    rw [← hpvEq]; exact beq_iff_eq.mp (pwEqFO_eq pv mb.pw ▸ hpw)
                  have hredTy : Red (envAt st.taskLimit) d (expandLets st.lets sty.toExpr) (.sort u) := by
                    have h0 := hs1.limEq ▸ hs1.letsEq ▸ hredTy0
                    rw [hwtyEq, expandLets_sort] at h0; exact h0
                  have hinfSb : Infer (envAt st.taskLimit) .io (d + 1)
                      ((expandLets st.lets body.toExpr).instantiate1 (.fvar d (expandLets st.lets ty.toExpr)) 0) sb := by
                    have h0 := hs02a.limEq ▸ hs02a.letsEq ▸ hinfSb0
                    rw [List.map_singleton, hfvExp, Expr.instantiateList_cons, Expr.instantiateList_nil] at h0; exact h0
                  exact ⟨fun out st' h => by
                    obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
                    refine ⟨hi3, hs03, ⟨.sort _, trivial, by rw [HExpr.toExpr_mkSort, expandLets_sort]; rfl⟩,
                      by rw [HExpr.toExpr_mkSort, expandLets_sort]; simp only [Expr.wscopedB], ?_⟩
                    rw [HExpr.toExpr, expandLets_forallE, HExpr.toExpr_mkSort, expandLets_sort]
                    exact .forallE hinfTy hredTy hinfSb (hs02a.limEq ▸ hredSb0) hpvB,
                    fun _ h => nomatch h⟩
                · rw [ite_eq_right hpw]
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs03⟩⟩
  | lam hh mm ty body mb =>
    dsimp only
    by_cases htele : (Nat.beq (HExpr.bvarBound (HExpr.lam hh mm ty body mb)) 0 &&
        Nat.ble (HExpr.fvarBound (HExpr.lam hh mm ty body mb)) d) = true
    · rw [ite_eq_left htele]
      obtain ⟨hbb, hfv⟩ := (Bool.and_eq_true _ _).mp htele
      have hbb0 : (HExpr.lam hh mm ty body mb).toExpr.bvarBound ≤ 0 := by
        rw [← he.1.bvarBound_eq, Nat.eq_of_beq_eq_true hbb]; exact Nat.le_refl 0
      have hnoL : hHasNoLetFVar (HExpr.lam hh mm ty body mb) = true := by
        unfold hHasNoLetFVar
        exact Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true hfv) hdLe)
      have hexpL := expandLets_of_hHasNoLetFVar st.lets he.1 hnoL
      have hrec := ih.inferIOLamTele d 0 (HExpr.lam hh mm ty body mb) [] st (by omega) hinv hlim
        he hnoL (fun _ hx => nomatch hx) rfl trivial (hexpL ▸ hwsE) hbb0
      exact ⟨fun out st' h => by
        obtain ⟨hi', hs', hoOk, hoWs, rawTy, hinfR, hresEq⟩ := hrec.1 out st' h
        rw [List.map_nil, Expr.instantiateList_nil, Nat.add_zero] at hinfR
        rw [abstractRange_zero] at hresEq
        exact ⟨hi', hs', hoOk, hoWs, by rw [hexpL, hresEq]; exact hinfR⟩, hrec.2⟩
    · rw [ite_eq_right htele]
      by_cases hdb : (!Nat.blt d nbeLetFVarBase) = true
      · rw [ite_eq_left hdb]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
      · rw [ite_eq_right hdb]
        have hdLt : d < nbeLetFVarBase := by
          cases hb : Nat.blt d nbeLetFVarBase with
          | true => exact nat_lt_of_blt_eq_true_nbe hb
          | false => simp [hb] at hdb
        have htyCr : (expandLets st.lets ty.toExpr).constsResolve (envAt st.taskLimit) = true := by
          have h0 := he.2.2; rw [HExpr.toExpr, expandLets_lam, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.1
        have hbdCr : (expandLets st.lets body.toExpr).constsResolve (envAt st.taskLimit) = true := by
          have h0 := he.2.2; rw [HExpr.toExpr, expandLets_lam, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.2
        have htyWs : (expandLets st.lets ty.toExpr).wscopedB d = true := by
          rw [HExpr.toExpr, expandLets_lam, Expr.wscopedB, Bool.and_eq_true] at hwsE; exact hwsE.1
        have hbdWs : (expandLets st.lets body.toExpr).wscopedB d = true := by
          rw [HExpr.toExpr, expandLets_lam, Expr.wscopedB, Bool.and_eq_true] at hwsE; exact hwsE.2
        have htyOk : NbEExprOk (envAt st.taskLimit) st.lets ty := ⟨he.1.inv_lam.1, he.2.1.1, htyCr⟩
        have hbdOk : NbEExprOk (envAt st.taskLimit) st.lets body := ⟨he.1.inv_lam.2, he.2.1.2, hbdCr⟩
        have hfvSp := NbEWorkerState.internFVarS_spec hinv d htyOk.1
        have hfvLets := st.internFVarS_letsEq d ty
        cases hr00 : st.internFVarS d ty with
        | mk fv st00 =>
          rw [hr00] at hfvSp hfvLets; dsimp only at hfvSp hfvLets ⊢
          have hs00 := NbERedStep.ofLetsEq hfvSp.2.2.2 hfvLets
          have hfvWf : fv.Wf := hfvSp.1
          have hfvRaw : fv.toExpr = .fvar d ty.toExpr := hfvSp.2.1
          have hfvExp : expandLets st.lets fv.toExpr = .fvar d (expandLets st.lets ty.toExpr) := by
            rw [hfvRaw, expandLets_fvar_of_getVal_none st.lets (expandLets_getVal_none_of_lt_base st.lets hdLt)]
          have hfvBel : fv.toExpr.letsBelow st.lets.count.toNat := by
            rw [hfvRaw]; exact ⟨fun hge => absurd hdLt (Nat.not_lt_of_ge hge), htyOk.2.1⟩
          have hfvCr : (expandLets st.lets fv.toExpr).constsResolve (envAt st.taskLimit) = true := by
            rw [hfvExp]; exact htyCr
          have hfvWs : (expandLets st.lets fv.toExpr).wscopedB (d + 1) = true := by
            rw [hfvExp]; simp only [Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨Nat.lt_succ_self d, htyWs⟩
          have hi1Sp := NbEWorkerState.inst1S_spec hfvSp.2.2.1 (d := 0) hbdOk.1 hfvWf
          have hi1Lets := st00.inst1S_letsEq body fv 0
          cases hr0 : st00.inst1S body fv 0 with
          | mk bOpen st0 =>
            rw [hr0] at hi1Sp hi1Lets; dsimp only at hi1Sp hi1Lets ⊢
            have hs0a := NbERedStep.ofLetsEq hi1Sp.2.2.2 hi1Lets
            have hs0 := hs00.trans hs0a
            have hboExp : expandLets st.lets bOpen.toExpr =
                (expandLets st.lets body.toExpr).instantiate1 (.fvar d (expandLets st.lets ty.toExpr)) 0 := by
              rw [hi1Sp.2.1, expandLets_instantiate1 hinv.letsInv, hfvExp]
            have hboBel : bOpen.toExpr.letsBelow st.lets.count.toNat := by
              rw [hi1Sp.2.1]; exact instantiate1_letsBelow hfvBel 0 hbdOk.2.1
            have hboCr : (expandLets st.lets bOpen.toExpr).constsResolve (envAt st.taskLimit) = true := by
              rw [hboExp]
              exact Expr.constsResolve_instantiate1_gen (by exact htyCr : (Expr.fvar d (expandLets st.lets ty.toExpr)).constsResolve (envAt st.taskLimit) = true) 0 hbdCr
            have hboWs : (expandLets st.lets bOpen.toExpr).wscopedB (d + 1) = true := by
              rw [hboExp]; exact wscopedB_instantiate1 (by rw [← hfvExp]; exact hfvWs) 0 (wscopedB_mono (Nat.le_succ d) hbdWs)
            have hboOk : NbEExprOk (envAt st.taskLimit) st.lets bOpen := ⟨hi1Sp.1, hboBel, hboCr⟩
            have hinfB := ih.inferIO (d + 1) bOpen st0 hdLt hi1Sp.2.2.1 (hs0.limEq.trans hlim)
              (hs0.limEq ▸ hs0.letsEq ▸ hboOk) (hs0.letsEq ▸ hboWs)
            cases hr1 : nbeInferIO fuel taskCtx (d + 1) bOpen st0 with
            | err st1 =>
              dsimp only; obtain ⟨hi1, hs1⟩ := hinfB.2 st1 hr1
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs0.trans hs1⟩⟩
            | ok bt st1 =>
              dsimp only; obtain ⟨hi1, hs1, hbtOk0, hbtWs0, hinfBt0⟩ := hinfB.1 bt st1 hr1
              have hs01 := hs0.trans hs1
              have hbtOk := hs0.limEq ▸ hs0.letsEq ▸ hbtOk0
              have hbtWs := hs0.letsEq ▸ hbtWs0
              have hinfBt : Infer (envAt st.taskLimit) .io (d + 1)
                  ((expandLets st.lets body.toExpr).instantiate1 (.fvar d (expandLets st.lets ty.toExpr)) 0)
                  (expandLets st.lets bt.toExpr) := hboExp ▸ hs0.limEq ▸ hs0.letsEq ▸ hinfBt0
              have hfinish : ∀ (stX : NbEWorkerState),
                  NbEWorkerInv ctxF envAt lps stX → NbERedStep st stX →
                  (∀ pwI, (expandLets st.lets body.toExpr).lamPw = some pwI → mb.pw = pwI) →
                  ((expandLets st.lets body.toExpr).lamPw = none →
                    (Ix.Kernel.typeSortPW (envAt st.taskLimit).find? (expandLets st.lets bt.toExpr) = some mb.pw) ∨
                    (∃ bttE vb, Infer (envAt st.taskLimit) .io (d + 1) (expandLets st.lets bt.toExpr) bttE ∧
                      Red (envAt st.taskLimit) (d + 1) bttE (.sort vb) ∧ Level.zeronessOf vb = mb.pw)) →
                  let rA := stX.abstract1S bt d 0
                  let rF := rA.st.internForallES ty rA.val mb
                  (∀ out st', NbEExprRes.ok rF.val rF.st = NbEExprRes.ok out st' →
                    NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
                    NbEExprOk (envAt st.taskLimit) st.lets out ∧
                    (expandLets st.lets out.toExpr).wscopedB d = true ∧
                    Infer (envAt st.taskLimit) .io d
                      (expandLets st.lets (HExpr.lam hh mm ty body mb).toExpr)
                      (expandLets st.lets out.toExpr)) ∧
                  (∀ st', NbEExprRes.ok rF.val rF.st = NbEExprRes.err st' →
                    NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
                intro stX hiX hsX hsome hnone
                have habSp := NbEWorkerState.abstract1S_spec hiX (d := d) (k := 0)
                  hbtOk.1 (hsX.letsEq ▸ hbtOk.2.1)
                have habLets := stX.abstract1S_letsEq bt d 0
                cases hrA : stX.abstract1S bt d 0 with
                | mk bAbs stA =>
                  rw [hrA] at habSp habLets; dsimp only at habSp habLets ⊢
                  have hsA := NbERedStep.ofLetsEq habSp.2.2.2.2 habLets
                  have hs0A := hsX.trans hsA
                  have hifSp := NbEWorkerState.internForallES_spec habSp.2.2.2.1 htyOk.1 habSp.1 mb
                  have hifLets := stA.internForallES_letsEq ty bAbs mb
                  cases hrF : stA.internForallES ty bAbs mb with
                  | mk res stF =>
                    rw [hrF] at hifSp hifLets; dsimp only at hifSp hifLets ⊢
                    have hsF := NbERedStep.ofLetsEq hifSp.2.2.2 hifLets
                    have hs0F := hs0A.trans hsF
                    have hbAbsExp : expandLets st.lets bAbs.toExpr = (expandLets st.lets bt.toExpr).abstract1 d 0 := by
                      rw [expandLets_of_hHasNoLetFVar _ habSp.1 habSp.2.1, habSp.2.2.1, hsX.letsEq]
                    have hresW : res.Wf := hifSp.1
                    have hresRaw : res.toExpr = .forallE ty.toExpr bAbs.toExpr mb := hifSp.2.1
                    have hresExp : expandLets st.lets res.toExpr =
                        .forallE (expandLets st.lets ty.toExpr) ((expandLets st.lets bt.toExpr).abstract1 d 0) mb := by
                      rw [hresRaw, expandLets_forallE, hbAbsExp]
                    have hresBel : res.toExpr.letsBelow st.lets.count.toNat := by
                      rw [hresRaw]
                      exact ⟨htyOk.2.1, (letsBelow_zero_of_hHasNoLetFVar habSp.1 habSp.2.1).mono (Nat.zero_le _)⟩
                    have hresCr : (expandLets st.lets res.toExpr).constsResolve (envAt st.taskLimit) = true := by
                      rw [hresExp, Expr.constsResolve, Bool.and_eq_true]
                      exact ⟨htyCr, constsResolve_abstract1 d (expandLets st.lets bt.toExpr) 0 hbtOk.2.2⟩
                    have hresWs : (expandLets st.lets res.toExpr).wscopedB d = true := by
                      rw [hresExp, Expr.wscopedB, Bool.and_eq_true]
                      exact ⟨htyWs, wscopedB_abstract1 0 hbtWs⟩
                    exact ⟨fun out st' h => by
                      obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
                      refine ⟨hifSp.2.2.1, hs0F, ⟨hresW, hresBel, hresCr⟩, hresWs, ?_⟩
                      rw [HExpr.toExpr, expandLets_lam, hresExp]
                      cases hlp : (expandLets st.lets body.toExpr).lamPw with
                      | some pwI =>
                        exact .lam (s := .bvar 0) (u := .zero) (btt := .bvar 0) (v := .zero)
                          (fun h' => nomatch h') (fun h' => nomatch h') hinfBt
                          hsome (fun hn => by rw [hlp] at hn; exact nomatch hn)
                          (fun hn => by rw [hlp] at hn; exact nomatch hn)
                          (fun hn => by rw [hlp] at hn; exact nomatch hn)
                      | none =>
                        rcases hnone hlp with htsE | ⟨bttE, vb, hinfBtt, hredVb, hpwEq⟩
                        · exact .lamPW (s := .bvar 0) (u := .zero)
                            (fun h' => nomatch h') (fun h' => nomatch h') hinfBt hlp htsE
                        · exact .lam (s := .bvar 0) (u := .zero) (btt := bttE) (v := vb)
                            (fun h' => nomatch h') (fun h' => nomatch h') hinfBt
                            (fun _ h' => by rw [hlp] at h'; exact nomatch h')
                            (fun _ => hinfBtt) (fun _ => hredVb) (fun _ => hpwEq),
                      fun _ h => nomatch h⟩
              have hlpEq : nbeLamPw st1.lets body = (expandLets st.lets body.toExpr).lamPw := by
                rw [hs01.letsEq]; exact nbeLamPw_eq hinv.letsInv.wf hbdOk.2.1
              cases hlpw : nbeLamPw st1.lets body with
              | some pwI =>
                dsimp only
                have hlpE : (expandLets st.lets body.toExpr).lamPw = some pwI := hlpEq.symm.trans hlpw
                by_cases hpw : pwEqFO mb.pw pwI = true
                · rw [ite_eq_left hpw]
                  have hpwEq : mb.pw = pwI := beq_iff_eq.mp (pwEqFO_eq mb.pw pwI ▸ hpw)
                  have hfin := hfinish st1 hi1 hs01
                    (fun pw' h' => by rw [hlpE] at h'; obtain rfl := Option.some.inj h'; exact hpwEq)
                    (fun hn => by rw [hlpE] at hn; exact nomatch hn)
                  cases hrA : st1.abstract1S bt d 0 with
                  | mk bAbs st2 =>
                    rw [hrA] at hfin; dsimp only at hfin ⊢
                    cases hrF : st2.internForallES ty bAbs mb with
                    | mk res st3 => rw [hrF] at hfin; exact hfin
                · rw [ite_eq_right hpw]
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs01⟩⟩
              | none =>
                dsimp only
                have hlpE : (expandLets st.lets body.toExpr).lamPw = none := hlpEq.symm.trans hlpw
                cases hts : (if hHasNoLetFVar bt = true then hTypeSortPW taskCtx bt else none) with
                | some pw =>
                  dsimp only
                  have htsInfo : hHasNoLetFVar bt = true ∧ hTypeSortPW taskCtx bt = some pw := by
                    by_cases hno : hHasNoLetFVar bt = true
                    · rw [ite_eq_left hno] at hts; exact ⟨hno, hts⟩
                    · rw [ite_eq_right hno] at hts; exact nomatch hts
                  have hexpBt := expandLets_of_hHasNoLetFVar st.lets hbtOk.1 htsInfo.1
                  have htsE := hTypeSortPW_sound htc'.agree (hexpBt ▸ hbtOk.2.2) htsInfo.2
                  by_cases hpw : pwEqFO pw mb.pw = true
                  · rw [ite_eq_left hpw]
                    have hpwEq : pw = mb.pw := beq_iff_eq.mp (pwEqFO_eq pw mb.pw ▸ hpw)
                    have hfin := hfinish st1 hi1 hs01
                      (fun _ h' => by rw [hlpE] at h'; exact nomatch h')
                      (fun _ => Or.inl (by rw [hexpBt, ← hpwEq]; exact htsE))
                    cases hrA : st1.abstract1S bt d 0 with
                    | mk bAbs st2 =>
                      rw [hrA] at hfin; dsimp only at hfin ⊢
                      cases hrF : st2.internForallES ty bAbs mb with
                      | mk res st3 => rw [hrF] at hfin; exact hfin
                  · rw [ite_eq_right hpw]
                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs01⟩⟩
                | none =>
                  dsimp only
                  have hinfBt2 := ih.inferIO (d + 1) bt st1 hdLt hi1 (hs01.limEq.trans hlim)
                    (hs01.limEq ▸ hs01.letsEq ▸ hbtOk) (hs01.letsEq ▸ hbtWs)
                  cases hr2 : nbeInferIO fuel taskCtx (d + 1) bt st1 with
                  | err st2 =>
                    dsimp only; obtain ⟨hi2, hs2⟩ := hinfBt2.2 st2 hr2
                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs01.trans hs2⟩⟩
                  | ok btt st2 =>
                    dsimp only; obtain ⟨hi2, hs2, hbttOk0, hbttWs0, hinfBtt0⟩ := hinfBt2.1 btt st2 hr2
                    have hs02 := hs01.trans hs2
                    have hw := ih.whnf (d + 1) btt st2 hdLt hi2 (hs02.limEq.trans hlim)
                      (hs2.limEq ▸ hs2.letsEq ▸ hbttOk0) (hs2.letsEq ▸ hbttWs0)
                    cases hr3 : nbeWhnf fuel taskCtx (d + 1) btt st2 with
                    | err st3 =>
                      dsimp only; obtain ⟨hi3, hs3⟩ := hw.2 st3 hr3
                      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs02.trans hs3⟩⟩
                    | ok wb st3 =>
                      dsimp only; obtain ⟨hi3, hs3, _, _, hredWb0⟩ := hw.1 wb st3 hr3
                      have hs03 := hs02.trans hs3
                      cases hsu : hExprAsSort? wb with
                      | none =>
                        dsimp only
                        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs03⟩⟩
                      | some vb =>
                        dsimp only
                        have hwbEq := hExprAsSort?_eq_some_3 hsu
                        by_cases hpw : pwEqFO (Level.zeronessOf vb) mb.pw = true
                        · rw [ite_eq_left hpw]
                          have hpwEq : Level.zeronessOf vb = mb.pw :=
                            beq_iff_eq.mp (pwEqFO_eq _ _ ▸ hpw)
                          have hredVb : Red (envAt st.taskLimit) (d + 1) (expandLets st.lets btt.toExpr) (.sort vb) := by
                            have h0 := hs02.limEq ▸ hs02.letsEq ▸ hredWb0
                            rw [hwbEq, expandLets_sort] at h0; exact h0
                          have hfin := hfinish st3 hi3 hs03
                            (fun _ h' => by rw [hlpE] at h'; exact nomatch h')
                            (fun _ => Or.inr ⟨expandLets st.lets btt.toExpr, vb,
                              hs01.limEq ▸ hs01.letsEq ▸ hinfBtt0, hredVb, hpwEq⟩)
                          cases hrA : st3.abstract1S bt d 0 with
                          | mk bAbs st4 =>
                            rw [hrA] at hfin; dsimp only at hfin ⊢
                            cases hrF : st4.internForallES ty bAbs mb with
                            | mk res st5 => rw [hrF] at hfin; exact hfin
                        · rw [ite_eq_right hpw]
                          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi3, hs03⟩⟩
  | app hh mm f0 a0 =>
    dsimp only
    have hspOk := hCollectAppSpineAcc_exprOk (acc := []) he (fun _ hx => nomatch hx)
    have hspSpec := hCollectAppSpineAcc_spec he.1 (acc := []) (fun _ hx => nomatch hx)
    have hfnEq0 : (Ix.Kernel.hGetAppFn (HExpr.app hh mm f0 a0)).toExpr =
        (hCollectAppSpineAcc (HExpr.app hh mm f0 a0) []).fn.toExpr := by
      have hgf : ∀ x : HExpr .anon, (Ix.Kernel.hGetAppFn x).toExpr = x.toExpr.getAppFn := by
        intro x; induction x with
        | app _ _ f _ ihf _ => simpa [Ix.Kernel.hGetAppFn, HExpr.toExpr, Expr.getAppFn] using ihf
        | _ => rfl
      rw [hgf, hspSpec.2.2.1]
    have hspMk : expandLets st.lets (HExpr.app hh mm f0 a0).toExpr =
        Expr.mkAppN (expandLets st.lets (hCollectAppSpineAcc (HExpr.app hh mm f0 a0) []).fn.toExpr)
          ((hCollectAppSpineAcc (HExpr.app hh mm f0 a0) []).args.map (fun a => expandLets st.lets a.toExpr)) := by
      rw [← hfnEq0]; exact expandLets_eq_mkAppN_spine st.lets he.1
    have hspWs := wscopedB_mkAppN_inv (hspMk ▸ hwsE)
    dsimp only at hspOk hspSpec hspMk hspWs
    have hinfFn := ih.inferIO d (hCollectAppSpineAcc (HExpr.app hh mm f0 a0) []).fn st
      hdLe hinv hlim hspOk.1 hspWs.1
    cases hr1 : nbeInferIO fuel taskCtx d (hCollectAppSpineAcc (HExpr.app hh mm f0 a0) []).fn st with
    | err st1 =>
      dsimp only; obtain ⟨hi1, hs1⟩ := hinfFn.2 st1 hr1
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
    | ok tf st1 =>
      dsimp only; obtain ⟨hi1, hs1, htfOk, htfWs, hinfF⟩ := hinfFn.1 tf st1 hr1
      have hrec := ih.inferIOAppSpine d (expandLets st1.lets (hCollectAppSpineAcc (HExpr.app hh mm f0 a0) []).fn.toExpr)
        tf [] (hCollectAppSpineAcc (HExpr.app hh mm f0 a0) []).args st1 hdLe hi1 (hs1.limEq.trans hlim)
        (hs1.limEq ▸ hs1.letsEq ▸ htfOk) (hs1.letsEq ▸ htfWs) (fun _ hx => nomatch hx)
        (fun a ha => by
          rw [hs1.limEq, hs1.letsEq]
          exact ⟨hspOk.2 a ha, hspWs.2 _ (List.mem_map_of_mem ha)⟩)
        rfl (by rw [List.map_nil, Expr.instantiateList_nil, hs1.limEq, hs1.letsEq]; exact hinfF)
      exact ⟨fun out st' h => by
        obtain ⟨hi', hs', hoOk, hoWs, hinfOut⟩ := hrec.1 out st' h
        refine ⟨hi', hs1.trans hs', hs1.limEq ▸ hs1.letsEq ▸ hoOk, hs1.letsEq ▸ hoWs, ?_⟩
        rw [hspMk]; exact hs1.limEq ▸ hs1.letsEq ▸ hinfOut,
        fun st' h => by obtain ⟨hi', hs'⟩ := hrec.2 st' h; exact ⟨hi', hs1.trans hs'⟩⟩
  | proj hh mm sn i pe =>
    dsimp only
    have hpeCr : (expandLets st.lets pe.toExpr).constsResolve (envAt st.taskLimit) = true := by
      have h0 := he.2.2; rw [HExpr.toExpr, expandLets_proj, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.2
    have hpeWs : (expandLets st.lets pe.toExpr).wscopedB d = true := by
      rw [HExpr.toExpr, expandLets_proj, Expr.wscopedB] at hwsE; exact hwsE
    have hpeOk : NbEExprOk (envAt st.taskLimit) st.lets pe := ⟨he.1.inv_proj, he.2.1, hpeCr⟩
    have hinfPe := ih.inferIO d pe st hdLe hinv hlim hpeOk hpeWs
    cases hr1 : nbeInferIO fuel taskCtx d pe st with
    | err st1 =>
      dsimp only; obtain ⟨hi1, hs1⟩ := hinfPe.2 st1 hr1
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
    | ok tpe st1 =>
      dsimp only; obtain ⟨hi1, hs1, htpeOk, htpeWs, hinfP⟩ := hinfPe.1 tpe st1 hr1
      have hw := ih.whnf d tpe st1 hdLe hi1 (hs1.limEq.trans hlim)
        (hs1.limEq ▸ hs1.letsEq ▸ htpeOk) (hs1.letsEq ▸ htpeWs)
      cases hr2 : nbeWhnf fuel taskCtx d tpe st1 with
      | err st2 =>
        dsimp only; obtain ⟨hi2, hs2⟩ := hw.2 st2 hr2
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs1.trans hs2⟩⟩
      | ok te st2 =>
        dsimp only; obtain ⟨hi2, hs2, hteOk0, hteWs0, hredT0⟩ := hw.1 te st2 hr2
        have hs02 := hs1.trans hs2
        have hteOk := hs1.limEq ▸ hs1.letsEq ▸ hteOk0
        have hteWs := hs1.letsEq ▸ hteWs0
        have hredT := hs1.limEq ▸ hs1.letsEq ▸ hredT0
        have hspOk := hCollectAppSpineRev_exprOk hteOk
        have hspSpec := hCollectAppSpineRev_spec hteOk.1
        have hspMk := expandLets_eq_mkAppN_spineRev st.lets hteOk.1
        have hspWs := wscopedB_mkAppN_inv (hspMk ▸ hteWs)
        dsimp only at hspOk hspSpec hspMk hspWs
        cases hhd : hExprAsConst? (hCollectAppSpineRev te).fn with
        | none =>
          dsimp only
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs02⟩⟩
        | some hd =>
          dsimp only
          cases hfp : taskCtx.findProj? hd.name i with
          | none =>
            dsimp only
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs02⟩⟩
          | some entry =>
            dsimp only
            by_cases hcond : (keyEqArr hd.name sn && Nat.beq (hCollectAppSpineRev te).argsRev.length entry.numParams &&
                Nat.beq hd.levels.length entry.levelParams.length &&
                entry.fireOk hd.levels) = true
            · rw [ite_eq_left hcond]
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨⟨⟨hsnEq0, halen0⟩, hulen0⟩, hfire0⟩ := hcond
              have hsnEq : hd.name = sn := keyEqArr_sound hsnEq0
              have halen : (hCollectAppSpineRev te).argsRev.length = entry.numParams := Nat.eq_of_beq_eq_true halen0
              have hulen : hd.levels.length = entry.levelParams.length := Nat.eq_of_beq_eq_true hulen0
              have hfire : FireSem entry.toProjEntry hd.levels := HProjEntry.fireOk_sound hfire0
              have hsnIs : ((envAt st.taskLimit).find? sn).isSome = true := by
                have h0 := he.2.2; rw [HExpr.toExpr, expandLets_proj, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.1
              have hfpE : (envAt st.taskLimit).findProj? sn i = some entry.toProjEntry := by
                have h1 := htc'.agree.findProj_of_isSome i hsnIs
                have hfp' : taskCtx.findProj? sn i = some entry := hsnEq ▸ hfp
                rw [hfp'] at h1; exact h1.symm
              have hfnRaw := hExprAsConst?_eq_some_3 hhd
              have hga := expandLets_getApp_of_nonLetFn st.lets te.toExpr
                (fun _ _ hfv => by rw [← hspSpec.2.2.1, hfnRaw] at hfv; exact nomatch hfv)
              have hfnEq : (expandLets st.lets te.toExpr).getAppFn = .const sn hd.levels := by
                rw [hga.1, ← hspSpec.2.2.1, hfnRaw, expandLets_const, hsnEq]
              have hargsE : (hCollectAppSpineRev te).argsRev.reverse.map (fun a => expandLets st.lets a.toExpr) =
                  (expandLets st.lets te.toExpr).getAppArgs := by
                have h1 : (hCollectAppSpineRev te).argsRev.map (fun a => expandLets st.lets a.toExpr) =
                    ((hCollectAppSpineRev te).argsRev.map HExpr.toExpr).map (expandLets st.lets) := by
                  rw [List.map_map]; rfl
                rw [hga.2, List.map_reverse, h1, hspSpec.2.2.2, ← List.map_reverse, List.reverse_reverse]
              have halenE : (expandLets st.lets te.toExpr).getAppArgs.length = entry.numParams := by
                rw [← hargsE, List.length_map, List.length_reverse]; exact halen
              have hbodyWf : entry.body.Wf :=
                htc'.agree.findProj_wf hsnIs (hsnEq ▸ hfp)
              have hbodyInfo : entry.body.toExpr.constsResolve (envAt st.taskLimit) = true ∧
                  fvarBoundDeep entry.body.toExpr = 0 := by
                obtain ⟨tbl, hfTbl, hiTbl, hentEq⟩ := Ix.Kernel.Env.findProj?_some hfpE
                obtain ⟨hsz, hb⟩ := (htc'.envWF _ (List.mem_of_find?_eq_some hfTbl)).2.2.2.2.2.2.1 tbl rfl
                have hi' : i < tbl.bodies.size := hsz ▸ hiTbl
                have hget : tbl.bodies[i]? = some tbl.bodies[i] := by simp [hi']
                have hbdEq : entry.body.toExpr = tbl.bodies[i] := by
                  have h1 : entry.toProjEntry.body = (tbl.entry i).body := congrArg ProjEntry.body hentEq
                  simpa [HProjEntry.toProjEntry, ProjTable.entry, hi'] using h1
                have hinfo := hb i _ hget
                exact ⟨hbdEq ▸ hinfo.2.2.1,
                  hbdEq ▸ fvarBoundDeep_of_hasFvar_false _ hinfo.1⟩
              have hproj := nbeProjEntryTypeAtClosedRevS_spec (d := d) (us := hd.levels) hi2 hbodyWf
                (hs02.limEq ▸ hbodyInfo.1) hbodyInfo.2 (hs02.limEq ▸ hs02.letsEq ▸ hpeOk)
                (hs02.letsEq ▸ hpeWs)
                (fun a ha => by
                  rw [hs02.limEq, hs02.letsEq]
                  exact ⟨hspOk.2 a ha, hspWs.2 _ (List.mem_map_of_mem (List.mem_reverse.mpr ha))⟩)
              exact ⟨fun out st' h => by
                obtain ⟨hoOk0, hoWs0, hto0, hi', hs'⟩ := hproj.1 out st' h
                refine ⟨hi', hs02.trans hs', hs02.limEq ▸ hs02.letsEq ▸ hoOk0, hs02.letsEq ▸ hoWs0, ?_⟩
                have hto := hs02.letsEq ▸ hto0
                rw [HExpr.toExpr, expandLets_proj, hto, hargsE]
                exact .proj hinfP hredT hfnEq hfpE halenE hulen hfire,
                fun st' h => by obtain ⟨hi', hs'⟩ := hproj.2 st' h; exact ⟨hi', hs02.trans hs'⟩⟩
            · rw [ite_eq_right hcond]
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi2, hs02⟩⟩

/-! ### 29. `nbeInferIO` -/

private theorem nbeInferIO_succ (ctx : FinalHEnv .anon) (depth : Nat)
    (e : HExpr .anon) (st : NbEWorkerState) :
    nbeInferIO (fuel + 1) ctx depth e st =
    match e with
    | .sort _ _ u => .ok (HExpr.mkSort (.succ u)) st
    | .fvar _ _ idx ty =>
      if Nat.blt idx depth then .ok ty st
      else if st.lets.checkLetFVar idx depth ty then .ok ty st
      else .err st
    | .const _ _ n us =>
      match ctx.findSlot? n with
      | none => .err st
      | some (slot, ci) =>
        if ci.isTowerEntry then .err st
        else
          let cv := ci.toConstantVal
          if Nat.beq us.length cv.levelParams.length then
            let ⟨ty, st1⟩ := nbeConstTyAt slot cv us st
            .ok ty st1
          else .err st
    | .lit _ _ (.natVal _) => if ctx.hasNat then .ok (HExpr.mkConst natName []) st else .err st
    | .lit _ _ (.strVal _) => if ctx.hasStr then .ok (HExpr.mkConst stringName []) st else .err st
    | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err st
    | .forallE _ _ _ _ _ | .lam _ _ _ _ _ | .app _ _ _ _ | .proj _ _ _ _ _ =>
      let k := HExpr.fvarBound e
      if hHasNoLetFVar e && Nat.ble k depth then
        match st.inferIOC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match st.inferC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
          | some hit => .ok hit st
          | none =>
            match nbeInferIOStep fuel ctx k e st with
            | .err st1 => .err st1
            | .ok out st1 =>
              if hHasNoLetFVar out && HExpr.fvarBoundLe k out then
                .ok out (st1.setInferIO e out k)
              else if HExpr.fvarBoundLe k out then .ok out st1
              else .err st1
      else if !hHasNoLetFVar e then
        match st.inferIOC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match nbeInferIOStep fuel ctx depth e st with
          | .err st1 => .err st1
          | .ok out st1 => .ok out (st1.setInferIO e out depth)
      else nbeInferIOStep fuel ctx depth e st := rfl

private theorem nbeInferIO_cached_body_sound
    (htl : NbETimeline ctxF envAt)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel)
    (d : Nat) (e : HExpr .anon) (st : NbEWorkerState)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    (hlim : st.taskLimit = UInt32.ofNat tLim)
    (he : NbEExprOk (envAt st.taskLimit) st.lets e)
    (hwsE : (expandLets st.lets e.toExpr).wscopedB d = true) :
    let k := HExpr.fvarBound e
    let body : NbEExprRes :=
      if hHasNoLetFVar e && Nat.ble k d then
        match st.inferIOC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match st.inferC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
          | some hit => .ok hit st
          | none =>
            match nbeInferIOStep fuel taskCtx k e st with
            | .err st1 => .err st1
            | .ok out st1 =>
              if hHasNoLetFVar out && HExpr.fvarBoundLe k out then
                .ok out (st1.setInferIO e out k)
              else if HExpr.fvarBoundLe k out then .ok out st1
              else .err st1
      else if !hHasNoLetFVar e then
        match st.inferIOC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match nbeInferIOStep fuel taskCtx d e st with
          | .err st1 => .err st1
          | .ok out st1 => .ok out (st1.setInferIO e out d)
      else nbeInferIOStep fuel taskCtx d e st
    (∀ out st', body = .ok out st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      Infer (envAt st.taskLimit) .io d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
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
    cases h1 : st.inferIOC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
    | some hit =>
      dsimp only
      obtain ⟨hW, hBel, hInf, hFv, hWs, _, hCr⟩ :=
        NbEWorkerInv.inferCache_hit htl hinv hinv.inferIOOk he.1 hkLt64 hfvK h1
      exact ⟨fun o st' h => by
        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
        exact ⟨hinv, .refl _, ⟨hW, hBel, hCr⟩, wscopedB_mono hkd hWs,
          Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed st.taskLimit) hkd hfvK hFv hInf⟩,
        fun _ h => nomatch h⟩
    | none =>
      dsimp only
      cases h2 : st.inferC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
      | some hit =>
        dsimp only
        obtain ⟨hW, hBel, hInf, hFv, hWs, _, hCr⟩ :=
          NbEWorkerInv.inferCache_hit htl hinv hinv.inferOk he.1 hkLt64 hfvK h2
        exact ⟨fun o st' h => by
          obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
          exact ⟨hinv, .refl _, ⟨hW, hBel, hCr⟩, wscopedB_mono hkd hWs,
            Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed st.taskLimit) hkd hfvK hFv hInf.toIO⟩,
          fun _ h => nomatch h⟩
      | none =>
        dsimp only
        have his := ih.inferIOStep k e st hkLeB hinv hlim he hwsK
        cases hr : nbeInferIOStep fuel taskCtx k e st with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := his.2 st1 hr
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
        | ok out st1 =>
          dsimp only; obtain ⟨hi1, hs1, hoOk, hoWs, hinfK⟩ := his.1 out st1 hr
          have hfvOutK := fvarBoundDeep_le_of_wscopedB hoWs
          have hinfD := Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed st.taskLimit) hkd hfvK hfvOutK hinfK
          have hoWsD := wscopedB_mono hkd hoWs
          by_cases hstC : (hHasNoLetFVar out && HExpr.fvarBoundLe k out) = true
          · rw [ite_eq_left hstC]
            have hnoOut := ((Bool.and_eq_true _ _).mp hstC).1
            have hexpOut := expandLets_of_hHasNoLetFVar st.lets hoOk.1 hnoOut
            have hC : (hIsCrossCacheSize e.metaW && hHasNoLetFVar e) = true →
                NbEInferCrossRel envAt .io st1.taskLimit st1.taskCaps e out := fun _ => by
              refine ⟨he.1, hoOk.1, hnoE, hnoOut, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hs1.limEq, ← hkEq, ← hexpE, ← hexpOut]; exact hinfK
              · rw [← hkEq, ← hexpOut]; exact hfvOutK
              · rw [← hkEq, ← hexpOut]; exact hoWs
              · rw [hs1.limEq, ← hexpE]; exact he.2.2
              · rw [hs1.limEq, ← hexpOut]; exact hoOk.2.2
            have hT : (hIsCrossCacheSize e.metaW && hHasNoLetFVar e) = false →
                NbEInferTaskRel (envAt st1.taskLimit) st1.lets .io k e out := fun _ => by
              rw [hs1.limEq, hs1.letsEq]
              exact ⟨he.1, hoOk.1, he.2.1, hoOk.2.1, hinfK, hfvK, hfvOutK, hoWs, he.2.2, hoOk.2.2⟩
            obtain ⟨hi', hst'⟩ := NbEWorkerInv.setInferIO hi1 hkLt64 hC hT
            exact ⟨fun o st' h => by
              obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
              exact ⟨hi', hs1.trans (NbERedStep.ofLetsEq hst' (st1.setInferIO_letsEq e out k)), hoOk, hoWsD, hinfD⟩,
              fun _ h => nomatch h⟩
          · rw [ite_eq_right hstC]
            by_cases hfb : HExpr.fvarBoundLe k out = true
            · rw [ite_eq_left hfb]
              exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h; exact ⟨hi1, hs1, hoOk, hoWsD, hinfD⟩,
                     fun _ h => nomatch h⟩
            · rw [ite_eq_right hfb]
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
  · rw [ite_eq_right hc1]
    by_cases hhasLet : (!hHasNoLetFVar e) = true
    · rw [ite_eq_left hhasLet]
      have hnoF : hHasNoLetFVar e = false := by cases h0 : hHasNoLetFVar e <;> simp [h0] at hhasLet ⊢
      have hfvD := fvarBoundDeep_le_of_wscopedB hwsE
      cases h1 : st.inferIOC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
      | some hit =>
        dsimp only
        obtain ⟨hW, hBel, hInf, _, hWs, _, hCr⟩ :=
          NbEWorkerInv.inferCache_hit htl hinv hinv.inferIOOk he.1 hdLt64 hfvD h1
        exact ⟨fun o st' h => by obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm; exact ⟨hinv, .refl _, ⟨hW, hBel, hCr⟩, hWs, hInf⟩,
               fun _ h => nomatch h⟩
      | none =>
        dsimp only
        have his := ih.inferIOStep d e st hdLe hinv hlim he hwsE
        cases hr : nbeInferIOStep fuel taskCtx d e st with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := his.2 st1 hr
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hi1, hs1⟩⟩
        | ok out st1 =>
          dsimp only; obtain ⟨hi1, hs1, hoOk, hoWs, hinfD⟩ := his.1 out st1 hr
          have hC : (hIsCrossCacheSize e.metaW && hHasNoLetFVar e) = true →
              NbEInferCrossRel envAt .io st1.taskLimit st1.taskCaps e out := fun hc => by
            rw [hnoF, Bool.and_false] at hc; exact nomatch hc
          have hT : (hIsCrossCacheSize e.metaW && hHasNoLetFVar e) = false →
              NbEInferTaskRel (envAt st1.taskLimit) st1.lets .io d e out := fun _ => by
            rw [hs1.limEq, hs1.letsEq]
            exact ⟨he.1, hoOk.1, he.2.1, hoOk.2.1, hinfD, hfvD, fvarBoundDeep_le_of_wscopedB hoWs, hoWs, he.2.2, hoOk.2.2⟩
          obtain ⟨hi', hst'⟩ := NbEWorkerInv.setInferIO hi1 hdLt64 hC hT
          exact ⟨fun o st' h => by
            obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
            exact ⟨hi', hs1.trans (NbERedStep.ofLetsEq hst' (st1.setInferIO_letsEq e out d)), hoOk, hoWs, hinfD⟩,
            fun _ h => nomatch h⟩
    · rw [ite_eq_right hhasLet]
      exact ih.inferIOStep d e st hdLe hinv hlim he hwsE

theorem step_nbeInferIO (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbERedCoreSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st →
      st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets e →
      (expandLets st.lets e.toExpr).wscopedB d = true →
      (∀ out st', nbeInferIO (fuel + 1) taskCtx d e st = .ok out st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        (expandLets st.lets out.toExpr).wscopedB d = true ∧
        Infer (envAt st.taskLimit) .io d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
      (∀ st', nbeInferIO (fuel + 1) taskCtx d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro d e st hdLe hinv hlim he hwsE
  have htc' := htc st hlim
  rw [nbeInferIO_succ]; dsimp only
  cases e with
  | sort _ _ u =>
    dsimp only
    exact ⟨fun out st' h => by
      obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
      refine ⟨hinv, .refl _, ⟨.sort _, trivial, by rw [HExpr.toExpr_mkSort, expandLets_sort]; rfl⟩,
        by rw [HExpr.toExpr_mkSort, expandLets_sort]; simp only [Expr.wscopedB], ?_⟩
      rw [HExpr.toExpr, expandLets_sort, HExpr.toExpr_mkSort, expandLets_sort]; exact .sort,
      fun _ h => nomatch h⟩
  | fvar hh mm idx ty =>
    dsimp only
    by_cases hlt : Nat.blt idx d = true
    · rw [ite_eq_left hlt]
      have hidxLt : idx < d := nat_lt_of_blt_eq_true_nbe hlt
      have hgn := expandLets_getVal_none_of_lt_base st.lets (Nat.lt_of_lt_of_le hidxLt hdLe)
      have hexpF : expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr = .fvar idx (expandLets st.lets ty.toExpr) :=
        expandLets_fvar_of_getVal_none st.lets hgn
      have htyCr : (expandLets st.lets ty.toExpr).constsResolve (envAt st.taskLimit) = true := by
        have h0 := he.2.2; rw [hexpF] at h0; exact h0
      have htyWs : (expandLets st.lets ty.toExpr).wscopedB d = true := by
        rw [hexpF, Expr.wscopedB, Bool.and_eq_true] at hwsE
        exact wscopedB_mono (Nat.le_of_lt hidxLt) hwsE.2
      exact ⟨fun out st' h => by
        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
        exact ⟨hinv, .refl _, ⟨he.1.inv_fvar, he.2.1.2, htyCr⟩, htyWs, by rw [hexpF]; exact .fvar hidxLt⟩,
        fun _ h => nomatch h⟩
    · rw [ite_eq_right hlt]
      by_cases hchk : st.lets.checkLetFVar idx d ty = true
      · rw [ite_eq_left hchk]
        have hchk0 := hchk; unfold NbELetStore.checkLetFVar at hchk0
        by_cases hltB : Nat.blt idx nbeLetFVarBase = true
        · rw [ite_eq_left hltB] at hchk0; exact nomatch hchk0
        · rw [ite_eq_right hltB] at hchk0
          simp only [Bool.and_eq_true] at hchk0
          obtain ⟨⟨⟨⟨hkc, hvs⟩, _⟩, hdle⟩, htyEq⟩ := hchk0
          have hkc' : idx - nbeLetFVarBase < st.lets.count.toNat := nat_lt_of_blt_eq_true_nbe hkc
          have hdle' : st.lets.getDepth (idx - nbeLetFVarBase) ≤ d := Nat.le_of_ble_eq_true hdle
          have htyTo : ty.toExpr = (st.lets.tys.getD (idx - nbeLetFVarBase) HExpr.dummy).toExpr :=
            hexprEqFO_toExpr htyEq
          have hgv : st.lets.getVal? idx = some (st.lets.vals.getD (idx - nbeLetFVarBase) HExpr.dummy) := by
            unfold NbELetStore.getVal?; rw [ite_eq_right hltB]; dsimp only
            rw [ite_eq_left (by simp [hkc, hvs])]
          have hexpF : expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr =
              expandLets st.lets (st.lets.vals.getD (idx - nbeLetFVarBase) HExpr.dummy).toExpr :=
            expandLets_fvar_of_getVal_some hinv.letsInv.wf hgv
          have hsem := hinv.letsInv.sem (idx - nbeLetFVarBase) hkc'
          have htyCr : (expandLets st.lets ty.toExpr).constsResolve (envAt st.taskLimit) = true := by
            rw [htyTo]; exact hsem.2.2.2.2.2.2.1
          have htyWs := NbELetStore.checkLetFVar_wscopedB hinv.letsInv hchk
          have hinfIO : Infer (envAt st.taskLimit) .io d (expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr)
              (expandLets st.lets ty.toExpr) := by
            rw [hexpF, htyTo]
            exact Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed st.taskLimit) hdle'
              hsem.2.1 hsem.2.2.1 hsem.2.2.2.2.2.2.2.2.toIO
          exact ⟨fun out st' h => by
            obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
            exact ⟨hinv, .refl _, ⟨he.1.inv_fvar, he.2.1.2, htyCr⟩, htyWs, hinfIO⟩,
            fun _ h => nomatch h⟩
      · rw [ite_eq_right hchk]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
  | const hh mm n us =>
    dsimp only
    cases hfs : taskCtx.findSlot? n with
    | none =>
      dsimp only
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
    | some p =>
      rcases p with ⟨slot, ci⟩; dsimp only
      by_cases htw : ci.isTowerEntry = true
      · rw [ite_eq_left htw]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
      · rw [ite_eq_right htw]
        have hnt : ci.isTowerEntry = false := by cases h0 : ci.isTowerEntry <;> simp [h0] at htw ⊢
        by_cases hlen : Nat.beq us.length ci.toConstantVal.levelParams.length = true
        · rw [ite_eq_left hlen]
          have hhis : ((envAt st.taskLimit).find? n).isSome = true := by
            have h0 := he.2.2; rw [HExpr.toExpr, expandLets_const] at h0; exact h0
          obtain ⟨hfe, hciWf⟩ := htc'.findSlot_of_isSome hfs hhis
          have hct := nbeConstTyAt_spec htl htc' hinv hfs hnt hfe hciWf (us := us)
          cases hr : nbeConstTyAt slot ci.toConstantVal us st with
          | mk ty st1 =>
            rw [hr] at hct; dsimp only at hct ⊢
            have htyOk := NbEExprOk.of_noLet (lts := st.lets) hct.1 hct.2.1 hct.2.2.2.1
            have htyWs : (expandLets st.lets ty.toExpr).wscopedB d = true := by
              rw [expandLets_of_hHasNoLetFVar _ hct.1 hct.2.1]
              exact wscopedB_of_fvarBoundDeep_zero d hct.2.2.2.2.1
            have hlenE : us.length = ci.toConstInfo.toConstantVal.levelParams.length := by
              rw [← ci.toConstInfo_toConstantVal]; exact Nat.eq_of_beq_eq_true hlen
            exact ⟨fun out st' h => by
              obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
              refine ⟨hct.2.2.2.2.2.1, hct.2.2.2.2.2.2, htyOk, htyWs, ?_⟩
              rw [HExpr.toExpr, expandLets_const, expandLets_of_hHasNoLetFVar _ hct.1 hct.2.1, hct.2.2.1]
              have hcvEq := ci.toConstInfo_toConstantVal
              have hlp : ci.toConstantVal.levelParams = ci.toConstInfo.toConstantVal.levelParams :=
                congrArg ConstantVal.levelParams hcvEq
              have hty : ci.toConstantVal.type.toExpr = ci.toConstInfo.toConstantVal.type :=
                congrArg ConstantVal.type hcvEq
              rw [hlp, hty]
              exact .const hfe (by cases ci <;> simp [HConstInfo.isTowerEntry, HConstInfo.toConstInfo, ConstantInfo.isTowerEntry] at hnt ⊢) hlenE,
              fun _ h => nomatch h⟩
        · rw [ite_eq_right hlen]
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
  | lit hh mm l =>
    cases l with
    | natVal n =>
      dsimp only
      by_cases hn : taskCtx.hasNat = true
      · rw [ite_eq_left hn]
        have hns : Ix.Kernel.natLitSupported (envAt st.taskLimit) = true := htc'.agree.caps.1 ▸ hn
        exact ⟨fun out st' h => by
          obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
          refine ⟨hinv, .refl _, ⟨.const _ _, trivial, by rw [HExpr.toExpr_mkConst, expandLets_const]; exact (Ix.Kernel.constsResolve_natLit_of_supported hns).1⟩,
            by rw [HExpr.toExpr_mkConst, expandLets_const]; simp only [Expr.wscopedB], ?_⟩
          rw [HExpr.toExpr, expandLets_lit, HExpr.toExpr_mkConst, expandLets_const]; exact .natLit hns,
          fun _ h => nomatch h⟩
      · rw [ite_eq_right hn]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
    | strVal s =>
      dsimp only
      by_cases hs : taskCtx.hasStr = true
      · rw [ite_eq_left hs]
        have hss : Ix.Kernel.strLitSupported (envAt st.taskLimit) = true := htc'.agree.caps.2.1 ▸ hs
        exact ⟨fun out st' h => by
          obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h.symm
          refine ⟨hinv, .refl _, ⟨.const _ _, trivial, by rw [HExpr.toExpr_mkConst, expandLets_const]; exact (Ix.Kernel.constsResolve_strLit_of_supported hss).2.1⟩,
            by rw [HExpr.toExpr_mkConst, expandLets_const]; simp only [Expr.wscopedB], ?_⟩
          rw [HExpr.toExpr, expandLets_lit, HExpr.toExpr_mkConst, expandLets_const]; exact .strLit hss,
          fun _ h => nomatch h⟩
      · rw [ite_eq_right hs]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
  | letE _ _ _ _ _ _ | bvar _ _ _ =>
    dsimp only
    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h.symm; exact ⟨hinv, .refl _⟩⟩
  | forallE hh mm ty b mb =>
    exact nbeInferIO_cached_body_sound htl ih d (HExpr.forallE hh mm ty b mb) st hdLe hinv hlim he hwsE
  | lam hh mm ty b mb =>
    exact nbeInferIO_cached_body_sound htl ih d (HExpr.lam hh mm ty b mb) st hdLe hinv hlim he hwsE
  | app hh mm f a =>
    exact nbeInferIO_cached_body_sound htl ih d (HExpr.app hh mm f a) st hdLe hinv hlim he hwsE
  | proj hh mm sn i pe =>
    exact nbeInferIO_cached_body_sound htl ih d (HExpr.proj hh mm sn i pe) st hdLe hinv hlim he hwsE

end MutualSteps3

/-! ## Section 2: Master Fuel Induction (`nbeRedCore_sound`) -/

theorem nbeRedCore_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim : Nat}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim) :
    ∀ fuel : Nat, NbERedCoreSound ctxF taskCtx envAt lps tLim fuel
  | 0 => nbeRedCore_zero ctxF taskCtx envAt lps tLim
  | fuel + 1 =>
    let ih := nbeRedCore_sound htl htc fuel
    { reduceNat := step_nbeReduceNat htc ih
      iotaRec := step_nbeIotaRec htl htc ih
      majorToCtor := step_nbeMajorToCtor htl htc ih
      structEtaCertWith := (step_nbeStructEtaCertWith_both htl htc ih).1
      structEtaCertWith_proj := (step_nbeStructEtaCertWith_both htl htc ih).2
      defEqMaskedNonProof := step_nbeDefEqMaskedNonProof ih
      defEqMaskedProofs := step_nbeDefEqMaskedProofs htc ih
      defEqConstSpineMasked := step_nbeDefEqConstSpineMasked ih
      defeqCore := step_nbeDefEqCore htl htc ih
      whnfCoreStep := step_nbeWhnfCoreStep htl htc ih
      whnfCore := step_nbeWhnfCore htl ih
      inferIO := step_nbeInferIO htl htc ih
      inferIOStep := step_nbeInferIOStep htc ih
      structUnitCert := step_nbeStructUnitCert htl htc ih
      proofIrrel := step_nbeProofIrrel htc ih
      propIrrel := step_nbePropIrrel ih
      stuckIrrel := step_nbeStuckIrrel ih
      defeqStuck := step_nbeDefEqStuck htl htc ih
      whnfLoop := step_nbeWhnfLoop htl htc ih
      whnf := step_nbeWhnf htl htc ih
      iotaCertsSpine := step_nbeIotaCertsSpine ih
      structEtaProjCerts := step_nbeStructEtaProjCerts htl htc ih
      etaCert := step_nbeEtaCert ih
      defEqList := step_nbeDefEqList ih
      defeq := step_nbeDefEq htl htc ih
      whnfBetaSpine := step_nbeWhnfBetaSpine ih
      inferIOAppSpine := step_nbeInferIOAppSpine ih
      inferIOForallTele := step_nbeInferIOForallTele htl ih
      inferIOLamTele := step_nbeInferIOLamTele htl htc ih
      defeqTele := step_nbeDefEqTele ih }

/-! ## Section 3: Public Entrypoints for `NbESound.lean` -/

theorem nbeWhnf_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim fuel d : Nat} {e : HExpr .anon} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    (hlim : st.taskLimit = UInt32.ofNat tLim)
    (he : NbEExprOk (envAt st.taskLimit) st.lets e)
    (hws : (expandLets st.lets e.toExpr).wscopedB d = true) :
    (∀ out st', nbeWhnf fuel taskCtx d e st = .ok out st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
    (∀ st', nbeWhnf fuel taskCtx d e st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') :=
  (nbeRedCore_sound htl htc fuel).whnf d e st hdLe hinv hlim he hws

theorem nbeWhnfCore_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim fuel d : Nat} {cheap : Bool} {e : HExpr .anon} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    (hlim : st.taskLimit = UInt32.ofNat tLim)
    (he : NbEExprOk (envAt st.taskLimit) st.lets e)
    (hws : (expandLets st.lets e.toExpr).wscopedB d = true) :
    (∀ out st', nbeWhnfCore fuel taskCtx cheap d e st = .ok out st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
    (∀ st', nbeWhnfCore fuel taskCtx cheap d e st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') :=
  (nbeRedCore_sound htl htc fuel).whnfCore cheap d e st hdLe hinv hlim he hws

theorem nbeDefEq_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim fuel d : Nat} {useCache : Bool} {a b : HExpr .anon} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    (hlim : st.taskLimit = UInt32.ofNat tLim)
    (ha : NbEExprOk (envAt st.taskLimit) st.lets a)
    (hb : NbEExprOk (envAt st.taskLimit) st.lets b)
    (hwsA : (expandLets st.lets a.toExpr).wscopedB d = true)
    (hwsB : (expandLets st.lets b.toExpr).wscopedB d = true) :
    (∀ res st', nbeDefEq fuel taskCtx d useCache a b st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → DefEq (envAt st.taskLimit) d (expandLets st.lets a.toExpr) (expandLets st.lets b.toExpr))) ∧
    (∀ st', nbeDefEq fuel taskCtx d useCache a b st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') :=
  (nbeRedCore_sound htl htc fuel).defeq d useCache a b st hdLe hinv hlim ha hb hwsA hwsB

theorem nbeInferIO_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim fuel d : Nat} {e : HExpr .anon} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    (hlim : st.taskLimit = UInt32.ofNat tLim)
    (he : NbEExprOk (envAt st.taskLimit) st.lets e)
    (hws : (expandLets st.lets e.toExpr).wscopedB d = true) :
    (∀ out st', nbeInferIO fuel taskCtx d e st = .ok out st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      (expandLets st.lets out.toExpr).wscopedB d = true ∧
      Infer (envAt st.taskLimit) .io d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
    (∀ st', nbeInferIO fuel taskCtx d e st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') :=
  (nbeRedCore_sound htl htc fuel).inferIO d e st hdLe hinv hlim he hws

theorem nbeDefEqConstSpineMasked_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim fuel d : Nat} {fnName : Key .anon} {us : List Level}
    {as₁ as₂ : List (HExpr .anon)} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    (hlim : st.taskLimit = UInt32.ofNat tLim)
    (has1 : ∀ a ∈ as₁, NbEExprOk (envAt st.taskLimit) st.lets a ∧ (expandLets st.lets a.toExpr).wscopedB d = true)
    (has2 : ∀ b ∈ as₂, NbEExprOk (envAt st.taskLimit) st.lets b ∧ (expandLets st.lets b.toExpr).wscopedB d = true) :
    (∀ res st', nbeDefEqConstSpineMasked fuel taskCtx d fnName us as₁ as₂ st = .ok res st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (res = true → DefEqList (envAt st.taskLimit) d
        (as₁.map (fun a => expandLets st.lets a.toExpr))
        (as₂.map (fun b => expandLets st.lets b.toExpr)))) ∧
    (∀ st', nbeDefEqConstSpineMasked fuel taskCtx d fnName us as₁ as₂ st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') :=
  (nbeRedCore_sound htl htc fuel).defEqConstSpineMasked d fnName us as₁ as₂ st hdLe hinv hlim has1 has2

theorem nbeEnsureSort_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim fuel d : Nat} {e : HExpr .anon} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    (hlim : st.taskLimit = UInt32.ofNat tLim)
    (he : NbEExprOk (envAt st.taskLimit) st.lets e)
    (hws : (expandLets st.lets e.toExpr).wscopedB d = true) :
    let r := nbeEnsureSort fuel taskCtx d e st
    NbEWorkerInv ctxF envAt lps r.2 ∧ NbERedStep st r.2 ∧
    (∀ u, r.1 = some u → Red (envAt st.taskLimit) d (expandLets st.lets e.toExpr) (.sort u)) := by
  unfold nbeEnsureSort
  have hw := nbeWhnf_sound (fuel := fuel) htl htc hdLe hinv hlim he hws
  cases hr : nbeWhnf fuel taskCtx d e st with
  | err st1 =>
    dsimp only; obtain ⟨hi1, hs1⟩ := hw.2 st1 hr
    exact ⟨hi1, hs1, fun _ h => nomatch h⟩
  | ok w st1 =>
    dsimp only; obtain ⟨hi1, hs1, _, _, hred⟩ := hw.1 w st1 hr
    refine ⟨hi1, hs1, fun u hu => ?_⟩
    have hwEq := hExprAsSort?_eq_some_3 hu
    rw [hwEq, expandLets_sort] at hred; exact hred

theorem nbeTypeSortPW_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim fuel d : Nat} {ty : HExpr .anon} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st)
    (hlim : st.taskLimit = UInt32.ofNat tLim)
    (hty : NbEExprOk (envAt st.taskLimit) st.lets ty)
    (hws : (expandLets st.lets ty.toExpr).wscopedB d = true) :
    let r := nbeTypeSortPW fuel taskCtx d ty st
    NbEWorkerInv ctxF envAt lps r.2 ∧ NbERedStep st r.2 ∧
    (∀ pw, r.1 = some pw →
      Ix.Kernel.typeSortPW (envAt st.taskLimit).find? (expandLets st.lets ty.toExpr) = some pw ∨
      ∃ sty u, Infer (envAt st.taskLimit) .io d (expandLets st.lets ty.toExpr) sty ∧
        Red (envAt st.taskLimit) d sty (.sort u) ∧ Level.zeronessOf u = pw) := by
  unfold nbeTypeSortPW
  have htc' := htc st hlim
  cases hts : (if hHasNoLetFVar ty = true then hTypeSortPW taskCtx ty else none) with
  | some pw =>
    dsimp only
    have htsInfo : hHasNoLetFVar ty = true ∧ hTypeSortPW taskCtx ty = some pw := by
      by_cases hno : hHasNoLetFVar ty = true
      · rw [ite_eq_left hno] at hts; exact ⟨hno, hts⟩
      · rw [ite_eq_right hno] at hts; exact nomatch hts
    have hexp := expandLets_of_hHasNoLetFVar st.lets hty.1 htsInfo.1
    have htsE := hTypeSortPW_sound htc'.agree (hexp ▸ hty.2.2) htsInfo.2
    exact ⟨hinv, .refl _, fun pw' h => by
      obtain rfl := Option.some.inj h; exact Or.inl (hexp.symm ▸ htsE)⟩
  | none =>
    dsimp only
    have hinf := nbeInferIO_sound (fuel := fuel) htl htc hdLe hinv hlim hty hws
    cases hr1 : nbeInferIO fuel taskCtx d ty st with
    | err st1 =>
      dsimp only; obtain ⟨hi1, hs1⟩ := hinf.2 st1 hr1
      exact ⟨hi1, hs1, fun _ h => nomatch h⟩
    | ok sty st1 =>
      dsimp only; obtain ⟨hi1, hs1, hstyOk, hstyWs, hinfTy⟩ := hinf.1 sty st1 hr1
      have hw := nbeWhnf_sound (fuel := fuel) htl htc hdLe hi1 (hs1.limEq.trans hlim)
        (hs1.limEq ▸ hs1.letsEq ▸ hstyOk) (hs1.letsEq ▸ hstyWs)
      cases hr2 : nbeWhnf fuel taskCtx d sty st1 with
      | err st2 =>
        dsimp only; obtain ⟨hi2, hs2⟩ := hw.2 st2 hr2
        exact ⟨hi2, hs1.trans hs2, fun _ h => nomatch h⟩
      | ok wty st2 =>
        dsimp only; obtain ⟨hi2, hs2, _, _, hred0⟩ := hw.1 wty st2 hr2
        cases hsu : hExprAsSort? wty with
        | none =>
          dsimp only; exact ⟨hi2, hs1.trans hs2, fun _ h => nomatch h⟩
        | some u =>
          dsimp only
          have hwEq := hExprAsSort?_eq_some_3 hsu
          have hred : Red (envAt st.taskLimit) d (expandLets st.lets sty.toExpr) (.sort u) := by
            have h0 := hs1.limEq ▸ hs1.letsEq ▸ hred0
            rw [hwEq, expandLets_sort] at h0; exact h0
          exact ⟨hi2, hs1.trans hs2, fun pw h => by
            obtain rfl := Option.some.inj h
            exact Or.inr ⟨expandLets st.lets sty.toExpr, u, hinfTy, hred, rfl⟩⟩

end Ix.ConIx.Verify

import IxVM_A_Refinement.Ordinary.FormersRun
import IxVM_A_Refinement.Ordinary.PrimaryGate
import IxVM_A_Refinement.Ordinary.ElimSpine
import IxVM_A_Refinement.Ordinary.MemberInputs
import IxVM_A_Refinement.Decl.NativeFront
import IxVM_A_Refinement.Levels.Spec

/-! # Extracting `FormersRun` hypotheses from `check_originals` and `peers_agree`

Connects observed `KernelModeled::check_originals` and `KernelModeled::peers_agree` calls
in the ordinary-record IxVM-A candidate (`w9-ordinary-a`) at a store-consistent `ScopedCtx`
to:
- `FormerCore` / `FormerOk` for every declared member in `data`;
- `LvEq` and `StructDomsShared` / `ParamsAgree` across all members;
- Sound `OracleTables` (`T.ann`, `T.inf`) satisfying `FormerOk` and `IdxSortsPinned`,
  ready for `FormersRun.formers_and_idxSorts_oracleOps`. -/

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (KExpr KKey KLevel addrTy addrListEnum ixAddr ScopedCtx)
open IxVM.Refinement.KernelLevels (RepKLevel)
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 150000

/-! ## Section 1: `Level.isEquiv` and `ParamsAgree` helpers -/

theorem level_isEquiv_of_simplify_eq {s s0 : Level}
    (h : Level.simplify s = Level.simplify s0) :
    Level.isEquiv s s0 = some true := by
  rw [Level.isEquiv_eq_withoutPtr, ite_eq_left h]
  rfl

theorem level_isEquiv_of_eq {s s0 : Level} (h : s = s0) :
    Level.isEquiv s s0 = some true :=
  level_isEquiv_of_simplify_eq (congrArg Level.simplify h)

theorem level_isEquiv_of_leq {s s0 : Level}
    (h1 : Level.leq s s0 = some true) (h2 : Level.leq s0 s = some true) :
    Level.isEquiv s s0 = some true := by
  rw [Level.isEquiv_eq_withoutPtr]
  by_cases hs : Level.simplify s = Level.simplify s0
  · rw [ite_eq_left hs]; rfl
  · rw [ite_eq_right hs]
    simp [h1, h2]

theorem paramsAgreeJ_of_structDomsShared {env : Env .anon} {nP : Nat} {ty0 ty : Expr .anon}
    (hshared : Decl.StructDomsShared env ty0 ty nP)
    (hst0 : ∃ tbs tbody, ty0.stripPis nP = some (tbs, tbody))
    (hst : ∃ cbs cbody, ty.stripPis nP = some (cbs, cbody))
    (hclosed : ty.hasFvar = false) :
    ParamsAgreeJ env nP ty0 ty := by
  intro tfvs0 trest0 tfvs trest hop0 hop
  obtain ⟨tbs, tbody, hst0'⟩ := hst0
  obtain ⟨cbs, cbody, hst'⟩ := hst
  exact .inr (hshared.toSharedPins hop0 hop hst0' hst' hclosed)

theorem paramsAgree_refl (env : Env .anon) (nP : Nat) (ty : Expr .anon) :
    ParamsAgree env nP ty ty := by
  intro fvs0 b0 fvs b hop0 hop j hj hj0
  have hpair := Option.some.inj (hop0.symm.trans hop)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  exact DefEq.refl

theorem paramsAgree_zero (env : Env .anon) (ty0 ty : Expr .anon) :
    ParamsAgree env 0 ty0 ty := by
  intro fvs0 b0 fvs b _ hop j hj _
  simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
  obtain ⟨rfl, _⟩ := hop
  exact absurd hj (Nat.not_lt_zero j)

theorem paramsAgree_of_structDomsShared_one {env : Env .anon} {ty0 ty : Expr .anon}
    (hshared : Decl.StructDomsShared env ty0 ty 1) :
    ParamsAgree env 1 ty0 ty := by
  intro fvs0 b0 fvs b hop0 hop j hj hj0
  obtain ⟨tfvs, trest, hopT, hcomp⟩ := hshared
  have heq0 := Option.some.inj (hopT.symm.trans hop0)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq0
  have hlen : fvs.length = 1 := Decl.openPisAtFvars_len 1 hop
  have hj0' : j = 0 := by omega
  subst hj0'
  obtain ⟨cbs, cbody, fv, hstC, hfv, hde⟩ := hcomp 0 (Nat.zero_lt_one)
  have hlenC : cbs.length = 1 := Expr.stripPis_length 1 hstC
  have hcharC := (Decl.openPisAtFvars_eq_instOpen 1 hstC hop).2.2
  have hfv_eq : tfvs[0]'hj0 = fv := by
    rw [List.getElem?_eq_getElem hj0] at hfv
    exact Option.some.inj hfv
  have hfvs_eq : fvs[0]'hj = .fvar 0 (cbs.getD 0 default).1 := by
    have hgetCB : cbs[0]? = some (cbs.getD 0 default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    have h0 := hcharC 0 (cbs.getD 0 default) (fvs[0]'hj) hgetCB (List.getElem?_eq_getElem hj)
    simpa [Decl.instOpen] using h0
  rw [hfvs_eq, hfv_eq]
  simpa [rulesJ, Expr.fvarTypeD, Decl.instOpen] using DefEq.symm hde

theorem paramsAgree_of_structDomsShared_samePrefix {env : Env .anon} {nP : Nat}
    {ty0 ty : Expr .anon}
    {tbs cbs : List (Expr .anon × BinderMeta)} {tbody cbody : Expr .anon}
    (hshared : Decl.StructDomsShared env ty0 ty nP)
    (hst0 : ty0.stripPis nP = some (tbs, tbody))
    (hst : ty.stripPis nP = some (cbs, cbody))
    (hpre : ∀ i < nP - 1, (cbs.getD i default).1 = (tbs.getD i default).1) :
    ParamsAgree env nP ty0 ty := by
  intro fvs0 b0 fvs b hop0 hop j hj hj0
  obtain ⟨tfvs, trest, hopT, hcomp⟩ := hshared
  have heq0 := Option.some.inj (hopT.symm.trans hop0)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq0
  have hlen0 : tfvs.length = nP := Decl.openPisAtFvars_len nP hop0
  have hlen : fvs.length = nP := Decl.openPisAtFvars_len nP hop
  have hlenT : tbs.length = nP := Expr.stripPis_length nP hst0
  have hlenC : cbs.length = nP := Expr.stripPis_length nP hst
  have hchar0 := (Decl.openPisAtFvars_eq_instOpen nP hst0 hop0).2.2
  have hchar := (Decl.openPisAtFvars_eq_instOpen nP hst hop).2.2
  have hprefix : ∀ t < nP - 1, fvs[t]? = tfvs[t]? := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t iht =>
      intro ht
      have htake : fvs.take t = tfvs.take t := by
        apply List.ext_getElem?
        intro s
        by_cases hs : s < t
        · rw [List.getElem?_take_of_lt hs, List.getElem?_take_of_lt hs]
          exact iht s hs (by omega)
        · rw [List.getElem?_take_eq_none (by omega), List.getElem?_take_eq_none (by omega)]
      have htF : t < fvs.length := by omega
      have ht0 : t < tfvs.length := by omega
      have hgetC : cbs[t]? = some (cbs.getD t default) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hgetT : tbs[t]? = some (tbs.getD t default) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hc := hchar t (cbs.getD t default) (fvs[t]'htF) hgetC (List.getElem?_eq_getElem htF)
      have h0 := hchar0 t (tbs.getD t default) (tfvs[t]'ht0) hgetT (List.getElem?_eq_getElem ht0)
      rw [List.getElem?_eq_getElem htF, List.getElem?_eq_getElem ht0, hc, h0, htake, hpre t ht]
  have htakeJ : fvs.take j = tfvs.take j := by
    apply List.ext_getElem?
    intro s
    by_cases hs : s < j
    · rw [List.getElem?_take_of_lt hs, List.getElem?_take_of_lt hs]
      exact hprefix s (by omega)
    · rw [List.getElem?_take_eq_none (by omega), List.getElem?_take_eq_none (by omega)]
  obtain ⟨cbs', cbody', fv, hstC', hfv, hde⟩ := hcomp j (by omega)
  have heqC := Option.some.inj (hst.symm.trans hstC')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqC
  have hfv_eq : tfvs[j]'hj0 = fv := by
    rw [List.getElem?_eq_getElem hj0] at hfv
    exact Option.some.inj hfv
  have hgetC : cbs[j]? = some (cbs.getD j default) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hfj := hchar j (cbs.getD j default) (fvs[j]'hj) hgetC (List.getElem?_eq_getElem hj)
  rw [hfj, htakeJ, hfv_eq]
  simpa [rulesJ, Expr.fvarTypeD] using DefEq.symm hde

theorem paramsAgree_of_same_doms {env : Env .anon} {nP : Nat} {ty0 ty : Expr .anon}
    {tbs cbs : List (Expr .anon × BinderMeta)} {tbody cbody : Expr .anon}
    (hst0 : ty0.stripPis nP = some (tbs, tbody))
    (hst : ty.stripPis nP = some (cbs, cbody))
    (hdoms : ∀ i < nP, (cbs.getD i default).1 = (tbs.getD i default).1) :
    ParamsAgree env nP ty0 ty := by
  intro fvs0 b0 fvs b hop0 hop j hj hj0
  have hlen0 : fvs0.length = nP := Decl.openPisAtFvars_len nP hop0
  have hlen : fvs.length = nP := Decl.openPisAtFvars_len nP hop
  have hlenT : tbs.length = nP := Expr.stripPis_length nP hst0
  have hlenC : cbs.length = nP := Expr.stripPis_length nP hst
  have hchar0 := (Decl.openPisAtFvars_eq_instOpen nP hst0 hop0).2.2
  have hchar := (Decl.openPisAtFvars_eq_instOpen nP hst hop).2.2
  have heqAll : ∀ t < nP, fvs[t]? = fvs0[t]? := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t iht =>
      intro ht
      have htake : fvs.take t = fvs0.take t := by
        apply List.ext_getElem?
        intro s
        by_cases hs : s < t
        · rw [List.getElem?_take_of_lt hs, List.getElem?_take_of_lt hs]
          exact iht s hs (by omega)
        · rw [List.getElem?_take_eq_none (by omega), List.getElem?_take_eq_none (by omega)]
      have htF : t < fvs.length := by omega
      have ht0 : t < fvs0.length := by omega
      have hgetC : cbs[t]? = some (cbs.getD t default) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hgetT : tbs[t]? = some (tbs.getD t default) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hc := hchar t (cbs.getD t default) (fvs[t]'htF) hgetC (List.getElem?_eq_getElem htF)
      have h0 := hchar0 t (tbs.getD t default) (fvs0[t]'ht0) hgetT (List.getElem?_eq_getElem ht0)
      rw [List.getElem?_eq_getElem htF, List.getElem?_eq_getElem ht0, hc, h0, htake, hdoms t ht]
  have hfj := heqAll j (by omega)
  rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj0] at hfj
  rw [Option.some.inj hfj]
  exact DefEq.refl

/-! ## Section 2: `FormerCore` and sound `OracleTables` construction -/

theorem FormerCore.toFormerOk {T : OracleTables} {env : Env .anon} {nP : Nat}
    {ms : MemberShape .anon} {tyA : Expr .anon} {s : Level}
    (hc : FormerCore env nP ms tyA s) (hann : T.ann env 0 ms.cvT.type = some tyA) :
    FormerOk T env nP ms tyA s where
  fresh := hc.fresh
  notReserved := hc.notReserved
  notProjFn := hc.notProjFn
  lpsNodup := hc.lpsNodup
  bounded := hc.bounded
  noFvar := hc.noFvar
  lpsRaw := hc.lpsRaw
  lpsAnn := hc.lpsAnn
  constsResolve := hc.constsResolve
  ann := hann
  tele := hc.tele
  typed := hc.typed

/-- Empty partial oracle tables (trivially sound). -/
def emptyOracleTables : OracleTables where
  ann _ _ _ := none
  inf _ _ _ := none
  srt _ _ _ := none
  wh _ _ _ := none

theorem oracleSound_emptyOracleTables : OracleSound emptyOracleTables where
  ann _ _ _ _ h := nomatch h
  inf _ _ _ _ h := nomatch h
  srt _ _ _ _ h := nomatch h
  wh _ _ _ _ h := nomatch h

/-- Extend `T₀.inf` to pin a sort-reducing inferred type whenever one exists under `rulesJ`. -/
noncomputable def pinSortInf (T₀ : OracleTables) : OracleTables :=
  { T₀ with
    inf := fun env d e =>
      open Classical in
      if h : ∃ ty u, rulesJ.infer env d e ty ∧ rulesJ.sort env d ty u then
        some (Classical.choose h)
      else T₀.inf env d e }

theorem oracleSound_pinSortInf {T₀ : OracleTables} (hT₀ : OracleSound T₀) :
    OracleSound (pinSortInf T₀) where
  ann := hT₀.ann
  inf := fun env d e t h => by
    classical
    unfold pinSortInf at h
    dsimp only at h
    split at h
    · rename_i hex
      have heq := Option.some.inj h
      subst heq
      exact (Classical.choose_spec hex).choose_spec.1
    · exact hT₀.inf env d e t h
  srt := hT₀.srt
  wh := hT₀.wh

theorem idxSortsPinned_pinSortInf {T₀ : OracleTables} {env env₁ : Env .anon}
    (hext : EnvExt env env₁) {nP : Nat} {ms : MemberShape .anon}
    {cvTa : ConstantVal .anon} {stype : Expr .anon}
    (hinf : rulesJ.infer env 0 cvTa.type stype) :
    IdxSortsPinned (pinSortInf T₀) env₁ nP ms cvTa := by
  classical
  intro fvs body hop j hj
  have hex : ∃ domTy u,
      rulesJ.infer env₁ (nP + j) ((fvs.drop nP)[j]'hj).fvarTypeD domTy ∧
      rulesJ.sort env₁ (nP + j) domTy u :=
    former_idx_doms_have_sorts hext hinf hop j hj
  refine ⟨Classical.choose hex, (Classical.choose_spec hex).choose, ?_,
    (Classical.choose_spec hex).choose_spec.2⟩
  unfold pinSortInf
  dsimp only
  rw [dite_eq_left hex]

/-- Lookup the first pair with matching raw expression. -/
noncomputable def lookupExpr (e : Expr .anon) : List (Expr .anon × Expr .anon) → Option (Expr .anon)
  | [] => none
  | (k, v) :: rest =>
    open Classical in
    if k = e then some v else lookupExpr e rest

theorem lookupExpr_mem {e v : Expr .anon} :
    ∀ {pairs : List (Expr .anon × Expr .anon)},
      lookupExpr e pairs = some v → (e, v) ∈ pairs
  | [], h => nomatch h
  | (k, v') :: rest, h => by
    classical
    unfold lookupExpr at h
    split at h
    · rename_i heq
      subst heq
      have hv := Option.some.inj h
      subst hv
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupExpr_mem h)

theorem lookupExpr_isSome_of_mem {e v : Expr .anon} :
    ∀ {pairs : List (Expr .anon × Expr .anon)},
      (e, v) ∈ pairs → ∃ v', lookupExpr e pairs = some v' ∧ (e, v') ∈ pairs
  | [], h => nomatch h
  | (k, v') :: rest, h => by
    classical
    unfold lookupExpr
    by_cases hk : k = e
    · subst hk
      exact ⟨v', ite_eq_left rfl, List.mem_cons_self⟩
    · rw [ite_eq_right hk]
      rcases List.mem_cons.mp h with hhead | htail
      · exact absurd (Prod.mk.inj hhead).1.symm hk
      · obtain ⟨w, hw, hmem⟩ := lookupExpr_isSome_of_mem htail
        exact ⟨w, hw, List.mem_cons_of_mem _ hmem⟩

/-- Pin `T₀.ann` at `(env, 0)` from a list of `(raw, annotated)` pairs, using first-match
lookup so duplicate raw types receive a single canonical annotation. -/
noncomputable def pinAnnList (T₀ : OracleTables) (env : Env .anon)
    (pairs : List (Expr .anon × Expr .anon)) : OracleTables :=
  { T₀ with
    ann := fun env' d e =>
      open Classical in
      if env' = env ∧ d = 0 then
        match lookupExpr e pairs with
        | some e' => some e'
        | none => T₀.ann env' d e
      else T₀.ann env' d e }

theorem oracleSound_pinAnnList {T₀ : OracleTables} (hT₀ : OracleSound T₀)
    {env : Env .anon} {pairs : List (Expr .anon × Expr .anon)}
    (hpairs : ∀ p ∈ pairs, rulesJ.annot env 0 p.1 p.2) :
    OracleSound (pinAnnList T₀ env pairs) where
  ann := fun env' d e e' h => by
    classical
    unfold pinAnnList at h
    dsimp only at h
    split at h
    · rename_i hed
      obtain ⟨rfl, rfl⟩ := hed
      cases hl : lookupExpr e pairs with
      | some v =>
        rw [hl] at h
        have hv := Option.some.inj h
        subst hv
        exact hpairs (e, v) (lookupExpr_mem hl)
      | none =>
        rw [hl] at h
        exact hT₀.ann env' 0 e e' h
    · exact hT₀.ann env' d e e' h
  inf := hT₀.inf
  srt := hT₀.srt
  wh := hT₀.wh

theorem pinAnnList_ann_eq {T₀ : OracleTables} {env : Env .anon}
    {pairs : List (Expr .anon × Expr .anon)} {e v : Expr .anon}
    (hl : lookupExpr e pairs = some v) :
    (pinAnnList T₀ env pairs).ann env 0 e = some v := by
  classical
  unfold pinAnnList
  dsimp only
  rw [ite_eq_left ⟨rfl, rfl⟩, hl]

private theorem forall₂_getElem_of {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), R (xs[i]'hx) (ys[i]'hy)
  | [], [], .nil, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | _ :: _, _ :: _, .cons h _, 0, _, _ => h
  | _ :: _, _ :: _, .cons _ htail, i + 1, hx, hy =>
    forall₂_getElem_of htail i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

/-- Given `FormerCore` certificates for every member (all sharing the same `levelParams`) and
agreement against member 0, construct sound `OracleTables` (`T.ann` and `T.inf`) that satisfy
`FormerOk`, `ParamsAgree`, `Level.isEquiv`, and `IdxSortsPinned`, and run
`FormersRun.formers_and_idxSorts_oracleOps`. -/
theorem formers_and_idxSorts_of_formerCores
    {env : Env .anon} {p₀ : BlockParts .anon} {isRec : Bool}
    {ms0 : MemberShape .anon} {rest : List (MemberShape .anon)}
    {tyA0 : Expr .anon} {s0 : Level} {annsRest : List (Expr .anon × Level)}
    (hmem : p₀.members = ms0 :: rest)
    (hlps : ∀ ms ∈ rest, ms.cvT.levelParams = ms0.cvT.levelParams)
    (h0 : FormerCore env p₀.nP ms0 tyA0 s0)
    (hrest : List.Forall₂ (fun ms a => FormerCore env p₀.nP ms a.1 a.2) rest annsRest)
    (hagree : ∀ a ∈ annsRest,
      ParamsAgree env p₀.nP tyA0 a.1 ∧ Level.isEquiv a.2 s0 = some true) :
    ∃ (T : OracleTables) (annsRest' : List (Expr .anon × Level)),
      OracleSound T ∧
      FormerOk T env p₀.nP ms0 tyA0 s0 ∧
      List.Forall₂ (fun ms a => FormerOk T env p₀.nP ms a.1 a.2) rest annsRest' ∧
      (∀ a ∈ annsRest',
        ParamsAgree env p₀.nP tyA0 a.1 ∧ Level.isEquiv a.2 s0 = some true) ∧
      let cvTa0 : ConstantVal .anon := { ms0.cvT with type := tyA0 }
      let cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest'
      let cvTas := cvTa0 :: cvsRest.map (·.1)
      let p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
      let p := p₀.complete p₁
      let env₁ := consBlockInds p₁ isRec cvTas 0 env
      checkBlockInds (oracleOps T) env p₀ isRec = .ok (env₁, cvTas, p₁) ∧
      EnvExt env env₁ ∧
      ∃ isorts,
        checkBlockIdxSorts (oracleOps T) env₁ p.toBlockShape (p.members.zip cvTas) = .ok isorts ∧
        isorts.length = p.members.length := by
  let pairs : List (Expr .anon × Expr .anon) :=
    (ms0.cvT.type, tyA0) :: List.zipWith (fun ms a => (ms.cvT.type, a.1)) rest annsRest
  have hlenEq : rest.length = annsRest.length := hrest.length_eq
  have hpairs_info : ∀ p ∈ pairs,
      rulesJ.annot env 0 p.1 p.2 ∧
      p.2.allLevelParamsDefined ms0.cvT.levelParams = true ∧
      p.2.constsResolve env = true ∧
      (∃ stype, rulesJ.infer env 0 p.2 stype) ∧
      ParamsAgree env p₀.nP tyA0 p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨h0.ann, h0.lpsAnn, h0.constsResolve, h0.typed, paramsAgree_refl env p₀.nP tyA0⟩
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_zipWith, hlenEq, Nat.min_self] at hi
      simp only [List.getElem_zipWith] at hget
      rw [← hget]
      have hiR : i < rest.length := by omega
      have hfi := forall₂_getElem_of hrest i hiR hi
      have hlpi := hlps rest[i] (List.getElem_mem hiR)
      exact ⟨hfi.ann, hlpi ▸ hfi.lpsAnn, hfi.constsResolve, hfi.typed,
        (hagree annsRest[i] (List.getElem_mem hi)).1⟩
  let T : OracleTables := pinSortInf (pinAnnList emptyOracleTables env pairs)
  have hT_ann : OracleSound (pinAnnList emptyOracleTables env pairs) :=
    oracleSound_pinAnnList oracleSound_emptyOracleTables (fun p hp => (hpairs_info p hp).1)
  have hT : OracleSound T := oracleSound_pinSortInf hT_ann
  have h0_lookup : lookupExpr ms0.cvT.type pairs = some tyA0 := by
    classical
    simp [pairs, lookupExpr]
  have h0_ok : FormerOk T env p₀.nP ms0 tyA0 s0 :=
    h0.toFormerOk (pinAnnList_ann_eq h0_lookup)
  have hbuild : ∀ (rs : List (MemberShape .anon)) (as : List (Expr .anon × Level)),
      (∀ ms ∈ rs, ms.cvT.levelParams = ms0.cvT.levelParams) →
      (∀ i (hi : i < rs.length) (hiA : i < as.length), (rs[i].cvT.type, as[i].1) ∈ pairs) →
      List.Forall₂ (fun ms a => FormerCore env p₀.nP ms a.1 a.2) rs as →
      (∀ a ∈ as, ParamsAgree env p₀.nP tyA0 a.1 ∧ Level.isEquiv a.2 s0 = some true) →
      ∃ as' : List (Expr .anon × Level),
        List.Forall₂ (fun ms a => FormerOk T env p₀.nP ms a.1 a.2) rs as' ∧
        ∀ a ∈ as', ParamsAgree env p₀.nP tyA0 a.1 ∧ Level.isEquiv a.2 s0 = some true := by
    intro rs
    induction rs with
    | nil =>
      intro as _ _ hfa _
      cases hfa
      exact ⟨[], .nil, fun _ h => nomatch h⟩
    | cons m rs ih =>
      intro as hlpR hin hfa hag
      cases hfa with
      | cons hhead htail =>
        rename_i a asTail
        have hin0 : (m.cvT.type, a.1) ∈ pairs :=
          hin 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        obtain ⟨tyA', hlu, hmemP⟩ := lookupExpr_isSome_of_mem hin0
        obtain ⟨_, hlpsAnn', hcr', htyped', hpa'⟩ := hpairs_info (m.cvT.type, tyA') hmemP
        have hlpm : m.cvT.levelParams = ms0.cvT.levelParams := hlpR m List.mem_cons_self
        have hok_head : FormerOk T env p₀.nP m tyA' a.2 := {
          fresh := hhead.fresh
          notReserved := hhead.notReserved
          notProjFn := hhead.notProjFn
          lpsNodup := hhead.lpsNodup
          bounded := hhead.bounded
          noFvar := hhead.noFvar
          lpsRaw := hhead.lpsRaw
          lpsAnn := hlpm.symm ▸ hlpsAnn'
          constsResolve := hcr'
          ann := pinAnnList_ann_eq hlu
          tele := hhead.tele
          typed := htyped'
        }
        obtain ⟨asTail', htailOk, htailAg⟩ := ih asTail
          (fun x hx => hlpR x (List.mem_cons_of_mem _ hx))
          (fun i hi hiA => hin (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hiA))
          htail
          (fun x hx => hag x (List.mem_cons_of_mem _ hx))
        refine ⟨(tyA', a.2) :: asTail', .cons hok_head htailOk, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hpa', (hag a List.mem_cons_self).2⟩
        · exact htailAg x hx
  have hinRest : ∀ i (hi : i < rest.length) (hiA : i < annsRest.length),
      (rest[i].cvT.type, annsRest[i].1) ∈ pairs := by
    intro i hi hiA
    apply List.mem_cons_of_mem
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi, hiA], by simp⟩
  obtain ⟨annsRest', hrestOk, hagree'⟩ := hbuild rest annsRest hlps hinRest hrest hagree
  obtain ⟨hinds, hext, isorts, hisorts, hisLen⟩ :=
    formers_and_idxSorts_oracleOps hT hmem h0_ok hrestOk hagree' (by
      dsimp only
      intro mc hmc
      have hlenEq' : rest.length = annsRest'.length := hrestOk.length_eq
      set cvTa0 : ConstantVal .anon := { ms0.cvT with type := tyA0 }
      set cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest'
      set cvTas := cvTa0 :: cvsRest.map (·.1)
      set p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
      set env₁ := consBlockInds p₁ isRec cvTas 0 env
      have hext₁ : EnvExt env env₁ := (checkBlockInds_oracleOps hT hmem h0_ok hrestOk hagree').2
      have hmemP : (p₀.complete p₁).members = ms0 :: rest := by
        simp only [BlockParts.complete_members, p₁, BlockShape.withSorts_members]
        exact hmem
      rw [hmemP] at hmc
      simp only [cvTas, List.zip_cons_cons, List.mem_cons] at hmc
      rcases hmc with rfl | hmc
      · obtain ⟨stype, hinf⟩ := h0_ok.typed
        exact idxSortsPinned_pinSortInf hext₁ hinf
      · have hlenCvs : (cvsRest.map (·.1)).length = rest.length := by
          simp [cvsRest, List.length_zipWith, hlenEq']
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmc
        simp only [List.length_zip, hlenCvs, Nat.min_self] at hi
        simp only [List.getElem_zip] at hget
        rw [← hget]
        have hiA : i < annsRest'.length := by omega
        have hfi := forall₂_getElem_of hrestOk i hi hiA
        obtain ⟨stype, hinf⟩ := hfi.typed
        have htyEq : ((cvsRest.map (fun x : ConstantVal .anon × Level => x.1))[i]'(by omega)).type =
            annsRest'[i].1 := by simp [cvsRest]
        exact idxSortsPinned_pinSortInf hext₁ (htyEq.symm ▸ hinf))
  exact ⟨T, annsRest', hT, h0_ok, hrestOk, hagree', hinds, hext, isorts, hisorts, hisLen⟩

/-- Given `FormerCore` certificates for every member and `ParamsAgreeJ` + semantic level
equality against member 0, establish `BlockIndsRunJ rulesJ` directly from each member's own
`FormerCore` (without `pinAnnList`) and construct sound `OracleTables` (`T.inf`) for
`checkBlockIdxSorts`. -/
theorem blockIndsRunJ_and_idxSorts_of_formerCores
    {env : Env .anon} {p₀ : BlockParts .anon} {isRec : Bool}
    {ms0 : MemberShape .anon} {rest : List (MemberShape .anon)}
    {tyA0 : Expr .anon} {s0 : Level} {annsRest : List (Expr .anon × Level)}
    (hmem : p₀.members = ms0 :: rest)
    (h0 : FormerCore env p₀.nP ms0 tyA0 s0)
    (hrest : List.Forall₂ (fun ms a => FormerCore env p₀.nP ms a.1 a.2) rest annsRest)
    (hagree : ∀ a ∈ annsRest,
      ParamsAgreeJ env p₀.nP tyA0 a.1 ∧
      (∀ φ : LevelParam → Nat, Level.eval φ a.2 = Level.eval φ s0)) :
    ∃ (T : OracleTables),
      OracleSound T ∧
      let cvTa0 : ConstantVal .anon := { ms0.cvT with type := tyA0 }
      let cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest
      let cvTas := cvTa0 :: cvsRest.map (·.1)
      let p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
      let p := p₀.complete p₁
      let env₁ := consBlockInds p₁ isRec cvTas 0 env
      BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁ ∧
      EnvExt env env₁ ∧
      ∃ isorts,
        checkBlockIdxSorts (oracleOps T) env₁ p.toBlockShape (p.members.zip cvTas) = .ok isorts ∧
        isorts.length = p.members.length := by
  let T : OracleTables := pinSortInf emptyOracleTables
  have hT : OracleSound T := oracleSound_pinSortInf oracleSound_emptyOracleTables
  obtain ⟨hinds, hext, isorts, hisorts, hisLen⟩ :=
    blockIndsRunJ_and_idxSorts_oracleOps hT hmem h0 hrest hagree (by
      dsimp only
      intro mc hmc
      have hlenEq : rest.length = annsRest.length := hrest.length_eq
      set cvTa0 : ConstantVal .anon := { ms0.cvT with type := tyA0 }
      set cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest
      set cvTas := cvTa0 :: cvsRest.map (·.1)
      set p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
      set env₁ := consBlockInds p₁ isRec cvTas 0 env
      have hext₁ : EnvExt env env₁ := (blockIndsRunJ_of_formerCores hmem h0 hrest hagree).2
      have hmemP : (p₀.complete p₁).members = ms0 :: rest := by
        simp only [BlockParts.complete_members, p₁, BlockShape.withSorts_members]
        exact hmem
      rw [hmemP] at hmc
      simp only [cvTas, List.zip_cons_cons, List.mem_cons] at hmc
      rcases hmc with rfl | hmc
      · obtain ⟨stype, hinf⟩ := h0.typed
        exact idxSortsPinned_pinSortInf hext₁ hinf
      · have hlenCvs : (cvsRest.map (·.1)).length = rest.length := by
          simp [cvsRest, List.length_zipWith, hlenEq]
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmc
        simp only [List.length_zip, hlenCvs, Nat.min_self] at hi
        simp only [List.getElem_zip] at hget
        rw [← hget]
        have hiA : i < annsRest.length := by omega
        have hfi := forall₂_getElem_of hrest i hi hiA
        obtain ⟨stype, hinf⟩ := hfi.typed
        have htyEq : ((cvsRest.map (fun x : ConstantVal .anon × Level => x.1))[i]'(by omega)).type =
            annsRest[i].1 := by simp [cvsRest]
        exact idxSortsPinned_pinSortInf hext₁ (htyEq.symm ▸ hinf))
  exact ⟨T, hT, hinds, hext, isorts, hisorts, hisLen⟩

/-! ## Section 3: Extracting `FormerCore` from `KernelModeled::check_originals` -/

/-- Canonical binder annotation determined solely by the serialized block's binder tree,
sharing table, root offset, and reader expression. -/
noncomputable def canonBinderAnn (src : Ixon.Constant) (nl : Nat) (root : F)
    (e : Ixon.Expr) (E_rd : Expr .anon) : Option (Expr .anon) :=
  open Classical in
  if h : ∃ tree, Ingress.BinderTreeBuilt (Ingress.binderLeavesData src.binders.toList) tree then
    (Ingress.binderRootPlan (Classical.choose h) src.sharing.toList root e).bind fun plan =>
      (Ingress.applyBinderTrace
        (fun level => Core.bmeta (Ingress.invPosLevel (List.range nl) level))
        E_rd plan).map Prod.fst
  else none

theorem canonBinderAnn_eq {src : Ixon.Constant} {nl : Nat} {root : F}
    {e : Ixon.Expr} {E_rd E' : Expr .anon}
    {tree : Ingress.BinderTreeData} {plan : List Core.KLevel}
    (built : Ingress.BinderTreeBuilt (Ingress.binderLeavesData src.binders.toList) tree)
    (planned : Ingress.binderRootPlan tree src.sharing.toList root e = some plan)
    (hap : Ingress.applyBinderTrace
      (fun level => Core.bmeta (Ingress.invPosLevel (List.range nl) level))
      E_rd plan = some (E', [])) :
    canonBinderAnn src nl root e E_rd = some E' := by
  classical
  have hex : ∃ t, Ingress.BinderTreeBuilt (Ingress.binderLeavesData src.binders.toList) t :=
    ⟨tree, built⟩
  unfold canonBinderAnn
  rw [dite_eq_left hex]
  have htree : Classical.choose hex = tree := (Classical.choose_spec hex).unique built
  rw [htree, planned]
  show (Ingress.applyBinderTrace
    (fun level => Core.bmeta (Ingress.invPosLevel (List.range nl) level))
    E_rd plan).map Prod.fst = some E'
  rw [hap]
  rfl

private theorem same_bytes {calls : List (Call F)} (ok : ¬ HashConflict calls)
    {x y : ByteArray} (hx : Hashed calls x) (hy : Hashed calls y)
    (same : _root_.Address.blake3Pure x = _root_.Address.blake3Pure y) : x = y :=
  Classical.byContradiction fun ne => ok ⟨x, y, hx, hy, ne, same⟩

def memberProjConst (b : ByteAddr) (i : Nat) : Ixon.Constant :=
  ⟨.iPrj ⟨i.toUInt64, ixAddr b⟩, #[], #[], #[], #[]⟩

private theorem memberProjConst_wf (b : ByteAddr) (i : Nat) : (memberProjConst b i).wireWF := by
  exact ⟨b.size_toArray, by change 0 < UInt64.size; decide, by simp [memberProjConst],
    by change 0 < UInt64.size; decide, by simp [memberProjConst],
    by change 0 < UInt64.size; decide, by simp [memberProjConst], Ixon.bindersWireWF_empty⟩

private theorem get_ci_iprj_origin_of_get_ci
    {calls sub : List (Call F)} {h m : Heap F} {b a : ByteAddr}
    {ptr x v : SV} {bytes : ByteArray} {src : Ixon.Constant}
    {ms : Array Ixon.MutConst} {i : Nat} {ind : Ixon.Inductive}
    (hbd : Bounded calls)
    (unique : ¬ HashConflict calls)
    (inside : ∀ cl ∈ sub, cl ∈ calls)
    (ha : AddressRef h a ptr)
    (ev : ObsFn Obs.W "Ingress::get_ci" [ptr] h x m sub)
    (expected : Hashed calls (Ixon.serConstant (memberProjConst b i)))
    (address : ixAddr a = _root_.Address.blake3Pure (Ixon.serConstant (memberProjConst b i)))
    (hash : Hashed calls bytes)
    (owner : _root_.Address.blake3Pure bytes = ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok src)
    (shape : src.info = .muts ms)
    (small : ms.size < 2 ^ 39)
    (atI : ms[i]? = some (.indc ind))
    (loaded : loadValue m x = .ok v) :
    ∃ (tree : Ingress.BinderTreeData) (plan : List Core.KLevel),
      Ingress.BinderTreeBuilt (Ingress.binderLeavesData src.binders.toList) tree ∧
      Ingress.binderRootPlan tree src.sharing.toList ((Ingress.mutsRootOffset ms.toList i : Nat) : F)
        ind.typ = some plan ∧
      Ingress.CITypeBinderLevels "Induct" m v plan := by
  have lt := (Array.getElem?_eq_some_iff.mp atI).1
  have ix : i.toUInt64.toNat = i := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rcases Obs.«Ingress::get_ci».obs ev with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ev14, _, _, _, _, _, _, _, hc⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ev14, _, _, _, _, _, _, _, _, _, hc⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ev14, _, _, _, _, _, hc⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ev14, _, _, _, _, _, hc⟩ |
    ⟨_, _, _, _, _, _, _, _, _, ev14, _, hc⟩ |
    ⟨m2, _, _, _, _, _, x_idx, x_block_addr, cs718, v722, m731, _, ev14, ev741, ev720, hc750⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ev14, _, _, _, hc⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, ev14, _, _, hc⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ev14, _, _, _, _, _, _, hc⟩
  · obtain ⟨_, rawList, c, hhash, haddr, hexact, _, _, _, _, _, _, _, _, _, _, _, hc_eq, hinfo, _⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _⟩; subst hinfo_eq
    obtain ⟨d, hc_info, _⟩ := Ingress.repConstantInfo_defn_inv hinfo
    have hsame := same_bytes unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf b i)))
    rw [hceq] at hc_info; simp [memberProjConst] at hc_info
  · obtain ⟨_, rawList, c, hhash, haddr, hexact, _, _, _, _, _, _, _, _, _, _, _, hc_eq, hinfo, _⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _⟩; subst hinfo_eq
    obtain ⟨d, hc_info, _⟩ := Ingress.repConstantInfo_defn_inv hinfo
    have hsame := same_bytes unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf b i)))
    rw [hceq] at hc_info; simp [memberProjConst] at hc_info
  · obtain ⟨_, rawList, c, hhash, haddr, hexact, _, _, _, _, _, _, _, _, _, _, _, hc_eq, hinfo, _⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _⟩; subst hinfo_eq
    obtain ⟨_, hc_info, _⟩ := Ingress.repConstantInfo_axio_inv hinfo
    have hsame := same_bytes unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf b i)))
    rw [hceq] at hc_info; simp [memberProjConst] at hc_info
  · obtain ⟨_, rawList, c, hhash, haddr, hexact, _, _, _, _, _, _, _, _, _, _, _, hc_eq, hinfo, _⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _⟩; subst hinfo_eq
    obtain ⟨_, hc_info, _⟩ := Ingress.repConstantInfo_quot_inv hinfo
    have hsame := same_bytes unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf b i)))
    rw [hceq] at hc_info; simp [memberProjConst] at hc_info
  · obtain ⟨_, rawList, c, hhash, haddr, hexact, _, _, _, _, _, _, _, _, _, _, _, hc_eq, hinfo, _⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _⟩; subst hinfo_eq
    obtain ⟨_, hc_info, _⟩ := Ingress.repConstantInfo_dPrj_inv hinfo
    have hsame := same_bytes unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf b i)))
    rw [hceq] at hc_info; simp [memberProjConst] at hc_info
  · obtain ⟨_, rawList, c, hhash, haddr, hexact, _, _, _, _, _, _, cRep⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    obtain ⟨infoVal, _, _, _, _, hc_eq, hinfo, _, _, _, _⟩ := cRep
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _, _, _, _⟩
    subst infoVal
    obtain ⟨p, hc_info, hx_idx, hblk_ix⟩ := Ingress.repConstantInfo_iPrj_inv hinfo
    subst x_idx
    have hsame := same_bytes unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc750]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf b i)))
    subst c
    simp only [memberProjConst, Ixon.ConstantInfo.iPrj.injEq] at hc_info
    subst p
    obtain ⟨hidx56, hv722, hm731⟩ :=
      Lib.u64_to_field_spec (Deserialize.repU64_u64Value m2 i.toUInt64) ev741
    subst v722 m731
    obtain ⟨bBlk, hb_eq, hb_rep⟩ := Ingress.repIxonAddressRef_to_core_ing hblk_ix
    have hsub718 : ∀ cl ∈ cs718, cl ∈ calls :=
      fun cl hcl => inside cl (by rw [hc750]; simp [hcl])
    obtain ⟨_, _, blkBytes, cb, ms', ind', _, v',
        hhash_blk, haddr_blk, hexact_blk, _, hcb_info, hmc_get, _, hld, _,
        tree, plan, built, planned, levels⟩ :=
      Ingress.get_ci_iprj_origin_spec (RomBound.bounded_mono hbd hsub718) hb_rep ev720
    have hsameBlk := same_bytes unique (Core.hashed_mono hsub718 hhash_blk) hash
      (haddr_blk.trans (hb_eq.trans owner.symm))
    subst blkBytes
    have hcbEq := Except.ok.inj (hexact_blk.symm.trans decoded)
    subst cb
    have hmsEq := Ixon.ConstantInfo.muts.inj (hcb_info.symm.trans shape)
    subst ms'
    rw [Ingress.val_cast_u56_ing hidx56, ix] at hmc_get planned
    rw [Array.getElem?_toList, atI] at hmc_get
    have hindEq := Ixon.MutConst.indc.inj (Option.some.inj hmc_get)
    subst ind'
    have hvEq := Except.ok.inj (hld.symm.trans loaded)
    subst v'
    exact ⟨tree, plan, built, planned, levels⟩
  · obtain ⟨_, rawList, c, hhash, haddr, hexact, _, _, _, _, _, _, _, _, _, _, _, hc_eq, hinfo, _⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _⟩; subst hinfo_eq
    obtain ⟨_, hc_info, _⟩ := Ingress.repConstantInfo_cPrj_inv hinfo
    have hsame := same_bytes unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf b i)))
    rw [hceq] at hc_info; simp [memberProjConst] at hc_info
  · obtain ⟨_, rawList, c, hhash, haddr, hexact, _, _, _, _, _, _, _, _, _, _, _, hc_eq, hinfo, _⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _⟩; subst hinfo_eq
    obtain ⟨_, hc_info, _⟩ := Ingress.repConstantInfo_rPrj_inv hinfo
    have hsame := same_bytes unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf b i)))
    rw [hceq] at hc_info; simp [memberProjConst] at hc_info
  · obtain ⟨_, rawList, c, hhash, haddr, hexact, _, _, _, _, _, _, _, _, _, _, _, hc_eq, hinfo, _⟩ :=
      Ingress.load_verified_constant_decode ha ev14
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _⟩; subst hinfo_eq
    obtain ⟨_, hc_info, _⟩ := Ingress.repConstantInfo_recr_inv hinfo
    have hsame := same_bytes unique (Core.hashed_mono inside (Ingress.hashed_sub hhash (by rw [hc]; intro u hu; simp [hu])))
      expected (haddr.trans address)
    rw [hsame] at hexact
    have hceq := Except.ok.inj (hexact.symm.trans (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf b i)))
    rw [hceq] at hc_info; simp [memberProjConst] at hc_info

/-- Extract `Decl.TmExact` and `canonBinderAnn` for an inductive member loaded via
`Ingress::get_ci` on its member projection address. -/
theorem get_ci_iprj_tmExact_canon
    {t : Ix.Kernel.RoleTable} {calls sub : List (Call F)} {h m : Heap F} {b a : ByteAddr}
    {ptr x nl ty np ni nc isU mblk iidx : SV}
    {bytes : ByteArray} {src : Ixon.Constant} {ms : Array Ixon.MutConst}
    {i : Nat} {ind : Ixon.Inductive} {blob : _root_.Address → Option ByteArray}
    {E_rd : Expr .anon}
    (ht : t.check = .ok ())
    (hbd : Bounded calls)
    (unique : ¬ HashConflict calls)
    (cover : BlobCoverage calls blob)
    (inside : ∀ cl ∈ sub, cl ∈ calls)
    (ha : AddressRef h a ptr)
    (ev : ObsFn Obs.W "Ingress::get_ci" [ptr] h x m sub)
    (loaded : loadValue m x = .ok (.construct Core.kciEnum "Induct"
      [nl, ty, np, ni, nc, isU, mblk, iidx]))
    (expected : Hashed calls (Ixon.serConstant (memberProjConst b i)))
    (address : ixAddr a = _root_.Address.blake3Pure (Ixon.serConstant (memberProjConst b i)))
    (hash : Hashed calls bytes)
    (owner : _root_.Address.blake3Pure bytes = ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok src)
    (shape : src.info = .muts ms)
    (small : ms.size < 2 ^ 39)
    (atI : ms[i]? = some (.indc ind))
    (hread : (exprReader t blob src id (blockSelf t (ixAddr b) ms)).read ind.typ = .ok E_rd)
    (hlbb : E_rd.looseBVarsBounded 0 = true)
    (hdef : E_rd.allLevelParamsDefined (List.range ind.lvls.toNat) = true) :
    ∃ tyA : Expr .anon,
      canonBinderAnn src ind.lvls.toNat
        ((Ingress.mutsRootOffset ms.toList i : Nat) : F) ind.typ E_rd = some tyA ∧
      Decl.TmExact (Core.keyOf t) 0 (fun _ => default) m 0 tyA ty := by
  obtain ⟨_, data, recAddr, blobs, hashed, loc, parse, _, _, blobsHashed, raw⟩ :=
    Ingress.get_ci_spec (RomBound.bounded_mono hbd inside) ha ev
  have same := same_bytes unique (Core.hashed_mono inside hashed) expected (loc.trans address)
  subst data
  have recEq := Except.ok.inj (parse.symm.trans
    (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf b i)))
  subst recAddr
  simp only [Ingress.GetCIRawResult, memberProjConst] at raw
  obtain ⟨-, payload, c', ms', ind', v, inCall, key, decode, _, info, mem, actual, representation⟩ := raw
  have sameBlock := same_bytes unique (Core.hashed_mono inside inCall) hash (key.trans owner.symm)
  subst payload
  have ec := Except.ok.inj (decode.symm.trans decoded)
  subst c'
  have em := Ixon.ConstantInfo.muts.inj (info.symm.trans shape)
  subst ms'
  have lt := (Array.getElem?_eq_some_iff.mp atI).1
  have ix : i.toUInt64.toNat = i := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [ix, Array.getElem?_toList, atI] at mem
  have er := Ixon.MutConst.indc.inj (Option.some.inj mem)
  subst ind'
  have evLoad := Except.ok.inj (actual.symm.trans loaded)
  subst v
  rw [ix] at representation
  obtain ⟨hl, _, _, _, _, tyPtr, _, _, _, _, shapeV, rawExpr⟩ := representation
  have fields := (Value.construct.inj shapeV).2.2
  simp only [List.cons.injEq] at fields
  obtain ⟨_, sameType, _⟩ := fields
  subst tyPtr
  have covered : ∀ y bs, (y, bs) ∈ blobs → blob y = some bs := by
    intro y bs hmem
    obtain ⟨hhash, haddr⟩ := Ingress.HashedPairs.sub inside blobsHashed (y, bs) hmem
    have eq := cover bs hhash
    rwa [haddr] at eq
  have typed : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t blob) src
      (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat)) (blockSelf t (ixAddr b) ms)).read ind.typ =
      .ok E_rd := by
    rw [Assembly.recParam_range]
    exact hread
  obtain ⟨hecx, htbl⟩ := Ingress.memberReader_mk'_eq (readCtx t blob) src
    (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat)) (blockSelf t (ixAddr b) ms)
  unfold Ix.Kernel.Reader.MemberReader.read at typed
  rw [hecx, htbl, ← List.take_length (l := src.sharing.toList)] at typed
  obtain ⟨R', tyA, _, hrawRep, hannTrace, _⟩ :=
    rawExpr.toRawTmExactTrace (κ := Core.keyOf t) (ps := List.range ind.lvls.toNat)
      (by simp) (by simpa using hl) rfl (by simp)
      (LoadedReads.readCtx_keyAt_inv ht blob) (LoadedReads.blockSelf_key t (ixAddr b) ms) covered
      (Nat.le_refl _) (Nat.min_le_right _ _) typed hlbb hdef
  obtain ⟨treeT, planT, builtT, plannedT, levelsT⟩ :=
    get_ci_iprj_origin_of_get_ci hbd unique inside ha ev expected address hash owner
      decoded shape small atI loaded
  obtain ⟨_, tyPtrT, _, shapeT, htyLevels⟩ := levelsT
  injection shapeT with _ _ hargsT
  injection hargsT with _ hrestT
  injection hrestT with htpT _
  subst htpT
  have hcanon : canonBinderAnn src ind.lvls.toNat
      ((Ingress.mutsRootOffset ms.toList i : Nat) : F) ind.typ E_rd = some tyA :=
    canonBinderAnn_eq builtT plannedT (by simpa only [List.append_nil] using hannTrace planT htyLevels [])
  have hraw0 : Decl.RawTmExact (Core.keyOf t) 0 (fun _ => default) m 0 R' tyA ty := by
    have h0 := hrawRep 0 (fun _ => default)
    rw [posOf_range_eq, posOf_range_eq] at h0
    exact h0
  exact ⟨tyA, hcanon, hraw0.toTmExact⟩

private theorem heap_extends_snoc {h m : Heap F} {x : SV} (eq : m = h ++ [x]) : Heap.Extends h m := by
  rw [eq]; exact Heap.Extends.snoc _ _

private theorem except_bind_ok_ce {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β} :
    (m >>= f) = .ok b ↔ ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => simp [bind, Except.bind]
  | ok a => simp [bind, Except.bind]

private theorem throw_ok_ce {ε α : Type} {e : ε} {a : α} (h : (throw e : Except ε α) = .ok a) :
    False := by
  cases h

private theorem convExpr_hasFvar_false {ecx : Ix.Kernel.Reader.ECx .anon}
    {tbl : Array (Ix.Kernel.Reader.ReadM KExpr)}
    (htbl : ∀ (i : Nat) (v : KExpr), tbl[i]? = some (Except.ok v) → v.hasFvar = false) :
    ∀ (e : Ixon.Expr) (v : KExpr),
      Ix.Kernel.Reader.convExpr ecx tbl e = .ok v → v.hasFvar = false := by
  intro e
  induction e with
  | sort _ =>
    intro v h; simp only [Ix.Kernel.Reader.convExpr] at h
    obtain ⟨_, _, h⟩ := except_bind_ok_ce.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | var _ =>
    intro v h; simp only [Ix.Kernel.Reader.convExpr, pure, Except.pure, Except.ok.injEq] at h
    subst h; simp [Ix.Kernel.Expr.mkBvar_eq, Expr.hasFvar]
  | ref _ _ =>
    intro v h; simp only [Ix.Kernel.Reader.convExpr] at h
    obtain ⟨_, _, h⟩ := except_bind_ok_ce.mp h
    obtain ⟨_, _, h⟩ := except_bind_ok_ce.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | recur i _ =>
    intro v h
    cases hs : ecx.self i.toNat with
    | none => simp only [Ix.Kernel.Reader.convExpr, hs] at h; exact (throw_ok_ce h).elim
    | some m =>
      simp only [Ix.Kernel.Reader.convExpr, hs] at h
      obtain ⟨_, _, h⟩ := except_bind_ok_ce.mp h
      obtain ⟨_, _, h⟩ := except_bind_ok_ce.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | prj _ _ _ ih =>
    intro v h; simp only [Ix.Kernel.Reader.convExpr] at h
    obtain ⟨_, _, h⟩ := except_bind_ok_ce.mp h
    obtain ⟨x, hx, h⟩ := except_bind_ok_ce.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ih x hx
  | str _ =>
    intro v h; simp only [Ix.Kernel.Reader.convExpr] at h
    obtain ⟨bs, _, h⟩ := except_bind_ok_ce.mp h
    cases hu : String.fromUTF8? bs with
    | none => simp only [hu] at h; exact (throw_ok_ce h).elim
    | some s =>
      simp only [hu, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | nat _ =>
    intro v h; simp only [Ix.Kernel.Reader.convExpr] at h
    obtain ⟨_, _, h⟩ := except_bind_ok_ce.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | app _ _ ihf iha =>
    intro v h; simp only [Ix.Kernel.Reader.convExpr] at h
    obtain ⟨x, hx, h⟩ := except_bind_ok_ce.mp h
    obtain ⟨y, hy, h⟩ := except_bind_ok_ce.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp [Expr.hasFvar, ihf x hx, iha y hy]
  | lam _ _ iht ihb | all _ _ iht ihb =>
    intro v h; simp only [Ix.Kernel.Reader.convExpr] at h
    obtain ⟨x, hx, h⟩ := except_bind_ok_ce.mp h
    obtain ⟨y, hy, h⟩ := except_bind_ok_ce.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp [Expr.hasFvar, iht x hx, ihb y hy]
  | letE _ _ _ _ _ iht ihv ihb =>
    intro v h; simp only [Ix.Kernel.Reader.convExpr] at h
    obtain ⟨x, hx, h⟩ := except_bind_ok_ce.mp h
    obtain ⟨y, hy, h⟩ := except_bind_ok_ce.mp h
    obtain ⟨z, hz, h⟩ := except_bind_ok_ce.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp [Expr.hasFvar, iht x hx, ihv y hy, ihb z hz]
  | share i =>
    intro v h
    cases ht : tbl[i.toNat]? with
    | none => simp only [Ix.Kernel.Reader.convExpr, ht] at h; exact (throw_ok_ce h).elim
    | some r => simp only [Ix.Kernel.Reader.convExpr, ht] at h; subst h; exact htbl _ _ ht

private theorem buildShareTblGo_hasFvar_false {ecx : Ix.Kernel.Reader.ECx .anon} :
    ∀ (es : List Ixon.Expr) (acc : Array (Ix.Kernel.Reader.ReadM KExpr)),
      (∀ (i : Nat) (v : KExpr), acc[i]? = some (Except.ok v) → v.hasFvar = false) →
      ∀ (i : Nat) (v : KExpr), (Ingress.buildShareTblGo ecx acc es)[i]? = some (Except.ok v) →
        v.hasFvar = false
  | [], _, hacc => hacc
  | e :: es, acc, hacc => by
    simp only [Ingress.buildShareTblGo]
    apply buildShareTblGo_hasFvar_false es
    intro i v hi
    rw [Array.getElem?_push] at hi
    by_cases hsize : i = acc.size
    · rw [ite_eq_left hsize] at hi
      exact convExpr_hasFvar_false hacc e v (Option.some.inj hi)
    · rw [ite_eq_right hsize] at hi
      exact hacc i v hi

theorem exprReader_hasFvar_false {t : Ix.Kernel.RoleTable}
    {blob : _root_.Address → Option ByteArray} {src : Ixon.Constant}
    {param : Nat → LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM KKey)}
    {e : Ixon.Expr} {v : KExpr}
    (h : (exprReader t blob src param self).read e = .ok v) :
    v.hasFvar = false := by
  obtain ⟨hecx, htbl⟩ := Ingress.memberReader_mk'_eq (readCtx t blob) src param self
  unfold exprReader Ix.Kernel.Reader.MemberReader.read at h
  rw [hecx, htbl] at h
  exact convExpr_hasFvar_false
    (buildShareTblGo_hasFvar_false src.sharing.toList #[] fun _ _ hi => by simp at hi) e v h

/-- A visit to original member `i` at address `a` inside `KernelModeled::check_originals`,
retaining `former_is_tele`, `validate_expr_well_scoped`, and `k_ensure_sort`. -/
def OriginalTypedVisit (calls : List (Call F)) (h₀ : Heap F)
    (rc np nl : SV) (i : Nat) (a : ByteAddr) : Prop :=
  ∃ (ptr : SV) (h m : Heap F) (x : SV) (bytes : ByteArray) (c : Ixon.Constant)
      (blobs : List (_root_.Address × ByteArray)) (sub : List (Call F))
      (ty ni nc owner n : SV) (teleStart teleEnd : Heap F) (teleCalls : List (Call F))
      (wsOut : SV) (wsEnd : Heap F) (wsCalls : List (Call F))
      (nilBase sortStart sortEnd : Heap F) (sortOut : SV) (sortCalls : List (Call F)),
    Heap.Extends h₀ h ∧
    AddressRef h a ptr ∧
    ObsFn Obs.W "Ingress::get_ci" [ptr] h x m sub ∧
    (∀ cl ∈ sub, cl ∈ calls) ∧
    Hashed sub bytes ∧ _root_.Address.blake3Pure bytes = ixAddr a ∧
    Ixon.deConstantExact bytes = .ok c ∧
    Ingress.HashedPairs calls blobs ∧
    Ingress.GetCIRawResult sub blobs m (ixAddr a) c x ∧
    loadValue m x = .ok (.construct Core.kciEnum "Induct"
      [nl, ty, np, ni, nc, .field 0, owner, .field (i : F)]) ∧
    evalBinOp .add np ni = .ok n ∧
    Heap.Extends m teleStart ∧
    ObsFn Obs.W "KernelCheck::former_is_tele" [ty, n] teleStart (.field 1) teleEnd teleCalls ∧
    ObsFn Obs.W "KernelCheck::validate_expr_well_scoped" [ty, .field 0, nl] teleEnd wsOut wsEnd wsCalls ∧
    (⟨"KernelCheck::validate_expr_well_scoped", [ty, .field 0, nl], teleEnd⟩ : Call F) ∈ calls ∧
    Heap.Extends wsEnd nilBase ∧
    sortStart = nilBase ++ [.construct Core.kexprListEnum "Nil" []] ∧
    (∀ cl ∈ sortCalls, cl ∈ calls) ∧
    ObsFn Obs.W "KernelInfer::k_ensure_sort"
      [rc, ty, .ptr (.enum Core.kexprListEnum) nilBase.length] sortStart sortOut sortEnd sortCalls

/-- Every address visited by `KernelModeled::check_originals` yields an `OriginalTypedVisit`. -/
theorem originalTypedVisits {calls : List (Call F)} {b : ByteAddr} {rc block np nl : SV}
    (bound : Bounded calls) :
    ∀ (xs : List ByteAddr) (k : Nat) {todo result : SV} {h₀ h h' : Heap F} {cs : List (Call F)},
      Heap.Extends h₀ h →
      AddressRef h b block → RepList addrListEnum AddressRef h xs todo →
      (∀ cl ∈ cs, cl ∈ calls) →
      ObsFn Obs.W "KernelModeled::check_originals"
        [rc, block, todo, np, nl, .field (k : F)] h result h' cs →
      ∀ i a, xs[i]? = some a → OriginalTypedVisit calls h₀ rc np nl (k + i) a := by
  intro xs
  induction xs with
  | nil =>
    intro k _ _ _ _ _ _ _ _ _ _ _ i a hi
    cases hi
  | cons a rest ih =>
    intro k todo result h₀ h h' cs ext₀ base represented inside seen
    match Obs.«KernelModeled::check_originals».obs seen with
    | .Nil (ld_bolbylmd := nil) .. => cases Lib.rep_nil_of_load represented nil
    | .Cons (cs_dhuytgng := loads) (m_dbsvohic := pre) (m_apwxjsvh := post)
        (ld_bolbylmd := cons) (ev_fnvkiccg := load) (ld_gyhswifc := held)
        (heq_pdkjesxg := safe) (ev_rvcqomfz := owner) (heq_cqbgafzc := slot)
        (heq_rgvolmzh := levels) (heq_tlokrjpg := params) (op_njpnhfii := add)
        (ev_fbxzdwvt := former) (heq_crulmnjb := good)
        (ev_kzyivdxy := scopeCheck) (ev_jcxcojvb := safety) (hm_qxedgbhr := nil)
        (ev_asbdmulf := typed) (hm_iqzrxzhm := push) (hm_swlyrxuf := empty)
        (ev_qmjzqkug := avoids) (ev_ysquujws := ctors) (sg_vbxpmimf := branch)
        (op_htzqleeg := increment) (ev_faltyxdt := later) (hc_gtnunfxa := children) .. =>
      obtain ⟨_, _, same, addr, tail⟩ := Lib.rep_cons_of_load represented cons
      injection same with he ht
      subst he ht
      have ext := load.heap_extends.trans <| owner.heap_extends.trans <| former.heap_extends.trans <|
        scopeCheck.heap_extends.trans <| safety.heap_extends.trans <| (heap_extends_snoc nil).trans <|
        typed.heap_extends.trans <| (heap_extends_snoc empty).trans <| (heap_extends_snoc push).trans
        avoids.heap_extends
      intro i v atI
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at atI
        subst v
        have sub : ∀ cl ∈ loads, cl ∈ calls :=
          fun cl hm => inside cl (by rw [children]; simp [hm])
        obtain ⟨_, _, _, _, hash, eq, decode, _, _, hashed, raw⟩ :=
          Ingress.get_ci_spec (RomBound.bounded_mono bound sub) addr load
        rw [Nat.add_zero]
        rw [levels, params, safe, slot] at held
        rw [good] at former
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          ext₀, addr, load, sub, hash, eq, decode, Ingress.HashedPairs.sub sub hashed, raw,
          held, add, owner.heap_extends, former, scopeCheck,
          inside _ (by rw [children]; simp), safety.heap_extends, nil,
          fun cl hm => inside cl (by rw [children]; simp [hm]), typed⟩
      | succ i =>
        have extra : Heap.Extends pre post := by
          match branch with
          | .n0 (ev_ygsjtnpe := eligible) (he_qllqglyh := eq) .. =>
            rw [eq]
            exact eligible.heap_extends
          | .other (ev_ygsjtnpe := eligible) (ev_pqtrfmfj := ctor) (hm_tddqkgta := nil')
              (ev_mvvqyiar := peel) (hm_egumkyxv := store) (ev_liybnola := lvls)
              (ev_iltcicfd := app) (ev_araovobk := lift) (hm_mpxjauon := cons')
              (ev_usrarglk := fields) .. =>
            exact eligible.heap_extends.trans <| ctor.heap_extends.trans <|
              (heap_extends_snoc nil').trans <| peel.heap_extends.trans <| lvls.heap_extends.trans <|
              (heap_extends_snoc store).trans <| app.heap_extends.trans <| lift.heap_extends.trans <|
              (heap_extends_snoc cons').trans fields.heap_extends
        have next := ext.trans (ctors.heap_extends.trans extra)
        simp only [evalBinOp, Except.ok.injEq] at increment
        rw [← increment, ← Nat.cast_one (R := F), ← Nat.cast_add] at later
        rw [show k + (i + 1) = k + 1 + i by omega]
        exact ih (k + 1) (ext₀.trans next) (Bytes.repAddressRef_heapMono₂ addrTy next base)
          (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) next tail)
          (fun cl hm => inside cl (by rw [children]; simp [hm])) later i v (by simpa using atI)

/-- Extract `FormerCore` for a single declared member from an `OriginalTypedVisit` at a
store-consistent `ScopedCtx`. -/
theorem formerCore_of_originalTypedVisit
    {c : ScopedCtx} [c.TableKeyed]
    {calls : List (Call F)} {h₀ : Heap F} {b a : ByteAddr}
    {rc np nl : SV} {bytes : ByteArray} {src : Ixon.Constant}
    {ms : Array Ixon.MutConst} {i nP : Nat} {ind : Ixon.Inductive}
    {blob : _root_.Address → Option ByteArray} {m : Declared.Member}
    (ht : c.t.check = .ok ())
    (hstore : Ix.Kernel.Open.StoreInv c.env)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hrc : Core.RCRep c.t c.lim h₀ rc)
    (hbd : Bounded calls)
    (unique : ¬ HashConflict calls)
    (cover : BlobCoverage calls blob)
    (hash : Hashed calls bytes)
    (owner : _root_.Address.blake3Pure bytes = ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok src)
    (shape : src.info = .muts ms)
    (small : ms.size < 2 ^ 39)
    (atI : ms[i]? = some (.indc ind))
    (expected : Hashed calls (Ixon.serConstant (memberProjConst b i)))
    (address : ixAddr a = _root_.Address.blake3Pure (Ixon.serConstant (memberProjConst b i)))
    (hnp : nP = ind.params.toNat)
    (hm_key : m.key = Core.keyOf c.t (memberAddr (ixAddr b) i (.indc ind)))
    (hm_raw : m.raw = Ix.Kernel.Reader.indRecordOf ind)
    (hm_type : (exprReader c.t blob src id (blockSelf c.t (ixAddr b) ms)).read ind.typ = .ok m.type)
    (hfresh : c.env.find? m.key = none)
    (hres : reservedBasisNames.contains m.key = false)
    (visit : OriginalTypedVisit calls h₀ rc np nl i a) :
    ∃ tyA s, FormerCore c.env nP m.shape tyA s ∧ Annotates tyA m.type ∧
      canonBinderAnn src ind.lvls.toNat
        ((Ingress.mutsRootOffset ms.toList i : Nat) : F) ind.typ m.type = some tyA := by
  obtain ⟨ptr, h, mHeap, x, data, recAddr, blobs, sub, ty, ni, nc, ownerPtr, n,
    teleStart, teleEnd, teleCalls, wsOut, wsEnd, wsCalls, nilBase, sortStart, sortEnd,
    sortOut, sortCalls, ext₀, haddrA, hgetCi, inside, hashed, loc, parse, blobsHashed, raw, loaded,
    add, extTele, tele, validate, wsInCalls, extNil, hsortNil, sortSub, evSort⟩ := visit
  have same := same_bytes unique (Core.hashed_mono inside hashed) expected (loc.trans address)
  subst data
  have recEq := Except.ok.inj (parse.symm.trans
    (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf b i)))
  subst recAddr
  simp only [Ingress.GetCIRawResult, memberProjConst] at raw
  obtain ⟨-, payload, c', ms', ind', v, inCall, key, decode, _, info, mem, actual, representation⟩ := raw
  have sameBlock := same_bytes unique (Core.hashed_mono inside inCall) hash (key.trans owner.symm)
  subst payload
  have ec := Except.ok.inj (decode.symm.trans decoded)
  subst c'
  have em := Ixon.ConstantInfo.muts.inj (info.symm.trans shape)
  subst ms'
  have lt := (Array.getElem?_eq_some_iff.mp atI).1
  have ix : i.toUInt64.toNat = i := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [ix, Array.getElem?_toList, atI] at mem
  have er := Ixon.MutConst.indc.inj (Option.some.inj mem)
  subst ind'
  have ev := Except.ok.inj (actual.symm.trans loaded)
  subst v
  rw [ix] at representation
  obtain ⟨hl, hp, hi, hc, _, tyPtr, _, _, _, _, shapeV, rawExpr⟩ := representation
  have fields := (Value.construct.inj shapeV).2.2
  simp only [List.cons.injEq] at fields
  obtain ⟨lv, sameType, params, sameNi, sameNc, _, _⟩ := fields
  subst tyPtr ni nc lv params
  have covered : ∀ y bs, (y, bs) ∈ blobs → blob y = some bs := by
    intro y bs hmem
    obtain ⟨hhash, haddr⟩ := blobsHashed (y, bs) hmem
    have eq := cover bs hhash
    rwa [haddr] at eq
  obtain ⟨_, hbound, hdefRaw⟩ := Assembly.validate_expr_well_scoped_spec hbd hl rawExpr
    (extTele.trans tele.heap_extends) hm_type validate wsInCalls
  have typed : (Ix.Kernel.Reader.MemberReader.mk' (readCtx c.t blob) src
      (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat)) (blockSelf c.t (ixAddr b) ms)).read ind.typ =
      .ok m.type := by
    rw [Assembly.recParam_range]
    exact hm_type
  obtain ⟨hecx, htbl⟩ := Ingress.memberReader_mk'_eq (readCtx c.t blob) src
    (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat)) (blockSelf c.t (ixAddr b) ms)
  unfold Ix.Kernel.Reader.MemberReader.read at typed
  rw [hecx, htbl, ← List.take_length (l := src.sharing.toList)] at typed
  obtain ⟨R', tyA, hann, hrawRep, hannTrace, hrawTrace⟩ :=
    rawExpr.toRawTmExactTrace (κ := Core.keyOf c.t) (ps := List.range ind.lvls.toNat)
      (by simp) (by simpa using hl) rfl (by simp)
      (LoadedReads.readCtx_keyAt_inv ht blob) (LoadedReads.blockSelf_key c.t (ixAddr b) ms) covered
      (Nat.le_refl _) (Nat.min_le_right _ _) typed hbound hdefRaw
  obtain ⟨treeT, planT, builtT, plannedT, levelsT⟩ :=
    get_ci_iprj_origin_of_get_ci hbd unique inside haddrA hgetCi expected address hash owner
      decoded shape small atI loaded
  obtain ⟨_, tyPtrT, _, shapeT, htyLevels⟩ := levelsT
  injection shapeT with _ _ hargsT
  injection hargsT with _ hrestT
  injection hrestT with htpT _
  subst htpT
  have hcanon : canonBinderAnn src ind.lvls.toNat
      ((Ingress.mutsRootOffset ms.toList i : Nat) : F) ind.typ m.type = some tyA :=
    canonBinderAnn_eq builtT plannedT (by simpa only [List.append_nil] using hannTrace planT htyLevels [])
  have hraw0 : Decl.RawTmExact (Core.keyOf c.t) 0 ghost0 mHeap 0 R' tyA ty := by
    have h0 := hrawRep 0 ghost0
    rw [posOf_range_eq, posOf_range_eq] at h0
    exact h0
  have hrep0 : Decl.TmExact c.κ 0 ghost0 mHeap 0 tyA ty := by
    rw [ScopedCtx.κ_eq c]
    exact hraw0.toTmExact
  rw [Decl.evalBinOp_add_nat _ _ add] at tele
  obtain ⟨u, hendR⟩ := endOfFormer (ind.params.toNat + ind.indices.toNat) (by omega)
    (hraw0.mono extTele) tele
  obtain ⟨plan, hplan⟩ := binderPlan hraw0
  have herase : R'.eraseMeta = m.type.eraseMeta :=
    Ingress.applyRawBinderTrace_eraseMeta m.type (hrawTrace plan hplan [])
  have hendRaw : EndsAt (ind.params.toNat + ind.indices.toNat) m.type u :=
    EndsAt.restore (herase ▸ hendR.erase)
  have hteleRaw : ∃ bs, m.type.stripPis (nP + m.shape.nIdx) = some (bs, .sort u) := by
    have hidx : m.shape.nIdx = ind.indices.toNat := by
      simp [Declared.Member.shape, hm_raw, Ix.Kernel.Reader.indRecordOf]
    rw [hnp, hidx]
    exact Declared.endsAt_stripPis hendRaw
  have hdefAnn : tyA.allLevelParamsDefined (List.range ind.lvls.toNat) = true :=
    Decl.validate_expr_well_scoped_spec (nl := ind.lvls.toNat) (by omega)
      (hrep0.mono (extTele.trans tele.heap_extends)) validate
  have extToNil : Heap.Extends mHeap nilBase :=
    extTele.trans (tele.heap_extends.trans (validate.heap_extends.trans extNil))
  have extToSort : Heap.Extends mHeap sortStart :=
    extToNil.trans (heap_extends_snoc hsortNil)
  have extH0ToSort : Heap.Extends h₀ sortStart :=
    ext₀.trans (hgetCi.heap_extends.trans extToSort)
  have htyNil : Core.TypesRep c.κ ghost0 sortStart 0 (.ptr (.enum Core.kexprListEnum) nilBase.length) := by
    rw [hsortNil]
    exact Decl.typesRep_alloc_nil c.κ ghost0 nilBase
  obtain ⟨stype, u₀, ℓ, hinf, _, _, _⟩ :=
    Decl.scoped_core_ensure_sort (hrc.mono extH0ToSort) htyNil (Decl.ghostScoped_zero ghost0)
      hef hlf (hgood.sub sortSub) evSort (hrep0.mono extToSort).toTm
  have hfvRaw : m.type.hasFvar = false := exprReader_hasFvar_false hm_type
  have hfvAnn : tyA.hasFvar = false := Decl.annotates_hasFvar_false hann hfvRaw
  have hcrAnn : tyA.constsResolve c.env = true := Decl.infer_constsResolve hinf hstore hfvAnn
  have hannot : rulesJ.annot c.env 0 m.type tyA :=
    Decl.annot_of_annotates hann hfvRaw hbound 0
  refine ⟨tyA, u, ?_, hann, hcanon⟩
  have hcv_name : m.shape.cvT.name = m.key := rfl
  have hcv_lps : m.shape.cvT.levelParams = List.range ind.lvls.toNat := by
    simp [Declared.Member.shape, Declared.Member.cv, hm_raw, Ix.Kernel.Reader.indRecordOf]
  exact {
    fresh := hfresh
    notReserved := hres
    notProjFn := by rw [hcv_name, hm_key]; exact Decl.nat_keyOf_isProjFnShape_false c.t _
    lpsNodup := by rw [hcv_lps]; exact levelParam_nodup_range ind.lvls.toNat
    bounded := hbound
    noFvar := hfvRaw
    lpsRaw := by rw [hcv_lps]; exact hdefRaw
    lpsAnn := by rw [hcv_lps]; exact hdefAnn
    constsResolve := hcrAnn
    ann := hannot
    tele := hteleRaw
    typed := ⟨stype, hinf⟩
  }

/-- Extract `FormerCore` for every declared member in `data` from an observed
`KernelModeled::check_originals` call at a store-consistent `ScopedCtx`. -/
theorem formerCores_of_check_originals
    {c : ScopedCtx} [c.TableKeyed]
    {calls cs : List (Call F)} {h₀ h' : Heap F} {b : ByteAddr}
    {rc block originals np nl output : SV}
    {bytes : ByteArray} {src : Ixon.Constant} {ms : Array Ixon.MutConst}
    {inds : List Ixon.Inductive} {xs : List ByteAddr}
    {data : List Declared.Member}
    {blob : _root_.Address → Option ByteArray} {nP : Nat}
    (ht : c.t.check = .ok ())
    (hstore : Ix.Kernel.Open.StoreInv c.env)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hrc : Core.RCRep c.t c.lim h₀ rc)
    (hbd : Bounded calls)
    (unique : ¬ HashConflict calls)
    (cover : BlobCoverage calls blob)
    (hash : Hashed calls bytes)
    (owner : _root_.Address.blake3Pure bytes = ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok src)
    (shape : src.info = .muts ms)
    (small : ms.size < 2 ^ 39)
    (order : ms.toList = inds.map .indc)
    (projected : ∀ i m, ms[i]? = some m → Hashed calls (Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (ixAddr b) i m, #[], #[], #[], #[]⟩))
    (base : AddressRef h₀ b block)
    (repXs : RepList addrListEnum AddressRef h₀ xs originals)
    (xsLen : xs.length = ms.size)
    (xsNames : xs.map ixAddr = (ms.toList.mapIdx fun i m =>
      Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b) i m)))
    (inside : ∀ cl ∈ cs, cl ∈ calls)
    (run : ObsFn Obs.W "KernelModeled::check_originals"
      [rc, block, originals, np, nl, .field 0] h₀ output h' cs)
    (hdecl : ∀ j (hj : j < data.length),
      ∃ ind, inds[j]? = some ind ∧
        nP = ind.params.toNat ∧
        data[j].key = Core.keyOf c.t (memberAddr (ixAddr b) j (.indc ind)) ∧
        data[j].raw = Ix.Kernel.Reader.indRecordOf ind ∧
        (exprReader c.t blob src id (blockSelf c.t (ixAddr b) ms)).read ind.typ = .ok data[j].type)
    (hfresh : ∀ m ∈ data, c.env.find? m.key = none)
    (hres : ∀ m ∈ data, reservedBasisNames.contains m.key = false) :
    ∃ anns : List (Expr .anon × Level),
      List.Forall₂ (fun m a => FormerCore c.env nP m.shape a.1 a.2 ∧ Annotates a.1 m.type) data anns ∧
      ∀ j (hj : j < data.length) (hjA : j < anns.length) {ind : Ixon.Inductive},
        inds[j]? = some ind →
        canonBinderAnn src ind.lvls.toNat
          ((Ingress.mutsRootOffset ms.toList j : Nat) : F) ind.typ data[j].type = some anns[j].1 := by
  have hvisits := originalTypedVisits hbd xs 0 (Heap.Extends.refl h₀) base repXs inside run
  have hmem : ∀ (j : Nat) (hj : j < data.length),
      ∃ a : Expr .anon × Level,
        FormerCore c.env nP data[j].shape a.1 a.2 ∧ Annotates a.1 data[j].type ∧
        ∀ {ind : Ixon.Inductive}, inds[j]? = some ind →
          canonBinderAnn src ind.lvls.toNat
            ((Ingress.mutsRootOffset ms.toList j : Nat) : F) ind.typ data[j].type = some a.1 := by
    intro j hj
    obtain ⟨ind, atInd, hnp, hkey, hraw, hty⟩ := hdecl j hj
    have atI : ms[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, order, List.getElem?_map, atInd]
      rfl
    have hlt : j < xs.length := by
      rw [xsLen]
      exact (Array.getElem?_eq_some_iff.mp atI).1
    have hxsJ := List.getElem?_eq_getElem hlt
    have hmapped : (xs.map ixAddr)[j]? =
        some (Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b) j (.indc ind))) := by
      rw [xsNames, List.getElem?_mapIdx, Array.getElem?_toList, atI]
      rfl
    rw [List.getElem?_map, hxsJ] at hmapped
    have hinfo : (Ixon.Constant.mk (Core.Specs.Callees.memberProjInfo (ixAddr b) j (.indc ind))
        #[] #[] #[] #[]) = memberProjConst b j := rfl
    have hexp := projected j (.indc ind) atI
    rw [hinfo] at hexp
    have haddr : ixAddr (xs[j]'hlt) = _root_.Address.blake3Pure (Ixon.serConstant (memberProjConst b j)) := by
      have htarget := Option.some.inj hmapped
      unfold Core.projAddr at htarget
      rwa [hinfo] at htarget
    have hvis := hvisits j (xs[j]'hlt) hxsJ
    rw [Nat.zero_add] at hvis
    obtain ⟨tyA, s, hcore, hann, hcanon⟩ := formerCore_of_originalTypedVisit ht hstore hef hlf hgood hrc
      hbd unique cover hash owner decoded shape small atI hexp haddr hnp hkey hraw hty
      (hfresh data[j] (List.getElem_mem hj)) (hres data[j] (List.getElem_mem hj)) hvis
    refine ⟨(tyA, s), hcore, hann, fun {ind'} atInd' => ?_⟩
    have heq := Option.some.inj (atInd'.symm.trans atInd)
    subst heq
    exact hcanon
  have hcollect : ∀ (off : Nat) (l : List Declared.Member),
      (∀ (j : Nat) (hj : j < l.length),
        ∃ a : Expr .anon × Level, FormerCore c.env nP l[j].shape a.1 a.2 ∧ Annotates a.1 l[j].type ∧
          ∀ {ind : Ixon.Inductive}, inds[off + j]? = some ind →
            canonBinderAnn src ind.lvls.toNat
              ((Ingress.mutsRootOffset ms.toList (off + j) : Nat) : F) ind.typ l[j].type = some a.1) →
      ∃ anns : List (Expr .anon × Level),
        List.Forall₂ (fun m a => FormerCore c.env nP m.shape a.1 a.2 ∧ Annotates a.1 m.type) l anns ∧
        ∀ j (hj : j < l.length) (hjA : j < anns.length) {ind : Ixon.Inductive},
          inds[off + j]? = some ind →
          canonBinderAnn src ind.lvls.toNat
            ((Ingress.mutsRootOffset ms.toList (off + j) : Nat) : F) ind.typ l[j].type = some anns[j].1 := by
    intro off l
    induction l generalizing off with
    | nil =>
      intro _
      exact ⟨[], .nil, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | cons hd tl ih =>
      intro h
      obtain ⟨a0, hcore0, hann0, hcan0⟩ := h 0 (Nat.zero_lt_succ _)
      obtain ⟨as, has, hcanTail⟩ := ih (off + 1) (fun j hj => by
        have := h (j + 1) (Nat.succ_lt_succ hj)
        simpa only [List.getElem_cons_succ, show off + (j + 1) = off + 1 + j by omega] using this)
      refine ⟨a0 :: as, .cons ⟨hcore0, hann0⟩ has, fun j hj hjA {ind} hInd => ?_⟩
      cases j with
      | zero => exact hcan0 hInd
      | succ k =>
        simpa only [List.getElem_cons_succ, show off + (k + 1) = off + 1 + k by omega] using
          hcanTail k (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hjA)
            (by simpa only [show off + 1 + k = off + (k + 1) by omega] using hInd)
  simpa only [Nat.zero_add] using hcollect 0 data (by simpa only [Nat.zero_add] using hmem)

/-! ## Section 4: Extracting `LvEq` and `StructDomsShared` from `KernelModeled::peers_agree` -/

/-- Inversion of `KernelModeled::peers_agree`: delegates directly to `peers_agree_go`. -/
theorem peers_agree_inv {rc typeAddrs nl0 lvl0 r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn Obs.W "KernelModeled::peers_agree" [rc, typeAddrs, nl0, lvl0] h r h' cs) :
    ∃ cs',
      ObsFn Obs.W "KernelModeled::peers_agree_go" [rc, typeAddrs, typeAddrs, nl0, lvl0] h r h' cs' ∧
      cs = ⟨"KernelModeled::peers_agree_go", [rc, typeAddrs, typeAddrs, nl0, lvl0], h⟩ :: cs' := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source)
    IxVM_A.KernelModeled.peers_agree.lookup
    (by simp [IxVM_A.KernelModeled.peers_agree, ControlLower.hasControl]) ev
  simp only [IxVM_A.KernelModeled.peers_agree] at d0
  obtain ⟨vs, _, _, cs', aArgs, evGo, hc⟩ := d0.call_inv
  rw [instanceName_plain_some] at evGo
  obtain ⟨v1, _, _, _, _, rfl, dv1, a1, hc1⟩ := aArgs.cons_inv
  obtain ⟨l1, rfl, rfl⟩ := dv1.var_inv; simp at l1; subst l1
  obtain ⟨v2, _, _, _, _, rfl, dv2, a2, hc2⟩ := a1.cons_inv
  obtain ⟨l2, rfl, rfl⟩ := dv2.var_inv; simp at l2; subst l2
  obtain ⟨v3, _, _, _, _, rfl, dv3, a3, hc3⟩ := a2.cons_inv
  obtain ⟨l3, rfl, rfl⟩ := dv3.var_inv; simp at l3; subst l3
  obtain ⟨v4, _, _, _, _, rfl, dv4, a4, hc4⟩ := a3.cons_inv
  obtain ⟨l4, rfl, rfl⟩ := dv4.var_inv; simp at l4; subst l4
  obtain ⟨v5, _, _, _, _, rfl, dv5, a5, hc5⟩ := a4.cons_inv
  obtain ⟨l5, rfl, rfl⟩ := dv5.var_inv; simp at l5; subst l5
  obtain ⟨rfl, rfl, hc6⟩ := a5.nil_inv
  subst hc hc1 hc2 hc3 hc4 hc5 hc6
  exact ⟨cs', evGo, rfl⟩

/-- A visit to member address `a` inside `KernelModeled::peers_agree_go`, retaining its
`get_ci`, conditional `get_ci_iprj` + `check_param_agreement`, `get_result_sort_level`, and
`level_equal = 1`. -/
def PeerVisit (calls : List (Call F)) (h₀ : Heap F) (rc nl0 lvl0 : SV) (a : ByteAddr) : Prop :=
  ∃ (ptr : SV) (h m : Heap F) (x : SV) (bytes : ByteArray) (c : Ixon.Constant)
      (blobs : List (_root_.Address × ByteArray)) (sub : List (Call F))
      (ty np ni nctors isUnsafe mblk iidx : SV)
      (paEnd : Heap F) (n : SV) (sortStart sortEnd : Heap F)
      (lvl : SV) (sortCalls eqCalls : List (Call F)) (eqEnd : Heap F),
    Heap.Extends h₀ h ∧
    AddressRef h a ptr ∧
    ObsFn Obs.W "Ingress::get_ci" [ptr] h x m sub ∧
    (∀ cl ∈ sub, cl ∈ calls) ∧
    Hashed sub bytes ∧ _root_.Address.blake3Pure bytes = ixAddr a ∧
    Ixon.deConstantExact bytes = .ok c ∧
    Ingress.HashedPairs calls blobs ∧
    Ingress.GetCIRawResult sub blobs m (ixAddr a) c x ∧
    loadValue m x = .ok (.construct Core.kciEnum "Induct"
      [nl0, ty, np, ni, nctors, isUnsafe, mblk, iidx]) ∧
    Heap.Extends m paEnd ∧
    (np ≠ .field 0 → iidx ≠ .field 0 →
      ∃ (iprjOut firstTy : SV) (iprjEnd : Heap F) (iprjCalls paCalls : List (Call F))
        (paOut : SV) (nl1 np1 ni1 nc1 uns1 mblk1 iidx1 : SV),
        ObsFn Obs.W "Ingress::get_ci_iprj" [mblk, .field 0] m iprjOut iprjEnd iprjCalls ∧
        (∀ cl ∈ iprjCalls, cl ∈ calls) ∧
        loadValue iprjEnd iprjOut = .ok (.construct Core.kciEnum "Induct"
          [nl1, firstTy, np1, ni1, nc1, uns1, mblk1, iidx1]) ∧
        ObsFn Obs.W "KernelCheck::check_param_agreement" [rc, firstTy, ty, np] iprjEnd paOut paEnd paCalls ∧
        (∀ cl ∈ paCalls, cl ∈ calls)) ∧
    evalBinOp .add np ni = .ok n ∧
    sortStart = paEnd ++ [.construct Core.kexprListEnum "Nil" []] ∧
    (∀ cl ∈ sortCalls, cl ∈ calls) ∧
    ObsFn Obs.W "KernelCheck::get_result_sort_level"
      [rc, ty, n, .ptr (.enum Core.kexprListEnum) paEnd.length] sortStart lvl sortEnd sortCalls ∧
    (∀ cl ∈ eqCalls, cl ∈ calls) ∧
    ObsFn Obs.W "KernelLevels::level_equal" [lvl, lvl0] sortEnd (.field 1) eqEnd eqCalls

/-- Every address in `xs` visited by `KernelModeled::peers_agree_go` yields a `PeerVisit`. -/
theorem peers_agree_go_visits {calls : List (Call F)} {rc members nl0 lvl0 : SV}
    (bound : Bounded calls) :
    ∀ (xs : List ByteAddr) {todo result : SV} {h₀ h h' : Heap F} {cs : List (Call F)},
      Heap.Extends h₀ h →
      RepList addrListEnum AddressRef h xs todo →
      (∀ cl ∈ cs, cl ∈ calls) →
      ObsFn Obs.W "KernelModeled::peers_agree_go" [rc, members, todo, nl0, lvl0] h result h' cs →
      ∀ (i : Nat) a, xs[i]? = some a → PeerVisit calls h₀ rc nl0 lvl0 a := by
  intro xs
  induction xs with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _ i a hi
    cases hi
  | cons a rest ih =>
    intro todo result h₀ h h' cs ext₀ repTodo inside ev
    have d0 := ObsFn.function_inv (s := IxVM_A.source)
      IxVM_A.KernelModeled.peers_agree_go.lookup
      (by simp [IxVM_A.KernelModeled.peers_agree_go, ControlLower.hasControl]) ev
    simp only [IxVM_A.KernelModeled.peers_agree_go] at d0
    obtain ⟨vTodo, mTodo, _, _, cTodo, cArm, dTodo, selTodo, dArm, hc0⟩ := d0.matchValue_inv
    obtain ⟨pTodo, dpTodo, ldTodo⟩ := dTodo.load_inv
    obtain ⟨lTodo, hmTodo, rfl⟩ := dpTodo.var_inv
    cases lTodo; subst mTodo
    -- Arm 1: Nil (impossible since xs = a :: rest)
    rcases selectArm_cons_inv selTodo with ⟨mtNil, rfl⟩ | ⟨_, selTodo⟩
    · obtain ⟨vsNil, hvNil, -, mlNil⟩ := matchPattern_construct_inv mtNil
      rw [Obs.Names.n8276273970664301260] at hvNil
      subst hvNil
      obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv mlNil
      exact absurd (Lib.rep_nil_of_load repTodo ldTodo) (by simp)
    -- Arm 2: Cons(t, rest)
    rcases selectArm_cons_inv selTodo with ⟨mtCons, rfl⟩ | ⟨_, selTodo⟩
    · obtain ⟨vsCons, hvCons, -, mlCons⟩ := matchPattern_construct_inv mtCons
      rw [Obs.Names.n8276273970664301260] at hvCons
      subst hvCons
      obtain ⟨t, vsC1, _, _, rfl, mtT, mlC1, rfl⟩ := matchListWith_cons_inv mlCons
      obtain rfl := matchPattern_bind_inv mtT
      obtain ⟨restPtr, vsC2, _, _, rfl, mtRest, mlC2, rfl⟩ := matchListWith_cons_inv mlC1
      obtain rfl := matchPattern_bind_inv mtRest
      obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv mlC2
      obtain ⟨_, _, hSame, hAddrA, hRepRest⟩ := Lib.rep_cons_of_load repTodo ldTodo
      injection hSame with hteq hrestEq
      subst hteq hrestEq
      -- match (*(Ingress::get_ci(t)))
      obtain ⟨vCi, mCi, _, _, cCi, cCiArm, dCi, selCi, dCiArm, hc1⟩ := dArm.matchValue_inv
      obtain ⟨pCi, dpCi, ldCi⟩ := dCi.load_inv
      obtain ⟨vsCi, mCiArgs, _, csCi, aCi, evCi, hcCi⟩ := dpCi.call_inv
      rw [instanceName_plain_some] at evCi
      obtain ⟨_, _, mT, _, _, rfl, dtVar, aCiNil, hcCi1⟩ := aCi.cons_inv
      obtain ⟨ltVar, hmT, rfl⟩ := dtVar.var_inv
      cases ltVar; subst mT
      obtain ⟨rfl, hmNil, hcCi2⟩ := aCiNil.nil_inv
      subst mCiArgs
      -- Arm 1 of KConstantInfo: Induct(nl, ty, np, ni, nctors, is_unsafe, mblk, iidx)
      rcases selectArm_cons_inv selCi with ⟨mtInd, rfl⟩ | ⟨_, selCi⟩
      · obtain ⟨vsInd, hvInd, -, mlInd⟩ := matchPattern_construct_inv mtInd
        rw [Obs.Names.n11677430323439928978] at hvInd
        subst hvInd
        obtain ⟨xnl, _, _, _, rfl, mt1, ml1, rfl⟩ := matchListWith_cons_inv mlInd
        obtain rfl := matchPattern_bind_inv mt1
        obtain ⟨xty, _, _, _, rfl, mt2, ml2, rfl⟩ := matchListWith_cons_inv ml1
        obtain rfl := matchPattern_bind_inv mt2
        obtain ⟨xnp, _, _, _, rfl, mt3, ml3, rfl⟩ := matchListWith_cons_inv ml2
        obtain rfl := matchPattern_bind_inv mt3
        obtain ⟨xni, _, _, _, rfl, mt4, ml4, rfl⟩ := matchListWith_cons_inv ml3
        obtain rfl := matchPattern_bind_inv mt4
        obtain ⟨xnc, _, _, _, rfl, mt5, ml5, rfl⟩ := matchListWith_cons_inv ml4
        obtain rfl := matchPattern_bind_inv mt5
        obtain ⟨xuns, _, _, _, rfl, mt6, ml6, rfl⟩ := matchListWith_cons_inv ml5
        obtain rfl := matchPattern_bind_inv mt6
        obtain ⟨xmblk, _, _, _, rfl, mt7, ml7, rfl⟩ := matchListWith_cons_inv ml6
        obtain rfl := matchPattern_bind_inv mt7
        obtain ⟨xiidx, _, _, _, rfl, mt8, ml8, rfl⟩ := matchListWith_cons_inv ml7
        obtain rfl := matchPattern_bind_inv mt8
        obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml8
        -- 1. assert_eq!(nl, nl0)
        obtain ⟨_, mAs1, _, cAs1, _, dAs1, mtAs1, dSeq1, hc2⟩ := dCiArm.letValue_inv
        obtain ⟨_, aAs1, apAs1⟩ := dAs1.builtin_inv
        obtain ⟨_, _, mAs1L, _, _, rfl, dAs1L, aAs1_1, rfl⟩ := aAs1.cons_inv
        obtain ⟨lAs1L, hmAs1L, rfl⟩ := dAs1L.var_inv; cases lAs1L; subst mAs1L
        obtain ⟨_, _, mAs1R, _, _, rfl, dAs1R, aAs1_2, rfl⟩ := aAs1_1.cons_inv
        obtain ⟨lAs1R, hmAs1R, rfl⟩ := dAs1R.var_inv; cases lAs1R; subst mAs1R
        obtain ⟨rfl, hmAs1N, rfl⟩ := aAs1_2.nil_inv; subst mAs1
        obtain ⟨hEqNl, rfl⟩ := Builtin.assertEq_inv apAs1
        subst hEqNl
        obtain rfl := matchPattern_wildcard_inv mtAs1
        -- 2. match np { 0 => (), _ => match iidx { 0 => (), _ => ... } }
        obtain ⟨vPa, mPa, _, cPa, cSeq2, dPa, mtPa, dSeq2, hc3⟩ := dSeq1.letValue_inv
        obtain rfl := matchPattern_wildcard_inv mtPa
        have hPaInfo : Heap.Extends mCi mPa ∧
            (xnp ≠ .field 0 → xiidx ≠ .field 0 →
              ∃ (iprjOut firstTy : SV) (iprjEnd : Heap F) (iprjCalls paCalls : List (Call F))
                (paOut : SV) (nl1 np1 ni1 nc1 uns1 mblk1 iidx1 : SV),
                ObsFn Obs.W "Ingress::get_ci_iprj" [xmblk, .field 0] mCi iprjOut iprjEnd iprjCalls ∧
                (∀ cl ∈ iprjCalls, cl ∈ cPa) ∧
                loadValue iprjEnd iprjOut = .ok (.construct Core.kciEnum "Induct"
                  [nl1, firstTy, np1, ni1, nc1, uns1, mblk1, iidx1]) ∧
                ObsFn Obs.W "KernelCheck::check_param_agreement" [rc, firstTy, xty, xnp]
                  iprjEnd paOut mPa paCalls ∧
                (∀ cl ∈ paCalls, cl ∈ cPa)) := by
          obtain ⟨vNp, mNp, _, _, cNp, cNpArm, dNp, selNp, dNpArm, hcNp⟩ := dPa.matchValue_inv
          obtain ⟨lNp, hmNp, rfl⟩ := dNp.var_inv; cases lNp; subst mNp
          rcases selectArm_cons_inv selNp with ⟨mtNp0, rfl⟩ | ⟨_, selNp⟩
          · obtain ⟨hxnp0, rfl⟩ := MatchesConst.some_inv (MatchesConst.literal 0) mtNp0
            obtain ⟨_, aTup, rfl⟩ := dNpArm.tuple_inv
            obtain ⟨rfl, hmTup, rfl⟩ := aTup.nil_inv; subst mPa
            exact ⟨Heap.Extends.refl _, fun hne _ => absurd hxnp0 hne⟩
          · rcases selectArm_cons_inv selNp with ⟨mtNpW, rfl⟩ | ⟨_, selNp⟩
            · obtain rfl := matchPattern_wildcard_inv mtNpW
              obtain ⟨vIdx, mIdx, _, _, cIdx, cIdxArm, dIdx, selIdx, dIdxArm, hcIdx⟩ :=
                dNpArm.matchValue_inv
              obtain ⟨lIdx, hmIdx, rfl⟩ := dIdx.var_inv; cases lIdx; subst mIdx
              rcases selectArm_cons_inv selIdx with ⟨mtIdx0, rfl⟩ | ⟨_, selIdx⟩
              · obtain ⟨hxi0, rfl⟩ := MatchesConst.some_inv (MatchesConst.literal 0) mtIdx0
                obtain ⟨_, aTup, rfl⟩ := dIdxArm.tuple_inv
                obtain ⟨rfl, hmTup, rfl⟩ := aTup.nil_inv; subst mPa
                exact ⟨Heap.Extends.refl _, fun _ hne => absurd hxi0 hne⟩
              · rcases selectArm_cons_inv selIdx with ⟨mtIdxW, rfl⟩ | ⟨_, selIdx⟩
                · obtain rfl := matchPattern_wildcard_inv mtIdxW
                  obtain ⟨vIprj, mIprj, _, cIprj, cPaCall, dIprj, mtIprj, dPaCall, hcInner⟩ :=
                    dIdxArm.letValue_inv
                  obtain ⟨pIprj, dpIprj, ldIprj⟩ := dIprj.load_inv
                  obtain ⟨vsIprj, mIprjArgs, _, csIprj, aIprj, evIprj, hcIprj⟩ := dpIprj.call_inv
                  rw [instanceName_plain_some] at evIprj
                  obtain ⟨_, _, mMb, _, _, rfl, dMb, aIprj1, hcI1⟩ := aIprj.cons_inv
                  obtain ⟨lMb, hmMb, rfl⟩ := dMb.var_inv; cases lMb; subst mMb
                  obtain ⟨_, _, mZ, _, _, rfl, dZ, aIprj2, hcI2⟩ := aIprj1.cons_inv
                  obtain ⟨rfl, hmZ, rfl⟩ := dZ.literal_inv; subst mZ
                  obtain ⟨rfl, hmI3, hcI3⟩ := aIprj2.nil_inv; subst mIprjArgs
                  obtain ⟨vsIp, hvIp, -, mlIp⟩ := matchPattern_construct_inv mtIprj
                  rw [Obs.Names.n11677430323439928978] at hvIp
                  subst hvIp
                  obtain ⟨nl1, _, _, _, rfl, mtI1, mlI1, rfl⟩ := matchListWith_cons_inv mlIp
                  obtain rfl := matchPattern_wildcard_inv mtI1
                  obtain ⟨firstTy, _, _, _, rfl, mtI2, mlI2, rfl⟩ := matchListWith_cons_inv mlI1
                  obtain rfl := matchPattern_bind_inv mtI2
                  obtain ⟨np1, _, _, _, rfl, mtI3, mlI3, rfl⟩ := matchListWith_cons_inv mlI2
                  obtain rfl := matchPattern_wildcard_inv mtI3
                  obtain ⟨ni1, _, _, _, rfl, mtI4, mlI4, rfl⟩ := matchListWith_cons_inv mlI3
                  obtain rfl := matchPattern_wildcard_inv mtI4
                  obtain ⟨nc1, _, _, _, rfl, mtI5, mlI5, rfl⟩ := matchListWith_cons_inv mlI4
                  obtain rfl := matchPattern_wildcard_inv mtI5
                  obtain ⟨uns1, _, _, _, rfl, mtI6, mlI6, rfl⟩ := matchListWith_cons_inv mlI5
                  obtain rfl := matchPattern_wildcard_inv mtI6
                  obtain ⟨mblk1, _, _, _, rfl, mtI7, mlI7, rfl⟩ := matchListWith_cons_inv mlI6
                  obtain rfl := matchPattern_wildcard_inv mtI7
                  obtain ⟨iidx1, _, _, _, rfl, mtI8, mlI8, rfl⟩ := matchListWith_cons_inv mlI7
                  obtain rfl := matchPattern_wildcard_inv mtI8
                  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv mlI8
                  obtain ⟨vsPa, mPaArgs, _, csPa, aPa, evPa, hcPa⟩ := dPaCall.call_inv
                  rw [instanceName_plain_some] at evPa
                  obtain ⟨_, _, mP1, _, _, rfl, dPa1, aPa1, hcP1⟩ := aPa.cons_inv
                  obtain ⟨lPa1, hmP1, rfl⟩ := dPa1.var_inv; cases lPa1; subst mP1
                  obtain ⟨_, _, mP2, _, _, rfl, dPa2, aPa2, hcP2⟩ := aPa1.cons_inv
                  obtain ⟨lPa2, hmP2, rfl⟩ := dPa2.var_inv; cases lPa2; subst mP2
                  obtain ⟨_, _, mP3, _, _, rfl, dPa3, aPa3, hcP3⟩ := aPa2.cons_inv
                  obtain ⟨lPa3, hmP3, rfl⟩ := dPa3.var_inv; cases lPa3; subst mP3
                  obtain ⟨_, _, mP4, _, _, rfl, dPa4, aPa4, hcP4⟩ := aPa3.cons_inv
                  obtain ⟨lPa4, hmP4, rfl⟩ := dPa4.var_inv; cases lPa4; subst mP4
                  obtain ⟨rfl, hmP5, hcP5⟩ := aPa4.nil_inv; subst mPaArgs
                  refine ⟨evIprj.heap_extends.trans evPa.heap_extends, fun _ _ => ?_⟩
                  refine ⟨pIprj, firstTy, mIprj, csIprj, csPa, vPa,
                    nl1, np1, ni1, nc1, uns1, mblk1, iidx1, evIprj, ?_, ldIprj, evPa, ?_⟩
                  · intro cl hcl
                    rw [hcNp, hcIdx, hcInner, hcIprj, hcI1, hcI2, hcI3]
                    simp [hcl]
                  · intro cl hcl
                    rw [hcNp, hcIdx, hcInner, hcPa, hcP1, hcP2, hcP3, hcP4, hcP5]
                    simp [hcl]
                · exact (selectArm_nil_inv selIdx).elim
            · exact (selectArm_nil_inv selNp).elim
        -- 3. let lvl = KernelCheck::get_result_sort_level(rc, ty, np + ni, (&(Lists::Node::Nil)))
        obtain ⟨xLvl, mSort, _, cSort, cSeq3, dSort, mtLvl, dSeq3, hc4⟩ := dSeq2.letValue_inv
        obtain rfl := matchPattern_bind_inv mtLvl
        obtain ⟨vsSort, mSortStart, _, csSort, aSort, evSort, hcSort⟩ := dSort.call_inv
        rw [instanceName_plain_some] at evSort
        obtain ⟨_, _, mS1, _, _, rfl, dS1, aS1, hcS1⟩ := aSort.cons_inv
        obtain ⟨lS1, hmS1, rfl⟩ := dS1.var_inv; cases lS1; subst mS1
        obtain ⟨_, _, mS2, _, _, rfl, dS2, aS2, hcS2⟩ := aS1.cons_inv
        obtain ⟨lS2, hmS2, rfl⟩ := dS2.var_inv; cases lS2; subst mS2
        obtain ⟨vAdd, _, mS3, _, _, rfl, dS3, aS3, hcS3⟩ := aS2.cons_inv
        obtain ⟨_, _, mAddL, _, _, dAddL, dAddR, opAdd, hcAdd⟩ := dS3.binary_inv
        obtain ⟨lAddL, hmAddL, rfl⟩ := dAddL.var_inv; cases lAddL; subst mAddL
        obtain ⟨lAddR, hmAddR, rfl⟩ := dAddR.var_inv; cases lAddR; subst mS3
        obtain ⟨vNilPtr, _, mS4, _, _, rfl, dS4, aS4, hcS4⟩ := aS3.cons_inv
        obtain ⟨vNilVal, mNilBase, dNilVal, hNilPtr, hStoreNil⟩ := dS4.store_inv
        obtain ⟨_, dNilArgs, rfl⟩ := dNilVal.construct_inv
        obtain ⟨rfl, hmNilA, hcNilA⟩ := dNilArgs.nil_inv; subst mNilBase
        obtain ⟨rfl, hmS5, hcS5⟩ := aS4.nil_inv; subst mSortStart
        rw [Core.kexprList_inst] at hNilPtr hStoreNil
        simp only [Value.type] at hNilPtr
        subst hNilPtr
        -- 4. assert_eq!(KernelLevels::level_equal(lvl, lvl0), 1)
        obtain ⟨_, mEq, _, cEq, cSeq4, dEq, mtEq, dSeq4, hc5⟩ := dSeq3.letValue_inv
        obtain rfl := matchPattern_wildcard_inv mtEq
        obtain ⟨_, aEqB, apEq⟩ := dEq.builtin_inv
        obtain ⟨_, _, mEq1, _, _, rfl, dEqL, aEqB1, hcEqB1⟩ := aEqB.cons_inv
        obtain ⟨vsEq, mEqArgs, _, csEq, aEq, evEq, hcEqCall⟩ := dEqL.call_inv
        rw [instanceName_plain_some] at evEq
        obtain ⟨_, _, mE1, _, _, rfl, dE1, aE1, hcE1⟩ := aEq.cons_inv
        obtain ⟨lE1, hmE1, rfl⟩ := dE1.var_inv; cases lE1; subst mE1
        obtain ⟨_, _, mE2, _, _, rfl, dE2, aE2, hcE2⟩ := aE1.cons_inv
        obtain ⟨lE2, hmE2, rfl⟩ := dE2.var_inv; cases lE2; subst mE2
        obtain ⟨rfl, hmE3, hcE3⟩ := aE2.nil_inv; subst mEqArgs
        obtain ⟨_, _, mEq2, _, _, rfl, dEqR, aEqB2, hcEqB2⟩ := aEqB1.cons_inv
        obtain ⟨rfl, hmEqR, rfl⟩ := dEqR.literal_inv; subst mEq2
        obtain ⟨rfl, hmEqB3, hcEqB3⟩ := aEqB2.nil_inv; subst mEq
        obtain ⟨hEqOne, rfl⟩ := Builtin.assertEq_inv apEq
        subst hEqOne
        -- 5. check_modeled_ctor_guards(...)
        obtain ⟨_, mGuards, _, cGuards, cSeq5, dGuards, mtGuards, dSeq5, hc6⟩ := dSeq4.letValue_inv
        obtain rfl := matchPattern_wildcard_inv mtGuards
        obtain ⟨_, _, _, _, aGuards, evGuards, hcGuards⟩ := dGuards.call_inv
        -- 6. peers_agree_go(rc, members, rest, nl0, lvl0)
        obtain ⟨vsRec, mRecArgs, _, csRec, aRec, evRec, hcRec⟩ := dSeq5.call_inv
        rw [instanceName_plain_some] at evRec
        obtain ⟨_, _, mR1, _, _, rfl, dR1, aR1, hcR1⟩ := aRec.cons_inv
        obtain ⟨lR1, hmR1, rfl⟩ := dR1.var_inv; cases lR1; subst mR1
        obtain ⟨_, _, mR2, _, _, rfl, dR2, aR2, hcR2⟩ := aR1.cons_inv
        obtain ⟨lR2, hmR2, rfl⟩ := dR2.var_inv; cases lR2; subst mR2
        obtain ⟨_, _, mR3, _, _, rfl, dR3, aR3, hcR3⟩ := aR2.cons_inv
        obtain ⟨lR3, hmR3, rfl⟩ := dR3.var_inv; cases lR3; subst mR3
        obtain ⟨_, _, mR4, _, _, rfl, dR4, aR4, hcR4⟩ := aR3.cons_inv
        obtain ⟨lR4, hmR4, rfl⟩ := dR4.var_inv; cases lR4; subst mR4
        obtain ⟨_, _, mR5, _, _, rfl, dR5, aR5, hcR5⟩ := aR4.cons_inv
        obtain ⟨lR5, hmR5, rfl⟩ := dR5.var_inv; cases lR5; subst mR5
        obtain ⟨rfl, hmR6, hcR6⟩ := aR5.nil_inv; subst mRecArgs
        have hSubCi : ∀ cl ∈ csCi, cl ∈ calls := fun cl hcl =>
          inside cl (by rw [hc0, hc1, hcCi, hcCi1, hcCi2]; simp [hcl])
        have hSubPa : ∀ cl ∈ cPa, cl ∈ calls := fun cl hcl =>
          inside cl (by rw [hc0, hc1, hc2, hc3]; simp [hcl])
        have hSubSort : ∀ cl ∈ csSort, cl ∈ calls := fun cl hcl =>
          inside cl (by rw [hc0, hc1, hc2, hc3, hc4, hcSort, hcS1, hcS2, hcS3, hcAdd, hcS4, hcNilA, hcS5]; simp [hcl])
        have hSubEq : ∀ cl ∈ csEq, cl ∈ calls := fun cl hcl =>
          inside cl (by rw [hc0, hc1, hc2, hc3, hc4, hc5, hcEqB1, hcEqCall, hcE1, hcE2, hcE3, hcEqB2, hcEqB3]; simp [hcl])
        have hSubRec : ∀ cl ∈ csRec, cl ∈ calls := fun cl hcl =>
          inside cl (by rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hcRec, hcR1, hcR2, hcR3, hcR4, hcR5, hcR6]; simp [hcl])
        intro i v atI
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at atI
          subst v
          obtain ⟨_, _, _, _, hash, eq, decode, _, _, hashed, raw⟩ :=
            Ingress.get_ci_spec (RomBound.bounded_mono bound hSubCi) hAddrA evCi
          refine ⟨t, h, mCi, pCi, _, _, _, csCi, xty, xnp, xni, xnc, xuns, xmblk, xiidx,
            mPa, vAdd, mS4, mSort, xLvl, csSort, csEq, mEq1,
            ext₀, hAddrA, evCi, hSubCi, hash, eq, decode, Ingress.HashedPairs.sub hSubCi hashed,
            raw, ldCi, hPaInfo.1, ?_, opAdd, hStoreNil, hSubSort, evSort, hSubEq, evEq⟩
          intro hnp0 hi0
          obtain ⟨iprjOut, firstTy, iprjEnd, iprjCalls, paCalls, paOut,
            nl1, np1, ni1, nc1, uns1, mblk1, iidx1, h1, h2, h3, h4, h5⟩ := hPaInfo.2 hnp0 hi0
          exact ⟨iprjOut, firstTy, iprjEnd, iprjCalls, paCalls, paOut,
            nl1, np1, ni1, nc1, uns1, mblk1, iidx1, h1, fun cl hcl => hSubPa cl (h2 cl hcl),
            h3, h4, fun cl hcl => hSubPa cl (h5 cl hcl)⟩
        | succ i =>
          have hExtGuards : Heap.Extends mEq1 mGuards :=
            (aGuards.heap_extends).trans evGuards.heap_extends
          have hExtStep : Heap.Extends h mGuards :=
            evCi.heap_extends.trans <| hPaInfo.1.trans <| (heap_extends_snoc hStoreNil).trans <|
              evSort.heap_extends.trans <| evEq.heap_extends.trans hExtGuards
          exact ih (ext₀.trans hExtStep)
            (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) hExtStep hRepRest)
            hSubRec evRec i v (by simpa using atI)
      · exact (selectArm_nil_inv selCi).elim
    · exact (selectArm_nil_inv selTodo).elim

/-- Every address in `xs` visited by `KernelModeled::peers_agree` yields a `PeerVisit`. -/
theorem peers_agree_visits {calls cs : List (Call F)} {rc typeAddrs nl0 lvl0 result : SV}
    {h₀ h' : Heap F} {xs : List ByteAddr}
    (bound : Bounded calls)
    (repXs : RepList addrListEnum AddressRef h₀ xs typeAddrs)
    (inside : ∀ cl ∈ cs, cl ∈ calls)
    (ev : ObsFn Obs.W "KernelModeled::peers_agree" [rc, typeAddrs, nl0, lvl0] h₀ result h' cs) :
    ∀ (i : Nat) a, xs[i]? = some a → PeerVisit calls h₀ rc nl0 lvl0 a := by
  obtain ⟨cs', evGo, hcs⟩ := peers_agree_inv ev
  exact peers_agree_go_visits bound xs (Heap.Extends.refl h₀) repXs
    (fun cl hcl => inside cl (by rw [hcs]; exact List.mem_cons_of_mem _ hcl)) evGo

/-- Extract semantic level equivalence `LvEq s ℓ0` and (when `nP > 0 ∧ i > 0`)
`StructDomsShared c.env tyA0' tyAi' nP` from a single `PeerVisit` at a store-consistent
`ScopedCtx`. -/
theorem peer_agree_of_peerVisit
    {c : ScopedCtx} [c.TableKeyed]
    {calls : List (Call F)} {h₀ : Heap F} {b a : ByteAddr}
    {rc nl0 lvl0 : SV} {ℓ0 : KLevel}
    {bytes : ByteArray} {src : Ixon.Constant} {ms : Array Ixon.MutConst}
    {i nP : Nat} {ind0 ind : Ixon.Inductive}
    {blob : _root_.Address → Option ByteArray} {tyRaw0 tyRaw : Expr .anon}
    {bs : List (Expr .anon × BinderMeta)} {s : Level}
    (ht : c.t.check = .ok ())
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hrc : Core.RCRep c.t c.lim h₀ rc)
    (hlvl0 : RepKLevel h₀ ℓ0 lvl0)
    (hbd : Bounded calls)
    (unique : ¬ HashConflict calls)
    (cover : BlobCoverage calls blob)
    (hash : Hashed calls bytes)
    (owner : _root_.Address.blake3Pure bytes = ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok src)
    (shape : src.info = .muts ms)
    (small : ms.size < 2 ^ 39)
    (at0 : ms[0]? = some (.indc ind0))
    (atI : ms[i]? = some (.indc ind))
    (expected : Hashed calls (Ixon.serConstant (memberProjConst b i)))
    (address : ixAddr a = _root_.Address.blake3Pure (Ixon.serConstant (memberProjConst b i)))
    (hnp : nP = ind.params.toNat)
    (hread0 : (exprReader c.t blob src id (blockSelf c.t (ixAddr b) ms)).read ind0.typ = .ok tyRaw0)
    (hbound0 : tyRaw0.looseBVarsBounded 0 = true)
    (hdef0 : tyRaw0.allLevelParamsDefined (List.range ind0.lvls.toNat) = true)
    (hread : (exprReader c.t blob src id (blockSelf c.t (ixAddr b) ms)).read ind.typ = .ok tyRaw)
    (hbound : tyRaw.looseBVarsBounded 0 = true)
    (hdef : tyRaw.allLevelParamsDefined (List.range ind.lvls.toNat) = true)
    (hstrip : tyRaw.stripPis (nP + ind.indices.toNat) = some (bs, .sort s))
    (visit : PeerVisit calls h₀ rc nl0 lvl0 a) :
    Core.LvEq s ℓ0 ∧
      (0 < nP → 0 < i →
        ∃ tyA0' tyAi',
          Annotates tyA0' tyRaw0 ∧
          Annotates tyAi' tyRaw ∧
          canonBinderAnn src ind0.lvls.toNat
            ((Ingress.mutsRootOffset ms.toList 0 : Nat) : F) ind0.typ tyRaw0 = some tyA0' ∧
          canonBinderAnn src ind.lvls.toNat
            ((Ingress.mutsRootOffset ms.toList i : Nat) : F) ind.typ tyRaw = some tyAi' ∧
          Decl.StructDomsShared c.env tyA0' tyAi' nP) := by
  obtain ⟨ptr, h, mHeap, x, data, recAddr, blobs, sub, ty, np, ni, nctors, isUnsafe,
    mblk, iidx, paEnd, n, sortStart, sortEnd, lvl, sortCalls, eqCalls, eqEnd,
    ext₀, haddrA, hgetCi, inside, hashed, loc, parse, blobsHashed, raw, loaded,
    extPa, hpaCond, opAdd, hsortNil, sortSub, evSort, eqSub, evEq⟩ := visit
  have same := same_bytes unique (Core.hashed_mono inside hashed) expected (loc.trans address)
  subst data
  have recEq := Except.ok.inj (parse.symm.trans
    (Ixon.Verify.deConstantExact_serConstant _ (memberProjConst_wf b i)))
  subst recAddr
  simp only [Ingress.GetCIRawResult, memberProjConst] at raw
  obtain ⟨-, payload, c', ms', ind', v, inCall, key, decode, _, info, mem, actual, representation⟩ := raw
  have sameBlock := same_bytes unique (Core.hashed_mono inside inCall) hash (key.trans owner.symm)
  subst payload
  have ec := Except.ok.inj (decode.symm.trans decoded)
  subst c'
  have em := Ixon.ConstantInfo.muts.inj (info.symm.trans shape)
  subst ms'
  have lt := (Array.getElem?_eq_some_iff.mp atI).1
  have ix : i.toUInt64.toNat = i := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [ix, Array.getElem?_toList, atI] at mem
  have er := Ixon.MutConst.indc.inj (Option.some.inj mem)
  subst ind'
  have ev := Except.ok.inj (actual.symm.trans loaded)
  subst v
  rw [ix] at representation
  obtain ⟨hl, hp, hi, hc, _, tyPtr, blkPtr, bBlk, hbBlk_eq, hbBlk_ref, shapeV, rawExpr⟩ := representation
  have fields := (Value.construct.inj shapeV).2.2
  simp only [List.cons.injEq] at fields
  obtain ⟨_, sameType, params, sameNi, _, _, sameBlk, sameIdx⟩ := fields
  obtain ⟨sameIdx, _⟩ := sameIdx
  subst tyPtr np ni mblk iidx
  have covered : ∀ y bs, (y, bs) ∈ blobs → blob y = some bs := by
    intro y bs hmem
    obtain ⟨hhash, haddr⟩ := blobsHashed (y, bs) hmem
    have eq := cover bs hhash
    rwa [haddr] at eq
  have typed : (Ix.Kernel.Reader.MemberReader.mk' (readCtx c.t blob) src
      (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat)) (blockSelf c.t (ixAddr b) ms)).read ind.typ =
      .ok tyRaw := by
    rw [Assembly.recParam_range]
    exact hread
  obtain ⟨hecx, htbl⟩ := Ingress.memberReader_mk'_eq (readCtx c.t blob) src
    (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat)) (blockSelf c.t (ixAddr b) ms)
  unfold Ix.Kernel.Reader.MemberReader.read at typed
  rw [hecx, htbl, ← List.take_length (l := src.sharing.toList)] at typed
  obtain ⟨tyAi', hannI, hrepI, hannTraceI⟩ :=
    rawExpr.toTmExactTrace (κ := Core.keyOf c.t) (ps := List.range ind.lvls.toNat)
      (by simp) (by simpa using hl) rfl (by simp)
      (LoadedReads.readCtx_keyAt_inv ht blob) (LoadedReads.blockSelf_key c.t (ixAddr b) ms) covered
      (Nat.le_refl _) (Nat.min_le_right _ _) typed hbound hdef
  obtain ⟨treeTI, planTI, builtTI, plannedTI, levelsTI⟩ :=
    get_ci_iprj_origin_of_get_ci hbd unique inside haddrA hgetCi expected address hash owner
      decoded shape small atI loaded
  obtain ⟨_, tyPtrTI, _, shapeTI, htyLevelsI⟩ := levelsTI
  injection shapeTI with _ _ hargsTI
  injection hargsTI with _ hrestTI
  injection hrestTI with htpTI _
  subst htpTI
  have hcanonI : canonBinderAnn src ind.lvls.toNat
      ((Ingress.mutsRootOffset ms.toList i : Nat) : F) ind.typ tyRaw = some tyAi' :=
    canonBinderAnn_eq builtTI plannedTI (by simpa only [List.append_nil] using hannTraceI planTI htyLevelsI [])
  have hrepI0 : Decl.TmExact c.κ 0 ghost0 mHeap 0 tyAi' ty := by
    have h0 := hrepI 0 ghost0
    rw [posOf_range_eq, ← ScopedCtx.κ_eq c] at h0
    exact h0
  -- 1. `get_result_sort_level` + `level_equal = 1` → `LvEq s ℓ0`
  have extToSort : Heap.Extends mHeap sortStart :=
    extPa.trans (heap_extends_snoc hsortNil)
  have extH0ToSort : Heap.Extends h₀ sortStart :=
    ext₀.trans (hgetCi.heap_extends.trans extToSort)
  have htyNil : Core.TypesRep c.κ ghost0 sortStart 0 (.ptr (.enum Core.kexprListEnum) paEnd.length) := by
    rw [hsortNil]
    exact Decl.typesRep_alloc_nil c.κ ghost0 paEnd
  rw [Decl.evalBinOp_add_nat _ _ opAdd] at evSort
  obtain ⟨ℓi, hℓi, hlvI⟩ :=
    Decl.get_result_sort_level_scoped_bounded_spec (c := c) (ind.params.toNat + ind.indices.toNat)
      (by omega) (hrc.mono extH0ToSort) htyNil (Decl.ghostScoped_zero ghost0)
      hef hlf.toScopedLoadBase (hgood.sub sortSub) (hrepI0.mono extToSort).toTm evSort
  obtain ⟨bsI, hstripI, _⟩ := Decl.stripPis_sort_of_annotates (ind.params.toNat + ind.indices.toNat)
    hannI (hnp ▸ hstrip)
  have hlv_si : Core.LvEq s ℓi := hlvI bsI s hstripI
  have hℓ0_at : RepKLevel sortEnd ℓ0 lvl0 :=
    IxVM.Refinement.KernelLevels.repKLevel_heapMono₂ (extH0ToSort.trans evSort.heap_extends) hlvl0
  obtain ⟨heqVal, _⟩ := Levels.levelEqual_obs evEq (RomBound.bounded_mono hbd eqSub) hℓi hℓ0_at
  have hlvEqTrue : IxVM.Refinement.KernelLevels.levelEqual ℓi ℓ0 = true := by
    cases hle : IxVM.Refinement.KernelLevels.levelEqual ℓi ℓ0
    · simp [hle] at heqVal
    · rfl
  have hlv_i0 : Core.LvEq ℓi ℓ0 :=
    IxVM.Refinement.KernelLevels.levelEqual_eq_true_sound hlvEqTrue
  have hlv_s0 : Core.LvEq s ℓ0 := fun φ => (hlv_si φ).trans (hlv_i0 φ)
  refine ⟨hlv_s0, fun hnpPos hiPos => ?_⟩
  -- 2. `check_param_agreement` when `0 < nP` and `0 < i`
  have hnpNe : (.field (ind.params.toNat : F) : SV) ≠ .field 0 := by
    intro hEq
    have hv := congrArg ZMod.val (Value.field.inj hEq)
    rw [ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega), ZMod.val_zero] at hv
    omega
  have hiNe : (.field (i : F) : SV) ≠ .field 0 := by
    intro hEq
    have hv := congrArg ZMod.val (Value.field.inj hEq)
    rw [ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega), ZMod.val_zero] at hv
    omega
  obtain ⟨iprjOut, firstTy, iprjEnd, iprjCalls, paCalls, paOut,
    nl1, np1, ni1, nc1, uns1, mblk1, iidx1, evIprj, iprjSub, ldIprj, evPa, paSub⟩ :=
    hpaCond hnpNe hiNe
  -- Unpack `get_ci_iprj` at slot 0 with its binder plan
  obtain ⟨extIprj, _, blkBytes0, cb0, ms0', ind0', blobs0, v0,
    hashed0, addr0, dec0, _, info0, mem0, hashedBlobs0, ld0, rawRep0,
    tree0, plan0, built0, planned0, levels0⟩ :=
    Ingress.get_ci_iprj_origin_spec (RomBound.bounded_mono hbd iprjSub) hbBlk_ref evIprj
  have sameBlk0 := same_bytes unique (Core.hashed_mono iprjSub hashed0) hash (addr0.trans (hbBlk_eq.trans owner.symm))
  subst blkBytes0
  have ecb0 := Except.ok.inj (dec0.symm.trans decoded)
  subst cb0
  have ems0 := Ixon.ConstantInfo.muts.inj (info0.symm.trans shape)
  subst ms0'
  rw [ZMod.val_zero, Array.getElem?_toList, at0] at mem0
  have eind0 := Ixon.MutConst.indc.inj (Option.some.inj mem0)
  subst ind0'
  rw [ZMod.val_zero] at planned0
  have ev0 := Except.ok.inj (ld0.symm.trans ldIprj)
  subst v0
  obtain ⟨hl0, _, _, _, _, firstTyPtr, _, _, _, _, shapeV0, rawExpr0⟩ := rawRep0
  have fields0 := (Value.construct.inj shapeV0).2.2
  simp only [List.cons.injEq] at fields0
  obtain ⟨_, sameFirstTy, _⟩ := fields0
  subst firstTyPtr
  obtain ⟨_, tyPtr0, _, shape0, htyLevels0⟩ := levels0
  injection shape0 with _ _ hargs0
  injection hargs0 with _ hrest0
  injection hrest0 with htp0 _
  subst htp0
  have covered0 : ∀ y bs, (y, bs) ∈ blobs0 → blob y = some bs := by
    intro y bs hmem
    obtain ⟨hhash, haddr⟩ := Ingress.HashedPairs.sub iprjSub hashedBlobs0 (y, bs) hmem
    have eq := cover bs hhash
    rwa [haddr] at eq
  have typed0 : (Ix.Kernel.Reader.MemberReader.mk' (readCtx c.t blob) src
      (Ix.Kernel.Reader.recParam (List.range ind0.lvls.toNat)) (blockSelf c.t (ixAddr b) ms)).read ind0.typ =
      .ok tyRaw0 := by
    rw [Assembly.recParam_range]
    exact hread0
  obtain ⟨hecx0, htbl0⟩ := Ingress.memberReader_mk'_eq (readCtx c.t blob) src
    (Ix.Kernel.Reader.recParam (List.range ind0.lvls.toNat)) (blockSelf c.t (ixAddr b) ms)
  unfold Ix.Kernel.Reader.MemberReader.read at typed0
  rw [hecx0, htbl0, ← List.take_length (l := src.sharing.toList)] at typed0
  rw [hbBlk_eq] at rawExpr0
  obtain ⟨tyA0', hann0, hrep0, hannTrace0⟩ :=
    rawExpr0.toTmExactTrace (κ := Core.keyOf c.t) (ps := List.range ind0.lvls.toNat)
      (by simp) (by simpa using hl0) rfl (by simp)
      (LoadedReads.readCtx_keyAt_inv ht blob) (LoadedReads.blockSelf_key c.t (ixAddr b) ms) covered0
      (Nat.le_refl _) (Nat.min_le_right _ _) typed0 hbound0 hdef0
  have hcanon0 : canonBinderAnn src ind0.lvls.toNat
      ((Ingress.mutsRootOffset ms.toList 0 : Nat) : F) ind0.typ tyRaw0 = some tyA0' :=
    canonBinderAnn_eq built0 planned0 (by simpa only [List.append_nil] using hannTrace0 plan0 htyLevels0 [])
  have hrep00 : Decl.TmExact c.κ 0 ghost0 iprjEnd 0 tyA0' firstTy := by
    have h0 := hrep0 0 ghost0
    rw [posOf_range_eq, ← ScopedCtx.κ_eq c] at h0
    exact h0
  have extH0ToIprj : Heap.Extends h₀ iprjEnd :=
    ext₀.trans (hgetCi.heap_extends.trans extIprj)
  have hshared : Decl.StructDomsShared c.env tyA0' tyAi' ind.params.toNat :=
    Decl.check_param_agreement_scoped_spec (c := c) (by omega)
      (hrc.mono extH0ToIprj) hef hlf.toScopedLoadBase
      (Core.ScopedCoreFacts.fires ⟨hef, hlf⟩) (hgood.sub paSub)
      hrep00.toTm (hrepI0.mono extIprj).toTm evPa
  exact ⟨tyA0', tyAi', hann0, hannI, hcanon0, hcanonI, hnp.symm ▸ hshared⟩

/-- Extract pairwise `LvEq s_i s_0` and (when `nP > 0 ∧ i > 0`) `StructDomsShared` for all
members from an observed `KernelModeled::peers_agree` call at a store-consistent `ScopedCtx`. -/
theorem peers_agree_spec
    {c : ScopedCtx} [c.TableKeyed]
    {calls cs : List (Call F)} {h₀ h' : Heap F} {b : ByteAddr}
    {rc typeAddrs nl0 lvl0 result : SV} {ℓ0 : KLevel}
    {bytes : ByteArray} {src : Ixon.Constant} {ms : Array Ixon.MutConst}
    {inds : List Ixon.Inductive} {xs : List ByteAddr}
    {data : List Declared.Member}
    {blob : _root_.Address → Option ByteArray} {nP : Nat}
    {m0 : Declared.Member} {ind0 : Ixon.Inductive}
    {bs0 : List (Expr .anon × BinderMeta)} {s0 : Level}
    (ht : c.t.check = .ok ())
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hrc : Core.RCRep c.t c.lim h₀ rc)
    (hlvl0 : RepKLevel h₀ ℓ0 lvl0)
    (hbd : Bounded calls)
    (unique : ¬ HashConflict calls)
    (cover : BlobCoverage calls blob)
    (hash : Hashed calls bytes)
    (owner : _root_.Address.blake3Pure bytes = ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok src)
    (shape : src.info = .muts ms)
    (small : ms.size < 2 ^ 39)
    (order : ms.toList = inds.map .indc)
    (projected : ∀ i m, ms[i]? = some m → Hashed calls (Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (ixAddr b) i m, #[], #[], #[], #[]⟩))
    (repXs : RepList addrListEnum AddressRef h₀ xs typeAddrs)
    (xsLen : xs.length = ms.size)
    (xsNames : xs.map ixAddr = (ms.toList.mapIdx fun i m =>
      Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b) i m)))
    (inside : ∀ cl ∈ cs, cl ∈ calls)
    (ev : ObsFn Obs.W "KernelModeled::peers_agree" [rc, typeAddrs, nl0, lvl0] h₀ result h' cs)
    (h0Mem : data[0]? = some m0)
    (h0Ind : inds[0]? = some ind0)
    (h0Strip : m0.type.stripPis (nP + ind0.indices.toNat) = some (bs0, .sort s0))
    (hdecl : ∀ j (hj : j < data.length),
      ∃ ind, inds[j]? = some ind ∧
        nP = ind.params.toNat ∧
        (exprReader c.t blob src id (blockSelf c.t (ixAddr b) ms)).read ind.typ = .ok data[j].type ∧
        data[j].type.looseBVarsBounded 0 = true ∧
        data[j].type.allLevelParamsDefined (List.range ind.lvls.toNat) = true) :
    ∀ j (hj : j < data.length) {ind : Ixon.Inductive}
      {bs : List (Expr .anon × BinderMeta)} {s : Level},
      inds[j]? = some ind →
      data[j].type.stripPis (nP + ind.indices.toNat) = some (bs, .sort s) →
      Core.LvEq s s0 ∧
      (0 < nP → 0 < j →
        ∃ tyA0' tyAj',
          Annotates tyA0' m0.type ∧
          Annotates tyAj' data[j].type ∧
          canonBinderAnn src ind0.lvls.toNat
            ((Ingress.mutsRootOffset ms.toList 0 : Nat) : F) ind0.typ m0.type = some tyA0' ∧
          canonBinderAnn src ind.lvls.toNat
            ((Ingress.mutsRootOffset ms.toList j : Nat) : F) ind.typ data[j].type = some tyAj' ∧
          Decl.StructDomsShared c.env tyA0' tyAj' nP) := by
  have hvisits := peers_agree_visits hbd repXs inside ev
  have hdataPos : 0 < data.length := (List.getElem?_eq_some_iff.mp h0Mem).1
  obtain ⟨ind0', h0Ind', hnp0, hread0, hbound0, hdef0⟩ := hdecl 0 hdataPos
  have h0IndEq : ind0' = ind0 := Option.some.inj (h0Ind'.symm.trans h0Ind)
  subst ind0'
  have hm0Eq : data[0]'hdataPos = m0 := by
    rw [List.getElem?_eq_getElem hdataPos] at h0Mem
    exact Option.some.inj h0Mem
  rw [hm0Eq] at hread0 hbound0 hdef0
  have at0 : ms[0]? = some (.indc ind0) := by
    rw [← Array.getElem?_toList, order, List.getElem?_map, h0Ind]; rfl
  -- Helper to extract `PeerVisit` at any index `j`
  have hpeerAt : ∀ (j : Nat) (hj : j < data.length) (ind : Ixon.Inductive)
      (bs : List (Expr .anon × BinderMeta)) (s : Level),
      inds[j]? = some ind →
      data[j].type.stripPis (nP + ind.indices.toNat) = some (bs, .sort s) →
      Core.LvEq s ℓ0 ∧
      (0 < nP → 0 < j →
        ∃ tyA0' tyAj',
          Annotates tyA0' m0.type ∧
          Annotates tyAj' data[j].type ∧
          canonBinderAnn src ind0.lvls.toNat
            ((Ingress.mutsRootOffset ms.toList 0 : Nat) : F) ind0.typ m0.type = some tyA0' ∧
          canonBinderAnn src ind.lvls.toNat
            ((Ingress.mutsRootOffset ms.toList j : Nat) : F) ind.typ data[j].type = some tyAj' ∧
          Decl.StructDomsShared c.env tyA0' tyAj' nP) := by
    intro j hj ind bs s atInd hstrip
    obtain ⟨ind', atInd', hnp, hread, hbound, hdef⟩ := hdecl j hj
    have hindEq : ind' = ind := Option.some.inj (atInd'.symm.trans atInd)
    subst ind'
    have atI : ms[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, order, List.getElem?_map, atInd]; rfl
    have hlt : j < xs.length := by
      rw [xsLen]; exact (Array.getElem?_eq_some_iff.mp atI).1
    have hxsJ := List.getElem?_eq_getElem hlt
    have hmapped : (xs.map ixAddr)[j]? =
        some (Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b) j (.indc ind))) := by
      rw [xsNames, List.getElem?_mapIdx, Array.getElem?_toList, atI]; rfl
    rw [List.getElem?_map, hxsJ] at hmapped
    have hinfo : (Ixon.Constant.mk (Core.Specs.Callees.memberProjInfo (ixAddr b) j (.indc ind))
        #[] #[] #[] #[]) = memberProjConst b j := rfl
    have hexp := projected j (.indc ind) atI
    rw [hinfo] at hexp
    have haddr : ixAddr (xs[j]'hlt) = _root_.Address.blake3Pure (Ixon.serConstant (memberProjConst b j)) := by
      have htarget := Option.some.inj hmapped
      unfold Core.projAddr at htarget
      rwa [hinfo] at htarget
    exact peer_agree_of_peerVisit ht hef hlf hgood hrc hlvl0 hbd unique cover hash owner
      decoded shape small at0 atI hexp haddr hnp hread0 hbound0 hdef0 hread hbound hdef hstrip
      (hvisits j (xs[j]'hlt) hxsJ)
  have hlv0 : Core.LvEq s0 ℓ0 :=
    (hpeerAt 0 hdataPos ind0 bs0 s0 h0Ind (hm0Eq.symm ▸ h0Strip)).1
  intro j hj ind bs s atInd hstrip
  obtain ⟨hlvj, hpa⟩ := hpeerAt j hj ind bs s atInd hstrip
  exact ⟨fun φ => (hlvj φ).trans (hlv0 φ).symm, hpa⟩

#guard_kernel_axioms IxVM_A.Ordinary.paramsAgreeJ_of_structDomsShared [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockIndsRunJ_and_idxSorts_of_formerCores [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.peers_agree_go_visits [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.peers_agree_visits [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.peer_agree_of_peerVisit [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.peers_agree_spec [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxVM_A.Ordinary.level_isEquiv_of_simplify_eq [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.level_isEquiv_of_eq [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.level_isEquiv_of_leq [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.paramsAgree_refl [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.paramsAgree_zero [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.paramsAgree_of_structDomsShared_one [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.paramsAgree_of_structDomsShared_samePrefix [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.paramsAgree_of_same_doms [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleSound_emptyOracleTables [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleSound_pinSortInf [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.idxSortsPinned_pinSortInf [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleSound_pinAnnList [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.formers_and_idxSorts_of_formerCores [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.originalTypedVisits [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.exprReader_hasFvar_false [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.formerCore_of_originalTypedVisit [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.formerCores_of_check_originals [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.FormerCore.toFormerOk [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.lookupExpr_mem [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.lookupExpr_isSome_of_mem [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.pinAnnList_ann_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.get_ci_iprj_tmExact_canon [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.peers_agree_inv [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary

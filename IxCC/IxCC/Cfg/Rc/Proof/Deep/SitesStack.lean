import IxCC.Cfg.Rc.DropDeep
import IxCC.Own.Plain.Proof.Owned.DeepSimulation

/-! # Join-Stack Preservation of `DropDeep.DeepSitesOk`

Mirrors `Own.Plain.DeepOwnedStack` with an additional `DropDeep.DeepSitesOk` witness on each
join entry's body under its exact declaration-site context `Γd.enterWith ...`, enabling
`sites_jump_body` to recover both `DeepOwnedState` and `DeepSitesOk` for the jump target body
and continuation join stack without modifying `IxCC/Own/Plain/*`. -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native.Spec

open IxCC.Own.Rc IxCC.Own.Plain

private abbrev RVal := Own.RVal

inductive DeepSitesStack (slotBase : Nat) (borrows : BorrowSigs) (uniqs : UniqSigs)
    (duns : DunSigs) (retUniq retDun : Bool) (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (Δ : JCtx) (jUniqs : JUniq) (jDuns : JDun) (strictCtor0 : Bool) (sf : DropDeep.FunSites) :
    Src.NatSet → Fir.Env → Own.Env → List Fir.Var → Joins →
    List Fir.JEntry → List JEntry → Prop
  | nil (pbrw : Src.NatSet) (ρf : Fir.Env) (ρo : Own.Env) (live : List Fir.Var) :
      DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0 sf
        pbrw ρf ρo live [] [] []
  | cons {pbrw : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live lexd captured : List Fir.Var}
      {older : Joins} {Δd : JCtx} {Γd : DeepCtx} {ef : Fir.JEntry} {eo : JEntry}
      {jf : List Fir.JEntry} {jo : List JEntry}
      (entry : DeepOwnedEntry (nc := false) borrows uniqs duns retUniq retDun ctors known
        Δ Δd pbrw Γd lexd captured jf ef eo jUniqs jDuns strictCtor0)
      (sitesBody : DropDeep.DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf
        (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])) eo.body)
      (oview : CaptureView eo.env ρo lexd live)
      (fview : ∀ x, x ∈ lexd → ef.env.get? x = ρf.get? x)
      (tail : DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0 sf
        Γd.ctx.pbrw ef.env eo.env lexd older jf jo) :
      DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0 sf
        pbrw ρf ρo live ((ef.id, lexd) :: older) (ef :: jf) (eo :: jo)

namespace DeepSitesStack

theorem toOwned {slotBase : Nat} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool} {sf : DropDeep.FunSites}
    {pbrw : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live : List Fir.Var}
    {lex : Joins} {Jf : List Fir.JEntry} {Jo : List JEntry}
    (h : DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0 sf
      pbrw ρf ρo live lex Jf Jo) :
    DeepOwnedStack (nc := false) borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      pbrw ρf ρo live lex Jf Jo := by
  induction h with
  | nil p ρf ρo l => exact .nil p ρf ρo l
  | cons entry _ oview fview _ ih => exact .cons entry oview fview ih

theorem bind {slotBase : Nat} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool} {sf : DropDeep.FunSites}
    {pbrw : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live : List Fir.Var}
    {lex : Joins} {Jf : List Fir.JEntry} {Jo : List JEntry}
    (h : DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0 sf
      pbrw ρf ρo live lex Jf Jo)
    (x : Fir.Var) (v : RVal) (w : Fir.Val) (hx : x ∉ live) :
    DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0 sf
      pbrw (ρf.insert x w) (ρo.insert x v) (live ++ [x]) lex Jf Jo := by
  cases h with
  | nil => exact .nil _ _ _ _
  | cons entry hsb oview fview tail =>
    refine .cons entry hsb (oview.bind x v hx) (fun y hy => ?_) tail
    have hne : y ≠ x := fun he => hx (he ▸ oview.order.subset hy)
    rw [Src.NatMap.get?_insert_ne _ _ hne]
    exact fview y hy

theorem mono_pbrw {slotBase : Nat} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool} {sf : DropDeep.FunSites}
    {pbrw pbrw' : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live : List Fir.Var}
    {lex : Joins} {Jf : List Fir.JEntry} {Jo : List JEntry}
    (h : DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0 sf
      pbrw ρf ρo live lex Jf Jo)
    (hsub : ∀ y, pbrw.contains y = true → pbrw'.contains y = true) :
    DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0 sf
      pbrw' ρf ρo live lex Jf Jo := by
  cases h with
  | nil => exact .nil _ _ _ _
  | cons entry hsb oview fview tail =>
    exact .cons { entry with pbrwSub := fun y hy => hsub y (entry.pbrwSub y hy) } hsb oview fview tail

theorem extend {slotBase : Nat} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool} {sf : DropDeep.FunSites}
    {pbrw : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live : List Fir.Var}
    {lex : Joins} {Jf : List Fir.JEntry} {Jo : List JEntry}
    (h : DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0 sf
      pbrw ρf ρo live lex Jf Jo)
    {j : Fir.JoinId} {captured : List Fir.Var} (hfresh : ∀ e, e ∈ Jf → e.id ≠ j) :
    DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known
      (Δ.insert j captured) jUniqs jDuns strictCtor0 sf pbrw ρf ρo live lex Jf Jo := by
  induction h with
  | nil p ρf ρo l => exact .nil p ρf ρo l
  | cons entry hsb oview fview tail ih =>
    have hne : _ ≠ j := hfresh _ List.mem_cons_self
    refine .cons { entry with
      here := by rw [Src.NatMap.get?_insert_ne _ _ hne]; exact entry.here
      agree := fun e he => by
        rw [Src.NatMap.get?_insert_ne _ _ (hfresh e (List.mem_cons_of_mem _ he))]
        exact entry.agree e he } hsb oview fview
      (ih (fun e he => hfresh e (List.mem_cons_of_mem _ he)))

theorem declare {slotBase : Nat} {functions : Signatures} {H : Own.Heap} {external : Nat → Nat}
    {live : List Fir.Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal}
    {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool} {sf : DropDeep.FunSites}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    (hst : DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors K Δ jUniqs jDuns strictCtor0 sf
      Γ.ctx.pbrw ρf ρo live lex Jf Jo)
    {j : Fir.JoinId} {ps captured : List Fir.Var} {rec : Bool} {body : Code}
    (hnd : nodupVars captured = true) (hneed : Γ.ctx.needCaptured j captured = .ok ())
    (htyped : checkDeepCode (if rec then Δ.insert j captured else Δ)
      (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) body
      borrows uniqs duns retUniq retDun ctors K jUniqs jDuns strictCtor0 false = .ok ())
    (hnone : (stackArities Jf).lookup j = none)
    (hsitesBody : DropDeep.DeepSitesOk slotBase borrows uniqs duns ctors K jUniqs jDuns sf
      (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) body) :
    DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors K (Δ.insert j captured)
      jUniqs jDuns strictCtor0 sf Γ.ctx.pbrw ρf ρo live ((j, live) :: lex)
      ({ id := j, charged := false, env := ρf, params := ps, body := eraseCode body, isRec := rec } :: Jf)
      ({ id := j, charged := false, env := ρo, params := ps, body, isRec := rec } :: Jo) := by
  have hfresh := lookup_none_fresh hnone
  have hcap := Ctx.needCaptured_avail hneed
  have entry : DeepOwnedEntry (nc := false) borrows uniqs duns retUniq retDun ctors K
      (Δ.insert j captured) Δ Γ.ctx.pbrw Γ live captured Jf
      { id := j, charged := false, env := ρf, params := ps, body := eraseCode body, isRec := rec }
      { id := j, charged := false, env := ρo, params := ps, body, isRec := rec }
      jUniqs jDuns strictCtor0 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, htyped, fun x hx => ?_, fun x hx => st.flat.known x ?_,
      fun x hx => st.flat.known x ?_, fun _ h => h,
      fun c hc => st.flat.known c (Ctx.avail_known (hcap c hc)), nodupVars_nodup hnd,
      Src.NatMap.get?_insert_self .., fun e he => (Src.NatMap.get?_insert_ne _ _ (hfresh e he)).symm,
      hfresh⟩
    · obtain ⟨v, hv, himm⟩ := st.flat.immOk x hx
      obtain ⟨v', w, hv', hw, hd⟩ := st.flat.den x (by simp [Ctx.avail_eq, hx])
      have : v' = v := Option.some.inj (hv'.symm.trans hv); subst this
      have himmU : Γ.ctx.isUniq x = true → ImmUniq ctors v' strictCtor0 := fun hux => by
        obtain ⟨_, u', hu', hvu⟩ := st.flat.uniqOk x hux
        have : u' = v' := Option.some.inj (hu'.symm.trans hv); subst this
        refine ⟨himm, ?_⟩
        cases u' with
        | loc l => exact absurd rfl (himm l)
        | ctor0 c => exact hvu
        | lit _ | erased => trivial
      exact ⟨v', w, hv, hw, himm, himmU, fun hdx => ⟨st.dunSubUniq x hdx, himmU (st.dunSubUniq x hdx)⟩,
        fun _ => den_imm himm hd⟩
    · simp [Ctx.known_eq, hx]
    · simp [Ctx.known_eq, hx]
  exact .cons entry hsitesBody (CaptureView.declare ρo live st.flat.distinct) (fun _ _ => rfl)
    (hst.extend hfresh)

theorem lookup {slotBase : Nat} {functions : Signatures} {borrows : BorrowSigs} {uniqs : UniqSigs}
    {duns : DunSigs} {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool} {sf : DropDeep.FunSites}
    {pbrw : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live : List Fir.Var}
    {lex : Joins} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {j : Fir.JoinId} {ef : Fir.JEntry} {restf : List Fir.JEntry}
    (hst : DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0 sf
      pbrw ρf ρo live lex Jf Jo)
    (hsc : StackScope functions live lex Jf)
    (hl : Fir.lookupJ j Jf = some (ef, restf)) :
    ∃ lexd captured older Δd Γd eo resto,
      lookupJ j Jo = some (eo, resto) ∧
      DeepOwnedEntry (nc := false) borrows uniqs duns retUniq retDun ctors known
        Δ Δd pbrw Γd lexd captured restf ef eo jUniqs jDuns strictCtor0 ∧
      DropDeep.DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf
        (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])) eo.body ∧
      CaptureView eo.env ρo lexd live ∧
      (∀ x, x ∈ lexd → ef.env.get? x = ρf.get? x) ∧
      DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0 sf
        Γd.ctx.pbrw ef.env eo.env lexd older restf resto ∧
      EntryScope functions lexd restf ef ∧
      StackScope functions lexd older restf := by
  revert hsc hl
  induction hst with
  | nil _ _ _ _ => intro _ hl; simp [Fir.lookupJ] at hl
  | @cons pbrw ρf ρo live lexd captured older Δd Γd ef₀ eo₀ jf jo entry hsb oview fview tail ih =>
    intro hsc hl
    obtain ⟨_, _, escope, tscope⟩ := StackScope.cons_inv hsc
    unfold Fir.lookupJ at hl
    by_cases hEq : ef₀.id = j
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨_, _, _, _, _, _, _, ?_, entry, hsb, oview, fview, tail, escope, tscope⟩
      simp [lookupJ, entry.id, hEq]
    · simp only [hEq, ↓reduceIte] at hl
      obtain ⟨lexd', captured', older', Δd', Γd', eo', resto', hlo, ent, hsb', ov, fv, tl, es, ts⟩ :=
        ih tscope hl
      refine ⟨lexd', captured', older', Δd', Γd', eo', resto', ?_,
        { ent with pbrwSub := fun y hy => entry.pbrwSub y (ent.pbrwSub y hy) }, hsb',
        ov.trans oview, fun x hx => (fv x hx).trans (fview x (ov.order.subset hx)),
        tl, es, ts⟩
      simp [lookupJ, entry.id, hEq, hlo]

theorem after_stack {slotBase : Nat} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {Δ Δd : JCtx} {pbrw : Src.NatSet} {Γd : DeepCtx}
    {lexd captured : List Fir.Var} {older : Joins} {jf : List Fir.JEntry} {jo : List JEntry}
    {ef : Fir.JEntry} {eo : JEntry} {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    {sf : DropDeep.FunSites}
    (entry : DeepOwnedEntry (nc := false) borrows uniqs duns retUniq retDun ctors known
      Δ Δd pbrw Γd lexd captured jf ef eo jUniqs jDuns strictCtor0)
    (hsb : DropDeep.DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf
      (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])) eo.body)
    (tail : DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0 sf
      Γd.ctx.pbrw ef.env eo.env lexd older jf jo)
    (hnodup : lexd.Nodup) (hfresh : fresh lexd ef.params = true)
    (vs : List RVal) (ws : List Fir.Val) :
    DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known
      (if ef.isRec then Δd.insert ef.id captured else Δd) jUniqs jDuns strictCtor0 sf
      (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])).ctx.pbrw
      (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs)
      (lexd ++ ef.params) (if ef.isRec then (ef.id, lexd) :: older else older)
      (ef.after jf) (eo.after jo) := by
  have restrict : ∀ {pbrw' : Src.NatSet} {ρf' : Fir.Env} {ρo' : Own.Env} {live' : List Fir.Var}
      {lex' : Joins} {Jf' : List Fir.JEntry} {Jo' : List JEntry},
      DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0 sf
        pbrw' ρf' ρo' live' lex' Jf' Jo' →
      (∀ e, e ∈ Jf' → Δd.get? e.id = Δ.get? e.id) →
      DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δd jUniqs jDuns strictCtor0 sf
        pbrw' ρf' ρo' live' lex' Jf' Jo' := by
    intro pbrw' ρf' ρo' live' lex' Jf' Jo' h hagr
    induction h with
    | nil p ρf ρo l => exact .nil p ρf ρo l
    | cons ent hsb' ov fv tl ih =>
      refine .cons { ent with
        here := (hagr _ List.mem_cons_self).trans ent.here
        agree := fun e he => (ent.agree e he).trans (hagr e (List.mem_cons_of_mem _ he)).symm }
        hsb' ov fv (ih (fun e he => hagr e (List.mem_cons_of_mem _ he)))
  have tailD := restrict tail entry.agree
  have hpbrwEq : (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])).ctx.pbrw =
      Γd.ctx.pbrw := rfl
  rw [hpbrwEq]
  have hstackBind : ∀ {Δ' : JCtx} {pbrw' : Src.NatSet} {ρf' : Fir.Env} {ρo' : Own.Env}
      {live' : List Fir.Var} {lex' : Joins} {Jf' : List Fir.JEntry} {Jo' : List JEntry},
      DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ' jUniqs jDuns strictCtor0 sf
        pbrw' ρf' ρo' live' lex' Jf' Jo' →
      live'.Nodup →
      fresh live' ef.params = true →
      DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ' jUniqs jDuns strictCtor0 sf
        pbrw' (Fir.bindAll ρf' ef.params ws) (Own.bindAll ρo' ef.params vs) (live' ++ ef.params)
        lex' Jf' Jo' := by
    intro Δ' pbrw' ρf' ρo' live' lex' Jf' Jo' h hnd' hf
    cases h with
    | nil => exact .nil _ _ _ _
    | cons ent hsb' ov fv tl =>
      refine .cons ent hsb'
        ⟨ov.order.trans (List.sublist_append_left live' ef.params), fresh_nodup_append hnd' hf, fun x hx => by
          rw [get_bindAll_untouched _ _ _ _ (fresh_avoids hf (ov.order.subset hx))]
          exact ov.agree x hx⟩
        (fun x hx => ?_) tl
      rw [Fir.Proof.bindAll_get_notin (fresh_avoids hf (ov.order.subset hx))]
      exact fv x hx
  unfold Fir.JEntry.after JEntry.after
  rw [entry.isRec, entry.params]
  cases hrec : ef.isRec with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hstackBind tailD hnodup hfresh
  | true =>
    simp only [↓reduceIte]
    have tailE := tailD.extend (captured := captured) entry.fresh
    have entRec : DeepOwnedEntry (nc := false) borrows uniqs duns retUniq retDun ctors known
        (Δd.insert ef.id captured) Δd Γd.ctx.pbrw Γd lexd captured jf
        { ef with charged := true, isRec := true } { eo with charged := true, isRec := true } jUniqs jDuns strictCtor0 :=
      { entry with
        charged := rfl
        isRec := rfl
        typed := by simpa [hrec] using entry.typed
        pbrwSub := fun _ hy => hy
        here := Src.NatMap.get?_insert_self ..
        agree := fun e he => by rw [Src.NatMap.get?_insert_ne _ _ (entry.fresh e he)] }
    have htop : DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known
        (Δd.insert ef.id captured) jUniqs jDuns strictCtor0 sf Γd.ctx.pbrw ef.env eo.env lexd
        ((ef.id, lexd) :: older)
        ({ ef with charged := true, isRec := true } :: jf)
        ({ eo with charged := true, isRec := true } :: jo) :=
      .cons entRec hsb (CaptureView.declare eo.env lexd hnodup) (fun _ _ => rfl) tailE
    have hres := hstackBind htop hnodup hfresh
    simpa only [entry.params] using hres

end DeepSitesStack

private theorem sites_bindAll_get_entryUniqueParams {y : Fir.Var} :
    ∀ (ρ : Own.Env) (ps : List Fir.Var) (us : List Bool) (vs : List RVal),
      ps.Nodup → vs.length = ps.length → y ∈ Ctx.entryUniqueParams ps us →
      ∃ v, (Own.bindAll ρ ps vs).get? y = some v ∧ v ∈ selectUniqueVals [] us vs
  | _, [], _, _, _, _, hm => by simp [Ctx.entryUniqueParams] at hm
  | _, _ :: _, [], _, _, _, hm => by simp [Ctx.entryUniqueParams] at hm
  | _, _ :: _, false :: _, [], _, hlen, _ => by simp at hlen
  | _, _ :: _, true :: _, [], _, hlen, _ => by simp at hlen
  | ρ, p :: ps, false :: us, u :: vs, hnd, hlen, hm => by
    simp only [Ctx.entryUniqueParams] at hm
    simp only [Own.bindAll, selectUniqueVals]
    exact sites_bindAll_get_entryUniqueParams (ρ.insert p u) ps us vs (List.nodup_cons.mp hnd).2
      (by simpa using hlen) hm
  | ρ, p :: ps, true :: us, u :: vs, hnd, hlen, hm => by
    obtain ⟨hpNot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [Ctx.entryUniqueParams, List.mem_cons] at hm
    simp only [Own.bindAll, selectUniqueVals]
    rcases hm with rfl | hm'
    · refine ⟨u, ?_, List.mem_cons_self⟩
      rw [get_bindAll_untouched _ _ _ _ hpNot, Src.NatMap.get?_insert_self]
    · obtain ⟨v, hv, hmem⟩ :=
        sites_bindAll_get_entryUniqueParams (ρ.insert p u) ps us vs hnd' (by simpa using hlen) hm'
      exact ⟨v, hv, List.mem_cons_of_mem u hmem⟩

private theorem sites_entryUniqueParams_zipAnd_sub :
    ∀ (ps : List Fir.Var) (us ds : List Bool) (y : Fir.Var),
      y ∈ Ctx.entryUniqueParams ps (zipAnd us ds) → y ∈ Ctx.entryUniqueParams ps us
  | [], _, _, _, h => by simp [Ctx.entryUniqueParams] at h
  | _ :: _, [], _, _, h => by simp [zipAnd, Ctx.entryUniqueParams] at h
  | _ :: _, _ :: _, [], _, h => by simp [zipAnd, Ctx.entryUniqueParams] at h
  | p :: ps, u :: us, d :: ds, y, h => by
    cases u with
    | false =>
      simp only [zipAnd, Bool.false_and, Ctx.entryUniqueParams] at h ⊢
      exact sites_entryUniqueParams_zipAnd_sub ps us ds y h
    | true =>
      cases d with
      | false =>
        simp only [zipAnd, Bool.and_false, Ctx.entryUniqueParams] at h ⊢
        exact List.mem_cons_of_mem p (sites_entryUniqueParams_zipAnd_sub ps us ds y h)
      | true =>
        simp only [zipAnd, Bool.and_true, Ctx.entryUniqueParams, List.mem_cons] at h ⊢
        rcases h with rfl | h'
        · exact Or.inl rfl
        · exact Or.inr (sites_entryUniqueParams_zipAnd_sub ps us ds y h')

private theorem sites_takeOwnedUniqueArgs_nil_nil :
    ∀ (Γ : Ctx) (args : List Fir.Arg),
      Γ.takeOwnedUniqueArgs [] [] args = Γ.takeArgs args
  | _, [] => rfl
  | _, .lit _ :: as => by
    simp only [Ctx.takeOwnedUniqueArgs, Ctx.takeArgs, Ctx.takeArg, bind, Except.bind]
    exact sites_takeOwnedUniqueArgs_nil_nil _ as
  | _, .erased :: as => by
    simp only [Ctx.takeOwnedUniqueArgs, Ctx.takeArgs, Ctx.takeArg, bind, Except.bind]
    exact sites_takeOwnedUniqueArgs_nil_nil _ as
  | Γ, .var x :: as => by
    simp only [Ctx.takeOwnedUniqueArgs, Ctx.takeArgs, Ctx.takeArg]
    cases Γ.take x <;> simp [bind, Except.bind, sites_takeOwnedUniqueArgs_nil_nil]

/-- Jump target builder from a looked-up `DeepOwnedEntry`, exposing the exact target
`Δb`, `Γb`, and `lexb` so callers with additional per-entry invariants (`DeepSitesStack`,
`DeepArrSitesStack`) can attach them directly without duplicating the ownership proof. -/
theorem deep_jump_body_of_entry {functions : Signatures} {H : Own.Heap}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List RVal} {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    {j : Fir.JoinId} {args : List Fir.Arg} {captured : List Fir.Var} {Γ₁ Γ₂ : DeepCtx} {what : String}
    (hΔ : Δ.get? j = some captured)
    (h1 : Γ.takeOwnedUniqDunArgs [] (jUniqs.getD j [])
        (zipAnd (jUniqs.getD j []) (jDuns.getD j [])) args = .ok Γ₁)
    (h2 : Γ₁.takeVars captured = .ok Γ₂) (h3 : Γ₂.ctx.closed what = .ok ())
    {ef : Fir.JEntry} {restf : List Fir.JEntry} (hl : Fir.lookupJ j Jf = some (ef, restf))
    {lexd captured' : List Fir.Var} {older : Joins} {Δd : JCtx} {Γd : DeepCtx}
    {eo : JEntry} {resto : List JEntry}
    (entry : DeepOwnedEntry (nc := false) borrows uniqs duns retUniq retDun ctors K
      Δ Δd Γ.ctx.pbrw Γd lexd captured' restf ef eo jUniqs jDuns strictCtor0)
    (oview : CaptureView eo.env ρo lexd live)
    (fview : ∀ x, x ∈ lexd → ef.env.get? x = ρf.get? x)
    (tailOwned : DeepOwnedStack (nc := false) borrows uniqs duns retUniq retDun ctors K Δ
      jUniqs jDuns strictCtor0 Γd.ctx.pbrw ef.env eo.env lexd older restf resto)
    (escope : EntryScope functions lexd restf ef)
    (tscope : StackScope functions lexd older restf) :
    ∃ (vs : List RVal) (ws : List Fir.Val),
      Own.evalArgs ρo args = some vs ∧ Fir.evalArgs ρf args = some ws ∧
      vs.length = ws.length ∧ eo.params = ef.params ∧ eo.charged = ef.charged ∧
      (ws.length = ef.params.length →
        ∃ (owned' : List RVal),
          DeepOwnedState functions H external (lexd ++ ef.params)
            (Γd.enterWith captured' ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id []))
            (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs) owned'
            (if ef.isRec then (ef.id, lexd) :: older else older)
            (if ef.isRec then Δd.insert ef.id captured' else Δd)
            (ef.after restf) (eo.after resto) borrows uniqs duns retUniq retDun ctors K iso
            .leaf [] jUniqs jDuns strictCtor0 ∧
          checkDeepCode (if ef.isRec then Δd.insert ef.id captured' else Δd)
            (Γd.enterWith captured' ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id []))
            eo.body borrows uniqs duns retUniq retDun ctors K jUniqs jDuns strictCtor0 false = .ok () ∧
          eraseCode eo.body = ef.body ∧
          scopeOk functions (lexd ++ ef.params) (stackArities (ef.after restf)) ef.body = true) := by
  have hid := Fir.lookupJ_id hl
  have hc : captured' = captured := by
    have := entry.here; rw [hid, hΔ] at this; exact (Option.some.inj this).symm
  subst captured'
  obtain ⟨h1c, _⟩ := DeepCtx.takeOwnedUniqDunArgs_ctx h1
  obtain ⟨h2c, _⟩ := DeepCtx.takeVars_ctx h2
  have h1jmp : (if (jUniqs.getD j []).isEmpty then Γ.ctx.takeArgs args
      else Γ.ctx.takeOwnedUniqueArgs [] (jUniqs.getD j []) args) = .ok Γ₁.ctx := by
    cases hju : jUniqs.getD j [] with
    | nil =>
      rw [hju] at h1c
      simpa only [List.isEmpty_nil, ↓reduceIte, ← sites_takeOwnedUniqueArgs_nil_nil] using h1c
    | cons _ _ => simpa only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hju] using h1c
  obtain ⟨vs, ws, owned₁, hvs, hws, hds, inv₁, hs₁, hw₁, hUv, havArgs⟩ :=
    takeOwnedUniqueArgs_jmp_sem st.flat h1jmp
  have hDv := takeOwnedUniqDunArgs_deepUniq st.dunOk hvs h1
  obtain ⟨cvs, owned₂, hcvs, havail, inv₂, hs₂, hw₂⟩ := takeVars_sem inv₁ h2c
  obtain ⟨toks₂, htok₂, hr₂⟩ := inv₂.roots
  have hnil := closed_nil htok₂ h3
  subst hnil
  have ho₂ := EnvRoots.nil_inv hr₂
  subst ho₂
  obtain ⟨skeys, hsk, hsroots⟩ := st.flat.slotRoots
  have hsnil := (hsk.same (hw₂.trans hw₁).rset).closed_nil (closed_rset h3)
  subst hsnil
  have hsv := EnvRoots.nil_inv hsroots
  subst hsv
  have hvsNoIso : ∀ k, iso k → ∀ v, v ∈ vs → v ≠ .loc k := fun k hk =>
    evalArgs_avoid (fun y hy => st.isoNoVar k hk y hy) havArgs hvs
  refine ⟨vs, ws, hvs, hws, hds.length, entry.params, entry.charged, fun hlen => ?_⟩
  let p : Fir.Var → Bool := fun c => !Γd.ctx.isImm c
  have hsubC : ∀ c, c ∈ captured → c ∈ lexd := entry.sub
  have hsav : ∀ c, c ∈ lexd → eo.env.get? c = ρo.get? c := oview.agree
  obtain ⟨cvsF, hcF, hsF⟩ := EnvRoots.filter p hcvs (fun c hc hpc => by
    have hi : Γd.ctx.isImm c = true := by simpa [p] using hpc
    obtain ⟨v, _, hv, _, himm, _, _, _⟩ := entry.imm c hi
    exact ⟨v, by rw [← hsav c (hsubC c hc)]; exact hv, himm⟩)
  have hfilt : ∀ c, c ∈ captured.filter p → c ∈ lexd := fun c hc => hsubC c ((List.mem_filter.mp hc).1)
  have hnlex : lexd.Nodup := oview.captured_nodup
  have hfreshF : fresh (captured.filter p) ef.params = true := fresh_mono escope.1 hfilt
  have hnodupE : (Γd.ctx.entered captured ef.params).Nodup :=
    fresh_nodup_append (entry.nodup.filter p) hfreshF
  have hcF' : EnvRoots eo.env (captured.filter p) cvsF := hcF.congr (fun c hc => hsav c (hfilt c hc))
  have hvlen : vs.length = ef.params.length := hds.length.trans hlen
  have hroots : EnvRoots (Own.bindAll eo.env eo.params vs) (Γd.ctx.entered captured ef.params)
      (cvsF ++ vs) := by
    rw [entry.params]; exact hcF'.bindAll ef.params vs hvlen hfreshF
  have hrefs : SameRefs owned (cvsF ++ vs) := by
    have h0 : SameRefs owned (vs ++ cvsF) :=
      hs₁.trans (SameRefs.append (SameRefs.refl vs) (hs₂.trans (by simpa using hsF)))
    exact h0.trans (SameRefs.comm vs cvsF)
  have hbal : Balance H external ((cvsF ++ vs) ++ []) := by
    simpa using hrefs.balance (by simpa using st.flat.counts)
  have hdenF : EnvDen H (captured.filter p) ef.env eo.env := by
    intro c hc
    have hcC : c ∈ captured := (List.mem_filter.mp hc).1
    obtain ⟨v, w, hv, hw, hd⟩ := inv₁.den c (havail c hcC)
    exact ⟨v, w, by rw [hsav c (hsubC c hcC)]; exact hv, by rw [fview c (hsubC c hcC)]; exact hw, hd⟩
  have hdenB := hdenF.bindAll ef.params hds hvlen
  have hbody : ∀ x, x ∈ lexd → (Own.bindAll eo.env eo.params vs).get? x = eo.env.get? x ∧
      (Fir.bindAll ef.env ef.params ws).get? x = ef.env.get? x := by
    intro x hx
    have hnp : x ∉ ef.params := fresh_avoids escope.1 hx
    refine ⟨?_, Fir.Proof.bindAll_get_notin hnp⟩
    rw [entry.params]; exact get_bindAll_untouched eo.env ef.params vs x hnp
  let us := jUniqs.getD ef.id []
  let ds := jDuns.getD ef.id []
  have hus_eq : us = jUniqs.getD j [] := by simp [us, hid]
  have hds_eq : ds = jDuns.getD j [] := by simp [ds, hid]
  have htokB := Ctx.Tokens.enterWith Γd.ctx captured ef.params us hnodupE
  have hown : ∀ y, (Γd.ctx.enterWith captured ef.params us).own.contains y = true →
      y ∈ Γd.ctx.entered captured ef.params := fun y hy => Ctx.ownHas_ofList hnodupE hy
  have hbrwB : ∀ y, (Γd.ctx.enterWith captured ef.params us).brw.get? y = none := fun _ => rfl
  have hbindParamMem : ∀ y v, y ∈ ef.params → (Own.bindAll eo.env eo.params vs).get? y = some v →
      v ∈ vs := by
    intro y v hy hv
    have hget : ∀ (ρ : Own.Env) (ps : List Fir.Var) (vals : List RVal),
        vals.length = ps.length → y ∈ ps → (Own.bindAll ρ ps vals).get? y = some v → v ∈ vals := by
      intro ρ ps
      induction ps generalizing ρ with
      | nil => intro _ _ hm; cases hm
      | cons q qs ih =>
        intro vals hlen' hm hv'
        cases vals with
        | nil => simp at hlen'
        | cons u us' =>
          by_cases hq : y ∈ qs
          · exact List.mem_cons_of_mem _ (ih (ρ.insert q u) us' (by simpa using hlen') hq hv')
          · rcases List.mem_cons.mp hm with rfl | hq'
            · simp only [Own.bindAll] at hv'
              rw [get_bindAll_untouched _ _ _ _ hq, Src.NatMap.get?_insert_self] at hv'
              cases hv'; exact List.mem_cons_self
            · exact absurd hq' hq
    rw [entry.params] at hv
    exact hget eo.env ef.params vs hvlen hy hv
  have hnodupAll := fresh_nodup_append hnlex escope.1
  have hpsNodup : ef.params.Nodup := (List.nodup_append.mp hnodupAll).2.1
  let Γb := Γd.enterWith captured ef.params us ds
  have hflat : OwnedState functions H external (lexd ++ ef.params) Γb.ctx
      (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs) (cvsF ++ vs)
      [] .leaf [] [] borrows uniqs retUniq ctors K (fun _ => False) .leaf [] jUniqs strictCtor0 := by
    refine ⟨fun y hy => ?_, ⟨_, htokB, hroots⟩, ⟨[], Ctx.SlotKeys.empty rfl, rfl⟩, hbal,
      fun y hy => ?_, hnodupAll, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
      fun y e hy => ?_, fun _ _ hc => by simp [Γb, DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.get?] at hc,
      fun _ _ _ _ hp => by simp [Γb, DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.get?] at hp,
      fun _ _ _ hc => by simp [Γb, DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.get?] at hc,
      fun _ _ _ _ _ _ hp => by simp [Γb, DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.get?] at hp,
      fun y hy => ?_, fun _ _ _ hrs => by simp [Γb, DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.get?] at hrs,
      Own.Plain.IsoClosed.empty _, fun _ h => False.elim h,
      fun _ h => False.elim h, .nil _ _ _ _, .nil _,
      fun y hy => Own.Plain.Ctx.enterWith_dunSubUniq hy,
      fun y hy => by
        simp only [Γb, Ctx.isDun, DeepCtx.enterWith, Ctx.enterWith,
          zipAnd_nil_right, Ctx.entryUniqueParams_nil_right, List.foldl_nil, contains_interSet,
          Bool.and_eq_true] at hy
        obtain ⟨v, _, hv, _, _, himmU, _, _⟩ := entry.imm y hy.1
        exact ⟨v, by rw [(hbody y (entry.immIn y hy.1)).1]; exact hv,
          Own.Plain.DunVal.of_immUniq (himmU hy.2)⟩⟩
    · simp only [Γb, DeepCtx.enterWith, Ctx.avail_eq, Ctx.borrowed_eq, hbrwB, Bool.or_eq_true,
        decide_eq_true_eq] at hy
      rcases hy with ((hi | hp) | hb) | hpb
      · obtain ⟨v, w, hv, hw, _, _, _, hall⟩ := entry.imm y hi
        obtain ⟨h1', h2'⟩ := hbody y (entry.immIn y hi)
        exact ⟨v, w, by rw [h1']; exact hv, by rw [h2']; exact hw, hall H⟩
      · have hm : y ∈ Γd.ctx.entered captured ef.params := htokB.mem hp
        rw [entry.params]; exact hdenB y hm
      · simp at hb
      · have hpbΓ : Γ.ctx.isPbrw y = true := entry.pbrwSub y hpb
        obtain ⟨v, w, hv, hw, hd⟩ := st.flat.den y (by simp [Ctx.avail_eq, hpbΓ])
        have hlex := entry.pbrwIn y hpb
        obtain ⟨h1', h2'⟩ := hbody y hlex
        exact ⟨v, w, by rw [h1', hsav y hlex]; exact hv, by rw [h2', fview y hlex]; exact hw, hd⟩
    · simp only [Γb, DeepCtx.enterWith, Ctx.known_eq, hbrwB, Option.isSome_none, Bool.or_false,
        Bool.or_eq_true] at hy
      rcases hy with (hi | ho) | hpb
      · exact List.mem_append_left _ (entry.immIn y hi)
      · rcases List.mem_append.mp (hown y ho) with hm | hm
        · exact List.mem_append_left _ (hfilt y hm)
        · exact List.mem_append_right _ hm
      · exact List.mem_append_left _ (entry.pbrwIn y hpb)
    · obtain ⟨v, _, hv, _, himm, _, _, _⟩ := entry.imm y hy
      exact ⟨v, by rw [(hbody y (entry.immIn y hy)).1]; exact hv, himm⟩
    · simp [Γb, DeepCtx.enterWith, Ctx.borrowed_eq, hbrwB] at hy
    · have hpbΓ : Γ.ctx.isPbrw y = true := entry.pbrwSub y hy
      obtain ⟨v, hv, hreach⟩ := st.flat.pbrwOk y hpbΓ
      have hlex := entry.pbrwIn y hy
      exact ⟨v, by rw [(hbody y hlex).1, hsav y hlex]; exact hv, hreach⟩
    · simp [Γb, DeepCtx.enterWith, hbrwB] at hy
    · simp only [Γb, DeepCtx.enterWith, Ctx.isUniq, Ctx.enterWith, Ctx.contains_foldl_insert_unit,
        contains_interSet, Bool.and_eq_true] at hy
      rcases hy with ⟨hi, hu⟩ | hparam
      · obtain ⟨v, _, hv, _, _, himmU, _, _⟩ := entry.imm y hi
        exact ⟨(fun hc => by simp only [Γb, DeepCtx.enterWith, Ctx.isImm, Ctx.enterWith] at hc; rw [hi] at hc; cases hc),
          v, by rw [(hbody y (entry.immIn y hi)).1]; exact hv, (himmU hu).toUniqVal⟩
      · have hyP : y ∈ ef.params := Ctx.entryUniqueParams_mem hparam
        have hyNotLex : y ∉ lexd := fun hx => fresh_avoids escope.1 hx hyP
        have hyNotPbrw : (Γd.ctx.enterWith captured ef.params us).isPbrw y = false := by
          cases hpb : Γd.ctx.isPbrw y with
          | false => exact hpb
          | true => exact absurd (entry.pbrwIn y hpb) hyNotLex
        have hyTok : (Γd.ctx.enterWith captured ef.params us).tokens y = 1 := by
          rw [← htokB.count y]
          have hm : y ∈ Γd.ctx.entered captured ef.params := List.mem_append_right _ hyP
          have := Ctx.count_nodup hnodupE (y := y)
          simpa [hm] using this
        obtain ⟨v, hv, hvU⟩ := sites_bindAll_get_entryUniqueParams eo.env ef.params us vs hpsNodup hvlen hparam
        rw [hus_eq] at hvU
        have hvu : UniqVal ctors H external ((cvsF ++ vs) ++ []) v strictCtor0 :=
          (hUv v hvU).sameRefs (fun l => by simpa using hrefs l)
        refine ⟨fun _ => ⟨hyTok, hyNotPbrw⟩, v, ?_, hvu⟩
        rw [entry.params]; exact hv
  refine ⟨cvsF ++ vs, ⟨hflat, st.isoClosed, fun k hk y hy => ?_,
    fun _ _ _ hs => by simp [DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.contains, Src.NatMap.get?] at hs,
    fun y hy => ?_, fun y hy => ?_,
    entry.after_stack tailOwned hnlex escope.1 vs ws, StackScope.after escope tscope⟩,
    entry.typed, entry.erases, by rw [stackArities_after]; exact escope.2⟩
  · simp only [DeepCtx.enterWith, Ctx.avail_eq, Ctx.borrowed_eq, Bool.or_eq_true,
      decide_eq_true_eq] at hy
    rcases hy with ((hi | hp) | hb) | hpb
    · obtain ⟨v, _, hv, _, himm, _, _, _⟩ := entry.imm y hi
      rw [(hbody y (entry.immIn y hi)).1, hv]
      intro hEq; cases hEq; exact himm k rfl
    · have hm : y ∈ Γd.ctx.entered captured ef.params := htokB.mem hp
      rcases List.mem_append.mp hm with hm' | hm'
      · have hcC : y ∈ captured := (List.mem_filter.mp hm').1
        rw [(hbody y (hfilt y hm')).1, hsav y (hfilt y hm')]
        exact st.isoNoVar k hk y (hw₁.avail (havail y hcC))
      · intro hEq
        exact hvsNoIso k hk (.loc k) (hbindParamMem y (.loc k) hm' hEq) rfl
    · have := hbrwB y; simp [us] at this; rw [this] at hb; cases hb
    · have hpbΓ : Γ.ctx.isPbrw y = true := entry.pbrwSub y hpb
      have hlex := entry.pbrwIn y hpb
      rw [(hbody y hlex).1, hsav y hlex]
      exact st.isoNoVar k hk y (by simp [Ctx.avail_eq, hpbΓ])
  · simp only [DeepCtx.isDun, DeepCtx.enterWith, Ctx.isUniq, Ctx.enterWith,
      Ctx.contains_foldl_insert_unit, contains_interSet, Bool.and_eq_true] at hy ⊢
    rcases hy with ⟨hi, hd⟩ | hparam
    · obtain ⟨_, _, _, _, _, _, hdu, _⟩ := entry.imm y hi
      exact Or.inl ⟨hi, (hdu hd).1⟩
    · exact Or.inr (sites_entryUniqueParams_zipAnd_sub ef.params us ds y hparam)
  · simp only [DeepCtx.isDun, DeepCtx.enterWith, Ctx.contains_foldl_insert_unit,
      contains_interSet, Bool.and_eq_true] at hy
    rcases hy with ⟨hi, hd⟩ | hparam
    · obtain ⟨v, _, hv, _, himm, _, hdu, _⟩ := entry.imm y hi
      refine ⟨v, by rw [(hbody y (entry.immIn y hi)).1]; exact hv, ?_⟩
      exact ⟨(hdu hd).2.toUniqVal, fun _ hr => False.elim (ReachFromVal.imm_false himm hr)⟩
    · obtain ⟨v, hv, hvD⟩ :=
        sites_bindAll_get_entryUniqueParams eo.env ef.params (zipAnd us ds) vs hpsNodup hvlen hparam
      rw [hus_eq, hds_eq] at hvD
      have hdv0 := hDv v hvD
      refine ⟨v, by rw [entry.params]; exact hv, ?_⟩
      exact ⟨hdv0.1.sameRefs (fun l => by simpa using hrefs l), hdv0.2⟩

/-- Jump target builder using `DeepSitesStack.lookup`: returns both `DeepOwnedState` and
`DropDeep.DeepSitesOk` + `DeepSitesStack` for the exact looked-up `(Δb, Γb)`. -/
theorem deep_jump_body_sites {slotBase : Nat} {functions : Signatures} {H : Own.Heap}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List RVal} {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool} {sf : DropDeep.FunSites}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    (hst : DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors K Δ jUniqs jDuns strictCtor0 sf
      Γ.ctx.pbrw ρf ρo live lex Jf Jo)
    {j : Fir.JoinId} {args : List Fir.Arg} {captured : List Fir.Var} {Γ₁ Γ₂ : DeepCtx} {what : String}
    (hΔ : Δ.get? j = some captured)
    (h1 : Γ.takeOwnedUniqDunArgs [] (jUniqs.getD j [])
        (zipAnd (jUniqs.getD j []) (jDuns.getD j [])) args = .ok Γ₁)
    (h2 : Γ₁.takeVars captured = .ok Γ₂) (h3 : Γ₂.ctx.closed what = .ok ())
    {ef : Fir.JEntry} {restf : List Fir.JEntry} (hl : Fir.lookupJ j Jf = some (ef, restf)) :
    ∃ (vs : List RVal) (ws : List Fir.Val) (eo : JEntry) (resto : List JEntry),
      Own.evalArgs ρo args = some vs ∧ Fir.evalArgs ρf args = some ws ∧
      vs.length = ws.length ∧ lookupJ j Jo = some (eo, resto) ∧ eo.params = ef.params ∧
      eo.charged = ef.charged ∧
      (ws.length = ef.params.length →
        ∃ (Δb : JCtx) (Γb : DeepCtx) (lexd : List Fir.Var) (lexb : Joins) (owned' : List RVal),
          DeepOwnedState functions H external (lexd ++ ef.params) Γb
            (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs) owned' lexb Δb
            (ef.after restf) (eo.after resto) borrows uniqs duns retUniq retDun ctors K iso
            .leaf [] jUniqs jDuns strictCtor0 ∧
          checkDeepCode Δb Γb eo.body borrows uniqs duns retUniq retDun ctors K jUniqs jDuns
            strictCtor0 false = .ok () ∧
          eraseCode eo.body = ef.body ∧
          scopeOk functions (lexd ++ ef.params) (stackArities (ef.after restf)) ef.body = true ∧
          DropDeep.DeepSitesOk slotBase borrows uniqs duns ctors K jUniqs jDuns sf Γb eo.body ∧
          DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors K Δb jUniqs jDuns strictCtor0 sf
            Γb.ctx.pbrw (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs)
            (lexd ++ ef.params) lexb (ef.after restf) (eo.after resto)) := by
  obtain ⟨lexd, captured', older, Δd, Γd, eo, resto, hlo, entry, hsb, oview, fview, tailSites,
    escope, tscope⟩ := hst.lookup st.scope hl
  obtain ⟨vs, ws, hvs, hws, hlen, hparams, hcharged, hbody⟩ :=
    deep_jump_body_of_entry st hΔ h1 h2 h3 hl entry oview fview tailSites.toOwned escope tscope
  refine ⟨vs, ws, eo, resto, hvs, hws, hlen, hlo, hparams, hcharged, fun hlen' => ?_⟩
  obtain ⟨owned', hst', htyped', herase', hscope'⟩ := hbody hlen'
  exact ⟨_, _, lexd, _, owned', hst', htyped', herase', hscope', hsb,
    DeepSitesStack.after_stack entry hsb tailSites oview.captured_nodup escope.1 vs ws⟩

end IxCC.Cfg.Rc.Native.Spec

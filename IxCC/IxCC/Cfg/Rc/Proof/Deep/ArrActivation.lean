import IxCC.Cfg.Rc.Proof.Deep.ArrTransport
import IxCC.Cfg.Rc.Proof.Deep.Activation

/-! # Deep-Uniqueness Boxed-Array Physical Activation & Contracts (`ArrActivation.lean`)

Defines the activation, join-stack, admission, cursor, frame, return, and simulation contracts
for the boxed-array deep-uniqueness count-free static-free route (`Native.lowerDeepArr` /
`Public.lowerDeepArr`):
1. `DeepSetUniqProgramOk`, `DeepArrSitesStack`, and `deepArr_jump_body` (reusing
   `deep_jump_body_of_entry` with zero proof duplication).
2. `arrMasked_fails_to_deepArr`, `arrMasked_trap_to_deepArr`, and `Raw.trivialArrLayout`
   reduction lemmas.
3. `DeepArrCodeAdmission` & `DeepArrCodeAdmission.of_publicDeepArr` unpacking `Public.lowerDeepArr`,
   plus `deepArr_function_receipt` and `deepArr_source_raw_layout`.
4. `DeepArrConsumedCursor` & `DeepArrFrameState` over standard `Rt.Proof.Cursor` (zero `LowerRaw`
   overhead since `Native.lowerDeepArr` uses `Rt.Lower.functions` and `Raw.trivialArrLayout F`).
5. `DeepArrActivation`, `DeepArrReturned`, `DeepArrResultAt`, `DeepArrPhysicalCode`,
   `DeepArrPhysicalAtClock`, and the terminal steps (`deepArr_physical_return`,
   `deepArr_physical_trap`, `deepArr_physical_declare`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Deep

open IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.ArrayNative IxCC.Cfg.Rc.Proof.Array
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (DeepCtx JCtx checkDeepCode)

/-! ## Section 1: `DeepSetUniqProgramOk` & `DeepArrSitesStack` -/

/-- Every function entry satisfies `DropDeep.DeepSetUniqOk` for `setUniqs`. -/
def DeepSetUniqProgramOk (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (duns : Own.Plain.DunSigs)
    (jUniqsMap : Src.NatMap Own.Plain.JUniq) (jDunsMap : Src.NatMap Own.Plain.JDun)
    (setUniqs : DropDeep.ProgramSetUniqs) : Prop :=
  ∀ {f : Nat} {fd : Fir.Fun} {body : Own.Plain.Code},
    f < F.size → F.fun? f = some fd → bodies.get? f = some body →
    DropDeep.DeepSetUniqOk borrows uniqs duns F.ctors F.known
      (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)
      (setUniqs.getD f .leaf)
      (DeepCtx.entryWith (fd.params.map Prod.fst) (borrows.getD f [])
        (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1) body

theorem deepSetUniqProgramOk_collect (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (duns : Own.Plain.DunSigs)
    (jUniqsMap : Src.NatMap Own.Plain.JUniq) (jDunsMap : Src.NatMap Own.Plain.JDun) :
    DeepSetUniqProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap
      (DropDeep.collectSetProgram F bodies borrows uniqs duns jUniqsMap jDunsMap) :=
  fun hf hfd hbody =>
    DropDeep.collectSetProgram_sound F bodies borrows uniqs duns jUniqsMap jDunsMap hf hfd hbody

/-- Join-stack invariant carrying BOTH `DropDeep.DeepSitesOk` and `DropDeep.DeepSetUniqOk` on every
saved join body under its declaration-site context `Γd.enterWith ...`. -/
inductive DeepArrSitesStack (slotBase : Nat) (borrows : Own.Plain.BorrowSigs)
    (uniqs : Own.Plain.UniqSigs) (duns : Own.Plain.DunSigs) (retUniq retDun : Bool)
    (ctors : List Lam.CtorInfo) (known : Lam.Known) (Δ : JCtx)
    (jUniqs : Own.Plain.JUniq) (jDuns : Own.Plain.JDun) (strictCtor0 : Bool)
    (sf : DropDeep.FunSites) (sm : DropDeep.SetUniqMap) :
    Src.NatSet → Fir.Env → Own.Env → List Fir.Var → Own.Plain.Joins →
    List Fir.JEntry → List Own.Plain.JEntry → Prop
  | nil (pbrw : Src.NatSet) (ρf : Fir.Env) (ρo : Own.Env) (live : List Fir.Var) :
      DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns
        strictCtor0 sf sm pbrw ρf ρo live [] [] []
  | cons {pbrw : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live lexd captured : List Fir.Var}
      {older : Own.Plain.Joins} {Δd : JCtx} {Γd : DeepCtx} {ef : Fir.JEntry} {eo : Own.Plain.JEntry}
      {jf : List Fir.JEntry} {jo : List Own.Plain.JEntry}
      (entry : Own.Plain.DeepOwnedEntry (nc := false) borrows uniqs duns retUniq retDun ctors known
        Δ Δd pbrw Γd lexd captured jf ef eo jUniqs jDuns strictCtor0)
      (sitesBody : DropDeep.DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf
        (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])) eo.body)
      (setBody : DropDeep.DeepSetUniqOk borrows uniqs duns ctors known jUniqs jDuns sm
        (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])) eo.body)
      (oview : Own.Plain.CaptureView eo.env ρo lexd live)
      (fview : ∀ x, x ∈ lexd → ef.env.get? x = ρf.get? x)
      (tail : DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns
        strictCtor0 sf sm Γd.ctx.pbrw ef.env eo.env lexd older jf jo) :
      DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns
        strictCtor0 sf sm pbrw ρf ρo live ((ef.id, lexd) :: older) (ef :: jf) (eo :: jo)

namespace DeepArrSitesStack

theorem toSitesStack {slotBase : Nat} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {Δ : JCtx}
    {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun} {strictCtor0 : Bool}
    {sf : DropDeep.FunSites} {sm : DropDeep.SetUniqMap}
    {pbrw : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live : List Fir.Var}
    {lex : Own.Plain.Joins} {Jf : List Fir.JEntry} {Jo : List Own.Plain.JEntry}
    (h : DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns
      strictCtor0 sf sm pbrw ρf ρo live lex Jf Jo) :
    DeepSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns
      strictCtor0 sf pbrw ρf ρo live lex Jf Jo := by
  induction h with
  | nil p ρf ρo l => exact .nil p ρf ρo l
  | cons entry hsb _ ov fv _ ih => exact .cons entry hsb ov fv ih

theorem toOwned {slotBase : Nat} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {Δ : JCtx}
    {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun} {strictCtor0 : Bool}
    {sf : DropDeep.FunSites} {sm : DropDeep.SetUniqMap}
    {pbrw : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live : List Fir.Var}
    {lex : Own.Plain.Joins} {Jf : List Fir.JEntry} {Jo : List Own.Plain.JEntry}
    (h : DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns
      strictCtor0 sf sm pbrw ρf ρo live lex Jf Jo) :
    Own.Plain.DeepOwnedStack (nc := false) borrows uniqs duns retUniq retDun ctors known Δ
      jUniqs jDuns strictCtor0 pbrw ρf ρo live lex Jf Jo :=
  h.toSitesStack.toOwned

theorem bind {slotBase : Nat} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {Δ : JCtx}
    {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun} {strictCtor0 : Bool}
    {sf : DropDeep.FunSites} {sm : DropDeep.SetUniqMap}
    {pbrw : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live : List Fir.Var}
    {lex : Own.Plain.Joins} {Jf : List Fir.JEntry} {Jo : List Own.Plain.JEntry}
    (h : DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns
      strictCtor0 sf sm pbrw ρf ρo live lex Jf Jo)
    (x : Fir.Var) (v : Own.RVal) (w : Fir.Val) (hx : x ∉ live) :
    DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns
      strictCtor0 sf sm pbrw (ρf.insert x w) (ρo.insert x v) (live ++ [x]) lex Jf Jo := by
  cases h with
  | nil => exact .nil _ _ _ _
  | cons entry hsb hsu oview fview tail =>
    refine .cons entry hsb hsu (oview.bind x v hx) (fun y hy => ?_) tail
    have hne : y ≠ x := fun he => hx (he ▸ oview.order.subset hy)
    rw [Src.NatMap.get?_insert_ne _ _ hne]
    exact fview y hy

theorem mono_pbrw {slotBase : Nat} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {Δ : JCtx}
    {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun} {strictCtor0 : Bool}
    {sf : DropDeep.FunSites} {sm : DropDeep.SetUniqMap}
    {pbrw pbrw' : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live : List Fir.Var}
    {lex : Own.Plain.Joins} {Jf : List Fir.JEntry} {Jo : List Own.Plain.JEntry}
    (h : DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns
      strictCtor0 sf sm pbrw ρf ρo live lex Jf Jo)
    (hsub : ∀ y, pbrw.contains y = true → pbrw'.contains y = true) :
    DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns
      strictCtor0 sf sm pbrw' ρf ρo live lex Jf Jo := by
  cases h with
  | nil => exact .nil _ _ _ _
  | cons entry hsb hsu oview fview tail =>
    exact .cons { entry with pbrwSub := fun y hy => hsub y (entry.pbrwSub y hy) }
      hsb hsu oview fview tail

theorem extend {slotBase : Nat} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {Δ : JCtx}
    {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun} {strictCtor0 : Bool}
    {sf : DropDeep.FunSites} {sm : DropDeep.SetUniqMap}
    {pbrw : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live : List Fir.Var}
    {lex : Own.Plain.Joins} {Jf : List Fir.JEntry} {Jo : List Own.Plain.JEntry}
    (h : DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns
      strictCtor0 sf sm pbrw ρf ρo live lex Jf Jo)
    {j : Fir.JoinId} {captured : List Fir.Var} (hfresh : ∀ e, e ∈ Jf → e.id ≠ j) :
    DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known
      (Δ.insert j captured) jUniqs jDuns strictCtor0 sf sm pbrw ρf ρo live lex Jf Jo := by
  induction h with
  | nil p ρf ρo l => exact .nil p ρf ρo l
  | cons entry hsb hsu oview fview tail ih =>
    have hne : _ ≠ j := hfresh _ List.mem_cons_self
    refine .cons { entry with
      here := by rw [Src.NatMap.get?_insert_ne _ _ hne]; exact entry.here
      agree := fun e he => by
        rw [Src.NatMap.get?_insert_ne _ _ (hfresh e (List.mem_cons_of_mem _ he))]
        exact entry.agree e he } hsb hsu oview fview
      (ih (fun e he => hfresh e (List.mem_cons_of_mem _ he)))

theorem declare {slotBase : Nat} {functions : Own.Plain.Signatures} {H : Own.Heap}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List Own.RVal} {lex : Own.Plain.Joins} {Δ : JCtx}
    {Jf : List Fir.JEntry} {Jo : List Own.Plain.JEntry}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun} {strictCtor0 : Bool}
    {sf : DropDeep.FunSites} {sm : DropDeep.SetUniqMap}
    (st : Own.Plain.DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    (hst : DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors K Δ jUniqs jDuns
      strictCtor0 sf sm Γ.ctx.pbrw ρf ρo live lex Jf Jo)
    {j : Fir.JoinId} {ps captured : List Fir.Var} {rec : Bool} {body : Own.Plain.Code}
    (hnd : Own.Plain.nodupVars captured = true) (hneed : Γ.ctx.needCaptured j captured = .ok ())
    (htyped : checkDeepCode (if rec then Δ.insert j captured else Δ)
      (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) body
      borrows uniqs duns retUniq retDun ctors K jUniqs jDuns strictCtor0 false = .ok ())
    (hnone : (Own.Plain.stackArities Jf).lookup j = none)
    (hsitesBody : DropDeep.DeepSitesOk slotBase borrows uniqs duns ctors K jUniqs jDuns sf
      (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) body)
    (hsetBody : DropDeep.DeepSetUniqOk borrows uniqs duns ctors K jUniqs jDuns sm
      (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) body) :
    DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors K (Δ.insert j captured)
      jUniqs jDuns strictCtor0 sf sm Γ.ctx.pbrw ρf ρo live ((j, live) :: lex)
      ({ id := j, charged := false, env := ρf, params := ps, body := Own.Plain.eraseCode body, isRec := rec } :: Jf)
      ({ id := j, charged := false, env := ρo, params := ps, body, isRec := rec } :: Jo) := by
  have hfresh := Own.Plain.lookup_none_fresh hnone
  have hcap := Own.Plain.Ctx.needCaptured_avail hneed
  have entry : Own.Plain.DeepOwnedEntry (nc := false) borrows uniqs duns retUniq retDun ctors K
      (Δ.insert j captured) Δ Γ.ctx.pbrw Γ live captured Jf
      { id := j, charged := false, env := ρf, params := ps, body := Own.Plain.eraseCode body, isRec := rec }
      { id := j, charged := false, env := ρo, params := ps, body, isRec := rec }
      jUniqs jDuns strictCtor0 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, htyped, fun x hx => ?_, fun x hx => st.flat.known x ?_,
      fun x hx => st.flat.known x ?_, fun _ h => h,
      fun c hc => st.flat.known c (Own.Plain.Ctx.avail_known (hcap c hc)), Own.Plain.nodupVars_nodup hnd,
      Src.NatMap.get?_insert_self .., fun e he => (Src.NatMap.get?_insert_ne _ _ (hfresh e he)).symm,
      hfresh⟩
    · obtain ⟨v, hv, himm⟩ := st.flat.immOk x hx
      obtain ⟨v', w, hv', hw, hd⟩ := st.flat.den x (by simp [Own.Plain.Ctx.avail_eq, hx])
      have : v' = v := Option.some.inj (hv'.symm.trans hv); subst this
      have himmU : Γ.ctx.isUniq x = true → Own.Plain.ImmUniq ctors v' strictCtor0 := fun hux => by
        obtain ⟨_, u', hu', hvu⟩ := st.flat.uniqOk x hux
        have : u' = v' := Option.some.inj (hu'.symm.trans hv); subst this
        refine ⟨himm, ?_⟩
        cases u' with
        | loc l => exact absurd rfl (himm l)
        | ctor0 c => exact hvu
        | lit _ | erased => trivial
      exact ⟨v', w, hv, hw, himm, himmU, fun hdx => ⟨st.dunSubUniq x hdx, himmU (st.dunSubUniq x hdx)⟩,
        fun _ => Own.Plain.den_imm himm hd⟩
    · simp [Own.Plain.Ctx.known_eq, hx]
    · simp [Own.Plain.Ctx.known_eq, hx]
  exact .cons entry hsitesBody hsetBody (Own.Plain.CaptureView.declare ρo live st.flat.distinct)
    (fun _ _ => rfl) (hst.extend hfresh)

theorem lookup {slotBase : Nat} {functions : Own.Plain.Signatures}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known} {Δ : JCtx}
    {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun} {strictCtor0 : Bool}
    {sf : DropDeep.FunSites} {sm : DropDeep.SetUniqMap}
    {pbrw : Src.NatSet} {ρf : Fir.Env} {ρo : Own.Env} {live : List Fir.Var}
    {lex : Own.Plain.Joins} {Jf : List Fir.JEntry} {Jo : List Own.Plain.JEntry}
    {j : Fir.JoinId} {ef : Fir.JEntry} {restf : List Fir.JEntry}
    (hst : DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns
      strictCtor0 sf sm pbrw ρf ρo live lex Jf Jo)
    (hsc : Own.Plain.StackScope functions live lex Jf)
    (hl : Fir.lookupJ j Jf = some (ef, restf)) :
    ∃ lexd captured older Δd Γd eo resto,
      Own.Plain.lookupJ j Jo = some (eo, resto) ∧
      Own.Plain.DeepOwnedEntry (nc := false) borrows uniqs duns retUniq retDun ctors known
        Δ Δd pbrw Γd lexd captured restf ef eo jUniqs jDuns strictCtor0 ∧
      DropDeep.DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf
        (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])) eo.body ∧
      DropDeep.DeepSetUniqOk borrows uniqs duns ctors known jUniqs jDuns sm
        (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])) eo.body ∧
      Own.Plain.CaptureView eo.env ρo lexd live ∧
      (∀ x, x ∈ lexd → ef.env.get? x = ρf.get? x) ∧
      DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns
        strictCtor0 sf sm Γd.ctx.pbrw ef.env eo.env lexd older restf resto ∧
      Own.Plain.EntryScope functions lexd restf ef ∧
      Own.Plain.StackScope functions lexd older restf := by
  revert hsc hl
  induction hst with
  | nil _ _ _ _ => intro _ hl; simp [Fir.lookupJ] at hl
  | @cons pbrw ρf ρo live lexd captured older Δd Γd ef₀ eo₀ jf jo entry hsb hsu oview fview tail ih =>
    intro hsc hl
    obtain ⟨_, _, escope, tscope⟩ := Own.Plain.StackScope.cons_inv hsc
    unfold Fir.lookupJ at hl
    by_cases hEq : ef₀.id = j
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨_, _, _, _, _, _, _, ?_, entry, hsb, hsu, oview, fview, tail, escope, tscope⟩
      simp [Own.Plain.lookupJ, entry.id, hEq]
    · simp only [hEq, ↓reduceIte] at hl
      obtain ⟨lexd', captured', older', Δd', Γd', eo', resto', hlo, ent, hsb', hsu', ov, fv, tl, es, ts⟩ :=
        ih tscope hl
      refine ⟨lexd', captured', older', Δd', Γd', eo', resto', ?_,
        { ent with pbrwSub := fun y hy => entry.pbrwSub y (ent.pbrwSub y hy) }, hsb', hsu',
        ov.trans oview, fun x hx => (fv x hx).trans (fview x (ov.order.subset hx)),
        tl, es, ts⟩
      simp [Own.Plain.lookupJ, entry.id, hEq, hlo]

theorem after_stack {slotBase : Nat} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs} {retUniq retDun : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {Δ Δd : JCtx} {pbrw : Src.NatSet}
    {Γd : DeepCtx} {lexd captured : List Fir.Var} {older : Own.Plain.Joins}
    {jf : List Fir.JEntry} {jo : List Own.Plain.JEntry} {ef : Fir.JEntry} {eo : Own.Plain.JEntry}
    {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun} {strictCtor0 : Bool}
    {sf : DropDeep.FunSites} {sm : DropDeep.SetUniqMap}
    (entry : Own.Plain.DeepOwnedEntry (nc := false) borrows uniqs duns retUniq retDun ctors known
      Δ Δd pbrw Γd lexd captured jf ef eo jUniqs jDuns strictCtor0)
    (hsb : DropDeep.DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf
      (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])) eo.body)
    (hsu : DropDeep.DeepSetUniqOk borrows uniqs duns ctors known jUniqs jDuns sm
      (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])) eo.body)
    (tail : DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns
      strictCtor0 sf sm Γd.ctx.pbrw ef.env eo.env lexd older jf jo)
    (hnodup : lexd.Nodup) (hfresh : Own.Plain.fresh lexd ef.params = true)
    (vs : List Own.RVal) (ws : List Fir.Val) :
    DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known
      (if ef.isRec then Δd.insert ef.id captured else Δd) jUniqs jDuns strictCtor0 sf sm
      (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])).ctx.pbrw
      (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs)
      (lexd ++ ef.params) (if ef.isRec then (ef.id, lexd) :: older else older)
      (ef.after jf) (eo.after jo) := by
  have restrict : ∀ {pbrw' : Src.NatSet} {ρf' : Fir.Env} {ρo' : Own.Env} {live' : List Fir.Var}
      {lex' : Own.Plain.Joins} {Jf' : List Fir.JEntry} {Jo' : List Own.Plain.JEntry},
      DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns
        strictCtor0 sf sm pbrw' ρf' ρo' live' lex' Jf' Jo' →
      (∀ e, e ∈ Jf' → Δd.get? e.id = Δ.get? e.id) →
      DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δd jUniqs jDuns
        strictCtor0 sf sm pbrw' ρf' ρo' live' lex' Jf' Jo' := by
    intro pbrw' ρf' ρo' live' lex' Jf' Jo' h hagr
    induction h with
    | nil p ρf ρo l => exact .nil p ρf ρo l
    | cons ent hsb' hsu' ov fv tl ih =>
      refine .cons { ent with
        here := (hagr _ List.mem_cons_self).trans ent.here
        agree := fun e he => (ent.agree e he).trans (hagr e (List.mem_cons_of_mem _ he)).symm }
        hsb' hsu' ov fv (ih (fun e he => hagr e (List.mem_cons_of_mem _ he)))
  have tailD := restrict tail entry.agree
  have hpbrwEq : (Γd.enterWith captured ef.params (jUniqs.getD ef.id []) (jDuns.getD ef.id [])).ctx.pbrw =
      Γd.ctx.pbrw := rfl
  rw [hpbrwEq]
  have hstackBind : ∀ {Δ' : JCtx} {pbrw' : Src.NatSet} {ρf' : Fir.Env} {ρo' : Own.Env}
      {live' : List Fir.Var} {lex' : Own.Plain.Joins} {Jf' : List Fir.JEntry} {Jo' : List Own.Plain.JEntry},
      DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ' jUniqs jDuns
        strictCtor0 sf sm pbrw' ρf' ρo' live' lex' Jf' Jo' →
      live'.Nodup → Own.Plain.fresh live' ef.params = true →
      DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known Δ' jUniqs jDuns
        strictCtor0 sf sm pbrw' (Fir.bindAll ρf' ef.params ws) (Own.bindAll ρo' ef.params vs)
        (live' ++ ef.params) lex' Jf' Jo' := by
    intro Δ' pbrw' ρf' ρo' live' lex' Jf' Jo' h hnd' hf
    cases h with
    | nil => exact .nil _ _ _ _
    | cons ent hsb' hsu' ov fv tl =>
      refine .cons ent hsb' hsu'
        ⟨ov.order.trans (List.sublist_append_left live' ef.params),
          Own.Plain.fresh_nodup_append hnd' hf, fun x hx => by
            rw [Own.Plain.get_bindAll_untouched _ _ _ _ (Own.Plain.fresh_avoids hf (ov.order.subset hx))]
            exact ov.agree x hx⟩
        (fun x hx => ?_) tl
      rw [Fir.Proof.bindAll_get_notin (Own.Plain.fresh_avoids hf (ov.order.subset hx))]
      exact fv x hx
  unfold Fir.JEntry.after Own.Plain.JEntry.after
  rw [entry.isRec, entry.params]
  cases hrec : ef.isRec with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hstackBind tailD hnodup hfresh
  | true =>
    simp only [↓reduceIte]
    have tailE := tailD.extend (captured := captured) entry.fresh
    have entRec : Own.Plain.DeepOwnedEntry (nc := false) borrows uniqs duns retUniq retDun ctors known
        (Δd.insert ef.id captured) Δd Γd.ctx.pbrw Γd lexd captured jf
        { ef with charged := true, isRec := true } { eo with charged := true, isRec := true }
        jUniqs jDuns strictCtor0 :=
      { entry with
        charged := rfl, isRec := rfl
        typed := by simpa [hrec] using entry.typed
        pbrwSub := fun _ hy => hy
        here := Src.NatMap.get?_insert_self ..
        agree := fun e he => by rw [Src.NatMap.get?_insert_ne _ _ (entry.fresh e he)] }
    have htop : DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors known
        (Δd.insert ef.id captured) jUniqs jDuns strictCtor0 sf sm Γd.ctx.pbrw ef.env eo.env lexd
        ((ef.id, lexd) :: older)
        ({ ef with charged := true, isRec := true } :: jf)
        ({ eo with charged := true, isRec := true } :: jo) :=
      .cons entRec hsb hsu (Own.Plain.CaptureView.declare eo.env lexd hnodup) (fun _ _ => rfl) tailE
    have hres := hstackBind htop hnodup hfresh
    simpa only [entry.params] using hres

end DeepArrSitesStack

/-- Jump transition carrying BOTH `DeepSitesOk` AND `DeepSetUniqOk` alongside `DeepOwnedState`. -/
theorem deepArr_jump_body {slotBase : Nat} {functions : Own.Plain.Signatures} {H : Own.Heap}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List Own.RVal} {lex : Own.Plain.Joins} {Δ : JCtx}
    {Jf : List Fir.JEntry} {Jo : List Own.Plain.JEntry}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun} {strictCtor0 : Bool}
    {sf : DropDeep.FunSites} {sm : DropDeep.SetUniqMap}
    (st : Own.Plain.DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    (hst : DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors K Δ jUniqs jDuns
      strictCtor0 sf sm Γ.ctx.pbrw ρf ρo live lex Jf Jo)
    {j : Fir.JoinId} {args : List Fir.Arg} {captured : List Fir.Var} {Γ₁ Γ₂ : DeepCtx} {what : String}
    (hΔ : Δ.get? j = some captured)
    (h1 : Γ.takeOwnedUniqDunArgs [] (jUniqs.getD j [])
        (Own.Plain.zipAnd (jUniqs.getD j []) (jDuns.getD j [])) args = .ok Γ₁)
    (h2 : Γ₁.takeVars captured = .ok Γ₂) (h3 : Γ₂.ctx.closed what = .ok ())
    {ef : Fir.JEntry} {restf : List Fir.JEntry} (hl : Fir.lookupJ j Jf = some (ef, restf)) :
    ∃ (vs : List Own.RVal) (ws : List Fir.Val) (eo : Own.Plain.JEntry) (resto : List Own.Plain.JEntry),
      Own.evalArgs ρo args = some vs ∧ Fir.evalArgs ρf args = some ws ∧
      vs.length = ws.length ∧ Own.Plain.lookupJ j Jo = some (eo, resto) ∧ eo.params = ef.params ∧
      eo.charged = ef.charged ∧
      (ws.length = ef.params.length →
        ∃ (Δb : JCtx) (Γb : DeepCtx) (lexd : List Fir.Var) (lexb : Own.Plain.Joins) (owned' : List Own.RVal),
          Own.Plain.DeepOwnedState functions H external (lexd ++ ef.params) Γb
            (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs) owned' lexb Δb
            (ef.after restf) (eo.after resto) borrows uniqs duns retUniq retDun ctors K iso
            .leaf [] jUniqs jDuns strictCtor0 ∧
          checkDeepCode Δb Γb eo.body borrows uniqs duns retUniq retDun ctors K jUniqs jDuns
            strictCtor0 false = .ok () ∧
          Own.Plain.eraseCode eo.body = ef.body ∧
          Own.Plain.scopeOk functions (lexd ++ ef.params) (Own.Plain.stackArities (ef.after restf)) ef.body = true ∧
          DropDeep.DeepSitesOk slotBase borrows uniqs duns ctors K jUniqs jDuns sf Γb eo.body ∧
          DropDeep.DeepSetUniqOk borrows uniqs duns ctors K jUniqs jDuns sm Γb eo.body ∧
          DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun ctors K Δb jUniqs jDuns
            strictCtor0 sf sm Γb.ctx.pbrw
            (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs)
            (lexd ++ ef.params) lexb (ef.after restf) (eo.after resto)) := by
  obtain ⟨lexd, captured', older, Δd, Γd, eo, resto, hlo, entry, hsb, hsu, oview, fview, tailA,
    escope, tscope⟩ := hst.lookup st.scope hl
  obtain ⟨vs, ws, hvs, hws, hlen, hparams, hcharged, hbody⟩ :=
    deep_jump_body_of_entry st hΔ h1 h2 h3 hl entry oview fview tailA.toOwned escope tscope
  refine ⟨vs, ws, eo, resto, hvs, hws, hlen, hlo, hparams, hcharged, fun hlen' => ?_⟩
  obtain ⟨owned', hst', htyped', herase', hscope'⟩ := hbody hlen'
  exact ⟨_, _, lexd, _, owned', hst', htyped', herase', hscope', hsb, hsu,
    DeepArrSitesStack.after_stack entry hsb hsu tailA oview.captured_nodup escope.1 vs ws⟩

/-! ## Section 2: Transport Helpers & `Raw.trivialArrLayout` Simplifiers -/

theorem arrMasked_fails_to_deepArr {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main : Nat} {ll : ListLayout} {s : Lir.State}
    (h : Sem.Fails (Lir.semStep (arrMaskedStage P source main ll)) s) :
    Sem.Fails (Lir.semStep (deepArrStage P sites source main ll)) s := by
  obtain ⟨c, s', failure, hstar, hfail⟩ := h
  have hns : Lir.step (arrMaskedStage P source main ll) s' ≠ .stuck := by
    intro hst
    have : Lir.semStep (arrMaskedStage P source main ll) s' = .stuck := by
      simp [Lir.semStep, hst, Lir.Step.toSem]
    rw [this] at hfail; cases hfail
  obtain ⟨htop, heq⟩ := arrMasked_step_eq (sites := sites) hns (fun s'' b h'' => by
    have : Lir.semStep (arrMaskedStage P source main ll) s' = .next s'' b := Lir.semStep_next.mpr h''
    rw [this] at hfail; cases hfail)
  obtain ⟨_, hstar'⟩ := arrMasked_star_to_deepArr (sites := sites) hstar htop
  exact ⟨c, s', failure, hstar', by simpa [Lir.semStep, heq] using hfail⟩

theorem arrMasked_trap_to_deepArr {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main : Nat} {ll : ListLayout} {s : Lir.State}
    (h : Lir.step (arrMaskedStage P source main ll) s = .trap) :
    Lir.step (deepArrStage P sites source main ll) s = .trap := by
  have hne : Lir.step (arrMaskedStage P source main ll) s ≠ .stuck := by rw [h]; intro hc; cases hc
  have heq := (arrMasked_step_eq (sites := sites) hne (fun s' b h' => by rw [h] at h'; cases h')).2
  exact heq.trans h

private theorem trivial_foldl_vars_leaf :
    ∀ (infos : List Fir.ShapeInfer.FunInfo) (m : Src.NatMap Fir.Shape.FunShapes),
      (∀ k fs, m.get? k = some fs → fs.vars = .leaf) →
      ∀ k fs, (infos.foldl (init := m) fun m fi =>
        m.insert fi.f
          { params := List.replicate fi.fd.params.length .any
            joins := fi.jps.toList.foldl (init := (.leaf : Src.NatMap (List Shape.Shape))) fun m e =>
              m.insert e.1 (List.replicate e.2.length .any) }).get? k = some fs →
      fs.vars = .leaf
  | [], _, hm, k, fs, h => hm k fs h
  | fi :: rest, m, hm, k, fs, h =>
    trivial_foldl_vars_leaf rest _ (fun j fs' hj => by
      by_cases hEq : j = fi.f
      · subst hEq; rw [Src.NatMap.get?_insert_self] at hj; cases hj; rfl
      · rw [Src.NatMap.get?_insert_ne _ _ hEq] at hj; exact hm j fs' hj) k fs h

private theorem trivial_var_eq_any (F : Fir.Program) (f x : Nat) :
    ((Fir.ShapeInfer.trivial F).fn f).var x = .any := by
  unfold Fir.Shape.ShapeCert.fn Fir.Shape.FunShapes.var
  cases h : (Fir.ShapeInfer.trivial F).funs.get? f with
  | none => simp [Src.NatMap.getD, h, Src.NatMap.get?]
  | some fs =>
    have hleaf : fs.vars = .leaf :=
      trivial_foldl_vars_leaf (Fir.ShapeInfer.funInfos F) .leaf (fun _ _ hc => by cases hc) f fs h
    simp [Src.NatMap.getD, h, hleaf, Src.NatMap.get?]

theorem trivialArrLayout_varWidth (F : Fir.Program) (f x : Nat) :
    (Raw.trivialArrLayout F).varWidth f x = none := rfl

theorem trivialArrLayout_arrKind (F : Fir.Program) (f x : Nat) :
    (Raw.trivialArrLayout F).arrKind f x = .boxed := by
  simp [Raw.trivialArrLayout, Raw.ArrLayout.arrKind, trivial_var_eq_any, Raw.ArrLayout.shapeArrKind]

theorem trivialArrLayout_argArrKind (F : Fir.Program) (f : Nat) (a : Fir.Arg) :
    (Raw.trivialArrLayout F).argArrKind f a = .boxed := by
  cases a with
  | var x => exact trivialArrLayout_arrKind F f x
  | lit l => cases l <;> rfl
  | erased => rfl

theorem trivialArrLayout_arrOpKind (F : Fir.Program) (f x : Nat) (op : Src.ArrOp) (args : List Fir.Arg) :
    ArrayNative.arrOpKind (Raw.trivialArrLayout F) f x op args = .boxed := by
  cases op with
  | empty | size => rfl
  | get | toList =>
    cases args with
    | nil => exact trivialArrLayout_arrKind F f x
    | cons a _ => exact trivialArrLayout_argArrKind F f a
  | replicate | set | push | pop | append | extract | copySlice | ofList | toLimbs =>
    exact trivialArrLayout_arrKind F f x
  | ofLimbs =>
    cases args with
    | nil => exact trivialArrLayout_arrKind F f x
    | cons _ _ => exact trivialArrLayout_arrKind F f x

theorem trivialArrLayout_staticDrop (F : Fir.Program) (uniqSets : ArrayUniq.ProgramUniqSets) (f x : Nat) :
    ArrayNative.staticDrop (Raw.trivialArrLayout F) uniqSets f x = false := by
  simp [ArrayNative.staticDrop, trivialArrLayout_arrKind, ElemKind.isBoxed]

theorem trivialArrLayout_staticPush (F : Fir.Program) (uniqSets : ArrayUniq.ProgramUniqSets)
    (f x : Nat) (args : List Fir.Arg) :
    ArrayNative.staticPush (Raw.trivialArrLayout F) uniqSets f x args = false := by
  cases args with
  | nil => rfl
  | cons a _ =>
    cases a with
    | var _ => simp [ArrayNative.staticPush, trivialArrLayout_arrKind, ElemKind.isBoxed]
    | lit _ | erased => rfl

theorem trivialArrLayout_isArrVar (F : Fir.Program) (f x : Nat) :
    ArrayUniq.isArrVar (Raw.trivialArrLayout F) f x = false := by
  simp [ArrayUniq.isArrVar, Raw.trivialArrLayout, trivial_var_eq_any, ArrayUniq.isArrShape]

theorem arrTablesOf_rawRet (P : Program) (pairs : List (Nat × Cfg.Fun)) (f : Nat) :
    (arrTablesOf P pairs).rawRet f = false := rfl

theorem arrTablesOf_rawVar (P : Program) (pairs : List (Nat × Cfg.Fun)) (f x : Nat) :
    (arrTablesOf P pairs).rawVar f x = false := rfl

theorem argFits_false_false (a : Fir.Arg) :
    Raw.argFits (fun _ => false) false a = true := by
  cases a <;> rfl

/-! ## Section 3: `DeepArrCodeAdmission` & Raw Source Layout -/

/-- Static admission contract for the boxed-array deep-uniqueness route (`Native.lowerDeepArr`). -/
structure DeepArrCodeAdmission (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (config : Rt.Config) (pairs : List (Nat × Cfg.Fun))
    (functions : List Lir.Func) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) (duns : Own.Plain.DunSigs := .leaf)
    (jUniqsMap : Src.NatMap Own.Plain.JUniq := .leaf)
    (jDunsMap : Src.NatMap Own.Plain.JDun := .leaf)
    (sites : DropDeep.ProgramSites := .leaf)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf)
    (ll : ListLayout := {}) : Prop where
  gate : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true
  noArrCtor : (!P.base.ctors.any (·.key == .arr)) = true
  noArrNatZero : P.base.known.natZero ≠ some .arr
  noArrNatSucc : P.base.known.natSucc ≠ some .arr
  llOk : ll.ok = true
  listMatch : ((!F.hasToList && (Fir.listCtors P.base.ctors P.base.known).isNone) ||
    ArrayNative.listLayoutMatches P.base.ctors P.base.known ll) = true
  switches : Rt.checkSwitches P.base = .ok ()
  ctorsOk : (layoutOf P).ctors.all (fun c => (CellLayout.ofFields c.arity c.tag).ok) = true
  consuming : ArrayNative.consumeAll P (Raw.trivialArrLayout F) uniqSets false = .ok pairs
  lowering : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
    (List.range P.base.size) = .ok functions
  sitesOk : DeepSitesProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap sites
  setUniqsOk : DeepSetUniqProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap uniqSets.sets
  decsLeaf : uniqSets.decs = .leaf

theorem lowerDeepArr_parts {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : Public.lowerDeepArr config F bodies P borrows uniqs ll = .ok lowered) :
    let (duns, jUniqsMap, jDunsMap) := Own.Plain.inferDeepAuto F bodies borrows uniqs
    let sites := DropDeep.collectProgram F bodies borrows uniqs duns jUniqsMap jDunsMap
    let uniqSets : ArrayUniq.ProgramUniqSets :=
      { sets := DropDeep.collectSetProgram F bodies borrows uniqs duns jUniqsMap jDunsMap
        decs := .leaf }
    ∃ main pairs functions,
      DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns jUniqsMap jDunsMap
        sites uniqSets ll ∧
      P.base.exports.head? = some main ∧
      lowered.runtime.program =
        { (inlinedDeepArrProgram (layoutOf P) sites functions main ll).splitCriticalEdges with
          funcs := (inlinedDeepArrProgram (layoutOf P) sites functions main ll).splitCriticalEdges.funcs.push
            (Public.dropWrapper (layoutOf P).decProc) } ∧
      lowered.drop = (inlinedDeepArrProgram (layoutOf P) sites functions main ll).splitCriticalEdges.funcs.size ∧
      lowered.runtime.init = (layoutOf P).init ∧
      lowered.runtime.roots = rootsOf config P := by
  unfold Public.lowerDeepArr at accepted
  cases hnat : Native.lowerDeepArr config F bodies P borrows uniqs ll with
  | error e => simp [hnat, bind, Except.bind] at accepted
  | ok original =>
    simp only [hnat, bind, Except.bind] at accepted
    have hlayEq : (⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩ : Layout) = layoutOf P := rfl
    rw [hlayEq] at accepted
    cases hchk : Lir.Program.check { original.program with
        funcs := original.program.funcs.push (Public.dropWrapper (layoutOf P).decProc) } with
    | error e => simp [hchk] at accepted
    | ok _ =>
      simp only [hchk, pure, Except.pure, Except.ok.injEq] at accepted
      subst lowered
      unfold Native.lowerDeepArr at hnat
      cases hgate : checkScopedProgramDeepArr F bodies P borrows uniqs with
      | false => simp [hgate, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hnat
      | true =>
        simp only [hgate, ↓reduceIte, bind, Except.bind] at hnat
        cases hna : !P.base.ctors.any (·.key == .arr) with
        | false => simp [hna, throw, throwThe, MonadExceptOf.throw] at hnat
        | true =>
          simp only [hna, ↓reduceIte] at hnat
          cases hnatK : (P.base.known.natZero != some .arr && P.base.known.natSucc != some .arr) with
          | false => simp [hnatK, throw, throwThe, MonadExceptOf.throw] at hnat
          | true =>
            simp only [hnatK, ↓reduceIte] at hnat
            cases hll : ll.ok with
            | false => simp [hll, throw, throwThe, MonadExceptOf.throw] at hnat
            | true =>
              simp only [hll, ↓reduceIte] at hnat
              cases hlm : ((!F.hasToList && (Fir.listCtors P.base.ctors P.base.known).isNone) ||
                  ArrayNative.listLayoutMatches P.base.ctors P.base.known ll) with
              | false => simp [hlm, throw, throwThe, MonadExceptOf.throw] at hnat
              | true =>
                simp only [hlm, ↓reduceIte] at hnat
                cases hsw : Rt.checkSwitches P.base with
                | error e => simp [hsw, Except.mapError] at hnat
                | ok u =>
                  simp only [hsw, Except.mapError] at hnat
                  cases hmain : P.base.exports.head? with
                  | none => simp [hmain, throw, throwThe, MonadExceptOf.throw] at hnat
                  | some main =>
                    simp only [hmain] at hnat
                    cases hct : ((P.base.ctors.filter (fun c => c.arity > 0)).all (fun c => (CellLayout.ofFields c.arity c.tag).ok)) with
                    | false =>
                      simp only [hct, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hnat
                      cases hnat
                    | true =>
                      simp only [hct, ↓reduceIte] at hnat
                      let inf := Own.Plain.inferDeepAuto F bodies borrows uniqs
                      let duns := inf.1
                      let jUniqsMap := inf.2.1
                      let jDunsMap := inf.2.2
                      let sites := DropDeep.collectProgram F bodies borrows uniqs duns jUniqsMap jDunsMap
                      let uniqSets : ArrayUniq.ProgramUniqSets :=
                        { sets := DropDeep.collectSetProgram F bodies borrows uniqs duns jUniqsMap jDunsMap
                          decs := .leaf }
                      cases hcons : ArrayNative.consumeAll P (Raw.trivialArrLayout F) uniqSets false with
                      | error e => simp [hcons, uniqSets, duns, jUniqsMap, jDunsMap, inf] at hnat
                      | ok pairs =>
                        simp only [hcons, uniqSets, duns, jUniqsMap, jDunsMap, inf] at hnat
                        split at hnat
                        · cases hnat
                        · rename_i functions hlowMap
                          have hlow : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs)
                              (rootsOf config P) (List.range P.base.size) = .ok functions := by
                            split at hlowMap
                            · cases hlowMap
                            · cases hlowMap; assumption
                          split at hnat
                          · cases hnat
                          · simp only [pure, Except.pure, Except.ok.injEq] at hnat
                            subst original
                            have hnz : P.base.known.natZero ≠ some .arr := by
                              simp only [Bool.and_eq_true, bne_iff_ne] at hnatK; exact hnatK.1
                            have hns : P.base.known.natSucc ≠ some .arr := by
                              simp only [Bool.and_eq_true, bne_iff_ne] at hnatK; exact hnatK.2
                            have hgate' : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true :=
                              hgate
                            refine ⟨main, pairs, functions,
                              ⟨hgate', hna, hnz, hns, hll, hlm, hsw, hct, hcons, hlow,
                                deepSitesProgramOk_collect F bodies borrows uniqs duns jUniqsMap jDunsMap,
                                deepSetUniqProgramOk_collect F bodies borrows uniqs duns jUniqsMap jDunsMap,
                                rfl⟩,
                              rfl, rfl, rfl, rfl, rfl⟩

/-- Per-function lowering receipt for `Native.lowerDeepArr` (standard `Rt.Lower.functions`). -/
theorem deepArr_function_receipt {config : Rt.Config} {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (consuming : ArrayNative.consumeAll P (Raw.trivialArrLayout F) uniqSets false = .ok pairs)
    (lowered : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    {f : Nat} (range : f < P.base.size) :
    ∃ original fd params raw target starts,
      P.base.fun? f = some original ∧
      ArrayNative.consumeFunction P (layoutOf P) (Raw.trivialArrLayout F) f original uniqSets false = .ok fd ∧
      (consumed P pairs).fun? f = some fd ∧
      Rt.Lower.functionRaw (arrTablesOf P pairs) f fd = .ok (params, raw) ∧
      Rt.Lower.reachClosed raw (Rt.Lower.reachable raw) = true ∧
      funcs[f]? = some target ∧
      target = (Lir.Func.mk s!"f{f}" params 1
        (Rt.Lower.pruneWith (Rt.Lower.reachable raw) raw).toArray
        (Rt.Proof.convOf (rootsOf config P) f)).splitCriticalEdges ∧
      Rt.Proof.Lowered (arrTablesOf P pairs) f fd
        { name := s!"f{f}", params, results := 1, blocks := raw.toArray,
          conv := Rt.Proof.convOf (rootsOf config P) f } starts := by
  obtain ⟨original, fd, horig, hcons, hfd⟩ := arrConsumeAll_entry consuming range
  obtain ⟨fd', target, hfd', htarget, hidx⟩ :=
    (Rt.Proof.functions_spec lowered).2 (i := f) (f := f) (by simp [range])
  rw [hfd] at hfd'; cases hfd'
  obtain ⟨params, raw, hraw, hclosed, heq⟩ := Rt.Proof.function_spec htarget
  obtain ⟨starts, hlayout⟩ := Rt.Proof.functionRaw_lowered hraw
    s!"f{f}" (Rt.Proof.convOf (rootsOf config P) f)
  exact ⟨original, fd, params, raw, target, starts, horig, hcons, hfd, hraw, hclosed, hidx, heq, hlayout⟩

/-- Raw source layout on `arrSourceStage` for `rawDeepArrSource`. -/
theorem deepArr_source_raw_layout {config : Rt.Config} {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (consuming : ArrayNative.consumeAll P (Raw.trivialArrLayout F) uniqSets false = .ok pairs)
    (lowered : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) {f : Nat} (range : f < P.base.size)
    (ll : ListLayout := {}) :
    ∃ original fd starts,
      P.base.fun? f = some original ∧
      ArrayNative.consumeFunction P (layoutOf P) (Raw.trivialArrLayout F) f original uniqSets false = .ok fd ∧
      (consumed P pairs).fun? f = some fd ∧
      (arrSourceStage P (rawDeepArrSource config P pairs) main ll).funcs[f]? =
        some (rawDeepArrSource config P pairs f) ∧
      Rt.Proof.Lowered (arrTablesOf P pairs) f fd (rawDeepArrSource config P pairs f) starts := by
  obtain ⟨original, fd, params, raw, _, starts, horig, hc, hfd, hraw, _, _, _, layout⟩ :=
    deepArr_function_receipt consuming lowered range
  refine ⟨original, fd, starts, horig, hc, hfd, ?_, ?_⟩
  · rw [arrSourceStage_get, ite_eq_left range]
  · simpa [rawDeepArrSource, hfd, hraw] using layout

/-! ## Section 4: `DeepArrConsumedCursor` & `DeepArrFrameState` -/

/-- Consumed cursor for `ArrayNative.consume` with `Raw.trivialArrLayout F` over standard
`Rt.Proof.Cursor` (no `LowerRaw` overhead). -/
def DeepArrConsumedCursor (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (lp : Lir.Program) (source : Cfg.Frame) (target : Lir.Frame)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) : Prop :=
  ∃ rest,
    source.rest.mapM (fun instr => ArrayNative.consume P (layoutOf P) (Raw.trivialArrLayout F) source.fn instr uniqSets false) =
      .ok rest ∧
    Cursor (arrTablesOf P pairs) (consumed P pairs) lp { source with rest } target

theorem DeepArrConsumedCursor.fn_eq {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (c : DeepArrConsumedCursor F P pairs lp source target uniqSets) :
    target.fn = source.fn := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfn, _, _⟩ := c
  exact hfn

theorem DeepArrConsumedCursor.withEnvs {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (cursor : DeepArrConsumedCursor F P pairs lp source target uniqSets)
    (sourceEnv : Own.Env) (targetEnv : Lir.Env) (destinations : List Nat) :
    DeepArrConsumedCursor F P pairs lp { source with env := sourceEnv }
      { target with env := targetEnv, dsts := destinations } uniqSets := by
  obtain ⟨rest, lowering, position⟩ := cursor
  exact ⟨rest, lowering, position.withEnvs sourceEnv targetEnv destinations⟩

theorem DeepArrConsumedCursor.next {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (cursor : DeepArrConsumedCursor F P pairs lp source target uniqSets)
    {instruction : Cfg.Instr} {tail : List Cfg.Instr}
    (head : source.rest = instruction :: tail) :
    ∃ actual rest,
      ArrayNative.consume P (layoutOf P) (Raw.trivialArrLayout F) source.fn instruction uniqSets false = .ok actual ∧
      tail.mapM (fun instr => ArrayNative.consume P (layoutOf P) (Raw.trivialArrLayout F) source.fn instr uniqSets false) = .ok rest ∧
      Cursor (arrTablesOf P pairs) (consumed P pairs) lp
        { source with rest := actual :: rest } target := by
  obtain ⟨rest, lowering, position⟩ := cursor
  rw [head, List.mapM_cons] at lowering
  cases hc : ArrayNative.consume P (layoutOf P) (Raw.trivialArrLayout F) source.fn instruction uniqSets false with
  | error _ => simp [hc, bind, Except.bind] at lowering
  | ok actual =>
    cases ht : tail.mapM (fun instr => ArrayNative.consume P (layoutOf P) (Raw.trivialArrLayout F) source.fn instr uniqSets false) with
    | error _ => simp [hc, ht, bind, Except.bind] at lowering
    | ok remaining =>
      simp only [hc, ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at lowering
      subst rest
      exact ⟨actual, remaining, rfl, rfl, position⟩

theorem DeepArrConsumedCursor.head {config : Rt.Config} {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (consuming : ArrayNative.consumeAll P (Raw.trivialArrLayout F) uniqSets false = .ok pairs)
    (lowered : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (main : Nat) {f i : Nat} (range : f < P.base.size)
    {fd : Cfg.Fun} {block : Cfg.Block} (lookup : P.base.fun? f = some fd)
    (blockLookup : fd.blocks[i]? = some block) (sourceEnv : Own.Env) (targetEnv : Lir.Env)
    (ll : ListLayout := {}) :
    ∃ offset, DeepArrConsumedCursor F P pairs
      (arrSourceStage P (rawDeepArrSource config P pairs) main ll)
      { fn := f, blk := i, rest := block.body, env := sourceEnv }
      { fn := f, label := offset, pos := 0, env := targetEnv } uniqSets := by
  obtain ⟨original, consumedFd, starts, originalLookup, receipt, consumedLookup, targetLookup, layout⟩ :=
    deepArr_source_raw_layout consuming lowered main range ll
  rw [lookup] at originalLookup; cases originalLookup
  obtain ⟨body, consumedBody, targetBlock⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  obtain ⟨offset, _, _, _, start, _⟩ := layout.chunk targetBlock
  exact ⟨offset, body, consumedBody,
    Cursor.head consumedLookup targetLookup layout targetBlock start sourceEnv targetEnv⟩

theorem DeepArrConsumedCursor.toMasked {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {sourceFn : Nat → Lir.Func} {main : Nat} {ll : ListLayout}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    (hlt : source.fn < P.base.size)
    (c : DeepArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) source target uniqSets) :
    DeepArrConsumedCursor F P pairs (arrMaskedStage P sourceFn main ll) source target uniqSets := by
  obtain ⟨rest, hmap, ⟨fd', block, function, starts, off, chunk, state, final,
    hfd, hblk, hfn, hlow, hst, hheld, hact, hext, hlab, hopen, hsup, hpre, htfn, htlbl, htpos⟩⟩ := c
  refine ⟨rest, hmap, ⟨fd', block, function, starts, off, chunk, state, final,
    hfd, hblk, ?_, hlow, hst, hheld, hact, hext, hlab, hopen, hsup, hpre, htfn, htlbl, htpos⟩⟩
  rw [arrMaskedStage_get_lt P sourceFn main ll hlt]
  exact hfn

theorem DeepArrConsumedCursor.ofMasked {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {sourceFn : Nat → Lir.Func} {main : Nat} {ll : ListLayout}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    (hlt : source.fn < P.base.size)
    (c : DeepArrConsumedCursor F P pairs (arrMaskedStage P sourceFn main ll) source target uniqSets) :
    DeepArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) source target uniqSets := by
  obtain ⟨rest, hmap, ⟨fd', block, function, starts, off, chunk, state, final,
    hfd, hblk, hfn, hlow, hst, hheld, hact, hext, hlab, hopen, hsup, hpre, htfn, htlbl, htpos⟩⟩ := c
  refine ⟨rest, hmap, ⟨fd', block, function, starts, off, chunk, state, final,
    hfd, hblk, ?_, hlow, hst, hheld, hact, hext, hlab, hopen, hsup, hpre, htfn, htlbl, htpos⟩⟩
  rw [← arrMaskedStage_get_lt P sourceFn main ll hlt]
  exact hfn

/-- Concrete frame invariant for the boxed-array deep-uniqueness route. -/
structure DeepArrFrameState (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (lp : Lir.Program) (addresses : AddressMap) (heapSize bound : Nat) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) : Prop where
  lookup : (consumed P pairs).fun? source.fn = some function
  cursor : DeepArrConsumedCursor F P pairs lp source target uniqSets
  words : FusedWords addresses (Omit (arrTablesOf P pairs) source.fn function) bound source.env target.env
  bounded : Own.Plain.EnvBounded heapSize source.env
  compatible : ArrFusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) function)
    source.env

theorem DeepArrFrameState.toMasked {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {sourceFn : Nat → Lir.Func} {main : Nat} {ll : ListLayout}
    {addresses : AddressMap} {size bound : Nat} {fd : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    (consuming : ArrayNative.consumeAll P (Raw.trivialArrLayout F) uniqSets false = .ok pairs)
    (frame : DeepArrFrameState F P pairs (arrSourceStage P sourceFn main ll)
      addresses size bound fd source target uniqSets) :
    DeepArrFrameState F P pairs (arrMaskedStage P sourceFn main ll)
      addresses size bound fd source target uniqSets :=
  ⟨frame.lookup, frame.cursor.toMasked (arrConsumeAll_lookup_lt consuming frame.lookup),
    frame.words, frame.bounded, frame.compatible⟩

theorem DeepArrFrameState.ofMasked {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {sourceFn : Nat → Lir.Func} {main : Nat} {ll : ListLayout}
    {addresses : AddressMap} {size bound : Nat} {fd : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    (consuming : ArrayNative.consumeAll P (Raw.trivialArrLayout F) uniqSets false = .ok pairs)
    (frame : DeepArrFrameState F P pairs (arrMaskedStage P sourceFn main ll)
      addresses size bound fd source target uniqSets) :
    DeepArrFrameState F P pairs (arrSourceStage P sourceFn main ll)
      addresses size bound fd source target uniqSets :=
  ⟨frame.lookup, frame.cursor.ofMasked (arrConsumeAll_lookup_lt consuming frame.lookup),
    frame.words, frame.bounded, frame.compatible⟩

theorem DeepArrFrameState.placeFresh {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program} {addresses : AddressMap}
    {oldSize newSize bound : Nat} {function : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    (before : DeepArrFrameState F P pairs lp addresses oldSize bound function source target uniqSets)
    (growth : oldSize ≤ newSize) (address : Lir.Word) :
    DeepArrFrameState F P pairs lp (placeAddr addresses oldSize address) newSize bound function
      source target uniqSets :=
  ⟨before.lookup, before.cursor,
    before.words.placeFresh before.bounded address,
    before.bounded.mono growth, before.compatible⟩

theorem DeepArrFrameState.lexical {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program} {addresses : AddressMap}
    {size bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (frame : DeepArrFrameState F P pairs lp addresses size bound function source target uniqSets)
    {ownedEnv : Own.Env} (sub : EnvSub ownedEnv source.env) :
    FusedWords addresses (Omit (arrTablesOf P pairs) source.fn function) bound ownedEnv target.env ∧
    Own.Plain.EnvBounded size ownedEnv ∧
    ArrFusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) function) ownedEnv :=
  ⟨frame.words.restrict sub,
    fun x value lookup => frame.bounded x value (sub x value lookup),
    frame.compatible.restrict sub⟩

/-! ## Section 5: `DeepArrActivation`, `DeepArrReturned`, `DeepArrResultAt` & Terminal Steps -/

/-- Combined source/native activation invariant for boxed-array deep-uniqueness (`Native.lowerDeepArr`). -/
structure DeepArrActivation (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (lp : Lir.Program) (H : Own.Heap) (addresses : AddressMap) (external : Nat → Nat)
    (live : List Fir.Var) (Γ : DeepCtx) (Δ : JCtx) (sourceEnv : Fir.Env) (ownedEnv : Own.Env)
    (roots : List Own.RVal) (lex : Own.Plain.Joins) (sourceJoins : List Fir.JEntry)
    (ownedJoins : List Own.Plain.JEntry) (code : Own.Plain.Code) (bound : Nat)
    (function : Cfg.Fun) (source : Cfg.Frame) (target : Lir.Frame)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (duns : Own.Plain.DunSigs := .leaf)
    (retUniq retDun : Bool := false)
    (iso : Nat → Prop := fun _ => False)
    (rslots : Src.NatMap Own.RVal := .leaf)
    (slotVals : List Own.RVal := [])
    (jUniqs : Own.Plain.JUniq := .leaf)
    (jDuns : Own.Plain.JDun := .leaf)
    (strictCtor0 : Bool := true)
    (slotBase : Nat := 0)
    (sf : DropDeep.FunSites := {})
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) : Prop where
  owned : Own.Plain.DeepOwnedState (Own.Plain.signatures F) H external live Γ sourceEnv ownedEnv
    roots lex Δ sourceJoins ownedJoins borrows uniqs duns retUniq retDun F.ctors F.known iso
    rslots slotVals jUniqs jDuns strictCtor0
  typed : checkDeepCode Δ Γ code borrows uniqs duns retUniq retDun F.ctors F.known
    jUniqs jDuns strictCtor0 false = .ok ()
  layout : AtSlot slotBase F P source ownedEnv ownedJoins code rslots
  frame : DeepArrFrameState F P pairs lp addresses H.size bound function source target uniqSets
  scope : Own.Plain.scopeOk (Own.Plain.signatures F) live (Own.Plain.stackArities sourceJoins)
    (Own.Plain.eraseCode code) = true
  running : target.dsts = []
  fused : ∀ block, function.blocks[source.blk]? = some block →
    Rt.Proof.FusedDone (arrTablesOf P pairs) function block source
  sitesOk : DropDeep.DeepSitesOk slotBase borrows uniqs duns F.ctors F.known jUniqs jDuns sf Γ code
  setUniqOk : DropDeep.DeepSetUniqOk borrows uniqs duns F.ctors F.known jUniqs jDuns
    (uniqSets.sets.getD source.fn .leaf) Γ code
  sitesStack : DeepArrSitesStack slotBase borrows uniqs duns retUniq retDun F.ctors F.known Δ
    jUniqs jDuns strictCtor0 sf (uniqSets.sets.getD source.fn .leaf)
    Γ.ctx.pbrw sourceEnv ownedEnv live lex sourceJoins ownedJoins
  noToList : F.hasToList = false → (Own.Plain.eraseCode code).hasToList = false
  joinsNoToList : F.hasToList = false → ∀ e ∈ sourceJoins, e.body.hasToList = false

theorem DeepArrActivation.lexical {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {live : List Fir.Var} {Γ : DeepCtx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {roots : List Own.RVal} {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry}
    {ownedJoins : List Own.Plain.JEntry} {code : Own.Plain.Code} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {retUniq retDun : Bool} {iso : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun}
    {strictCtor0 : Bool} {slotBase : Nat} {sf : DropDeep.FunSites}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (before : DeepArrActivation F P pairs lp H addresses external live Γ Δ sourceEnv ownedEnv roots
      lex sourceJoins ownedJoins code bound function source target borrows uniqs duns retUniq retDun
      iso rslots slotVals jUniqs jDuns strictCtor0 slotBase sf uniqSets) :
    EnvSub ownedEnv source.env ∧
    FusedWords addresses (Omit (arrTablesOf P pairs) source.fn function) bound ownedEnv target.env ∧
    Own.Plain.EnvBounded H.size ownedEnv ∧
    ArrFusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) function) ownedEnv := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  exact ⟨sub, before.frame.lexical sub⟩

/-- Physical return witness on the boxed-array deep-uniqueness route. -/
structure DeepArrReturned (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (origin : Own.Heap) (originAddresses : AddressMap) (external : Nat → Nat)
    (context base limit : Lir.Word) (regionBytes : Nat) (logical : Fir.Val)
    (ctors : List Lam.CtorInfo := []) (retUniq retDun : Bool := false)
    (iso : Nat → Prop := fun _ => False) (strictCtor0 : Bool := true) where
  heap : Own.Heap
  addresses : AddressMap
  memory : X86.Memory
  bump : Lir.Word
  slots : List Slot
  lists : Nat → List Lir.Word
  frame : Lir.Frame
  value : Own.RVal
  word : Lir.Word
  den : Own.Proof.Den heap value logical
  balance : Balance heap external [value]
  state : DeepArrHeapState P pairs heap addresses memory external [value]
    context base bump limit regionBytes slots lists
  terminator : Rt.Proof.RetAt lp frame word
  fnLt : frame.fn < P.base.size
  represented : valueWord addresses value = some word
  bounded : Own.Plain.Bounded heap.size value
  compatible : ArrValueCtorOk (arrTablesOf P pairs) value
  preserved : Own.Plain.ExternalPreserved origin heap external
  reachable : Own.Plain.ReachablePreserved origin heap external
  history : HeapHistory origin.size originAddresses heap.size addresses
  isoPreserved : Own.Plain.IsoPreserved origin heap iso
  isoClosed : Own.Plain.IsoClosed heap iso
  retNoIso : ∀ k, iso k → value ≠ .loc k
  uniqRet : retUniq = true → Own.Plain.UniqVal ctors heap external [value] value strictCtor0
  dunRet : retDun = true → Own.Plain.DeepUniqVal ctors heap external [value] value strictCtor0

section DeepArrReturnedHelpers
variable {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
  {H₀ H₁ : Own.Heap} {addresses₀ addresses₁ : AddressMap} {external : Nat → Nat}
  {context base limit : Lir.Word} {regionBytes : Nat}
  {ctors ctors' : List Lam.CtorInfo} {retUniq retUniq' retDun retDun' : Bool}
  {iso iso' : Nat → Prop} {strictCtor0 strictCtor0' : Bool}

def DeepArrReturned.preheap {logical : Fir.Val}
    (after : DeepArrReturned P pairs lp H₁ addresses₁ external context base limit regionBytes logical
      ctors retUniq retDun iso strictCtor0)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hiso : Own.Plain.IsoPreserved H₀ H₁ iso)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁) :
    DeepArrReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors retUniq retDun iso strictCtor0 := {
  heap := after.heap
  addresses := after.addresses
  memory := after.memory
  bump := after.bump
  slots := after.slots
  lists := after.lists
  frame := after.frame
  value := after.value
  word := after.word
  den := after.den
  balance := after.balance
  state := after.state
  terminator := after.terminator
  fnLt := after.fnLt
  represented := after.represented
  bounded := after.bounded
  compatible := after.compatible
  preserved := (reachable.trans after.reachable).externalPreserved
  reachable := reachable.trans after.reachable
  history := history.trans after.history
  isoPreserved := hiso.trans after.isoPreserved
  isoClosed := after.isoClosed
  retNoIso := after.retNoIso
  uniqRet := after.uniqRet
  dunRet := after.dunRet }

def DeepArrReturned.weaken {logical : Fir.Val}
    (after : DeepArrReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors retUniq retDun iso strictCtor0)
    (hretU : retUniq' = true → retUniq = true ∧ ctors' = ctors ∧ strictCtor0' = strictCtor0)
    (hretD : retDun' = true → retDun = true ∧ ctors' = ctors ∧ strictCtor0' = strictCtor0)
    (hiso : ∀ l, iso' l → iso l)
    (hclosed' : Own.Plain.IsoClosed after.heap iso') :
    DeepArrReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors' retUniq' retDun' iso' strictCtor0' := {
  heap := after.heap
  addresses := after.addresses
  memory := after.memory
  bump := after.bump
  slots := after.slots
  lists := after.lists
  frame := after.frame
  value := after.value
  word := after.word
  den := after.den
  balance := after.balance
  state := after.state
  terminator := after.terminator
  fnLt := after.fnLt
  represented := after.represented
  bounded := after.bounded
  compatible := after.compatible
  preserved := after.preserved
  reachable := after.reachable
  history := after.history
  isoPreserved := after.isoPreserved.mono hiso
  isoClosed := hclosed'
  retNoIso := fun k hk => after.retNoIso k (hiso k hk)
  uniqRet := fun hr => by
    obtain ⟨hr1, hc, hs⟩ := hretU hr; subst hc; subst hs; exact after.uniqRet hr1
  dunRet := fun hr => by
    obtain ⟨hr1, hc, hs⟩ := hretD hr; subst hc; subst hs; exact after.dunRet hr1 }

def DeepArrResultAt (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (origin : Own.Heap) (originAddresses : AddressMap) (external : Nat → Nat)
    (context base limit : Lir.Word) (regionBytes clock : Nat)
    (initial : Lir.State) (callers : List Lir.Frame) (result : Sem.Result Fir.Val)
    (ctors : List Lam.CtorInfo := []) (retUniq retDun : Bool := false)
    (iso : Nat → Prop := fun _ => False) (strictCtor0 : Bool := true) : Prop :=
  match result with
  | .ok logical =>
      (∃ after : DeepArrReturned P pairs lp origin originAddresses external context base limit
          regionBytes logical ctors retUniq retDun iso strictCtor0,
        ∃ cost, Sem.Star (Lir.semStep lp) initial cost
          {mem := after.memory, ctx := context, stack := after.frame :: callers}) ∨
      Sem.Fails (Lir.semStep lp) initial
  | .trap =>
      (∃ cost final, Sem.Star (Lir.semStep lp) initial cost final ∧ Lir.step lp final = .trap) ∨
      Sem.Fails (Lir.semStep lp) initial
  | .timeout => Sem.Forward.TimeoutOrFail (Lir.semStep lp) initial clock
  | .resource _ => Sem.Fails (Lir.semStep lp) initial
  | .stuck => True

theorem DeepArrResultAt.of_fails {clock : Nat} {initial : Lir.State} {callers : List Lir.Frame}
    {result : Sem.Result Fir.Val} (failed : Sem.Fails (Lir.semStep lp) initial) :
    DeepArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers result ctors retUniq retDun iso strictCtor0 := by
  cases result with
  | ok _ | trap => exact .inr failed
  | timeout => exact Sem.Forward.TimeoutOrFail.of_fails failed clock
  | resource _ => exact failed
  | stuck => trivial

theorem DeepArrResultAt.weaken {clock : Nat} {initial : Lir.State} {callers : List Lir.Frame}
    {result : Sem.Result Fir.Val}
    (hretU : retUniq' = true → retUniq = true ∧ ctors' = ctors ∧ strictCtor0' = strictCtor0)
    (hretD : retDun' = true → retDun = true ∧ ctors' = ctors ∧ strictCtor0' = strictCtor0)
    (hiso : ∀ l, iso' l → iso l)
    (hiso_eq : iso' = iso)
    (execution : DeepArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock
      initial callers result ctors retUniq retDun iso strictCtor0) :
    DeepArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers result ctors' retUniq' retDun' iso' strictCtor0' := by
  subst hiso_eq
  cases result with
  | ok logical =>
    rcases execution with ⟨after, cost, trace⟩ | failed
    · exact .inl ⟨after.weaken hretU hretD hiso after.isoClosed, cost, trace⟩
    · exact .inr failed
  | trap | timeout | resource _ | stuck => exact execution

theorem DeepArrResultAt.prefix {clock₀ clock₁ cost : Nat} {initial middle : Lir.State}
    {callers : List Lir.Frame} {result : Sem.Result Fir.Val}
    (trace : Sem.Star (Lir.semStep lp) initial cost middle)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hiso : Own.Plain.IsoPreserved H₀ H₁ iso)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁)
    (clockBound : clock₀ ≤ clock₁ + cost)
    (execution : DeepArrResultAt P pairs lp H₁ addresses₁ external context base limit regionBytes
      clock₁ middle callers result ctors retUniq retDun iso strictCtor0) :
    DeepArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock₀ initial
      callers result ctors retUniq retDun iso strictCtor0 := by
  cases result with
  | ok logical =>
    rcases execution with ⟨after, more, rest⟩ | failed
    · exact .inl ⟨after.preheap reachable hiso history, cost + more, trace.trans rest⟩
    · exact .inr (fails_prefix trace failed)
  | trap =>
    rcases execution with ⟨more, final, rest, trapped⟩ | failed
    · exact .inl ⟨cost + more, final, trace.trans rest, trapped⟩
    · exact .inr (fails_prefix trace failed)
  | timeout =>
    exact Sem.Forward.TimeoutOrFail.star trace fun enough => execution.down (by omega)
  | resource _ => exact fails_prefix trace execution
  | stuck => trivial

theorem DeepArrResultAt.charge {clock cost : Nat} {initial middle : Lir.State}
    {callers : List Lir.Frame} {body : Nat → Sem.Result Fir.Val}
    (trace : Sem.Star (Lir.semStep lp) initial cost middle) (charged : 1 ≤ cost)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hiso : Own.Plain.IsoPreserved H₀ H₁ iso)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁)
    (next : ∀ smaller, clock = smaller + 1 →
      DeepArrResultAt P pairs lp H₁ addresses₁ external context base limit regionBytes smaller middle
        callers (body smaller) ctors retUniq retDun iso strictCtor0) :
    DeepArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers (Sem.later clock body) ctors retUniq retDun iso strictCtor0 := by
  cases clock with
  | zero => exact .inl (Sem.Reaches.timeout_of_star trace (by omega))
  | succ smaller =>
    exact DeepArrResultAt.prefix trace reachable hiso history (by omega) (next smaller rfl)

end DeepArrReturnedHelpers

/-- Recursive boxed-array deep-uniqueness physical code claim at one source clock and join stack,
executing on `deepArrStage P sites (rawDeepArrSource config P pairs) main ll`. -/
def DeepArrPhysicalCode (F : Fir.Program) (P : Program) (config : Rt.Config)
    (pairs : List (Nat × Cfg.Fun)) (main clock : Nat) (sourceJoins : List Fir.JEntry)
    (code : Own.Plain.Code)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (bodies : Src.NatMap Own.Plain.Code := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (duns : Own.Plain.DunSigs := .leaf)
    (sites : DropDeep.ProgramSites := .leaf)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf)
    (ll : ListLayout := {}) : Prop :=
  ∀ (H : Own.Heap) (addresses : AddressMap) (external : Nat → Nat)
    (retUniq retDun : Bool) (iso : Nat → Prop)
    (rslots : Src.NatMap Own.RVal) (slotVals : List Own.RVal)
    (jUniqs : Own.Plain.JUniq) (jDuns : Own.Plain.JDun)
    (live : List Fir.Var) (Γ : DeepCtx) (Δ : JCtx) (sourceEnv : Fir.Env)
    (ownedEnv : Own.Env) (roots : List Own.RVal) (lex : Own.Plain.Joins)
    (ownedJoins : List Own.Plain.JEntry)
    (sourceFunction : Fir.Fun) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame) (memory : X86.Memory)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) (callers : List Lir.Frame),
    F.fun? source.fn = some sourceFunction →
    DeepArrActivation F P pairs (arrSourceStage P (rawDeepArrSource config P pairs) main ll)
      H addresses external live Γ Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins
      code (funcFirst bodies source.fn sourceFunction) function source target
      borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
      (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) uniqSets →
    DeepArrHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists →
    DeepArrResultAt P pairs (deepArrStage P sites (rawDeepArrSource config P pairs) main ll)
      H addresses external context base limit regionBytes clock
      {mem := memory, ctx := context, stack := target :: callers} callers
      (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode code))
      F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)

/-- Recursive boxed-array deep-uniqueness physical simulation at one source clock. -/
def DeepArrPhysicalAtClock (F : Fir.Program) (P : Program) (config : Rt.Config)
    (pairs : List (Nat × Cfg.Fun)) (main clock : Nat)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (bodies : Src.NatMap Own.Plain.Code := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (duns : Own.Plain.DunSigs := .leaf)
    (sites : DropDeep.ProgramSites := .leaf)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf)
    (ll : ListLayout := {}) : Prop :=
  ∀ (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code),
    DeepArrPhysicalCode F P config pairs main clock sourceJoins code borrows bodies uniqs duns
      sites uniqSets ll

theorem DeepArrActivation.declare {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {live : List Fir.Var} {Γ : DeepCtx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {roots : List Own.RVal} {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry}
    {ownedJoins : List Own.Plain.JEntry} {j : Fir.JoinId} {params captured : List Fir.Var}
    {rec : Bool} {body cont : Own.Plain.Code} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {retUniq retDun : Bool} {iso : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun}
    {strictCtor0 : Bool} {slotBase : Nat} {sf : DropDeep.FunSites}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (before : DeepArrActivation F P pairs lp H addresses external live Γ Δ sourceEnv ownedEnv roots
      lex sourceJoins ownedJoins (.jp j params captured rec body cont) bound function source target
      borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns strictCtor0 slotBase sf uniqSets) :
    DeepArrActivation F P pairs lp H addresses external live Γ (Δ.insert j captured) sourceEnv
      ownedEnv roots ((j, live) :: lex)
      ({id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
        isRec := rec} :: sourceJoins)
      ({id := j, charged := false, env := ownedEnv, params, body, isRec := rec} :: ownedJoins)
      cont bound function source target borrows uniqs duns retUniq retDun iso rslots slotVals
      jUniqs jDuns strictCtor0 slotBase sf uniqSets := by
  obtain ⟨hnd, hneed, htyped, hcont⟩ := Own.Plain.checkDeepCode_jp before.typed
  have scopeFacts := before.scope
  simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc] at scopeFacts
  obtain ⟨hnone, fresh, bodyScope, contScope⟩ := scopeFacts
  refine ⟨before.owned.declare hnd hneed htyped hnone fresh bodyScope, hcont, before.layout.join,
    before.frame, ?_, before.running, before.fused, before.sitesOk.2, before.setUniqOk.2,
    before.sitesStack.declare before.owned hnd hneed htyped hnone before.sitesOk.1 before.setUniqOk.1,
    fun h => (code_hasToList_jp (before.noToList h)).2,
    fun h e he => by
      rcases List.mem_cons.mp he with rfl | he'
      · exact (code_hasToList_jp (before.noToList h)).1
      · exact before.joinsNoToList h e he'⟩
  simpa only [Own.Plain.stackArities, List.map_cons] using contScope

theorem DeepArrActivation.return_value
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {pairs : List (Nat × Cfg.Fun)} {uniqSets : ArrayUniq.ProgramUniqSets}
    (consuming : ArrayNative.consumeAll P (Raw.trivialArrLayout F) uniqSets false = .ok pairs)
    (sites : DropDeep.ProgramSites) (functions : Nat → Lir.Func) (main : Nat) (ll : ListLayout)
    {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat} {roots : List Own.RVal}
    {retUniq retDun : Bool} {iso : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun}
    {strictCtor0 : Bool} {slotBase : Nat} {sf : DropDeep.FunSites}
    {live : List Fir.Var} {Γ : DeepCtx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {arg : Fir.Arg} {bound : Nat} {sourceFunction : Fir.Fun} {function : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame}
    (before : DeepArrActivation F P pairs (arrSourceStage P functions main ll) H addresses
      external live Γ Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins (.ret arg)
      bound function source target borrows uniqs duns retUniq retDun iso rslots slotVals
      jUniqs jDuns strictCtor0 slotBase sf uniqSets)
    (_sourceLookup : F.fun? source.fn = some sourceFunction)
    {memory : X86.Memory} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (heap : DeepArrHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists)
    (callers : List Lir.Frame) :
    (∃ value logical word,
      Own.evalArg ownedEnv arg = some value ∧ Fir.Arg.eval sourceEnv arg = some logical ∧
      Own.Proof.Den H value logical ∧ Balance H external [value] ∧
      DeepArrHeapState P pairs H addresses memory external [value]
        context base bump limit regionBytes slots lists ∧
      Rt.Proof.RetAt (deepArrStage P sites functions main ll) target word ∧
      target.fn < P.base.size ∧
      valueWord addresses value = some word ∧ Own.Plain.Bounded H.size value ∧
      ArrValueCtorOk (arrTablesOf P pairs) value ∧
      (∀ k, iso k → value ≠ .loc k) ∧
      (retUniq = true → Own.Plain.UniqVal F.ctors H external [value] value strictCtor0) ∧
      (retDun = true → Own.Plain.DeepUniqVal F.ctors H external [value] value strictCtor0)) ∨
    Sem.Fails (Lir.semStep (deepArrStage P sites functions main ll))
      {mem := memory, ctx := context, stack := target :: callers} := by
  obtain ⟨hretU, hretD, Γ', ht, hcl⟩ := Own.Plain.checkDeepCode_ret before.typed
  obtain ⟨htC, _⟩ := Own.Plain.DeepCtx.takeArg_ctx ht
  obtain ⟨value, logical, owned₁, ownValue, sourceValue, den, inv₁, refs, hwk⟩ :=
    Own.Plain.takeArg_sem before.owned.takeInv htC
  obtain ⟨toks₁, htok₁, hr₁⟩ := inv₁.roots
  have hnil := Own.Plain.closed_nil htok₁ hcl
  subst hnil
  have ho := Own.Plain.EnvRoots.nil_inv hr₁
  subst ho
  obtain ⟨skeys, hsk, hsr⟩ := before.owned.flat.slotRoots
  have hsnil := (hsk.same hwk.rset).closed_nil (Own.Plain.closed_rset hcl)
  subst hsnil
  have hsv := Own.Plain.EnvRoots.nil_inv hsr
  subst hsv
  have balance : Balance H external [value] := refs.balance (by simpa using before.owned.flat.counts)
  have retNoIso : ∀ k, iso k → value ≠ .loc k := by
    intro k hk hEq; subst hEq
    cases arg with
    | lit _ | erased => simp [Own.evalArg] at ownValue
    | var y =>
      have havy : Γ.ctx.avail y = true := by
        rcases Own.Plain.Ctx.take_ok htC with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
        · simp [Own.Plain.Ctx.avail_eq, hi]
        · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens_eq, hn]
      exact before.owned.isoNoVar k hk y havy ownValue
  have uniqRet : retUniq = true → Own.Plain.UniqVal F.ctors H external [value] value strictCtor0 := by
    intro hru
    cases arg with
    | lit _ | erased => simp [Own.evalArg] at ownValue; subst ownValue; trivial
    | var y =>
      obtain ⟨_, u', hu', hvu⟩ := before.owned.flat.uniqOk y (hretU hru y rfl)
      have : u' = value := Option.some.inj (hu'.symm.trans ownValue); subst this
      exact hvu.sameRefs (fun k => by simpa using refs k)
  have dunRet : retDun = true → Own.Plain.DeepUniqVal F.ctors H external [value] value strictCtor0 := by
    intro hrd
    cases arg with
    | lit _ | erased =>
      simp only [Own.evalArg, Option.some.injEq] at ownValue; subst ownValue
      exact ⟨trivial, fun _ hr => False.elim (Own.Plain.ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
    | var y =>
      obtain ⟨u', hu', hdu⟩ := before.owned.dunOk y (hretD hrd y rfl)
      have : u' = value := Option.some.inj (hu'.symm.trans ownValue); subst this
      exact ⟨hdu.1.sameRefs (fun k => by simpa using refs k), hdu.2⟩
  have lexical := before.lexical.1
  have frameValue := Cfg.Proof.evalArg_sub lexical ownValue
  obtain ⟨fd, scopeNames, params, acc, next, supply, lower, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, names, vb, rc, saved⟩ := before.layout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let block : Cfg.Block := {params, body := acc.reverse, term := .ret arg}
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Fun.block?] using layout
  have programSize : P.base.size = F.size :=
    generate_size (checkScopedProgramDeep_generate checked)
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using range
  obtain ⟨original, actual, originalLookup, receipt, consumedLookup⟩ :=
    arrConsumeAll_entry consuming nativeRange
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  have actualEqual : actual = function :=
    Option.some.inj (consumedLookup.symm.trans before.frame.lookup)
  subst actual
  obtain ⟨consumedBody, consumedBodyEq, consumedBlock⟩ :=
    (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  have argLive : Rt.Proof.LiveArg (Rt.Proof.Fused (arrTablesOf P pairs) function) arg :=
    fused_term_live consumedBlock (args := [arg]) (fun x member => by
      simp only [Rt.Proof.otherUses, List.mem_append]
      exact .inr (by simpa [Cfg.Check.termVars] using Rt.Proof.argVars_of_mem member)) arg (by simp)
  have compatible : ArrValueCtorOk (arrTablesOf P pairs) value := by
    cases arg with
    | lit _ | erased => cases frameValue; trivial
    | var x => exact before.frame.compatible x value frameValue (argLive x rfl)
  have heap' : DeepArrHeapState P pairs H addresses memory external [value]
      context base bump limit regionBytes slots lists :=
    ⟨⟨by rw [← holdRoots_sameRefs refs]; simpa using heap.arr.ready,
      heap.arr.ordered, heap.arr.compatible, heap.arr.extent⟩, heap.boxed⟩
  have htfn : target.fn = source.fn := before.frame.cursor.fn_eq
  have htfnLt : target.fn < P.base.size := htfn ▸ nativeRange
  have frameMask := before.frame.toMasked consuming
  obtain ⟨restMask, hrestMask, curMask⟩ := frameMask.cursor
  rw [finished] at hrestMask
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrestMask
  subst restMask
  rcases Cursor.ret curMask frameMask.lookup consumedBlock rfl rfl frameMask.words
      (arrTablesOf_rawRet P pairs source.fn) (argFits_false_false arg) frameValue before.running
      memory context callers with returned | failure
  · obtain ⟨word, represented, retMask⟩ := returned
    have retSrc : Rt.Proof.RetAt (arrSourceStage P functions main ll) target word := by
      obtain ⟨hdst, F', B', la, hF', hB', hpos, hterm, heval⟩ := retMask
      rw [arrMaskedStage_get_lt P functions main ll htfnLt] at hF'
      exact ⟨hdst, F', B', la, hF', hB', hpos, hterm, heval⟩
    exact .inl ⟨value, logical, word, ownValue, sourceValue, den, balance, heap',
      (deepArrStage_retAt_iff htfnLt).mpr retSrc, htfnLt, represented,
      Own.Plain.den_bounded den, compatible, retNoIso, uniqRet, dunRet⟩
  · exact .inr (arrMasked_fails_to_deepArr failure)

section Terminals
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
  {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
  {sites : DropDeep.ProgramSites} {uniqSets : ArrayUniq.ProgramUniqSets} {ll : ListLayout}

theorem deepArr_physical_return
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    (arg : Fir.Arg) :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins (.ret arg) borrows bodies uniqs
      duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  rcases before.return_value admission.gate admission.consuming
      sites (rawDeepArrSource config P pairs) main ll sourceLookup heap callers with success | failure
  · obtain ⟨value, logical, word, _, sourceValue, den, balance, afterState, ret, fnLt, represented,
      bounded, compatible, retNoIso, uniqRet, dunRet⟩ := success
    show DeepArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins (.ret arg))
      F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
    simp only [Fir.eval_ret, sourceValue, Sem.Result.ofOption]
    let returned : DeepArrReturned P pairs
        (deepArrStage P sites (rawDeepArrSource config P pairs) main ll) H addresses
        external context base limit regionBytes logical F.ctors retUniq retDun iso
        (!Own.Plain.mapHasEnsureUnique bodies) := {
      heap := H, addresses, memory, bump, slots, lists, frame := target, value, word, den, balance,
      state := afterState, terminator := ret, fnLt, represented, bounded, compatible,
      preserved := fun _ _ _ h => h,
      reachable := Own.Plain.ReachablePreserved.refl H external,
      history := ⟨Nat.le_refl _, fun _ _ => rfl⟩,
      isoPreserved := Own.Plain.IsoPreserved.refl H iso,
      isoClosed := before.owned.isoClosed,
      retNoIso, uniqRet, dunRet }
    exact .inl ⟨returned, 0, .refl _⟩
  · exact DeepArrResultAt.of_fails failure

theorem deepArr_physical_trap
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll) :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins .trap borrows bodies uniqs duns
      sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins .trap)
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  rw [Fir.eval_trap]
  obtain ⟨fd, scopeNames, params, acc, next, supply, lower, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, names, vb, rc, saved⟩ := before.layout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let block : Cfg.Block := {params, body := acc.reverse, term := .trap}
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Fun.block?] using layout
  have programSize : P.base.size = F.size :=
    generate_size (checkScopedProgramDeep_generate admission.gate)
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using range
  obtain ⟨original, actual, originalLookup, receipt, consumedLookup⟩ :=
    arrConsumeAll_entry admission.consuming nativeRange
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  have actualEqual : actual = function :=
    Option.some.inj (consumedLookup.symm.trans before.frame.lookup)
  subst actual
  obtain ⟨consumedBody, _, consumedBlock⟩ :=
    (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  have frameMask := before.frame.toMasked admission.consuming
  obtain ⟨restMask, hrestMask, curMask⟩ := frameMask.cursor
  rw [finished] at hrestMask
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrestMask
  subst restMask
  have htrapMask := Cursor.trap curMask frameMask.lookup consumedBlock rfl rfl
    before.running memory context callers
  exact .inl ⟨0, _, .refl _, arrMasked_trap_to_deepArr htrapMask⟩

theorem deepArr_physical_declare
    {j : Fir.JoinId} {params captured : List Fir.Var} {rec : Bool}
    {body cont : Own.Plain.Code}
    (next : ∀ sourceEnv : Fir.Env,
      DeepArrPhysicalCode F P config pairs main clock
        ({id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
          isRec := rec} :: sourceJoins) cont borrows bodies uniqs duns sites uniqSets ll) :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins
      (.jp j params captured rec body cont) borrows bodies uniqs duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins
      (.jp j params rec (Own.Plain.eraseCode body) (Own.Plain.eraseCode cont)))
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  rw [Fir.eval_jp]
  exact next sourceEnv H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ
    (Δ.insert j captured) sourceEnv ownedEnv roots ((j, live) :: lex) _ sourceFunction function
    source target memory context base bump limit regionBytes slots lists callers sourceLookup
    before.declare heap

end Terminals

end IxCC.Cfg.Rc.Proof.Deep

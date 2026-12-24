import IxCC.Cfg.Rc.Proof.Array.BasicSteps
import IxCC.Cfg.Rc.Proof.Array.RawControl
import IxCC.Cfg.Rc.Proof.Physical.CaseLayout
import IxCC.Cfg.Rc.Proof.Physical.CaseSelection
import IxCC.Cfg.Rc.Proof.Physical.EntryActivation
import IxCC.Cfg.Rc.Proof.Physical.TailResult
import IxCC.Cfg.Rc.Proof.Physical.Bridge.DynamicTag
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarSwitch
import IxCC.Cfg.Rc.Proof.Physical.Bridge.RawSlots
import IxCC.Cfg.Rc.Proof.JumpStep
import IxCC.Cfg.Rc.Proof.Extend
import IxCC.Own.Plain.Proof.Owned.Joins
import IxCC.Own.Plain.Proof.Owned.Takes
import IxCC.Own.Plain.Proof.Values
import IxCC.Own.Plain.Proof.Frames
import IxCC.Fir.Proof.Unfold
import IxCC.Cfg.Rc.Proof.Native.Pipeline

/-! # Certified RC Array Control-Flow Step Lemmas (`ControlSteps.lean`)

Proves all control-flow and terminal `ArrPhysicalCode` step lemmas for the certified RC array
route (`ArrayPublic.lower`) with width-indexed raw scalars and static
`ElemKind` arrays:
* Section 0: Shape & representation helpers for args, params, returns, and join jumps.
* Section 1: Terminals & join declaration (`arr_physical_return`, `arr_physical_trap`,
  `arr_physical_declare`).
* Section 2: Function entry activation (`arr_entry_activation`).
* Section 3: Pattern matching (`arr_compatible_dispatches`, `arr_dynamic_switch`,
  `arr_case_entry`, `arr_case_result`).
* Section 4: Join jumps (`arr_jump_entry`, `arr_jump_result`).
* Section 5: Non-tail & tail calls (`arr_self_entry_activation`, `arr_call_result`,
  `arr_tail_result`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW (WantFit WantsFit)
open IxCC.Rt IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower IxCC.Rt.Proof
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Section 0: Shape, Width-Fit, and Join-Environment Helpers -/

theorem ArrFusedCtorOk.arg {tables : Rt.Lower.Tables} {F : Nat → Prop} {env : Own.Env}
    (h : ArrFusedCtorOk tables F env) {a : Fir.Arg} (hlive : LiveArg F a) {v : Own.RVal}
    (hev : Own.evalArg env a = some v) : ArrValueCtorOk tables v := by
  cases a with
  | var y => exact h y v hev (hlive y rfl)
  | lit _ | erased => cases hev; trivial

private theorem arrShape_argOk_le {fs : Fir.Shape.FunShapes} {a : Fir.Arg} {σ : Shape.Shape}
    (h : Fir.Shape.ArgOk fs a σ) : (Fir.Shape.argShape fs a).le σ = true := by
  cases h with
  | var h | nat h | erased h => exact h
  | str => rfl

private theorem arrShape_wantFit_ret {F : Fir.Program} {f : Nat} {fd : Fir.Fun} {H : Own.Heap}
    (hparts : ArrLayoutOkParts F (arrLayoutOf F)) (hfd : F.fun? f = some fd)
    {v : Own.RVal} {w : Fir.Val} (hden : Own.Proof.Den H v w)
    (hv : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc ((arrLayoutOf F).cert.fn f).ret w) :
    WantFit ((arrLayoutOf F).retWidth f) v := by
  cases hrw : (arrLayoutOf F).retWidth f with
  | none => trivial
  | some sw =>
    have hle := (hparts.retOk hfd hrw).2
    exact WantFit_of_den_natFit hden hv hle

private theorem arrShape_params_eq {fs : Fir.Shape.FunShapes} {ps : List Fir.Var}
    {σs : List Shape.Shape} (h : Fir.Shape.ParamsOk fs ps σs) :
    σs = ps.map fs.var := by
  induction h with
  | nil => rfl
  | cons _ ih => simp [ih]

private theorem arrShape_args_valRepOk {F : Fir.Program} {H : Own.Heap} {addresses : AddressMap}
    {mem : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry} {code : Own.Plain.Code}
    {fs : Fir.Shape.FunShapes}
    (hparts : ArrLayoutOkParts F (arrLayoutOf F))
    (hshape : ArrShapeState F H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins code)
    (href : FsRefines fs ((arrLayoutOf F).cert.fn f)) :
    ∀ {args : List Fir.Arg} {σs : List Shape.Shape} {vs : List Own.RVal},
      Fir.Shape.ArgsOk fs args σs →
      Fir.ShapeInfer.argsFlowData (Fir.ShapeInfer.allBoxedTable (arrLayoutOf F).cert)
        ((arrLayoutOf F).cert.fn f) args σs = true →
      Own.evalArgs ownedEnv args = some vs →
      (∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true) →
      Sem.Forall2 (RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses mem)) σs vs
  | [], [], _, .nil, _, hvs, _ => by
    simp only [Own.evalArgs, Option.some.injEq] at hvs; subst hvs; exact .nil
  | a :: as, σ :: σs, vs, .cons ha has, hfl, hvs, hav => by
    simp only [Fir.ShapeInfer.argsFlowData, Bool.and_eq_true] at hfl
    cases hv0 : Own.evalArg ownedEnv a with
    | none => simp [Own.evalArgs, hv0] at hvs
    | some v0 =>
      cases hvs' : Own.evalArgs ownedEnv as with
      | none => simp [Own.evalArgs, hv0, hvs'] at hvs
      | some vs' =>
        simp only [Own.evalArgs, hv0, hvs', Option.some.injEq] at hvs
        subst hvs
        have hr0 := arrShape_arg_valRepOk hshape hv0 (fun y hy => hav y (hy ▸ List.mem_cons_self))
        have hrep0 := href.flowOkRep_sound_rep hparts.allBoxedOk
          (ShapeLeRep.of_le (arrShape_argOk_le ha)) hfl.1 hr0
        exact .cons hrep0 (arrShape_args_valRepOk hparts hshape href has hfl.2 hvs'
          (fun y hy => hav y (List.mem_cons_of_mem _ hy)))

private theorem arrShape_args_valOk {F : Fir.Program} {fs : Fir.Shape.FunShapes} {sourceEnv : Fir.Env}
    (henv : Fir.Shape.EnvOk (arrLayoutOf F).cert Fir.Shape.arrEnc fs sourceEnv) :
    ∀ {args : List Fir.Arg} {σs : List Shape.Shape} {ws : List Fir.Val},
      Fir.Shape.ArgsOk fs args σs →
      Fir.evalArgs sourceEnv args = some ws →
      Fir.Shape.ValsOk (arrLayoutOf F).cert Fir.Shape.arrEnc σs ws
  | [], [], _, .nil, hws => by
    simp only [Fir.evalArgs, Option.some.injEq] at hws; subst hws; exact .nil
  | a :: as, σ :: σs, ws, .cons ha has, hws => by
    cases hw0 : Fir.Arg.eval sourceEnv a with
    | none => simp [Fir.evalArgs, hw0] at hws
    | some w0 =>
      cases hws' : Fir.evalArgs sourceEnv as with
      | none => simp [Fir.evalArgs, hw0, hws'] at hws
      | some ws' =>
        simp only [Fir.evalArgs, hw0, hws', Option.some.injEq] at hws
        subst hws
        exact .cons (Fir.Proof.Shape.argSound henv ha hw0)
          (arrShape_args_valOk henv has hws')

private theorem arrShape_wantsFit_params {F : Fir.Program} {g : Nat} {gfd : Fir.Fun} {H : Own.Heap}
    {fs : Fir.Shape.FunShapes}
    (hparts : ArrLayoutOkParts F (arrLayoutOf F)) (hgfd : F.fun? g = some gfd)
    (href : FsRefines fs ((arrLayoutOf F).cert.fn g))
    {ps : List Fir.Var} {σs : List Shape.Shape} {vs : List Own.RVal} {ws : List Fir.Val}
    (hps : Fir.Shape.ParamsOk fs ps σs)
    (hws : Fir.Shape.ValsOk (arrLayoutOf F).cert Fir.Shape.arrEnc σs ws)
    (hds : Sem.Forall2 (Own.Proof.Den H) vs ws) :
    WantsFit (ps.map ((arrLayoutOf F).varWidth g)) vs := by
  induction hps generalizing vs ws with
  | nil =>
    cases hws
    cases hds
    exact .nil []
  | cons _ ih =>
    cases hws with
    | cons hw hws' =>
      cases hds with
      | cons hd hds' =>
        simp only [List.map_cons]
        have hwBase := Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert _ _ _
          (href.var_le _) hw
        exact .cons (arrShape_wantFit_var hparts hgfd hd hwBase) (ih hws' hds')

private theorem arrShape_bindAll_repOk {cert : Fir.Shape.ShapeCert} {rep : RawW.RepModel Own.RVal}
    {fs : Fir.Shape.FunShapes} :
    ∀ {ps : List Fir.Var} {σs : List Shape.Shape} {vs : List Own.RVal} {env : Own.Env},
      Fir.Shape.ParamsOk fs ps σs →
      Sem.Forall2 (RawW.ValRepOk cert rep) σs vs →
      ∀ y v, y ∈ ps → (Own.bindAll env ps vs).get? y = some v →
        RawW.ValRepOk cert rep (fs.var y) v
  | [], [], [], _, .nil, .nil, _, _, hm, _ => nomatch hm
  | p :: ps, _ :: σs, v0 :: vs, env, .cons hps, .cons hv0 hvs, y, v, hm, hget => by
    by_cases hmem : y ∈ ps
    · exact arrShape_bindAll_repOk hps hvs y v hmem hget
    · rcases List.mem_cons.mp hm with rfl | hmem'
      · simp only [Own.bindAll] at hget
        rw [Own.Plain.get_bindAll_untouched _ _ _ _ hmem, Src.NatMap.get?_insert_self] at hget
        cases hget; exact hv0
      · exact absurd hmem' hmem

private theorem arrShape_bindAll_immRepOk {cert : Fir.Shape.ShapeCert} {rep : RawW.RepModel Own.RVal}
    {fs : Fir.Shape.FunShapes} :
    ∀ {ps : List Fir.Var} {σs : List Shape.Shape} {vs : List Own.RVal} {env : Own.Env},
      Fir.Shape.ParamsOk fs ps σs →
      Sem.Forall2 (RawW.ValRepOk cert rep) σs vs →
      (∀ y v, env.get? y = some v → Own.Plain.ImmVal v → RawW.ValRepOk cert rep (fs.var y) v) →
      ∀ y v, (Own.bindAll env ps vs).get? y = some v → Own.Plain.ImmVal v →
        RawW.ValRepOk cert rep (fs.var y) v
  | [], [], [], _, .nil, .nil, himm, y, v, hget, hv => himm y v hget hv
  | p :: ps, _ :: σs, v0 :: vs, env, .cons hps, .cons hv0 hvs, himm, y, v, hget, hv => by
    apply arrShape_bindAll_immRepOk hps hvs (env := env.insert p v0) ?_ y v hget hv
    intro z u hz hu
    rw [Src.NatMap.get?_insert] at hz
    split at hz
    · rename_i heq; subst heq; cases hz; exact hv0
    · exact himm z u hz hu

private theorem arrShape_entry {F : Fir.Program} {H : Own.Heap} {addresses : AddressMap}
    {mem : X86.Memory} {f : Nat} {fd : Fir.Fun} {body : Own.Plain.Code}
    {bs us ds : List Bool} {values : List Own.RVal} {logical : List Fir.Val}
    (hparts : ArrLayoutOkParts F (arrLayoutOf F))
    (hfd : F.fun? f = some fd) (herased : Own.Plain.eraseCode body = fd.body)
    (hvalsOk : Fir.Shape.ValsOk (arrLayoutOf F).cert Fir.Shape.arrEnc
      ((arrLayoutOf F).cert.fn f).params logical)
    (hrepsOk : Sem.Forall2 (RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses mem))
      ((arrLayoutOf F).cert.fn f).params values) :
    ArrShapeState F H addresses mem f
      (Ctx.entryWith (fd.params.map Prod.fst) bs us ds)
      (Fir.bindAll .leaf (fd.params.map Prod.fst) logical)
      (Own.bindAll .leaf (fd.params.map Prod.fst) values) [] [] body := by
  obtain ⟨hpsOk, hbodyOk⟩ := hparts.checked.funs f fd hfd
  have henv0 : Fir.Shape.EnvOk (arrLayoutOf F).cert Fir.Shape.arrEnc ((arrLayoutOf F).cert.fn f)
      (Fir.bindAll .leaf (fd.params.map Prod.fst) logical) :=
    Fir.Proof.Shape.envOk_bindAll (fd.params.map Prod.fst) _ logical .leaf
      (fun _ _ h => by simp [Src.NatMap.get?] at h) hpsOk hvalsOk
  refine {
    codeOk := ⟨(arrLayoutOf F).cert.fn f, FsRefines.refl _, .inl (herased ▸ hbodyOk), henv0⟩
    codeFlows := herased ▸ hparts.flowsOk hfd
    arrCode := herased ▸ hparts.arrCodeOk hfd
    noSwitchRaw := fun x hx => by
      cases hvw : (arrLayoutOf F).varWidth f x with
      | none => rfl
      | some w =>
        have hno := (hparts.varsOk hfd hvw).1
        rw [herased] at hx
        simp [hx] at hno
    envOk := henv0
    envRepOk := fun x v _ hx => by
      have hm : x ∈ fd.params.map Prod.fst :=
        Classical.byContradiction fun hnot => by
          rw [Own.Plain.get_bindAll_untouched .leaf _ values x hnot] at hx
          simp [Src.NatMap.get?] at hx
      exact arrShape_bindAll_repOk hpsOk hrepsOk x v hm hx
    immEnvRepOk := fun x v hx himm =>
      arrShape_bindAll_immRepOk hpsOk hrepsOk
        (fun _ _ h _ => by simp [Src.NatMap.get?] at h) x v hx himm
    joinsOk := fun _ h => nomatch h
    joinsImmRepOk := fun _ h => nomatch h }

/-- Specialization of `Own.Plain.jump_body_refs_with_uniq` that also exposes which variables are
live in the join body (`y ∈ ef.params`, `Γb.isImm y`, or `y ∈ lexd ∧ Γ.avail y`) and lexical
agreement `eo.env.get? c = ρo.get? c` on `lexd`. -/
theorem arr_bindAll_get_entryUniqueParams {y : Fir.Var} :
    ∀ (ρ : Own.Env) (ps : List Fir.Var) (us : List Bool) (vs : List Own.RVal),
      ps.Nodup → vs.length = ps.length → y ∈ Ctx.entryUniqueParams ps us →
      ∃ v, (Own.bindAll ρ ps vs).get? y = some v ∧ v ∈ Own.Plain.selectUniqueVals [] us vs
  | _, [], _, _, _, _, hm => by simp [Ctx.entryUniqueParams] at hm
  | _, _ :: _, [], _, _, _, hm => by simp [Ctx.entryUniqueParams] at hm
  | _, _ :: _, false :: _, [], _, hlen, _ => by simp at hlen
  | _, _ :: _, true :: _, [], _, hlen, _ => by simp at hlen
  | ρ, p :: ps, false :: us, u :: vs, hnd, hlen, hm => by
    simp only [Ctx.entryUniqueParams] at hm
    simp only [Own.bindAll, Own.Plain.selectUniqueVals]
    exact arr_bindAll_get_entryUniqueParams (ρ.insert p u) ps us vs (List.nodup_cons.mp hnd).2
      (by simpa using hlen) hm
  | ρ, p :: ps, true :: us, u :: vs, hnd, hlen, hm => by
    obtain ⟨hpNot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [Ctx.entryUniqueParams, List.mem_cons] at hm
    simp only [Own.bindAll, Own.Plain.selectUniqueVals]
    rcases hm with rfl | hm'
    · refine ⟨u, ?_, List.mem_cons_self⟩
      rw [Own.Plain.get_bindAll_untouched _ _ _ _ hpNot, Src.NatMap.get?_insert_self]
    · obtain ⟨v, hv, hmem⟩ :=
        arr_bindAll_get_entryUniqueParams (ρ.insert p u) ps us vs hnd' (by simpa using hlen) hm'
      exact ⟨v, hv, List.mem_cons_of_mem u hmem⟩

theorem arr_jump_body_refs {functions : Own.Plain.Signatures} {nc : Bool} {H : Own.Heap nc}
    {external : Nat → Nat}
    {live : List Fir.Var} {Γ : Ctx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List Own.RVal}
    {lex : Own.Plain.Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List Own.Plain.JEntry}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {K : Lam.Known} {priv : Nat → Prop}
    {slots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {jUniqs : Own.Plain.JUniq} {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool}
    {jDuns : Own.Plain.JDun}
    (st : Own.Plain.OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {j : Fir.JoinId} {args : List Fir.Arg} {captured : List Fir.Var} {Γ₁ Γ₂ : Ctx} {what : String}
    (hΔ : Δ.get? j = some captured)
    (h1 : (if (jUniqs.getD j []).isEmpty then Γ.takeArgs args
           else Γ.takeOwnedUniqueArgs [] (jUniqs.getD j []) args) = .ok Γ₁)
    (h2 : Γ₁.takeVars captured = .ok Γ₂) (h3 : Γ₂.closed what = .ok ())
    (hdun : Γ.dunArgs (Own.Plain.zipAnd (jUniqs.getD j []) (jDuns.getD j [])) [] args = true)
    {ef : Fir.JEntry} {restf : List Fir.JEntry} (hl : Fir.lookupJ j Jf = some (ef, restf)) :
    ∃ (vs : List Own.RVal) (ws : List Fir.Val) (eo : Own.Plain.JEntry) (resto : List Own.Plain.JEntry),
      Own.evalArgs ρo args = some vs ∧ Fir.evalArgs ρf args = some ws ∧
      vs.length = ws.length ∧ Own.Plain.lookupJ j Jo = some (eo, resto) ∧
      eo.params = ef.params ∧ eo.charged = ef.charged ∧
      Sem.Forall2 (Own.Proof.Den H) vs ws ∧
      (∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true) ∧
      (ws.length = ef.params.length →
        ∃ (Δb : JCtx) (Γb : Ctx) (lexd : List Fir.Var) (lexb : Own.Plain.Joins)
          (owned' : List Own.RVal),
          Own.Plain.OwnedState functions H external (lexd ++ ef.params) Γb
            (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs) owned' lexb Δb
            (ef.after restf) (eo.after resto) borrows uniqs retUniq ctors K priv .leaf []
            jUniqs strictCtor0 duns retDun jDuns ∧
          checkCode Δb Γb eo.body borrows uniqs retUniq ctors K jUniqs strictCtor0 nc
            duns retDun jDuns = .ok () ∧
          Own.Plain.eraseCode eo.body = ef.body ∧
          Own.Plain.scopeOk functions (lexd ++ ef.params) (Own.Plain.stackArities (ef.after restf)) ef.body = true ∧
          Own.Plain.SameRefs owned owned' ∧
          (∀ y, Γb.avail y = true → y ∈ ef.params ∨ Γb.isImm y = true ∨ (y ∈ lexd ∧ Γ.avail y = true)) ∧
          (∀ c, c ∈ lexd → eo.env.get? c = ρo.get? c) ∧
          (∀ c, c ∈ lexd → c ∉ ef.params) ∧
          (∀ p, p ∈ Ctx.entryUniqueParams ef.params (jUniqs.getD j []) → Γb.isUniq p = true) ∧
          ∀ U, ProjNotIn Γb U) := by
  obtain ⟨lexd, captured', older, Δd, Γd, eo, resto, hlo, entry, oview, fview, tail, escope,
    tscope⟩ := st.stack.lookup st.scope hl
  have hid := Own.Plain.Fir.lookupJ_id hl
  have hc : captured' = captured := by
    have := entry.here; rw [hid, hΔ] at this; exact (Option.some.inj this).symm
  subst captured'
  obtain ⟨vs, ws, owned₁, hvs, hws, hds, inv₁, hs₁, hw₁, hUv, havArgs⟩ :=
    Own.Plain.takeOwnedUniqueArgs_jmp_sem st h1
  obtain ⟨cvs, owned₂, hcvs, havail, inv₂, hs₂, hw₂⟩ := Own.Plain.takeVars_sem inv₁ h2
  obtain ⟨toks₂, htok₂, hr₂⟩ := inv₂.roots
  have hnil := Own.Plain.closed_nil htok₂ h3
  subst hnil
  have ho₂ := Own.Plain.EnvRoots.nil_inv hr₂
  subst ho₂
  obtain ⟨skeys, hsk, hsroots⟩ := st.slotRoots
  have hsnil := (hsk.same (hw₂.trans hw₁).rset).closed_nil (Own.Plain.closed_rset h3)
  subst hsnil
  have hsv := Own.Plain.EnvRoots.nil_inv hsroots
  subst hsv
  have hvsNoPriv : ∀ l, priv l → ∀ v ∈ vs, v ≠ .loc l := by
    intro l hl v hv hEq; subst hEq
    have hmemArg : ∀ {as : List Fir.Arg} {us : List Own.RVal},
        Own.evalArgs ρo as = some us → .loc l ∈ us → ∃ y, Fir.Arg.var y ∈ as ∧ ρo.get? y = some (.loc l) := by
      intro as
      induction as with
      | nil => intro us h hm; simp [Own.evalArgs] at h; subst h; cases hm
      | cons a rest ih =>
        intro us h hm
        cases ha : Own.evalArg ρo a with
        | none => simp [Own.evalArgs, ha] at h
        | some u0 =>
          cases hrest : Own.evalArgs ρo rest with
          | none => simp [Own.evalArgs, ha, hrest] at h
          | some us' =>
            simp only [Own.evalArgs, ha, hrest, Option.some.injEq] at h
            subst h
            rcases List.mem_cons.mp hm with rfl | hm'
            · cases a with
              | var y => exact ⟨y, List.mem_cons_self, ha⟩
              | lit _ | erased => simp [Own.evalArg] at ha
            · obtain ⟨y, hy, hget⟩ := ih hrest hm'
              exact ⟨y, List.mem_cons_of_mem _ hy, hget⟩
    obtain ⟨y, hy, hget⟩ := hmemArg hvs hv
    exact st.privNoVar l hl y (havArgs y hy) hget
  refine ⟨vs, ws, eo, resto, hvs, hws, hds.length, hlo, entry.params, entry.charged, hds,
    havArgs, fun hlen => ?_⟩
  let p : Fir.Var → Bool := fun c => !Γd.isImm c
  have hsubC : ∀ c, c ∈ captured → c ∈ lexd := entry.sub
  have hsav : ∀ c, c ∈ lexd → eo.env.get? c = ρo.get? c := oview.agree
  obtain ⟨cvsF, hcF, hsF⟩ := Own.Plain.EnvRoots.filter p hcvs (fun c hc hpc => by
    have hi : Γd.isImm c = true := by simpa [p] using hpc
    obtain ⟨v, _, hv, _, himm, _, _⟩ := entry.imm c hi
    exact ⟨v, by rw [← hsav c (hsubC c hc)]; exact hv, himm⟩)
  have hfilt : ∀ c, c ∈ captured.filter p → c ∈ lexd := fun c hc => hsubC c ((List.mem_filter.mp hc).1)
  have hnlex : lexd.Nodup := oview.captured_nodup
  have hfreshF : Own.Plain.fresh (captured.filter p) ef.params = true :=
    Own.Plain.fresh_mono escope.1 hfilt
  have hnodupE : (Γd.entered captured ef.params).Nodup :=
    Own.Plain.fresh_nodup_append (entry.nodup.filter p) hfreshF
  have hcF' : Own.Plain.EnvRoots eo.env (captured.filter p) cvsF :=
    hcF.congr (fun c hc => hsav c (hfilt c hc))
  have hvlen : vs.length = ef.params.length := hds.length.trans hlen
  have hroots : Own.Plain.EnvRoots (Own.bindAll eo.env eo.params vs)
      (Γd.entered captured ef.params) (cvsF ++ vs) := by
    rw [entry.params]; exact hcF'.bindAll ef.params vs hvlen hfreshF
  have hrefs : Own.Plain.SameRefs owned (cvsF ++ vs) := by
    have h0 : Own.Plain.SameRefs owned (vs ++ cvsF) :=
      hs₁.trans (Own.Plain.SameRefs.append (Own.Plain.SameRefs.refl vs) (hs₂.trans (by simpa using hsF)))
    exact h0.trans (Own.Plain.SameRefs.comm vs cvsF)
  have hbal : Balance H external ((cvsF ++ vs) ++ []) := by
    simpa using hrefs.balance (by simpa using st.counts)
  have hdenF : Own.Plain.EnvDen H (captured.filter p) ef.env eo.env := by
    intro c hc
    have hcC : c ∈ captured := (List.mem_filter.mp hc).1
    obtain ⟨v, w, hv, hw, hd⟩ := inv₁.den c (havail c hcC)
    exact ⟨v, w, by rw [hsav c (hsubC c hcC)]; exact hv, by rw [fview c (hsubC c hcC)]; exact hw, hd⟩
  have hdenB := hdenF.bindAll ef.params hds hvlen
  have hbody : ∀ x, x ∈ lexd → (Own.bindAll eo.env eo.params vs).get? x = eo.env.get? x ∧
      (Fir.bindAll ef.env ef.params ws).get? x = ef.env.get? x := by
    intro x hx
    have hnp : x ∉ ef.params := Own.Plain.fresh_avoids escope.1 hx
    refine ⟨?_, Fir.Proof.bindAll_get_notin hnp⟩
    rw [entry.params]; exact Own.Plain.get_bindAll_untouched eo.env ef.params vs x hnp
  let us := jUniqs.getD ef.id []
  let ds := jDuns.getD ef.id []
  have hus_eq : us = jUniqs.getD j [] := by simp [us, hid]
  have hds_eq : ds = jDuns.getD j [] := by simp [ds, hid]
  have htokB : Ctx.Tokens (Γd.enterWith captured ef.params us ds) (Γd.entered captured ef.params) :=
    Ctx.Tokens.ofList hnodupE _ rfl rfl
  have hown : ∀ y, (Γd.enterWith captured ef.params us ds).own.contains y = true →
      y ∈ Γd.entered captured ef.params := fun y hy => Ctx.ownHas_ofList hnodupE hy
  have hbrwB : ∀ y, (Γd.enterWith captured ef.params us ds).brw.get? y = none := fun _ => rfl
  have hbindParamMem : ∀ y v, y ∈ ef.params → (Own.bindAll eo.env ef.params vs).get? y = some v →
      v ∈ vs := by
    intro y v hy hv
    have hget : ∀ (ρ : Own.Env) (ps : List Fir.Var) (vals : List Own.RVal),
        vals.length = ps.length → y ∈ ps → (Own.bindAll ρ ps vals).get? y = some v → v ∈ vals := by
      intro ρ ps
      induction ps generalizing ρ with
      | nil => intro _ _ hm; cases hm
      | cons q qs ih =>
        intro vals hlen' hm hv'
        cases vals with
        | nil => simp at hlen'
        | cons u us =>
          by_cases hq : y ∈ qs
          · exact List.mem_cons_of_mem _ (ih (ρ.insert q u) us (by simpa using hlen') hq hv')
          · rcases List.mem_cons.mp hm with rfl | hq'
            · simp only [Own.bindAll] at hv'
              rw [Own.Plain.get_bindAll_untouched _ _ _ _ hq, Src.NatMap.get?_insert_self] at hv'
              cases hv'; exact List.mem_cons_self
            · exact absurd hq' hq
    exact hget eo.env ef.params vs hvlen hy hv
  have hnodupAll := Own.Plain.fresh_nodup_append hnlex escope.1
  have hpsNodup : ef.params.Nodup := (List.nodup_append.mp hnodupAll).2.1
  refine ⟨_, Γd.enterWith captured ef.params us ds, lexd, _, cvsF ++ vs,
    ⟨fun y hy => ?_, ⟨_, htokB, hroots⟩, ⟨[], Ctx.SlotKeys.empty rfl, rfl⟩, hbal,
      fun y hy => ?_, hnodupAll, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
      fun y e hy => ?_, fun y key hc => by simp [Ctx.enterWith, Src.NatMap.get?] at hc,
      fun v y key idx hp => by simp [Ctx.enterWith, Src.NatMap.get?] at hp,
      fun y key _ hc => by simp [Ctx.enterWith, Src.NatMap.get?] at hc,
      fun v y key idx _ _ hp => by simp [Ctx.enterWith, Src.NatMap.get?] at hp,
      fun y hy => ?_, fun s cls u hrs => by simp [Ctx.enterWith, Src.NatMap.get?] at hrs,
      st.privClosed, fun l hl y hy => ?_,
      fun _ _ s hs => by simp [Ctx.enterWith, Src.NatMap.contains, Src.NatMap.get?] at hs,
      entry.after_stack tail hnlex escope.1 vs ws, Own.Plain.StackScope.after escope tscope,
      fun y hy => Own.Plain.Ctx.enterWith_dunSubUniq hy,
      fun y hy => by
        simp only [Ctx.isDun, Ctx.enterWith, Ctx.contains_foldl_insert_unit,
          Own.Plain.contains_interSet, Bool.and_eq_true] at hy
        rcases hy with ⟨hi, hu⟩ | hparam
        · obtain ⟨v, _, hv, _, _, himmU, _⟩ := entry.imm y hi
          exact ⟨v, by rw [(hbody y (entry.immIn y hi)).1]; exact hv,
            Own.Plain.DunVal.of_immUniq (himmU hu)⟩
        · obtain ⟨v, hv, hvD⟩ := arr_bindAll_get_entryUniqueParams eo.env ef.params
            (Own.Plain.zipAnd us ds) vs hpsNodup hvlen hparam
          rw [hus_eq, hds_eq] at hvD
          obtain ⟨a, ha, hev⟩ := Own.Plain.Ctx.dunArgs_vals hdun hvs v hvD
          exact ⟨v, by rw [entry.params]; exact hv,
            (st.argDun_val ha hev).sameRefs (fun l => by simpa using hrefs l)⟩⟩,
    entry.typed, entry.erases, by rw [Own.Plain.stackArities_after]; exact escope.2, hrefs,
    ?_, hsav, fun c hc => Own.Plain.fresh_avoids escope.1 hc,
    fun p hp => by
      simp only [Ctx.isUniq, Ctx.enterWith, Ctx.contains_foldl_insert_unit]
      exact Or.inr (hus_eq ▸ hp),
    fun U => ProjNotIn.enterWith Γd captured ef.params us _ U⟩
  · simp only [Ctx.avail_eq, Ctx.borrowed_eq, hbrwB, Bool.or_eq_true, decide_eq_true_eq] at hy
    rcases hy with ((hi | hp) | hb) | hpb
    · obtain ⟨v, w, hv, hw, _, _, hall⟩ := entry.imm y hi
      obtain ⟨h1', h2'⟩ := hbody y (entry.immIn y hi)
      exact ⟨v, w, by rw [h1']; exact hv, by rw [h2']; exact hw, hall H⟩
    · have hm : y ∈ Γd.entered captured ef.params := htokB.mem hp
      rw [entry.params]; exact hdenB y hm
    · simp at hb
    · have hpbΓ : Γ.isPbrw y = true := entry.pbrwSub y hpb
      obtain ⟨v, w, hv, hw, hd⟩ := st.den y (by simp [Ctx.avail_eq, hpbΓ])
      have hlex := entry.pbrwIn y hpb
      obtain ⟨h1', h2'⟩ := hbody y hlex
      exact ⟨v, w, by rw [h1', hsav y hlex]; exact hv, by rw [h2', fview y hlex]; exact hw, hd⟩
  · simp only [Ctx.known_eq, hbrwB, Option.isSome_none, Bool.or_false, Bool.or_eq_true] at hy
    rcases hy with (hi | ho) | hpb
    · exact List.mem_append_left _ (entry.immIn y hi)
    · rcases List.mem_append.mp (hown y ho) with hm | hm
      · exact List.mem_append_left _ (hfilt y hm)
      · exact List.mem_append_right _ hm
    · exact List.mem_append_left _ (entry.pbrwIn y hpb)
  · obtain ⟨v, _, hv, _, himm, _, _⟩ := entry.imm y hy
    exact ⟨v, by rw [(hbody y (entry.immIn y hy)).1]; exact hv, himm⟩
  · simp [Ctx.borrowed_eq, hbrwB] at hy
  · have hpbΓ : Γ.isPbrw y = true := entry.pbrwSub y hy
    obtain ⟨v, hv, hreach⟩ := st.pbrwOk y hpbΓ
    have hlex := entry.pbrwIn y hy
    exact ⟨v, by rw [(hbody y hlex).1, hsav y hlex]; exact hv, hreach⟩
  · simp [hbrwB] at hy
  · simp only [Ctx.isUniq, Ctx.enterWith, Ctx.contains_foldl_insert_unit, Own.Plain.contains_interSet,
      Bool.and_eq_true] at hy
    rcases hy with ⟨hi, hu⟩ | hparam
    · obtain ⟨v, _, hv, _, _, himmU, _⟩ := entry.imm y hi
      exact ⟨(fun hc => by simp only [Ctx.isImm, Ctx.enterWith] at hc; rw [hi] at hc; cases hc),
        v, by rw [(hbody y (entry.immIn y hi)).1]; exact hv, (himmU hu).toUniqVal⟩
    · have hyP : y ∈ ef.params := Ctx.entryUniqueParams_mem hparam
      have hyNotLex : y ∉ lexd := fun hx => Own.Plain.fresh_avoids escope.1 hx hyP
      have hyNotPbrw : (Γd.enterWith captured ef.params us ds).isPbrw y = false := by
        cases hpb : Γd.isPbrw y with
        | false => exact hpb
        | true => exact absurd (entry.pbrwIn y hpb) hyNotLex
      have hyTok : (Γd.enterWith captured ef.params us ds).tokens y = 1 := by
        rw [← htokB.count y]
        have hm : y ∈ Γd.entered captured ef.params := List.mem_append_right _ hyP
        have := Ctx.count_nodup hnodupE (y := y)
        simpa [hm] using this
      obtain ⟨v, hv, hvU⟩ := arr_bindAll_get_entryUniqueParams eo.env ef.params us vs hpsNodup hvlen hparam
      rw [hus_eq] at hvU
      have hvu : Own.Plain.UniqVal ctors H external ((cvsF ++ vs) ++ []) v strictCtor0 :=
        (hUv v hvU).sameRefs (fun l => by simpa using hrefs l)
      refine ⟨fun _ => ⟨hyTok, hyNotPbrw⟩, v, ?_, hvu⟩
      rw [entry.params]; exact hv
  · simp only [Ctx.avail_eq, Ctx.borrowed_eq, hbrwB, Bool.or_eq_true, decide_eq_true_eq] at hy
    rcases hy with ((hi | hp) | hb) | hpb
    · obtain ⟨v, _, hv, _, himm, _, _⟩ := entry.imm y hi
      rw [(hbody y (entry.immIn y hi)).1, hv]
      intro hEq; cases hEq; exact himm l rfl
    · have hm : y ∈ Γd.entered captured ef.params := htokB.mem hp
      rcases List.mem_append.mp hm with hm' | hm'
      · have hcC : y ∈ captured := (List.mem_filter.mp hm').1
        rw [(hbody y (hfilt y hm')).1, hsav y (hfilt y hm')]
        exact st.privNoVar l hl y (hw₁.avail (havail y hcC))
      · intro hEq
        rw [entry.params] at hEq
        exact hvsNoPriv l hl (.loc l) (hbindParamMem y (.loc l) hm' hEq) rfl
    · simp at hb
    · have hpbΓ : Γ.isPbrw y = true := entry.pbrwSub y hpb
      have hlex := entry.pbrwIn y hpb
      rw [(hbody y hlex).1, hsav y hlex]
      exact st.privNoVar l hl y (by simp [Ctx.avail_eq, hpbΓ])
  · intro y hy
    simp only [Ctx.avail_eq, Ctx.borrowed_eq, hbrwB, Bool.or_eq_true, decide_eq_true_eq] at hy
    rcases hy with ((hi | hp) | hb) | hpb
    · exact .inr (.inl hi)
    · have hm : y ∈ Γd.entered captured ef.params := htokB.mem hp
      rcases List.mem_append.mp hm with hm' | hm'
      · have hcC : y ∈ captured := (List.mem_filter.mp hm').1
        exact .inr (.inr ⟨hfilt y hm', hw₁.avail (havail y hcC)⟩)
      · exact .inl hm'
    · simp at hb
    · have hpbΓ : Γ.isPbrw y = true := entry.pbrwSub y hpb
      exact .inr (.inr ⟨entry.pbrwIn y hpb, by simp [Ctx.avail_eq, hpbΓ]⟩)

/-! ## Section 1: Terminals (`ret`, `trap`) and Join Declaration (`jp`) -/

theorem ArrActivation.return_value
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    (hparts : ArrLayoutOkParts F (arrLayoutOf F))
    {pairs : List (Nat × Cfg.Fun)} {uniqSets : ArrayUniq.ProgramUniqSets}
    (consuming : ArrayNative.consumeAll P (arrLayoutOf F) uniqSets = .ok pairs)
    (functions : Nat → Lir.Func) (main : Nat) {ll : ListLayout}
    {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat} {roots : List Own.RVal}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {jUniqs : Own.Plain.JUniq} {uniqVars : Src.NatSet} {strictCtor0 : Bool}
    {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {arg : Fir.Arg} {sourceFunction : Fir.Fun} {function : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame}
    {memory : X86.Memory} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (before : ArrActivation F P pairs (arrSourceStage P functions main ll) H addresses memory
      external live Γ Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins (.ret arg)
      (funcFirst bodies source.fn sourceFunction) function source target
      borrows uniqs retUniq priv rslots slotVals jUniqs uniqSets uniqVars strictCtor0 duns retDun jDuns)
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (heap : ArrHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists)
    (callers : List Lir.Frame) :
    (∃ value logical after word,
      Own.evalArg ownedEnv arg = some value ∧ Fir.Arg.eval sourceEnv arg = some logical ∧
      Own.Proof.Den H value logical ∧ Balance H external [value] ∧
      ArrHeapState P pairs H addresses memory external [value]
        context base bump limit regionBytes slots lists ∧
      Sem.Star (Lir.semStep (arrSourceStage P functions main ll))
        { mem := memory, ctx := context, stack := target :: callers } 0
        { mem := memory, ctx := context, stack := after :: callers } ∧
      Rt.Proof.RetAt (arrSourceStage P functions main ll) after word ∧
      RawW.SlotValW addresses ((arrLayoutOf F).retWidth source.fn) value word ∧
      Own.Plain.Bounded H.size value ∧
      ArrValueCtorOk (arrTablesOf P pairs) value ∧
      (∀ k, priv k → value ≠ .loc k) ∧
      (retUniq = true → Own.Plain.UniqVal F.ctors H external [value] value strictCtor0) ∧
      (retDun = true → Own.Plain.DeepUniqVal F.ctors H external [value] value strictCtor0) ∧
      Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
        ((arrLayoutOf F).cert.fn source.fn).ret logical ∧
      RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
        ((arrLayoutOf F).cert.fn source.fn).ret value) ∨
    Sem.Fails (Lir.semStep (arrSourceStage P functions main ll))
      { mem := memory, ctx := context, stack := target :: callers } := by
  obtain ⟨hretU, Γ', ht, hcl⟩ := Own.Plain.checkCode_ret before.typed
  have hretD := Own.Plain.checkCode_ret_dun before.typed
  obtain ⟨value, logical, owned₁, ownValue, sourceValue, den, inv₁, refs, hwk⟩ :=
    Own.Plain.takeArg_sem before.owned.takeInv ht
  obtain ⟨toks₁, htok₁, hr₁⟩ := inv₁.roots
  have hnil := Own.Plain.closed_nil htok₁ hcl
  subst hnil
  have ho := Own.Plain.EnvRoots.nil_inv hr₁
  subst ho
  obtain ⟨skeys, hsk, hsr⟩ := before.owned.slotRoots
  have hsnil := (hsk.same hwk.rset).closed_nil (Own.Plain.closed_rset hcl)
  subst hsnil
  have hsv := Own.Plain.EnvRoots.nil_inv hsr
  subst hsv
  have balance : Balance H external [value] := refs.balance (by simpa using before.owned.counts)
  have havArg : ∀ y, arg = .var y → Γ.avail y = true := by
    intro y hy; subst hy
    rcases Own.Plain.Ctx.take_ok ht with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
    · simp [Own.Plain.Ctx.avail_eq, hi]
    · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens_eq, hn]
  have retNoPriv : ∀ k, priv k → value ≠ .loc k := by
    intro k hk hEq; subst hEq
    cases arg with
    | lit _ | erased => simp [Own.evalArg] at ownValue
    | var y => exact before.owned.privNoVar k hk y (havArg y rfl) ownValue
  have uniqRet : retUniq = true → Own.Plain.UniqVal F.ctors H external [value] value strictCtor0 := by
    intro hru
    cases arg with
    | lit _ | erased => simp [Own.evalArg] at ownValue; subst ownValue; trivial
    | var y =>
      obtain ⟨_, u', hu', hvu⟩ := before.owned.uniqOk y (hretU hru y rfl)
      have : u' = value := Option.some.inj (hu'.symm.trans ownValue); subst this
      exact hvu.sameRefs (fun k => by simpa using refs k)
  have dunRet : retDun = true →
      Own.Plain.DeepUniqVal F.ctors H external [value] value strictCtor0 := by
    intro hrd
    cases arg with
    | lit _ | erased =>
      simp only [Own.evalArg, Option.some.injEq] at ownValue; subst ownValue
      exact ⟨trivial, fun _ hr =>
        False.elim (Own.Plain.ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
    | var y =>
      obtain ⟨u', hu', hdu⟩ := before.owned.dunOk y (hretD hrd y rfl)
      have : u' = value := Option.some.inj (hu'.symm.trans ownValue); subst this
      exact hdu.1.sameRefs (fun k => by simpa using refs k)
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
  cases hcodeOk with | ret hargOk =>
  have hretValOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
      ((arrLayoutOf F).cert.fn source.fn).ret logical := by
    rw [← href.retEq]
    exact Fir.Proof.Shape.argSound henvFs hargOk sourceValue
  have hretFlow : Fir.ShapeInfer.flowOkRep (Fir.ShapeInfer.allBoxedTable (arrLayoutOf F).cert)
      (Fir.Shape.argShape ((arrLayoutOf F).cert.fn source.fn) arg)
      ((arrLayoutOf F).cert.fn source.fn).ret = true :=
    before.shape.codeFlows
  have hretRepOk : RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
      ((arrLayoutOf F).cert.fn source.fn).ret value :=
    href.flowOkRep_sound_rep hparts.allBoxedOk
      (by rw [← href.retEq]; exact ShapeLeRep.of_le (arrShape_argOk_le hargOk))
      hretFlow (arrShape_arg_valRepOk before.shape ownValue havArg)
  have hretFit : WantFit ((arrLayoutOf F).retWidth source.fn) value :=
    arrShape_wantFit_ret hparts sourceLookup den hretValOk
  have frameValue := Cfg.Proof.evalArg_sub before.lexical.1 ownValue
  obtain ⟨fd, scopeNames, params, acc, next, supply, lower, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, names, vb, rc, saved⟩ := before.layout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let block : Cfg.Block := { params, body := acc.reverse, term := .ret arg }
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Fun.block?] using layout
  have programSize : P.base.size = F.size :=
    generate_size (checkProgram_parts (checkScopedProgram_parts checked).1).2
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using range
  obtain ⟨original, actual, originalLookup, receipt, consumedLookup⟩ :=
    arrConsumeAll_entry consuming nativeRange
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  have actualEqual : actual = function :=
    Option.some.inj (consumedLookup.symm.trans before.frame.lookup)
  subst actual
  obtain ⟨consumedBody, _, consumedBlock⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  have argLive : Rt.Proof.LiveArg (Rt.Proof.Fused (arrTablesOf P pairs) function) arg :=
    fused_term_live consumedBlock (args := [arg]) (fun x member => by
      simp only [Rt.Proof.otherUses, List.mem_append]
      exact .inr (by simpa [Cfg.Check.termVars] using Rt.Proof.argVars_of_mem member)) arg (by simp)
  have compatible := before.frame.compatible.arg argLive frameValue
  have heap' : ArrHeapState P pairs H addresses memory external [value]
      context base bump limit regionBytes slots lists :=
    ⟨by rw [← holdRoots_sameRefs refs]; simpa using heap.ready, heap.ordered, heap.compatible,
      heap.extent⟩
  obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  have hsrc : { source with rest := [] } = source := by cases source; simp_all
  rw [hsrc] at position
  have hsup := arrChecked_consumed_sup checked range sourceLookup lookup receipt
  have hretEq : (arrRawTablesOf F P pairs).retWidth source.fn = (arrLayoutOf F).retWidth source.fn :=
    arrRawTablesOf_retWidth_lt F P pairs nativeRange
  rcases CursorRaw.ret before.frame.lookup consumedBlock position finished rfl
      before.frame.words before.frame.raws hsup frameValue (hretEq.symm ▸ hretFit)
      before.running memory context callers with returned | failure
  · obtain ⟨after, word, trace, hslot, ret⟩ := returned
    rw [hretEq] at hslot
    exact .inl ⟨value, logical, after, word, ownValue, sourceValue, den, balance, heap', trace,
      ret, hslot, Own.Plain.den_bounded den, compatible, retNoPriv, uniqRet, dunRet, hretValOk,
      hretRepOk⟩
  · exact .inr failure

section Terminals
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {duns : Own.Plain.DunSigs}

/-- **`.ret arg`** on the certified RC array route. -/
theorem arr_physical_return
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (arg : Fir.Arg) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.ret arg) borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  rcases before.return_value admission.scopedProgram admission.arrLayoutParts admission.consuming
      (arrPtrEqSource config F P borrows pairs) main sourceLookup heap callers with success | failure
  · obtain ⟨value, logical, after, word, _, sourceValue, den, balance, afterState, trace, ret,
      represented, bounded, compatible, retNoPriv, uniqRet, dunRet, hretValOk, hretRepOk⟩ := success
    show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins (.ret arg))
      F.ctors retUniq priv _ _ _ _ _
    simp only [Fir.eval_ret, sourceValue, Sem.Result.ofOption]
    let returned : ArrReturned P pairs
        (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H addresses
        external context base limit regionBytes logical F.ctors retUniq priv
        ((arrLayoutOf F).retWidth source.fn) (some memory)
        (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn source.fn).ret))
        (!Own.Plain.mapHasEnsureUnique bodies) retDun := {
      heap := H
      addresses := addresses
      memory := memory
      bump := bump
      slots := slots
      lists := lists
      frame := after
      value := value
      word := word
      den := den
      balance := balance
      state := afterState
      terminator := ret
      represented := represented
      bounded := bounded
      compatible := compatible
      preserved := fun _ _ _ h => h
      reachable := Own.Plain.ReachablePreserved.refl H external
      history := ⟨Nat.le_refl _, fun _ _ => rfl⟩
      privPreserved := Own.Plain.PrivPreserved.refl
      retNoPriv := retNoPriv
      uniqRet := uniqRet
      dunRet := dunRet
      liveBack := LiveBack.refl H
      arrKinds := arrKindsPreserved_refl H addresses memory
      retValOk := hretValOk
      retRepOk := hretRepOk }
    exact .inl ⟨returned, 0, trace⟩
  · exact ArrResultAt.of_fails failure

/-- **`.trap`** on the certified RC array route. -/
theorem arr_physical_trap
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll) :
    ArrPhysicalCode F P config pairs main clock sourceJoins .trap borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins .trap)
    F.ctors retUniq priv _ _ _ _ _
  rw [Fir.eval_trap]
  obtain ⟨fd, scopeNames, params, acc, next, supply, lower, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, names, vb, rc, saved⟩ := before.layout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let block : Cfg.Block := { params, body := acc.reverse, term := .trap }
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Fun.block?] using layout
  have programSize : P.base.size = F.size :=
    generate_size (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using range
  obtain ⟨original, actual, originalLookup, receipt, consumedLookup⟩ :=
    arrConsumeAll_entry admission.consuming nativeRange
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  obtain ⟨body, _, targetBlock⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  have hsrc : { source with rest := [] } = source := by cases source; simp_all
  rw [hsrc] at position
  exact .inl ⟨0, _, .refl _,
    CursorRaw.trap consumedLookup targetBlock position finished rfl before.running memory context callers⟩

/-- **`.jp j params captured rec body cont`** on the certified RC array route. -/
theorem arr_physical_declare {j : Fir.JoinId} {params captured : List Fir.Var} {rec : Bool}
    {body cont : Own.Plain.Code}
    (next : ∀ sourceEnv : Fir.Env,
      ArrPhysicalCode F P config pairs main clock
        ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
           isRec := rec } :: sourceJoins) cont borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins
      (.jp j params captured rec body cont) borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins
      (.jp j params rec (Own.Plain.eraseCode body) (Own.Plain.eraseCode cont)))
    F.ctors retUniq priv _ _ _ _ _
  rw [Fir.eval_jp]
  exact next sourceEnv H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ
    (Δ.insert j captured) sourceEnv ownedEnv roots ((j, live) :: lex) _ sourceFunction function
    source target memory context base bump limit regionBytes slots lists callers sourceLookup
    before.declare heap

end Terminals

/-! ## Section 2: Function Entry Activation (`arr_entry_activation`) -/

/-- The checked body at the signature triple the gate validated: the body checks from the
entry context that marks the deep-unique parameters, under the triple's `duns`, the function's
`retDun` and its join masks. -/
theorem arr_checked_owned_body {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true) {f : Nat} {source : Fir.Fun}
    (sourceLookup : F.fun? f = some source) :
    ∃ body, f < F.size ∧ bodies.get? f = some body ∧ Own.Plain.eraseCode body = source.body ∧
      checkCode .leaf
        (Ctx.entryWith (source.params.map Prod.fst) (borrows.getD f []) (uniqs.getD f ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).1)
        body borrows uniqs (uniqs.getD f ([], false)).2 F.ctors F.known
        ((Own.Plain.ownSigs F bodies borrows uniqs).jUniqs.getD f .leaf)
        (!Own.Plain.mapHasEnsureUnique bodies) false (Own.Plain.ownSigs F bodies borrows uniqs).duns
        ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).2
        ((Own.Plain.ownSigs F bodies borrows uniqs).jDuns.getD f .leaf) = .ok () ∧
      Own.Plain.fresh [] (source.params.map Prod.fst) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (source.params.map Prod.fst)
        (Own.Plain.stackArities []) (Own.Plain.eraseCode body) = true := by
  obtain ⟨body, range, bodyLookup, erased, fresh, scope⟩ :=
    checked_body_shape (nc := false) checked sourceLookup
  obtain ⟨_, _, checkedBodies, _⟩ := checkScopedProgram_ownedParts checked
  obtain ⟨body', bodyLookup', _, typed⟩ := checkedBodies f source range sourceLookup
  have hsame : body' = body := Option.some.inj (bodyLookup'.symm.trans bodyLookup)
  subst hsame
  exact ⟨body', range, bodyLookup, erased, typed, fresh, scope⟩

/-- Construct the complete source/native `ArrActivation` on function entry under `LowerRaw`. -/
theorem arr_entry_activation {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    (hparts : ArrLayoutOkParts F (arrLayoutOf F))
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (consuming : ArrayNative.consumeAll P (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs) = .ok pairs)
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (main : Nat) {f : Nat} {source : Fir.Fun} (sourceLookup : F.fun? f = some source)
    {H : Own.Heap} {external : Nat → Nat} {addresses : AddressMap} {mem : X86.Memory}
    {priv : Nat → Prop}
    {values : List Own.RVal} {logical : List Fir.Val} {words : List Lir.Word}
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Own.Rc.Balance H external (Own.Plain.selectOwnedVals (borrows.getD f []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD f []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f []) (uniqs.getD f ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD f []) values) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f [])
        (Own.Plain.zipAnd (uniqs.getD f ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).1) values →
      Own.Plain.DunVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD f []) values) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hprivC : Own.Plain.IsoClosed H priv)
    (hprivArgs : ∀ l, priv l → ∀ v, v ∈ values → v ≠ .loc l)
    (represented : RawW.SlotsRelW addresses ((source.params.map Prod.fst).map ((arrLayoutOf F).varWidth f))
      values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (hvalsOk : Fir.Shape.ValsOk (arrLayoutOf F).cert Fir.Shape.arrEnc
      ((arrLayoutOf F).cert.fn f).params logical)
    (hrepsOk : Sem.Forall2 (RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses mem))
      ((arrLayoutOf F).cert.fn f).params values)
    (arity : values.length = source.params.length)
    (sourceCallers : List (Cfg.Frame × Fir.Var)) (context : Lir.Word)
    (callers : List Lir.Frame) (ll : ListLayout := {})
    (hguard : ∀ e, PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e →
      words[e.prefixLen]? ≠ words[e.prefixLen + 1]?) :
    let lp := arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll
    let params := source.params.map Prod.fst
    let bs := borrows.getD f []
    let us := (uniqs.getD f ([], false)).1
    let retU := (uniqs.getD f ([], false)).2
    let S := Own.Plain.ownSigs F bodies borrows uniqs
    let ds := (S.duns.getD f ([], false)).1
    ∃ fd block consumedFd callee targetEnv offset body,
      P.base.fun? f = some fd ∧ fd.blocks[0]? = some block ∧
      Own.Plain.eraseCode body = source.body ∧
      Lir.enter lp f words = some callee ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := callee :: callers } 0
        (Lir.atState mem context f offset 0 targetEnv callers) ∧
      step P (.call f values sourceCallers H) =
        .next (.run {
          fn := f
          blk := 0
          rest := block.body
          env := Own.bindAll .leaf params values } sourceCallers H) true ∧
      ArrActivation F P pairs lp H addresses mem external params (Ctx.entryWith params bs us ds) .leaf
        (Fir.bindAll .leaf params logical) (Own.bindAll .leaf params values)
        (Own.Plain.selectOwnedVals bs values) [] [] []
        body (funcFirst bodies f source) consumedFd
        { fn := f, blk := 0, rest := block.body, env := Own.bindAll .leaf params values }
        { fn := f, label := offset, pos := 0, env := targetEnv }
        borrows uniqs retU priv .leaf []
        ((Own.Plain.ownSigs F bodies borrows uniqs).jUniqs.getD f .leaf)
        (arrUniqSetsOf F bodies borrows uniqs)
        (ArrayUniq.funEntryUniq params bs us)
        (!Own.Plain.mapHasEnsureUnique bodies) S.duns (S.duns.getD f ([], false)).2
        (S.jDuns.getD f .leaf) := by
  dsimp only
  obtain ⟨body, range, bodyLookup, erased, typed, fresh, scope⟩ :=
    arr_checked_owned_body checked sourceLookup
  have generation := (checkProgram_parts (checkScopedProgram_parts checked).1).2
  have rangeP : f < P.base.size := by rw [generate_size generation]; exact range
  obtain ⟨fd, block, lookup, blockLookup, params, length, _, bounds⟩ :=
    checked_entry_block checked range sourceLookup bodyLookup
  have real := functionBounds_params bounds blockLookup
  obtain ⟨original, consumedFd, starts, origLookup, receipt, consumedLookup, targetLookup, layout,
      hung, hrawNe, _, _⟩ :=
    arrSource_ptrEq_layout checked consuming lowered main rangeP ll
  have sameOrig : original = fd := Option.some.inj (origLookup.symm.trans lookup)
  subst original
  obtain ⟨body', bodyRun, entryBlock⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  have wordArity : words.length = block.params.length :=
    represented.length_eq.symm.trans (arity.trans length.symm)
  have hcursorGuard : ∀ pa pb env,
      starts.get? 0 ≠ some 0 →
      (arrPtrEqSource config F P borrows pairs f).blocks[0]? =
        some { term := .br .eq .w64 (.v pa) (.v pb) ⟨1, []⟩ ⟨2, []⟩ } →
      Lir.bindParams {} (arrPtrEqSource config F P borrows pairs f).params words = some env →
      ∃ wa wb, env[pa]? = some wa ∧ env[pb]? = some wb ∧ wa ≠ wb := by
    intro pa pb env hne0 hbr0 hbind
    cases he : PtrEq.lookupEntry (arrPtrEqPlan F borrows) f with
    | none => exact False.elim ((hung he).1 pa pb hne0 hbr0)
    | some e =>
      obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
      obtain ⟨hfid', hpfx', _, _, _, _, _, fd', _, _, _, _, _, _, hfdLkp, hlenFd, _⟩ :=
        PtrEq.buildEntry?_spec hbuild
      have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
      have hfdSame : fd' = source := Option.some.inj ((hcfEq ▸ hfdLkp).symm.trans sourceLookup)
      subst fd'
      have hparamsLen : (arrPtrEqSource config F P borrows pairs f).params.length = e.prefixLen + 2 := by
        obtain ⟨_, _, h1 | h2 | ⟨_, _, _, h3 | h4⟩ | h5⟩ := layout.entry entryBlock
        · rw [h1.2.2, List.length_map, length, hlenFd, hpfx']
        · rw [h2.2.2.2.2.2, length, hlenFd, hpfx']
        · rw [h3.2.2, List.length_map, length, hlenFd, hpfx']
        · rw [h4.2.2.2.2.2, length, hlenFd, hpfx']
        · rw [h5.2.2.2.2.2.1, length, hlenFd, hpfx']
      have hparamsNd : (arrPtrEqSource config F P borrows pairs f).params.Nodup := by
        obtain ⟨_, _, h1 | h2 | ⟨_, _, _, h3 | h4⟩ | h5⟩ := layout.entry entryBlock
        · rw [h1.2.2, params]; exact Own.Plain.fresh_nodup_append List.nodup_nil fresh
        · exact h2.2.2.2.1
        · rw [h3.2.2, params]; exact Own.Plain.fresh_nodup_append List.nodup_nil fresh
        · exact h4.2.2.2.1
        · exact h5.2.2.2.1
      have hrawLen : (arrRawSource config F P pairs f).params.length = e.prefixLen + 2 := by
        have hpEq : (arrPtrEqSource config F P borrows pairs f).params =
            (arrRawSource config F P pairs f).params := by
          simp [arrPtrEqSource, PtrEq.instrumentAtBase, he, PtrEq.instrumentFuncAtBase_params]
        rw [← hpEq]; exact hparamsLen
      obtain ⟨pa', pb', hdropRaw, hpaRaw, hpbRaw⟩ := PtrEq.drop_eq_pair_getElem? hrawLen
      have hinstEq : arrPtrEqSource config F P borrows pairs f =
          PtrEq.instrumentFuncAtBase (layoutOf P) e (arrPtrEqBase config F P pairs f)
            (arrRawSource config F P pairs f) := by
        simp [arrPtrEqSource, PtrEq.instrumentAtBase, he]
      have hnoLoop : PtrEq.isLoopGuard e (arrRawSource config F P pairs f) = false := by
        cases hl : PtrEq.isLoopGuard e (arrRawSource config F P pairs f) with
        | false => rfl
        | true =>
          obtain ⟨h0L, _, _, _⟩ := PtrEq.instrumentFuncAtBase_blocks_getElem?_loop (layoutOf P) e
            (arrPtrEqBase config F P pairs f) (arrRawSource config F P pairs f) hl hdropRaw
          rw [hinstEq] at hbr0
          rw [h0L] at hbr0
          cases hbr0
      obtain ⟨hblk0, _, _⟩ := PtrEq.instrumentFuncAtBase_blocks_getElem? (layoutOf P) e
        (arrPtrEqBase config F P pairs f) (arrRawSource config F P pairs f) hrawNe hdropRaw hnoLoop
      rw [hinstEq] at hbr0
      rw [hblk0, Option.some.injEq] at hbr0
      have hpaEq : pa' = pa := by cases hbr0; rfl
      have hpbEq : pb' = pb := by cases hbr0; rfl
      subst hpaEq hpbEq
      have hwordsLen : words.length = e.prefixLen + 2 := by rw [wordArity, length, hlenFd, hpfx']
      obtain ⟨wa, wb, _, hwa, hwb⟩ := PtrEq.drop_eq_pair_getElem? hwordsLen
      have hpaP : (arrPtrEqSource config F P borrows pairs f).params[e.prefixLen]? = some pa' := by
        rw [hinstEq, PtrEq.instrumentFuncAtBase_params]; exact hpaRaw
      have hpbP : (arrPtrEqSource config F P borrows pairs f).params[e.prefixLen + 1]? = some pb' := by
        rw [hinstEq, PtrEq.instrumentFuncAtBase_params]; exact hpbRaw
      refine ⟨wa, wb, PtrEq.bindParams_getElem?_of_nodup hparamsNd hbind hpaP hwa,
        PtrEq.bindParams_getElem?_of_nodup hparamsNd hbind hpbP hwb, ?_⟩
      intro heq
      exact hguard e he (by rw [hwa, hwb, heq])
  have hloopGuard : LoopGuardAtRaw consumedFd (arrPtrEqSource config F P borrows pairs f)
      { block with body := body' } starts →
      ∀ pfx, words.length = pfx + 2 →
        ∃ wa wb, words[pfx]? = some wa ∧ words[pfx + 1]? = some wb ∧ wa ≠ wb := by
    intro hlg pfx hlenW
    cases he : PtrEq.lookupEntry (arrPtrEqPlan F borrows) f with
    | none => exact False.elim ((hung he).2 consumedFd _ entryBlock hlg)
    | some e =>
      obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
      obtain ⟨hfid', hpfx', _, _, _, _, _, fd', _, _, _, _, _, _, hfdLkp, hlenFd, _⟩ :=
        PtrEq.buildEntry?_spec hbuild
      have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
      have hfdSame : fd' = source := Option.some.inj ((hcfEq ▸ hfdLkp).symm.trans sourceLookup)
      subst fd'
      have hpfxEq : pfx = e.prefixLen := by
        have h1 : words.length = source.params.length := wordArity.trans length
        omega
      subst hpfxEq
      obtain ⟨wa, wb, _, hwa, hwb⟩ := PtrEq.drop_eq_pair_getElem? hlenW
      exact ⟨wa, wb, hwa, hwb, fun hEq => hguard e he (by rw [hwa, hwb, hEq])⟩
  obtain ⟨callee, prior, targetEnv, offset, entered, binding, trace, rawCursor⟩ :=
    CursorRaw.enter consumedLookup targetLookup layout entryBlock
      (Own.bindAll .leaf (block.params.map Prod.fst) values) words wordArity mem context callers
      hcursorGuard hloopGuard
  have hrepBlock : RawW.SlotsRelW addresses ((block.params.map Prod.fst).map ((arrLayoutOf F).varWidth f))
      values words := by
    simpa only [params] using represented
  obtain ⟨afterEnv, hbindAfter, registers, raws⟩ :=
    RawW.slotsW_bindParams (F := Rt.Proof.Fused (arrTablesOf P pairs) consumedFd)
      (bound := funcFirst bodies f source) (source := .leaf) (target := prior)
      FusedWords.empty RawW.RawWordsW.empty hrepBlock (by simpa using length.trans arity.symm) real
  have hEnvEq : afterEnv = targetEnv := Option.some.inj (hbindAfter.symm.trans binding)
  subst afterEnv
  have cursor : ArrConsumedCursor F P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
      { fn := f, blk := 0, rest := block.body,
        env := Own.bindAll .leaf (block.params.map Prod.fst) values }
      { fn := f, label := offset, pos := 0, env := targetEnv }
      (arrUniqSetsOf F bodies borrows uniqs) :=
    ⟨body', bodyRun, rawCursor⟩
  rw [params] at cursor registers raws
  obtain ⟨sourceStep, atEntry⟩ := checked_entry_at checked range sourceLookup bodyLookup
    lookup blockLookup values arity sourceCallers H
  have hshape := arrShape_entry (bs := borrows.getD f []) (us := (uniqs.getD f ([], false)).1)
    (ds := ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).1)
    hparts sourceLookup erased hvalsOk hrepsOk
  refine ⟨fd, block, consumedFd, callee, targetEnv, offset, body, lookup, blockLookup, erased,
    entered, trace, sourceStep, ?_⟩
  refine ⟨Own.Plain.ownedState_entryDun_exact (Own.Plain.signatures F) H external _
      (borrows.getD f []) (uniqs.getD f ([], false)).1
      ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).1 values logical den
      (by simpa using arity)
      fresh balance hbrw borrows uniqs (uniqs.getD f ([], false)).2 F.ctors F.known priv
      (!Own.Plain.mapHasEnsureUnique bodies) huniq hdun hprivC hprivArgs
      ((Own.Plain.ownSigs F bodies borrows uniqs).jUniqs.getD f .leaf)
      (Own.Plain.ownSigs F bodies borrows uniqs).duns
      ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).2
      ((Own.Plain.ownSigs F bodies borrows uniqs).jDuns.getD f .leaf),
    typed, atEntry,
    ⟨consumedLookup, cursor, registers, raws,
      (Own.Plain.envBounded_empty H.size).bindAll _ (Own.Plain.dens_bounded den),
      (ArrFusedCtorOk.empty (arrTablesOf P pairs) _).bindAll _ _ compatible⟩,
    hshape, scope, rfl, ?_, (fun hno => by rw [erased]; exact program_hasToList_fun hno range sourceLookup),
    (fun _ _ h => nomatch h),
    (fun _ hx => Or.inr hx),
    ArrayUniq.collectProgram_sound F bodies borrows uniqs (Own.Plain.ownSigs F bodies borrows uniqs)
      range sourceLookup bodyLookup,
    (fun _ h => nomatch h),
    ⟨_, DropUniq.collectAll_sound F bodies borrows uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs) range sourceLookup bodyLookup⟩,
    (fun _ h => nomatch h),
    ProjNotIn.entryWith _ _ _ _ _, SlotsNonArr.empty⟩
  intro actualBlock actualBlockLookup
  have sameBlock : actualBlock = { block with body := body' } :=
    Option.some.inj (actualBlockLookup.symm.trans entryBlock)
  subst actualBlock
  intro init condition left right fused empty
  have emptyBody : block.body = [] := empty
  rw [emptyBody] at bodyRun
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at bodyRun
  have bodyNil : body' = [] := bodyRun.symm
  obtain ⟨x, op, alts, default, actualBody, _⟩ := Rt.Proof.fusable_some fused
  simp only [bodyNil] at actualBody
  have lengths := congrArg List.length actualBody
  simp at lengths

/-! ## Section 3: Pattern Matching / Case (`arr_case_result`) -/

/-- The reserved `.arr` constructor key has `keyKind = none` under admitted tables. -/
theorem arr_keyKind_arr_none {P : Program} {pairs : List (Nat × Cfg.Fun)}
    (hnoArr : !P.base.ctors.any (·.key == .arr) = true)
    (hnoZ : P.base.known.natZero ≠ some .arr)
    (hnoS : P.base.known.natSucc ≠ some .arr) :
    keyKind (arrTablesOf P pairs) .arr = none := by
  unfold keyKind
  rw [arrTablesOf_known, arrTablesOf_ctors]
  have h1 : (P.base.known.natZero == some .arr) = false := by
    simp [beq_false_of_ne hnoZ]
  have h2 : (P.base.known.natSucc == some .arr) = false := by
    simp [beq_false_of_ne hnoS]
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  unfold Fir.CtorInfo.ofKey
  cases hf : P.base.ctors.find? (·.key == .arr) with
  | none => rfl
  | some c' =>
    exfalso
    have hany : P.base.ctors.any (·.key == .arr) = true :=
      List.any_eq_true.mpr ⟨c', List.mem_of_find?_eq_some hf,
        List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == .arr) hf⟩
    simp [hany] at hnoArr

/-- No admitted switch (with `switchOk` and lowered `switch`) can select the reserved `.arr` key! -/
theorem arr_selectEdge_ne_arr {T : Rt.Lower.Tables} {f : Fir.FunId} {src x : Nat}
    {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st st' : St}
    (hrun : (switch f T src x alts d).run st = .ok ((), st'))
    (harrNone : keyKind T .arr = none)
    (hok : switchOk T alts d = true)
    {key : Key.CtorKey} {e : Cfg.Edge} (hsel : Cfg.selectEdge key alts d = some e) :
    key ≠ .arr := by
  intro heq; subst heq
  simp only [switchOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  obtain ⟨⟨rfl, _⟩, _⟩ := hok
  obtain ⟨q, hq, hqk⟩ := selectEdge_key hsel
  unfold switch at hrun
  obtain ⟨es, st₁, h₁, _⟩ := run_bind hrun
  have hmem : ∀ {as : List (Key.CtorKey × Cfg.Edge)} {bs : List (KeyKind × PEdge)}
      {s₀ s₁ : St}, (as.mapM (switchAlt f T src)).run s₀ = .ok (bs, s₁) →
      ∀ p ∈ as, keyKind T p.1 ≠ none := by
    intro as
    induction as with
    | nil => intro _ _ _ _ _ hm; cases hm
    | cons hd tl ih =>
      intro bs s₀ s₁ hm p hp
      simp only [List.mapM_cons] at hm
      obtain ⟨b0, sm, hhead, hrest⟩ := run_bind hm
      rcases List.mem_cons.mp hp with rfl | htl
      · unfold switchAlt at hhead
        cases hk : keyKind T p.1 with
        | none =>
          rw [hk] at hhead
          exact False.elim (throw_not_ok _ _ (by rw [hhead]; rfl))
        | some kk => intro hc; exact Option.some_ne_none kk hc
      · obtain ⟨bt, sf, htlRun, _⟩ := run_bind hrest
        exact ih htlRun p htl
  have hne := hmem h₁ q hq
  rw [hqk] at hne
  exact hne harrNone

/-- `Dispatches` over `ArrHeapCtorOk` when `key ≠ .arr`, derived directly from `compatible_dispatches`
by masking array cells to `.dead` and stripping fields (which `Accepts` does not inspect). -/
theorem arr_compatible_dispatches {T : Rt.Lower.Tables} {H : Own.Heap}
    {v : Own.RVal} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    {key : Key.CtorKey} {fs : List Own.RVal} {e : Cfg.Edge}
    (hpins : pinsApart T.known = true) (hok : switchOk T alts d = true)
    (hv : ArrValueCtorOk T v) (hheap : ArrHeapCtorOk T H)
    (hac : v.asCtor T.known H = some (key, fs))
    (hsel : Cfg.selectEdge key alts d = some e)
    (hneArr : key ≠ .arr) :
    Dispatches T H v alts := by
  have hvalOk : ValueCtorOk T v := by
    cases v with
    | lit _ | loc _ | erased => trivial
    | ctor0 c =>
      rcases hv with hokC | hArr
      · exact hokC
      · exfalso
        simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at hac
        rw [hArr] at hac; exact hneArr hac.1.symm
  let maskCell : Own.Cell → Own.Cell
    | .dead => .dead
    | .live rc m b =>
      if b.ctor.key == .arr then .dead else .live rc m { ctor := b.ctor, fields := [] }
  let Hmask : Own.Heap := { cells := H.cells.map maskCell }
  have hHmask_cell : ∀ l, Hmask.cell? l = (H.cell? l).map maskCell := by
    intro l; simp [Hmask, Own.Heap.cell?, Array.getElem?_map]
  have hHmask_ok : HeapCtorOk T Hmask := by
    intro l rc m b hc
    rw [hHmask_cell] at hc
    cases h0 : H.cell? l with
    | none => simp [h0] at hc
    | some c0 =>
      rw [h0] at hc
      cases c0 with
      | dead => simp [maskCell] at hc
      | live rc0 m0 b0 =>
        simp only [Option.map_some, maskCell] at hc
        by_cases ha : (b0.ctor.key == .arr) = true
        · simp [ha] at hc
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Own.Cell.live.injEq] at hc
          obtain ⟨rfl, rfl, rfl⟩ := hc
          rcases (hheap l rc0 m0 b0 h0).1 with ⟨hcok, hfl⟩ | ⟨harr, _⟩ | ⟨nb, hnatB, _⟩
          · exact ⟨hcok, hfl, fun _ hu => nomatch hu⟩
          · exfalso; rw [harr] at ha; simp [Fir.arrInfo] at ha
          · exfalso; rw [hnatB] at ha; simp [Own.natBody, Own.natInfo] at ha
  have hacMask : ∃ fs', v.asCtor T.known Hmask = some (key, fs') := by
    cases v with
    | lit l =>
      cases l with
      | str _ => simp [Own.RVal.asCtor] at hac
      | nat n => cases n <;> exact ⟨fs, hac⟩
    | ctor0 _ | erased => exact ⟨fs, hac⟩
    | loc ℓ =>
      simp only [Own.RVal.asCtor] at hac ⊢
      cases h0 : H.cell? ℓ with
      | none => simp [h0] at hac
      | some c0 =>
        cases c0 with
        | dead => simp [h0] at hac
        | live rc m b =>
          simp only [h0, Option.some.injEq, Prod.mk.injEq] at hac
          obtain ⟨rfl, _⟩ := hac
          have hneB : (b.ctor.key == .arr) = false := beq_false_of_ne hneArr
          rw [hHmask_cell, h0]
          exact ⟨[], by simp only [Option.map_some, maskCell, hneB, Bool.false_eq_true, ↓reduceIte]⟩
  obtain ⟨fs', hacM⟩ := hacMask
  have hdisM := compatible_dispatches hpins hok hvalOk hHmask_ok hacM hsel
  have haccIff : ∀ k, Accepts T H k v ↔ Accepts T Hmask k v := by
    intro k
    unfold Accepts
    cases hk : keyKind T k with
    | none => rfl
    | some kk =>
      cases kk with
      | zero | succ | imm _ => rfl
      | cell t =>
        cases v with
        | lit _ | ctor0 _ | erased =>
          constructor <;> (rintro ⟨_, _, _, _, h, _⟩; cases h)
        | loc ℓ =>
          constructor
          · rintro ⟨ℓ', rc, m, b, hEq, hcell, htag⟩
            cases hEq
            have hcell' : H.cell? ℓ = some (.live rc m b) := hcell
            have hneB : (b.ctor.key == .arr) = false := by
              simp only [Own.RVal.asCtor, hcell', Option.some.injEq, Prod.mk.injEq] at hac
              exact beq_false_of_ne (hac.1.symm ▸ hneArr)
            refine ⟨ℓ, rc, m, { ctor := b.ctor, fields := [] }, rfl, ?_, htag⟩
            show Hmask.cell? ℓ = _
            rw [hHmask_cell, hcell']
            simp only [Option.map_some, maskCell, hneB, Bool.false_eq_true, ↓reduceIte]
          · rintro ⟨ℓ', rc, m, b, hEq, hcell, htag⟩
            cases hEq
            have hcell' : Hmask.cell? ℓ = some (.live rc m b) := hcell
            rw [hHmask_cell] at hcell'
            cases h0 : H.cell? ℓ with
            | none => simp [h0] at hcell'
            | some c0 =>
              cases c0 with
              | dead => simp [h0, maskCell] at hcell'
              | live rc0 m0 b0 =>
                simp only [h0, Option.map_some, maskCell] at hcell'
                by_cases ha : (b0.ctor.key == .arr) = true
                · simp [ha] at hcell'
                · simp only [ha, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                    Own.Cell.live.injEq] at hcell'
                  obtain ⟨rfl, rfl, rfl⟩ := hcell'
                  exact ⟨ℓ, rc0, m0, b0, rfl, h0, htag⟩
  refine ⟨hdisM.1, fun p hp c fs0 hac0 => ?_⟩
  rw [hac] at hac0
  simp only [Option.some.injEq, Prod.mk.injEq] at hac0
  obtain ⟨rfl, _⟩ := hac0
  rw [haccIff p.1]
  exact hdisM.2 p hp key fs' hacM

/-- Switch dispatch for a dynamic `.loc ℓ` scrutinee over `UnifiedAllocatorReady`. -/
theorem arr_dynamic_switch {T : Rt.Lower.Tables} {f : Fir.FunId} {lp : Lir.Program} {fn : Nat} {F : Lir.Func}
    {off : Nat} {starts : Src.NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {src x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st st' stF : St}
    (hrun : (switch f T src x alts d).run st = .ok ((), st')) (hl : Labels st) (ho : Open st)
    (hg : Grows st' stF) (hC : Ext C stF)
    {addresses : AddressMap} {H : Own.Heap} {ctx base bump limit : Lir.Word} {mem : X86.Memory}
    {external : Nat → Nat} {slots : List Slot} {lists : Nat → List Lir.Word}
    {rest : List Lir.Frame} {D : Nat → Prop} {sup : Nat} {ρ : Own.Env} {ρl : Lir.Env}
    (hready : UnifiedAllocatorReady H addresses mem external ctx base bump limit slots lists)
    (hρ : FusedWords addresses D sup ρ ρl) (hsup : sup ≤ st.fresh) (hxD : ¬ D x)
    {ℓ : Nat} (hv : ρ.get? x = some (.loc ℓ)) {c : Key.CtorKey} {fs : List Own.RVal}
    (hac : (Own.RVal.loc ℓ).asCtor T.known H = some (c, fs))
    {e : Cfg.Edge} (hsel : Cfg.selectEdge c alts d = some e)
    (hdis : Dispatches T H (.loc ℓ) alts) (hneArr : c ≠ .arr) :
    ∃ pe le ρl', EdgeOk C f T e pe ∧ e.back = decide (e.target ≤ src) ∧
      resolveEdge f off starts pe = .ok le ∧
      ReachesEdge lp fn F mem ctx rest (off + st.cur)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) le ρl' ∧
      FusedWords addresses D sup ρ ρl' ∧ ∀ y, y < sup → ρl'[y]? = ρl[y]? := by
  obtain ⟨wx, hrel, hwx⟩ := hρ.word hv hxD
  unfold switch at hrun
  obtain ⟨es, st₁, h₁, h₂⟩ := run_bind hrun
  obtain ⟨dd, st₂, h₃, h₄⟩ := run_bind h₂
  obtain ⟨hg₁, hl₁, hc₁, ha₁, -, hf₁, ho₁, hrel₁⟩ := alts_run (mapM_run h₁) hl
  obtain ⟨hg₂, hl₂, hc₂, ha₂, -, hf₂, ho₂, hdd⟩ := dflt_run h₃ hl₁
  have ho₂' := ho₂ (ho₁ ho)
  have hcur : st₂.cur = st.cur := hc₂.trans hc₁
  have hacc : st₂.acc = st.acc := ha₂.trans ha₁
  have hfresh : st₂.fresh = st.fresh := hf₂.trans hf₁
  rw [← hcur, ← hacc]
  have hR : ∀ p q, AltIn C f T src alts es p q →
      EdgeOk C f T p.2 q.2 ∧ p.2.back = decide (p.2.target ≤ src) :=
    fun p q h => ⟨h.1.2.1, h.1.2.2⟩
  dsimp only at h₄
  split at h₄
  · rename_i hnats
    obtain ⟨hall, h₆⟩ : ((es.filter (·.1.isNat)).length == es.length) = true ∧
        (natSwitch x es dd).run st₂ = .ok ((), st') := by
      split at h₄
      · exact ⟨by assumption, h₄⟩
      · exfalso
        obtain ⟨_, s, h₅, -⟩ := run_bind h₄
        exact throw_not_ok _ _ (by rw [h₅]; rfl)
    obtain ⟨t, rfl⟩ := natSwitch_grows h₆
    have hgF : Grows st₁ stF := (hg₂.trans (grows_close ho₂' t)).trans hg
    have hallNat : ∀ q ∈ es, q.1.isNat = true := by
      have h' : ∀ (a : KeyKind) (b : PEdge), (a, b) ∈ es → a.isNat = true := by simpa using hall
      intro q hq; exact h' q.1 q.2 hq
    obtain ⟨q₀, hq₀⟩ : ∃ q, q ∈ es := by
      cases es with
      | nil => simp at hnats
      | cons q _ => exact ⟨q, by simp⟩
    obtain ⟨p₀, hp₀, hpq₀⟩ := (hrel₁ hgF hC).exists_left hq₀
    obtain ⟨n, impossible⟩ := hdis.1 p₀ hp₀ (by rw [hpq₀.1]; simp [hallNat q₀ hq₀])
    cases impossible
  · rename_i hnats
    have hnone : ∀ q ∈ es, q.1.isNat = false := by
      intro q hq
      cases hqn : q.1.isNat
      · rfl
      · exfalso; apply hnats
        simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff]
        exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hq, hqn⟩)
    have hg₂F : Grows st₂ stF := (tagSwitch_grows h₄ hl₂ ho₂').trans hg
    have hgF : Grows st₁ stF := hg₂.trans hg₂F
    have hrelM : ListRel (AltIn C f T src alts es) alts es := ListRel.with_mem (hrel₁ hgF hC)
    have hddF := hdd hg₂F hC
    simp only [Own.RVal.asCtor, Own.Heap.cell?] at hac
    split at hac
    · rename_i rc mode b hcell
      simp only [Option.some.injEq, Prod.mk.injEq] at hac
      obtain ⟨rfl, -⟩ := hac
      have hcell' : H.cell? ℓ = some (.live rc mode b) := hcell
      obtain ⟨rfl, _⟩ := hready.idle.placed ℓ rc mode b hcell'
      obtain ⟨_, slot, _, _, placed, hlc⟩ := hready.idle.live_slot hcell'
      have equal : slot.address = wx := Option.some.inj (placed.symm.trans hrel)
      cases hlc with
      | nat _ _ _ _ _ hnc => cases hnc
      | arr hctorArr _ _ _ _ _ =>
        exfalso; exact hneArr (by rw [hctorArr]; rfl)
      | ctor _ _ hcellAt =>
        rw [equal] at hcellAt
        have heven := live_pointer_even hcellAt
        have htag := live_tag_read hcellAt
        obtain ⟨pe, hpick, hok, hb⟩ : ∃ pe, (if cellTests es = [] then chainOrPick wx (immTests es) dd
            else chainOrPick (UInt64.ofNat b.ctor.tag) (cellTests es) dd) = some pe ∧ EdgeOk C f T e pe ∧
            e.back = decide (e.target ≤ src) := by
          by_cases hce : cellTests es = []
          · simp only [hce, ↓reduceIte]
            have hnoCell : ∀ q ∈ es, cellTest q = none := List.filterMap_eq_nil_iff.1 hce
            refine pick_tests hR (link_tests (g := immTest) (fun _ _ _ h => immTest_snd h)
              (fun p q hpq => ?_) hrelM) hddF hsel
            obtain ⟨⟨hk, -, -⟩, hp, hq⟩ := hpq
            constructor
            · rintro ⟨a, pe, hga, ha⟩
              obtain ⟨w, hw, rfl, -⟩ := immTest_some.1 hga
              simp only [immOf, Option.some.injEq] at ha
              subst ha; rw [hw] at hk
              obtain ⟨t, rfl⟩ := keyKind_imm hk
              have := ctor0Word_odd t
              have h0 := and_one_toNat (ctor0Word t)
              rw [heven] at h0; simp at h0; omega
            · intro hpc
              have hAcc := (hdis.2 p hp b.ctor.key b.fields (by simp [Own.RVal.asCtor, Own.Heap.cell?, hcell])).2 hpc
              obtain ⟨k, e'⟩ := q
              cases k with
              | imm w => simp only at hk; simp only [Accepts, hk, valWord] at hAcc; cases hAcc
              | cell t => exact absurd (hnoCell _ hq) (by simp [cellTest])
              | zero => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
              | succ => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
          · simp only [hce, ↓reduceIte]
            refine pick_tests hR (link_tests (g := cellTest) (fun _ _ _ h => cellTest_snd h)
              (fun p q hpq => ?_) hrelM) hddF hsel
            obtain ⟨⟨hk, -, -⟩, hp, hq⟩ := hpq
            have hiff := hdis.2 p hp b.ctor.key b.fields (by simp [Own.RVal.asCtor, Own.Heap.cell?, hcell])
            rw [← hiff]
            obtain ⟨k, e'⟩ := q
            simp only at hk
            cases k with
            | cell t =>
              simp only [Accepts, hk]
              constructor
              · rintro ⟨a, pe, hga, ha⟩
                obtain ⟨t', ht', rfl, -⟩ := cellTest_some.1 hga
                cases ht'; simp only [immOf, Option.some.injEq] at ha
                exact ⟨ℓ, rc, .dyn, b, rfl, hcell, ha.symm⟩
              · rintro ⟨ℓ', rc', mode', b', hℓ, hcell', htag'⟩
                cases hℓ; rw [hcell] at hcell'; cases hcell'
                exact ⟨_, _, rfl, by simp [immOf, htag']⟩
            | imm w =>
              simp only [Accepts, hk, valWord]
              constructor
              · rintro ⟨a, pe, hga, -⟩; simp [cellTest] at hga
              · intro h; cases h
            | zero => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
            | succ => exact absurd (hnone _ hq) (by simp [KeyKind.isNat])
        obtain ⟨le, ρl', hle, hρl', hr⟩ := tagSwitch_even (mem := mem) (ctx := ctx) (rest := rest)
          hF hH h₄ hl₂ ho₂' hg hC hwx heven htag hpick
        refine ⟨pe, le, ρl', hok, hb, hle, hr, ?_⟩
        rcases hρl' with rfl | rfl
        · exact ⟨hρ, fun _ _ => rfl⟩
        · exact ⟨hρ.marker (hfresh ▸ hsup) _, fun y hy =>
            Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (hfresh ▸ hsup)))⟩
    · cases hac

/-- Read switch checks from `Rt.checkSwitches P.base = .ok ()` for `arrTablesOf P pairs`. -/
theorem arr_admitted_switch_checks {P : Program} (pairs : List (Nat × Cfg.Fun))
    (accepted : Rt.checkSwitches P.base = .ok ())
    {f label x : Nat} {function : Cfg.Fun} {block : Cfg.Block}
    (functionLookup : P.base.fun? f = some function)
    (blockLookup : function.blocks[label]? = some block)
    {alts : List (Key.CtorKey × Cfg.Edge)} {default : Option Cfg.Edge}
    (terminator : block.term = .switch x alts default) :
    pinsApart (arrTablesOf P pairs).known = true ∧
      switchOk (arrTablesOf P pairs) alts default = true := by
  have checked := checkSwitches_ok accepted
  simp only [switchesOk, Bool.and_eq_true, List.all_eq_true] at checked
  have selected := checked.2 _ (Src.NatMap.mem_toList functionLookup)
    block (List.mem_of_getElem? blockLookup)
  simp only [blockSwitchOk, terminator] at selected
  have hkk : ∀ k, keyKind (arrTablesOf P pairs) k = keyKind (Rt.Lower.tables P.base) k := fun k => by
    simp [keyKind, arrTablesOf_known, arrTablesOf_ctors, Rt.Lower.tables]
  have distinct : ∀ alternatives, testsDistinct (arrTablesOf P pairs) alternatives =
      testsDistinct (Rt.Lower.tables P.base) alternatives := by
    intro alternatives
    induction alternatives with
    | nil => rfl
    | cons head tail ih =>
      simp only [testsDistinct, ih, altTest, hkk]
  have natural : ∀ key, natAlt (arrTablesOf P pairs) key =
      natAlt (Rt.Lower.tables P.base) key := fun k => by
    simp [natAlt, hkk]
  refine ⟨by simpa [arrTablesOf_known] using checked.1, ?_⟩
  simpa only [switchOk, distinct, natural] using selected

private theorem armEdges_args_nil (alts : List Own.Alt) :
    ∀ (next : Nat) (ke : Key.CtorKey × Cfg.Edge),
      ke ∈ Cfg.Lower.armEdges next alts → ke.2.args = [] := by
  induction alts with
  | nil => intro _ _ hm; cases hm
  | cons a rest ih =>
    cases a with
    | mk _ body =>
      intro next ke hm
      simp only [Cfg.Lower.armEdges, List.mem_cons] at hm
      rcases hm with rfl | hm'
      · rfl
      · exact ih _ ke hm'

private theorem armEdges_skeletonAlts_keys (n first : Nat) (ctors : List Lam.CtorInfo)
    (sb : Nat) (alts : List Own.Plain.Alt) (next : Nat) :
    (Cfg.Lower.armEdges next (skeletonAlts n first alts ctors sb)).map Prod.fst =
      (Own.Plain.eraseAlts alts).map (·.key) := by
  induction alts generalizing first next with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | mk key body =>
      simp only [skeletonAlts, Own.Plain.eraseAlts, Cfg.Lower.armEdges, List.map_cons]
      exact congrArg (key :: ·) (ih _ _)

/-- Enter the selected branch of a `case` on the certified RC array route (via `CursorRaw.switch_step`). -/
theorem arr_case_entry {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {uniqSets : ArrayUniq.ProgramUniqSets}
    (consuming : ArrayNative.consumeAll P (arrLayoutOf F) uniqSets = .ok pairs)
    (switches : Rt.checkSwitches P.base = .ok ())
    (hnoArr : !P.base.ctors.any (·.key == .arr) = true)
    (hnoZ : P.base.known.natZero ≠ some .arr)
    (hnoS : P.base.known.natSucc ≠ some .arr)
    {source : Cfg.Frame} {target : Lir.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {x : Fir.Var} {alts : List Own.Plain.Alt} {default : Option Own.Plain.Code}
    {key : Key.CtorKey} {body : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (sourceState : At F P source ρ saved (.case x alts default) rslots)
    (selected : ownCase key alts default = some body)
    (hxOk : (arrLayoutOf F).varWidth source.fn x = none ∨
      ((arrTablesOf P pairs).known.natZero ≠ (arrTablesOf P pairs).known.natSucc ∧
        Own.Plain.eraseAlts alts ≠ [] ∧
        ∀ a ∈ Own.Plain.eraseAlts alts,
          (arrTablesOf P pairs).known.natZero = some a.key ∨
          (arrTablesOf P pairs).known.natSucc = some a.key))
    {addresses : AddressMap} {H : Own.Heap} {bound : Nat} {function : Cfg.Fun}
    (frame : ArrFrameState F P pairs lp addresses H.size bound function source target uniqSets)
    (range : source.fn < P.base.size) (real : bound ≤ supOf function)
    (done : ∀ block, function.blocks[source.blk]? = some block →
      FusedDone (arrTablesOf P pairs) function block source)
    {value : Own.RVal} (lookup : ρ.get? x = some value) {fields : List Own.RVal}
    (constructor : value.asCtor (arrTablesOf P pairs).known H = some (key, fields))
    {mem : X86.Memory} {context base bump limit : Lir.Word} {external : Nat → Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (compatibleHeap : ArrHeapCtorOk (arrTablesOf P pairs) H)
    (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ after final cost,
      At F P after ρ saved body rslots ∧
      ArrFrameState F P pairs lp addresses H.size bound function after final uniqSets ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        { mem, ctx := context, stack := final :: callers } ∧
      final.dsts = [] ∧ after.fn = source.fn ∧
      (∀ block, function.blocks[after.blk]? = some block →
        FusedDone (arrTablesOf P pairs) function block after)) ∨
    Sem.Fails (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } := by
  have lexical : EnvSub ρ source.env := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := sourceState
    exact sub
  obtain ⟨fd, block, edges, fallback, edge, targetBlock, sourceLookup, blockLookup,
    finished, terminal, choice, noArgs, forward, targetLookup, noParams, enteredLayout⟩ :=
    case_layout sourceState selected
  have hswitchEdges : (∀ ke ∈ edges, ke.2.args = []) ∧
      edges.map Prod.fst = (Own.Plain.eraseAlts alts).map (·.key) := by
    obtain ⟨fd0, scope0, ps0, acc0, next0, first0, lo0, sb0, lkp0, _, lay0, _⟩ := sourceState
    have hfdEq : fd0 = fd := Option.some.inj (lkp0.symm.trans sourceLookup)
    subst fd0
    simp only [skeleton, Cfg.Proof.Impl] at lay0
    let edges0 := Cfg.Lower.armEdges next0 (skeletonAlts P.base.size first0 alts F.ctors sb0)
    let fallback0 := default.map fun _ =>
      ({ target := next0 + Cfg.Lower.countAlts (skeletonAlts P.base.size first0 alts F.ctors sb0) } : Cfg.Edge)
    let block0 : Cfg.Block := { params := ps0, body := acc0.reverse, term := .switch x edges0 fallback0 }
    have h1 : fd.blocks[source.blk]? = some block0 := by
      cases default <;>
        simpa only [Cfg.Fun.block?, Cfg.Proof.caseTerm, skeletonOpt, edges0, fallback0, block0,
          Option.map_none, Option.map_some] using lay0.1
    have hblkEq : block0 = block := Option.some.inj (h1.symm.trans blockLookup)
    have htermEq : block0.term = .switch x edges fallback := hblkEq ▸ terminal
    simp only [block0, Cfg.Term.switch.injEq] at htermEq
    rw [← htermEq.2.1]
    exact ⟨armEdges_args_nil _ next0, armEdges_skeletonAlts_keys _ _ _ _ _ next0⟩
  have hdNil : ∀ e', fallback = some e' → e'.args = [] := by
    obtain ⟨fd0, scope0, ps0, acc0, next0, first0, lo0, sb0, lkp0, _, lay0, _⟩ := sourceState
    have hfdEq : fd0 = fd := Option.some.inj (lkp0.symm.trans sourceLookup)
    subst fd0
    simp only [skeleton, Cfg.Proof.Impl] at lay0
    let edges0 := Cfg.Lower.armEdges next0 (skeletonAlts P.base.size first0 alts F.ctors sb0)
    let fallback0 := default.map fun _ =>
      ({ target := next0 + Cfg.Lower.countAlts (skeletonAlts P.base.size first0 alts F.ctors sb0) } : Cfg.Edge)
    let block0 : Cfg.Block := { params := ps0, body := acc0.reverse, term := .switch x edges0 fallback0 }
    have h1 : fd.blocks[source.blk]? = some block0 := by
      cases default <;>
        simpa only [Cfg.Fun.block?, Cfg.Proof.caseTerm, skeletonOpt, edges0, fallback0, block0,
          Option.map_none, Option.map_some] using lay0.1
    have hblkEq : block0 = block := Option.some.inj (h1.symm.trans blockLookup)
    have htermEq : block0.term = .switch x edges fallback := hblkEq ▸ terminal
    simp only [block0, Cfg.Term.switch.injEq] at htermEq
    rw [← htermEq.2.2]
    intro e' he'
    cases default with
    | none => simp [fallback0] at he'
    | some _ => simp only [fallback0, Option.map_some, Option.some.injEq] at he'; subst he'; rfl
  have haltsNil := hswitchEdges.1
  have hedgesKeys := hswitchEdges.2
  have hxOkEdges : (arrRawTablesOf F P pairs).varWidth source.fn x = none ∨
      ((arrRawTablesOf F P pairs).base.known.natZero ≠ (arrRawTablesOf F P pairs).base.known.natSucc ∧
        edges ≠ [] ∧
        ∀ ke ∈ edges,
          (arrRawTablesOf F P pairs).base.known.natZero = some ke.1 ∨
          (arrRawTablesOf F P pairs).base.known.natSucc = some ke.1) := by
    rcases hxOk with hnone | ⟨hdisj, hneNil, hnatAlts⟩
    · exact .inl hnone
    · right
      refine ⟨hdisj, ?_, ?_⟩
      · intro hempty; subst hempty
        have : (Own.Plain.eraseAlts alts).map (·.key) = [] := hedgesKeys.symm
        exact hneNil (List.map_eq_nil_iff.mp this)
      · intro ke hke
        have hmemK : ke.1 ∈ (Own.Plain.eraseAlts alts).map (·.key) := by
          rw [← hedgesKeys]; exact List.mem_map.mpr ⟨ke, hke, rfl⟩
        obtain ⟨a, ha, hkeyEq⟩ := List.mem_map.mp hmemK
        rw [← hkeyEq]
        exact hnatAlts a ha
  obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ :=
    arrConsumeAll_entry consuming range
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans sourceLookup)
  subst original
  have actualEqual : actual = function := Option.some.inj (actualLookup.symm.trans frame.lookup)
  subst actual
  obtain ⟨body', _, actualBlockLookup⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  obtain ⟨targetBody, targetMapping, actualTargetLookup⟩ :=
    (arrConsume_function_parts receipt).2.2.2.2.2 targetLookup
  obtain ⟨rest, consumeRest, rawCursor⟩ := frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  have hsrc : { source with rest := [] } = source := by cases source; simp_all
  rw [hsrc] at rawCursor
  obtain ⟨pins, accepted⟩ := arr_admitted_switch_checks pairs switches sourceLookup blockLookup terminal
  rcases CursorRaw.switch_step frame.lookup actualBlockLookup rawCursor finished terminal
      hxOkEdges haltsNil hdNil frame.words frame.raws real (done { block with body := body' } actualBlockLookup)
      (lexical x value lookup) constructor choice actualTargetLookup noParams
      running mem context callers
      (fun {F' starts off chunk state final} hF held hrun hl ho hC hfresh hnotFused hxTagged => by
        have hnotOmit : ¬ RawW.OmitW ((arrLayoutOf F).varWidth source.fn)
            (Fused (arrTablesOf P pairs) function) x := by
          intro hOmit
          rcases hOmit with h1 | h2
          · exact hnotFused h1
          · rw [arrRawTablesOf_varWidth] at hxTagged; rw [hxTagged] at h2; cases h2
        have hneArr : key ≠ .arr :=
          arr_selectEdge_ne_arr hrun (arr_keyKind_arr_none hnoArr hnoZ hnoS) accepted choice
        have hdis : Dispatches (arrTablesOf P pairs) H value edges :=
          arr_compatible_dispatches pins accepted
            (frame.compatible x value (lexical x value lookup) hnotFused)
            compatibleHeap constructor choice hneArr
        by_cases cell : ∃ location, value = .loc location
        · obtain ⟨location, rfl⟩ := cell
          obtain ⟨pe, le, targetEnv, h1, h2, h3, h4, _, h6⟩ :=
            arr_dynamic_switch hF held hrun hl ho (Grows.refl _) hC ready frame.words
              hfresh hnotOmit (lexical x (.loc location) lookup) constructor choice hdis hneArr
          exact ⟨pe, le, targetEnv, h1, h2, h3, h4, h6⟩
        · have hvalOk : ValueCtorOk (arrTablesOf P pairs) value := by
            have hok := frame.compatible x value (lexical x value lookup) hnotFused
            cases value with
            | lit _ | loc _ | erased => trivial
            | ctor0 c =>
              rcases hok with h1 | hArr
              · exact h1
              · exfalso
                simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at constructor
                rw [hArr] at constructor; exact hneArr constructor.1.symm
          obtain ⟨pe, le, targetEnv, h1, h2, h3, h4, _, h6⟩ :=
            scalar_switch hF held hrun hl ho (Grows.refl _) hC frame.words
              hfresh hnotOmit (lexical x value lookup) constructor choice hdis hvalOk
              (fun l eq => cell ⟨l, eq⟩)
          exact ⟨pe, le, targetEnv, h1, h2, h3, h4, h6⟩) with
    ⟨cost, targetEnv, offset, _, trace, nextCursor, nextWords, nextRaws⟩ | failure
  · let after : Cfg.Frame := { source with blk := edge.target, rest := targetBlock.body }
    let final : Lir.Frame := { fn := source.fn, label := offset, pos := 0, env := targetEnv }
    refine .inl ⟨after, final, cost, enteredLayout,
      ⟨frame.lookup, ⟨targetBody, targetMapping, nextCursor⟩, nextWords, nextRaws,
        frame.bounded, frame.compatible⟩,
      trace, rfl, rfl, ?_⟩
    intro consumedTarget foundTarget
    rw [foundTarget] at actualTargetLookup; cases actualTargetLookup
    intro init condition left right fused empty
    have originalEmpty : targetBlock.body = [] := empty
    have actualEmpty : targetBody = [] := by
      simpa only [originalEmpty, List.mapM_nil, pure, Except.pure, Except.ok.injEq] using targetMapping.symm
    obtain ⟨_, _, _, _, nonempty, _⟩ := fusable_some fused
    simp [actualEmpty] at nonempty
  · exact .inr failure

/-- `ownCase_erase` at any deep-uniqueness signatures. -/
private theorem arr_ownCase_erase (x : Fir.Var) (key : Key.CtorKey) {Δ : JCtx} {Γ : Ctx}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {jUniqs : Own.Plain.JUniq} {allowUniqReset natCells : Bool}
    {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun} :
    ∀ (alts : List Own.Plain.Alt) (d : Option Own.Plain.Code),
    Own.Plain.checkAlts Δ Γ x alts borrows uniqs retUniq ctors known jUniqs allowUniqReset
      natCells duns retDun jDuns = .ok () →
    Own.Plain.checkOpt Δ Γ d borrows uniqs retUniq ctors known jUniqs allowUniqReset
      natCells duns retDun jDuns = .ok () →
    ∀ fbody, firCase key (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt d) = some fbody →
    ∃ body Γb, ownCase key alts d = some body ∧ Own.Plain.eraseCode body = fbody ∧
      checkCode Δ Γb body borrows uniqs retUniq ctors known jUniqs allowUniqReset
        natCells duns retDun jDuns = .ok () ∧
      (Γb = Γ ∨ Γb = Γ.setCtor x key)
  | [], none, _, _, fbody, h => by simp [Own.Plain.eraseAlts, Own.Plain.eraseOpt, firCase] at h
  | [], some c, _, ho, fbody, h => by
    simp only [Own.Plain.eraseAlts, Own.Plain.eraseOpt, firCase, Option.some.injEq] at h
    exact ⟨c, Γ, rfl, h, by simpa [Own.Plain.checkOpt] using ho, Or.inl rfl⟩
  | .mk tag b :: rest, d, ha, ho, fbody, h => by
    obtain ⟨tb, tr⟩ := Own.Plain.checkAlts_cons ha
    simp only [Own.Plain.eraseAlts, firCase] at h
    by_cases ht : tag = key
    · subst ht
      simp only [↓reduceIte, Option.some.injEq] at h
      exact ⟨b, Γ.setCtor x tag, by simp [ownCase], h, tb, Or.inr rfl⟩
    · simp only [ht, ↓reduceIte] at h
      obtain ⟨body, Γb, chosen, erased, typed, hΓb⟩ := arr_ownCase_erase x key rest d tr ho fbody h
      exact ⟨body, Γb, by simp [ownCase, ht, chosen], erased, typed, hΓb⟩

private theorem firCase_hasToList {key : Key.CtorKey} {alts : List Fir.Alt} {d : Option Fir.Code}
    {body : Fir.Code}
    (hal : Fir.altsHaveToList alts = false) (hd : Fir.optHasToList d = false)
    (hsel : firCase key alts d = some body) : body.hasToList = false := by
  induction alts with
  | nil =>
    cases d with
    | none => simp [firCase] at hsel
    | some c =>
      simp only [firCase, Option.some.injEq] at hsel
      subst hsel; simpa [Fir.optHasToList] using hd
  | cons a rest ih =>
    cases a with
    | mk k b =>
      simp only [Fir.altsHaveToList, Bool.or_eq_false_iff] at hal
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel; exact hal.1
      · exact ih hal.2 hsel

private theorem firCase_codeOk {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {key : Key.CtorKey} {alts : List Fir.Alt} {d : Option Fir.Code}
    {body : Fir.Code}
    (hal : Fir.Shape.AltsOk F cert fs alts) (hd : Fir.Shape.OptOk F cert fs d)
    (hsel : firCase key alts d = some body) : Fir.Shape.CodeOk F cert fs body := by
  induction alts with
  | nil =>
    cases hd with
    | absent => simp [firCase] at hsel
    | present hc => simp only [firCase, Option.some.injEq] at hsel; subst hsel; exact hc
  | cons a rest ih =>
    cases hal with
    | cons hb hrest =>
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel; exact hb
      · exact ih hrest hsel

private theorem firCase_codeFlows {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {tbl : Array Bool} {fs : Fir.Shape.FunShapes} {key : Key.CtorKey} {alts : List Fir.Alt}
    {d : Option Fir.Code} {body : Fir.Code}
    (hal : Fir.ShapeInfer.altsFlowsData F cert tbl fs alts = true)
    (hd : Fir.ShapeInfer.optFlowsData F cert tbl fs d = true)
    (hsel : firCase key alts d = some body) :
    Fir.ShapeInfer.codeFlowsData F cert tbl fs body = true := by
  induction alts with
  | nil =>
    cases d with
    | none => simp [firCase] at hsel
    | some c =>
      simp only [firCase, Option.some.injEq] at hsel
      subst hsel; simpa [Fir.ShapeInfer.optFlowsData] using hd
  | cons a rest ih =>
    cases a with
    | mk k b =>
      simp only [Fir.ShapeInfer.altsFlowsData, Bool.and_eq_true] at hal
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel; exact hal.1
      · exact ih hal.2 hsel

private theorem firCase_arrCode {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {key : Key.CtorKey} {alts : List Fir.Alt}
    {d : Option Fir.Code} {body : Fir.Code}
    (hal : Raw.arrAltsConsistent F cert fs alts = true)
    (hd : Raw.arrOptConsistent F cert fs d = true)
    (hsel : firCase key alts d = some body) :
    Raw.arrCodeConsistent F cert fs body = true := by
  induction alts with
  | nil =>
    cases d with
    | none => simp [firCase] at hsel
    | some c =>
      simp only [firCase, Option.some.injEq] at hsel
      subst hsel; simpa [Raw.arrOptConsistent] using hd
  | cons a rest ih =>
    cases a with
    | mk k b =>
      simp only [Raw.arrAltsConsistent, Bool.and_eq_true] at hal
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel; exact hal.1
      · exact ih hal.2 hsel

private theorem firCase_codeOkBound {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {fact : Fir.Shape.NatBoundFact}
    {key : Key.CtorKey} {alts : List Fir.Alt} {d : Option Fir.Code} {body : Fir.Code}
    (hal : Fir.Shape.AltsOkBound F cert fs fact alts) (hd : Fir.Shape.OptOk F cert fs d)
    (hsel : firCase key alts d = some body) :
    Fir.Shape.CodeOk F cert fs body ∨
      (fact.matchesKey F.known key = true ∧
        Fir.Shape.CodeOk F cert (fs.refineVar fact.var fact.bound) body) := by
  induction alts with
  | nil =>
    cases hd with
    | absent => simp [firCase] at hsel
    | present hc => simp only [firCase, Option.some.injEq] at hsel; subst hsel; exact .inl hc
  | cons a rest ih =>
    cases a with
    | mk k b =>
      cases hal with
      | cons hb hrest =>
        simp only [firCase] at hsel
        split at hsel
        · rename_i hkeq
          simp only [Option.some.injEq] at hsel; subst hsel; subst hkeq
          cases hm : fact.matchesKey F.known k with
          | false => simp only [hm, Bool.false_eq_true, ↓reduceIte] at hb; exact .inl hb
          | true => simp only [hm, ↓reduceIte] at hb; exact .inr ⟨rfl, hb⟩
        · exact ih hrest hsel

private theorem firCase_nonNatSwitchVars {K : Lam.Known} {key : Key.CtorKey} {alts : List Fir.Alt}
    {d : Option Fir.Code} {body : Fir.Code} (hsel : firCase key alts d = some body)
    {s : Src.NatSet} {y : Nat}
    (hy : (Raw.nonNatSwitchVars K body .leaf).contains y = true) :
    (Raw.nonNatSwitchOpt K d (Raw.nonNatSwitchAlts K alts s)).contains y = true := by
  induction alts generalizing s with
  | nil =>
    cases d with
    | none => simp [firCase] at hsel
    | some c =>
      simp only [firCase, Option.some.injEq] at hsel; subst hsel
      exact nonNatSwitchVars_of_leaf K c s y hy
  | cons a rest ih =>
    cases a with
    | mk k b =>
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel
        exact nonNatSwitchOpt_mono K d _ y
          (nonNatSwitchAlts_mono K rest _ y (nonNatSwitchVars_of_leaf K b s y hy))
      · exact ih hsel

section CaseStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {duns : Own.Plain.DunSigs}

private theorem uniqSetsOk_of_ownCase {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo}
    {jUniqs : Own.Plain.JUniq} {umap : ArrayUniq.UniqSetMap} {U : Src.NatSet}
    {key : Key.CtorKey} {alts : List Own.Plain.Alt} {dflt : Option Own.Plain.Code}
    {body : Own.Plain.Code}
    (hal : ArrayUniq.UniqSetsOkAlts uniqs ctors jUniqs umap U alts)
    (hd : ArrayUniq.UniqSetsOkOpt uniqs ctors jUniqs umap U dflt)
    (hch : ownCase key alts dflt = some body) :
    ArrayUniq.UniqSetsOk uniqs ctors jUniqs umap U body := by
  induction alts with
  | nil =>
    cases dflt with
    | none => simp [ownCase] at hch
    | some c => simp only [ownCase, Option.some.injEq] at hch; subst hch; exact hd
  | cons a rest ih =>
    cases a with | mk k b =>
    simp only [ownCase] at hch
    split at hch
    · cases hch; exact hal.1
    · exact ih hal.2 hch

private theorem uniqDecsOk_of_ownCase {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo}
    {jUniqs : Own.Plain.JUniq} {umap : DropUniq.UniqDecMap} {U : Src.NatSet}
    {x : Fir.Var} {key : Key.CtorKey} {alts : List Own.Plain.Alt} {dflt : Option Own.Plain.Code}
    {body : Own.Plain.Code}
    (h : DropUniq.UniqDecsOkSome uniqs ctors jUniqs umap U (.case x alts dflt))
    (hch : ownCase key alts dflt = some body) :
    DropUniq.UniqDecsOkSome uniqs ctors jUniqs umap U body := by
  obtain ⟨sb, hal, hd⟩ := h.alts
  refine ⟨sb, ?_⟩
  clear h
  induction alts with
  | nil =>
    cases dflt with
    | none => simp [ownCase] at hch
    | some c => simp only [ownCase, Option.some.injEq] at hch; subst hch; exact hd
  | cons a rest ih =>
    cases a with | mk k b =>
    simp only [ownCase] at hch
    split at hch
    · cases hch; exact hal.1
    · exact ih hch hal.2

/-- **`.case x alts dflt`** on the certified RC array route. -/
theorem arr_case_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} {alts : List Own.Plain.Alt} {dflt : Option Own.Plain.Code}
    (next : ∀ body : Own.Plain.Code,
      (Own.Plain.eraseCode body).size < (Own.Plain.eraseCode (.case x alts dflt)).size →
      ArrPhysicalCode F P config pairs main clock sourceJoins body borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.case x alts dflt)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins
    (.case x (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt dflt))) F.ctors retUniq priv _ _ _ _ _
  rw [Fir.eval_case]
  obtain ⟨hneed, typedAlts, typedOpt⟩ := Own.Plain.checkCode_case before.typed
  cases lookup : sourceEnv.get? x with
  | none => simp only [Sem.Result.ofOption, Sem.Result.bind]; trivial
  | some logical =>
    simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
    cases constructor : logical.asCtor F.known with
    | none => trivial
    | some pair =>
      obtain ⟨key, fields⟩ := pair
      simp only []
      rw [firCase_eval]
      cases selected : firCase key (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt dflt) with
      | none => trivial
      | some fbody =>
        simp only []
        obtain ⟨body, Γb, chosen, erased, typed, hΓb⟩ :=
          arr_ownCase_erase x key alts dflt typedAlts typedOpt fbody selected
        have havail := Own.Plain.Ctx.need_avail hneed
        obtain ⟨value, actualLogical, ownedLookup, logicalLookup, den⟩ := before.owned.den x havail
        have equal : actualLogical = logical := Option.some.inj (logicalLookup.symm.trans lookup)
        subst actualLogical
        obtain ⟨ownFields, ownCtor, _⟩ :=
          (Own.Plain.Values.asCtor_den F.known den).1 key fields constructor
        have known : (arrTablesOf P pairs).known = F.known := by
          rw [arrTablesOf_known]
          exact congrArg Own.Tables.known
            (generate_tables (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2)
        have ctor : value.asCtor (arrTablesOf P pairs).known H = some (key, ownFields) := by
          rw [known]; exact ownCtor
        obtain ⟨fd, _, _, _, _, _, _, _, fdLookup, range, _⟩ := before.layout
        have programSize : P.base.size = F.size :=
          generate_size (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
        have nativeRange : source.fn < P.base.size := by simpa only [programSize] using range
        obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ :=
          arrConsumeAll_entry admission.consuming nativeRange
        have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans fdLookup)
        subst original
        have actualEqual : actual = function :=
          Option.some.inj (actualLookup.symm.trans before.frame.lookup)
        subst actual
        have real := arrChecked_consumed_sup admission.scopedProgram range sourceLookup fdLookup receipt
        have hxOk : (arrLayoutOf F).varWidth source.fn x = none ∨
            ((arrTablesOf P pairs).known.natZero ≠ (arrTablesOf P pairs).known.natSucc ∧
              Own.Plain.eraseAlts alts ≠ [] ∧
              ∀ a ∈ Own.Plain.eraseAlts alts,
                (arrTablesOf P pairs).known.natZero = some a.key ∨
                (arrTablesOf P pairs).known.natSucc = some a.key) := by
          by_cases hnat : Raw.isNatCaseAlts F.known (Own.Plain.eraseAlts alts) = true
          · right
            rw [known]
            simp only [Raw.isNatCaseAlts, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
              List.isEmpty_eq_false_iff, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hnat
            exact ⟨hnat.1.1, hnat.1.2, hnat.2⟩
          · left
            apply before.shape.noSwitchRaw x
            simp only [Own.Plain.eraseCode, Raw.nonNatSwitchVars, hnat, Bool.false_eq_true, ↓reduceIte]
            exact nonNatSwitchOpt_mono F.known _ _ x
              (nonNatSwitchAlts_mono F.known _ _ x
                (by simp [Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]))
        rcases arr_case_entry admission.consuming admission.switches admission.noArrCtor
            admission.noArrNatZero admission.noArrNatSucc before.layout chosen hxOk before.frame
            nativeRange real before.fused ownedLookup ctor heap.ready heap.compatible
            before.running callers with success | failure
        · obtain ⟨after, final, cost, layout, frame, trace, running, sameFn, fused⟩ := success
          have caseScope : Own.Plain.scopeOk (Own.Plain.signatures F) live
              (Own.Plain.stackArities sourceJoins)
              (.case x (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt dflt)) = true := before.scope
          have parts : x ∈ live ∧ Own.Plain.scopeAlts (Own.Plain.signatures F) live
              (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseAlts alts) = true ∧
              Own.Plain.scopeOpt (Own.Plain.signatures F) live (Own.Plain.stackArities sourceJoins)
                (Own.Plain.eraseOpt dflt) = true := by
            simpa [Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using caseScope
          have ownedB : Own.Plain.OwnedState (Own.Plain.signatures F) H external live Γb sourceEnv
              ownedEnv roots lex Δ sourceJoins ownedJoins borrows uniqs retUniq F.ctors F.known
              priv rslots slotVals jUniqs (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns := by
            rcases hΓb with rfl | rfl
            · exact before.owned
            · exact before.owned.setCtor parts.1 ownedLookup ownCtor
          have huokB : ArrayUniq.UOk Γb uniqVars := by
            rcases hΓb with rfl | rfl
            · exact before.uok
            · exact before.uok.setCtor x key
          obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
          have hnextCode : ∃ fs' : Fir.Shape.FunShapes,
              FsRefines fs' ((arrLayoutOf F).cert.fn source.fn) ∧
              ArrCodeOk F fs' sourceEnv (Own.Plain.eraseCode body) ∧
              Fir.Shape.EnvOk (arrLayoutOf F).cert Fir.Shape.arrEnc fs' sourceEnv := by
            rcases hco0 with hcodeOk | ⟨b, fact, alts', d', rv, hEq, hgetB, hbound, haltsB, hdB⟩
            · cases hcodeOk with | case haltsOk hoptOk =>
              exact ⟨fs, href, .inl (erased ▸ firCase_codeOk haltsOk hoptOk selected), henvFs⟩
            · simp only [Own.Plain.eraseCode, Fir.Code.case.injEq] at hEq
              obtain ⟨rfl, rfl, rfl⟩ := hEq
              have hrvEq : rv = logical := Option.some.inj (hgetB.symm.trans lookup)
              subst hrvEq
              rcases firCase_codeOkBound haltsB hdB selected with hplain | ⟨hmatch, hrefBody⟩
              · exact ⟨fs, href, .inl (erased ▸ hplain), henvFs⟩
              · obtain ⟨n, hgetVar, hltN⟩ := hbound key fields constructor hmatch
                exact ⟨fs.refineVar fact.var fact.bound, href.refineVar fact.var fact.bound,
                  .inl (erased ▸ hrefBody),
                  Fir.Proof.Shape.envOk_refineVar henvFs hgetVar hltN⟩
          have hflows := before.shape.codeFlows
          simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Bool.and_eq_true] at hflows
          have harrC := before.shape.arrCode
          simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
          have hΓbAvail : ∀ z, Γb.avail z = true → Γ.avail z = true := by
            intro z hz
            rcases hΓb with rfl | rfl
            · exact hz
            · simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setCtor, Own.Plain.Ctx.tokens_eq,
                Own.Plain.Ctx.borrowed_eq] at hz ⊢
              exact hz
          have hshapeB : ArrShapeState F H addresses memory after.fn Γb sourceEnv ownedEnv
              sourceJoins ownedJoins body := by
            rw [sameFn]
            exact {
              codeOk := hnextCode
              codeFlows := by rw [erased]; exact firCase_codeFlows hflows.1 hflows.2 selected
              arrCode := by rw [erased]; exact firCase_arrCode harrC.1 harrC.2 selected
              noSwitchRaw := fun y hy => by
                apply before.shape.noSwitchRaw y
                rw [erased] at hy
                simp only [Own.Plain.eraseCode, Raw.nonNatSwitchVars]
                exact firCase_nonNatSwitchVars selected hy
              envOk := before.shape.envOk
              envRepOk := fun z v hz hv => before.shape.envRepOk z v (hΓbAvail z hz) hv
              immEnvRepOk := before.shape.immEnvRepOk
              joinsOk := before.shape.joinsOk
              joinsImmRepOk := before.shape.joinsImmRepOk }
          have activation : ArrActivation F P pairs
              (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H addresses memory
              external live Γb Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins body
              (funcFirst bodies after.fn sourceFunction) function after final
              borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs)
              uniqVars (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
            ⟨ownedB, typed, layout, by simpa only [sameFn] using frame, hshapeB,
              by rw [erased]; exact firCase_scope parts.2.1 parts.2.2 selected, running, fused,
              fun hno => by rw [erased]; obtain ⟨hal, hd⟩ := code_hasToList_case (before.noToList hno); exact firCase_hasToList hal hd selected,
              before.joinsNoToList, huokB,
              by rw [sameFn]; exact uniqSetsOk_of_ownCase before.uniqSetsOk.1 before.uniqSetsOk.2 chosen,
              by rw [sameFn]; exact before.joinsUniqOk,
              by rw [sameFn]; exact uniqDecsOk_of_ownCase before.uniqDecsOk chosen,
              by rw [sameFn]; exact before.joinsDecsOk,
              by
                rcases hΓb with rfl | ⟨_, rfl⟩
                · exact before.projNotIn
                · exact before.projNotIn,
              by
                rcases hΓb with rfl | ⟨_, rfl⟩
                · exact before.slotsNonArr
                · exact before.slotsNonArr⟩
          have smaller : (Own.Plain.eraseCode body).size <
              (Own.Plain.eraseCode (.case x alts dflt)).size := by
            have size := firCase_size selected
            rw [erased]
            simp only [Own.Plain.eraseCode, Fir.Code.size]
            omega
          rw [← erased]
          have hnext := next body smaller H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars
            live Γb Δ sourceEnv ownedEnv roots lex ownedJoins
            sourceFunction function after final memory context base bump limit regionBytes slots
            lists callers (by simpa only [sameFn] using sourceLookup) activation heap
          rw [sameFn] at hnext
          exact ArrResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
            (Own.Plain.PrivPreserved.refl)
            (HeapHistory.refl _ _) (LiveBack.refl H)
            ⟨memory, rfl, arrKindsPreserved_refl H addresses memory⟩ (by omega) hnext
        · exact ArrResultAt.of_fails failure

end CaseStep

/-! ## Section 4: Join Jumps (`arr_jump_entry`, `arr_jump_result`) -/

/-- Enter the selected join block on the certified RC array route (via `CursorRaw.jump_step`). -/
theorem arr_jump_entry
    {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (consuming : ArrayNative.consumeAll P (arrLayoutOf F) uniqSets = .ok pairs)
    {source : Cfg.Frame} {target : Lir.Frame} {ρ : Own.Env} {saved rest : List Own.Plain.JEntry}
    {j : Fir.JoinId} {args : List Fir.Arg} {entry : Own.Plain.JEntry} {rslots : Src.NatMap Own.RVal}
    (sourceState : At F P source ρ saved (.jmp j args) rslots)
    (found : Own.Plain.lookupJ j saved = some (entry, rest))
    {values : List Own.RVal} (arguments : Own.evalArgs ρ args = some values)
    (arity : values.length = entry.params.length)
    (hfit : WantsFit (entry.params.map ((arrLayoutOf F).varWidth source.fn)) values)
    {addresses : AddressMap} {heapSize bound : Nat} {function : Cfg.Fun}
    (frame : ArrFrameState F P pairs lp addresses heapSize bound function source target uniqSets)
    (range : source.fn < P.base.size) (real : bound ≤ supOf function)
    (paramsReal : ∀ fd, P.base.fun? source.fn = some fd →
      ∀ (label : Nat) (block : Cfg.Block), fd.blocks[label]? = some block →
        ∀ x ∈ block.params.map Prod.fst, x < bound)
    (running : target.dsts = []) (mem : X86.Memory) (context : Lir.Word) (callers : List Lir.Frame) :
    (∃ after final cost,
      At F P after (Own.bindAll entry.env entry.params values) (entry.after rest) entry.body .leaf ∧
      ArrFrameState F P pairs lp addresses heapSize bound function after final uniqSets ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        { mem, ctx := context, stack := final :: callers } ∧
      entry.charged.toNat ≤ cost ∧ final.dsts = [] ∧
      after.fn = source.fn ∧
      (∀ block, function.blocks[after.blk]? = some block →
        FusedDone (arrTablesOf P pairs) function block after)) ∨
    Sem.Fails (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, sourceRange, sourceLayout, cursor,
    sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := sourceState
  obtain ⟨bj, scope', ps, loEntry, loBody, bodyFirst, label, idEq, previous, lower,
    paramsEq, chargeRec, bodyLayout, savedSub, savedBelow, psLower, bodyLower, bodySlot, psUpper,
    bodyNames, bodyVb, bodyRc, hbj⟩ := joins.lookup found
  let edge : Cfg.Edge := { target := bj, args, back := entry.charged }
  let block : Cfg.Block := { params, body := acc.reverse, term := .jump edge }
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Proof.jumpTerm, Cfg.Fun.block?, label, edge, block]
      using sourceLayout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  obtain ⟨terminal, targetLookup⟩ := Cfg.Proof.impl_head bodyLayout
  let targetBlock : Cfg.Block := {
    params := ps
    body := Cfg.Proof.spine (skeleton P.base.size bodyFirst entry.body F.ctors slotBase)
    term := terminal }
  have targetLookup' : fd.blocks[bj]? = some targetBlock := by
    simpa only [Cfg.Fun.block?, List.reverse_nil, List.nil_append] using targetLookup
  obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ :=
    arrConsumeAll_entry consuming range
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  have actualEqual : actual = function := Option.some.inj (actualLookup.symm.trans frame.lookup)
  subst actual
  have member : edge ∈ block.term.edges := by simp [block, Cfg.Term.edges]
  obtain ⟨_, _, actualBlockLookup⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  obtain ⟨targetBody, targetMapping, actualTargetLookup⟩ :=
    (arrConsume_function_parts receipt).2.2.2.2.2 targetLookup'
  obtain ⟨restInstrs, consumeRest, rawCursor⟩ := frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst restInstrs
  have hsrc : { source with rest := [] } = source := by cases source; simp_all
  rw [hsrc] at rawCursor
  have frameArgs : Own.evalArgs source.env args = some values := Cfg.Proof.evalArgs_sub sub arguments
  have hpw : (arrRawTablesOf F P pairs).paramWidths source.fn edge.target =
      (({ targetBlock with body := targetBody }.params).map Prod.fst).map
        ((arrRawTablesOf F P pairs).varWidth source.fn) := by
    rw [List.map_map]
    exact arrRawTablesOf_paramWidths_lt F P pairs range frame.lookup actualTargetLookup
  have hfit' : WantsFit ((arrRawTablesOf F P pairs).paramWidths source.fn edge.target) values := by
    rw [hpw]
    change WantsFit ((ps.map Prod.fst).map ((arrLayoutOf F).varWidth source.fn)) values
    rw [← paramsEq]; exact hfit
  have hlen : targetBlock.params.length = values.length := by
    dsimp only [targetBlock]; rw [arity, paramsEq]; simp
  have hpsReal : ∀ p ∈ ({ targetBlock with body := targetBody } : Cfg.Block).params, p.1 < bound := by
    intro p hp
    exact paramsReal fd lookup bj targetBlock targetLookup' p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rcases CursorRaw.jump_step frame.lookup actualBlockLookup rawCursor finished rfl actualTargetLookup
      frame.words frame.raws real frameArgs hpw hfit' hlen hpsReal
      (fun _ _ _ _ h0 => absurd h0 (Nat.ne_of_gt hbj))
      running mem context callers with
    ⟨cost, targetEnv, offset, costBound, trace, nextCursor, nextWords, nextRaws⟩ | failure
  · let after : Cfg.Frame := { source with
      blk := bj
      rest := targetBlock.body
      env := Own.bindAll source.env (ps.map Prod.fst) values }
    let final : Lir.Frame := { fn := source.fn, label := offset, pos := 0, env := targetEnv }
    have restored : At F P after (Own.bindAll entry.env entry.params values) (entry.after rest) entry.body .leaf := by
      refine ⟨fd, _, ps, [], bj + 1, bodyFirst, loBody, slotBase, lookup, sourceRange, bodyLayout, rfl,
        ?_, ?_, ⟨bodySlot, loSlot.2.1, Nat.zero_lt_succ _⟩, SlotSub.leaf slotBase _, bodyNames, bodyVb,
        bodyRc, ?_⟩
      · rw [paramsEq]; exact Cfg.Proof.Sub.bindAll savedSub _ _
      · apply Cfg.Proof.below_bindAll
          (fun y value hy => Nat.lt_of_lt_of_le (savedBelow y value hy) bodyLower) ?_ values
        intro y hy; rw [paramsEq] at hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy; exact psUpper p hp
      · have agree : ∀ y, y < loEntry →
            (Own.bindAll source.env (ps.map Prod.fst) values).get? y = source.env.get? y := by
          intro y hy
          apply Cfg.Proof.bindAll_get_notin
          intro member
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp member
          exact (Nat.not_lt_of_ge (psLower p hp)) hy
        have tail := (previous.agree agree).mono bodyLower
        unfold Own.Plain.JEntry.after
        cases recCase : entry.isRec with
        | false => simpa [recCase] using tail
        | true =>
          simp only [↓reduceIte]
          have self := Joins.cons (e := { entry with charged := true }) (ps := ps) (bj := bj)
            (previous.agree agree) bodyLower paramsEq (fun _ => recCase)
            (by simpa [recCase] using bodyLayout)
            (fun y value hy => by rw [agree y (savedBelow y value hy)]; exact savedSub y value hy)
            savedBelow psLower bodyLower bodySlot psUpper bodyNames bodyVb bodyRc hbj
          simpa [recCase] using self
    have compatible := frame.compatible.args (edge_live actualBlockLookup member) frameArgs
    have bounded := frame.bounded.args args frameArgs
    refine .inl ⟨after, final, cost, restored,
      ⟨frame.lookup, ⟨targetBody, targetMapping, nextCursor⟩, nextWords, nextRaws,
        frame.bounded.bindAll _ bounded, frame.compatible.bindAll _ _ compatible⟩,
      trace, costBound, rfl, rfl, ?_⟩
    intro consumedTarget foundTarget
    rw [foundTarget] at actualTargetLookup; cases actualTargetLookup
    intro init condition left right fused empty
    have originalEmpty : targetBlock.body = [] := empty
    have actualEmpty : targetBody = [] := by
      simpa only [originalEmpty, List.mapM_nil, pure, Except.pure, Except.ok.injEq] using targetMapping.symm
    obtain ⟨_, _, _, _, nonempty, _⟩ := fusable_some fused
    simp [actualEmpty] at nonempty
  · exact .inr failure

theorem lookupJ_mem {j : Fir.JoinId} {js : List Fir.JEntry} {entry : Fir.JEntry}
    {rest : List Fir.JEntry} (h : Fir.lookupJ j js = some (entry, rest)) :
    entry ∈ js ∧ ∀ je ∈ entry.after rest, je ∈ js ∨ je = { entry with charged := true } := by
  induction js with
  | nil => simp [Fir.lookupJ] at h
  | cons hd tl ih =>
    simp only [Fir.lookupJ] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨List.mem_cons_self, fun je hje => ?_⟩
      unfold Fir.JEntry.after at hje
      split at hje
      · rcases List.mem_cons.mp hje with rfl | hmem
        · exact .inr rfl
        · exact .inl (List.mem_cons_of_mem _ hmem)
      · exact .inl (List.mem_cons_of_mem _ hje)
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, fun je hje =>
        (h2 je hje).imp (List.mem_cons_of_mem _) id⟩

theorem lookupJ_own_mem {j : Fir.JoinId} {js : List Own.Plain.JEntry}
    {eo : Own.Plain.JEntry} {resto : List Own.Plain.JEntry}
    (h : Own.Plain.lookupJ j js = some (eo, resto)) :
    eo ∈ js ∧ eo.id = j ∧
      ∀ je ∈ eo.after resto, je ∈ js ∨ je = { eo with charged := true } := by
  induction js with
  | nil => simp [Own.Plain.lookupJ] at h
  | cons hd tl ih =>
    simp only [Own.Plain.lookupJ] at h
    split at h
    · rename_i hid
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨List.mem_cons_self, hid, fun je hje => ?_⟩
      unfold Own.Plain.JEntry.after at hje
      split at hje
      · rcases List.mem_cons.mp hje with rfl | hmem
        · exact .inr rfl
        · exact .inl (List.mem_cons_of_mem _ hmem)
      · exact .inl (List.mem_cons_of_mem _ hje)
    · obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, h2, fun je hje =>
        (h3 je hje).imp (List.mem_cons_of_mem _) id⟩

section JumpStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {duns : Own.Plain.DunSigs}

/-- **`.jmp j args`** on the certified RC array route. -/
theorem arr_jump_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (smaller : ∀ k, k < clock → ArrPhysicalAtClock F P config pairs main k borrows bodies uniqs ll (duns := duns))
    {j : Fir.JoinId} {args : List Fir.Arg}
    (next : ∀ entry rest, Fir.lookupJ j sourceJoins = some (entry, rest) → entry.charged = false →
      ∀ body : Own.Plain.Code, Own.Plain.eraseCode body = entry.body →
        ArrPhysicalCode F P config pairs main clock (entry.after rest) body borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.jmp j args) borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins (.jmp j args))
    F.ctors retUniq priv _ _ _ _ _
  rw [Fir.eval_jmp]
  obtain ⟨captured, Γ₁, Γ₂, hΔ, h1, h2, h3⟩ := Own.Plain.checkCode_jmp_with before.typed
  cases found : Fir.lookupJ j sourceJoins with
  | none => simp only [Sem.Result.ofOption, Sem.Result.bind]; trivial
  | some pair =>
    obtain ⟨entry, rest⟩ := pair
    simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
    obtain ⟨vs, ws, eo, resto, ownArgs, sourceArgs, lengths, ownedLookup, params, charged, hds,
      havArgs, body⟩ := arr_jump_body_refs before.owned hΔ h1 h2 h3
        (Own.Plain.checkCode_jmp_dun before.typed) found
    obtain ⟨skeys, hsk, hsr⟩ := before.owned.slotRoots
    have hw1 : Γ₁.Weaker Γ := by
      split at h1
      · exact Own.Plain.Ctx.takeArgs_weaker h1
      · exact Own.Plain.Ctx.takeOwnedUniqueArgs_weaker h1
    have hsnil := (hsk.same ((Own.Plain.Ctx.takeVars_weaker h2).rset.trans
      hw1.rset)).closed_nil (Own.Plain.closed_rset h3)
    subst hsnil
    have hsv := Own.Plain.EnvRoots.nil_inv hsr
    subst hsv
    simp only [sourceArgs, Sem.Result.bind_ok]
    by_cases length : ws.length = entry.params.length
    · obtain ⟨Δb, Γb, lexd, lexb, owned', state, typed, erased, scope, refs,
        hΓbCases, hLexAgree, hLexFresh, hparamU, hpnuJ⟩ := body length
      obtain ⟨fd, _, _, _, _, _, _, _, fdLookup, sourceRange, _⟩ := before.layout
      have programSize : P.base.size = F.size :=
        generate_size (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
      have nativeRange : source.fn < P.base.size := by simpa only [programSize] using sourceRange
      obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ :=
        arrConsumeAll_entry admission.consuming nativeRange
      have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans fdLookup)
      subst original
      have actualEqual : actual = function :=
        Option.some.inj (actualLookup.symm.trans before.frame.lookup)
      subst actual
      have real := arrChecked_consumed_sup admission.scopedProgram sourceRange sourceLookup fdLookup receipt
      have arity : vs.length = eo.params.length := by rw [params, lengths]; exact length
      have realParams : ∀ fd, P.base.fun? source.fn = some fd →
          ∀ (label : Nat) (block : Cfg.Block), fd.blocks[label]? = some block →
            ∀ x ∈ block.params.map Prod.fst, x < funcFirst bodies source.fn sourceFunction :=
        fun fd fdLookup label block blockLookup =>
          checked_block_params admission.scopedProgram sourceRange sourceLookup fdLookup blockLookup
      have hparts := admission.arrLayoutParts
      obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
      have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
      cases hcodeOk with | jmp hargsOk =>
      have hmemE := lookupJ_mem found
      have hmemO := lookupJ_own_mem ownedLookup
      have hjeOk := before.shape.joinsOk entry hmemE.1
      obtain ⟨fsJ, hrefJ, hpsJ, hbodyJ, hflowsJ, harrJ, hnswJ, henvJ⟩ := hjeOk
      have hid : entry.id = j := Own.Plain.Fir.lookupJ_id found
      have hjoinEq : fs.join j = fsJ.join j := by
        rw [href.join_eq j, hrefJ.join_eq j]
      have hpsOkJ : Fir.Shape.ParamsOk fsJ entry.params (fsJ.join j) := hid ▸ hpsJ
      have hvalsOk : Fir.Shape.ValsOk (arrLayoutOf F).cert Fir.Shape.arrEnc (fsJ.join j) ws := by
        rw [← hjoinEq]
        exact arrShape_args_valOk henvFs hargsOk sourceArgs
      have hrepsOk : Sem.Forall2 (RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory))
          (fsJ.join j) vs := by
        rw [← hjoinEq]
        exact arrShape_args_valRepOk hparts before.shape href hargsOk
          (by rw [href.join_eq j]; exact before.shape.codeFlows) ownArgs havArgs
      have hfit : WantsFit (eo.params.map ((arrLayoutOf F).varWidth source.fn)) vs := by
        rw [params]; exact arrShape_wantsFit_params hparts sourceLookup hrefJ hpsOkJ hvalsOk hds
      rcases arr_jump_entry admission.consuming before.layout ownedLookup ownArgs arity hfit before.frame
          nativeRange real realParams before.running memory context callers with entered | failure
      · obtain ⟨after, final, cost, afterLayout, afterFrame, trace, costBound, running, sameFn,
          fused⟩ := entered
        have henvFsJ : Fir.Shape.EnvOk (arrLayoutOf F).cert Fir.Shape.arrEnc fsJ
            (Fir.bindAll entry.env entry.params ws) :=
          Fir.Proof.Shape.envOk_bindAll entry.params _ ws entry.env henvJ hpsOkJ hvalsOk
        have hshapeJ : ArrShapeState F H addresses memory after.fn Γb
            (Fir.bindAll entry.env entry.params ws) (Own.bindAll eo.env eo.params vs)
            (entry.after rest) (eo.after resto) eo.body := by
          rw [sameFn]
          refine {
            codeOk := ⟨fsJ, hrefJ, .inl (erased ▸ hbodyJ), henvFsJ⟩
            codeFlows := by rw [erased]; exact hflowsJ
            arrCode := by rw [erased]; exact harrJ
            noSwitchRaw := fun y hy => by rw [erased] at hy; exact hnswJ y hy
            envOk := fun z w hz => Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert
              _ _ w (hrefJ.var_le z) (henvFsJ z w hz)
            envRepOk := fun y val hy hv => by
              rcases hΓbCases y hy with hp | himm | ⟨hlex, hav0⟩
              · rw [params] at hv
                exact (hrefJ.valRepOk_iff y val).mp (arrShape_bindAll_repOk hpsOkJ hrepsOk y val hp hv)
              · obtain ⟨v', hv', himmV⟩ := state.immOk y himm
                have hEqV : v' = val := Option.some.inj (hv'.symm.trans hv); subst hEqV
                rw [params] at hv
                exact (hrefJ.valRepOk_iff y v').mp (arrShape_bindAll_immRepOk hpsOkJ hrepsOk
                  (fun z u hz hu => (hrefJ.valRepOk_iff z u).mpr
                    (before.shape.joinsImmRepOk eo hmemO.1 z u hz hu)) y v' hv himmV)
              · rw [params, Own.Plain.get_bindAll_untouched _ _ _ _ (hLexFresh y hlex),
                  hLexAgree y hlex] at hv
                exact before.shape.envRepOk y val hav0 hv
            immEnvRepOk := fun y v hv himmV => by
              rw [params] at hv
              exact (hrefJ.valRepOk_iff y v).mp (arrShape_bindAll_immRepOk hpsOkJ hrepsOk
                (fun z u hz hu => (hrefJ.valRepOk_iff z u).mpr
                  (before.shape.joinsImmRepOk eo hmemO.1 z u hz hu)) y v hv himmV)
            joinsOk := fun je hje => by
              rcases hmemE.2 je hje with hmem | rfl
              · exact before.shape.joinsOk je hmem
              · exact ⟨fsJ, hrefJ, hpsJ, hbodyJ, hflowsJ, harrJ, hnswJ, henvJ⟩
            joinsImmRepOk := fun je hje z u hz hu => by
              rcases hmemO.2.2 je hje with hmem | rfl
              · exact before.shape.joinsImmRepOk je hmem z u hz hu
              · exact before.shape.joinsImmRepOk eo hmemO.1 z u hz hu }
        have heoid : eo.id = j := by
          have haux : ∀ (js : List Own.Plain.JEntry) {e r}, Own.Plain.lookupJ j js = some (e, r) → e.id = j := by
            intro js
            induction js with
            | nil => intro _ _ h; simp [Own.Plain.lookupJ] at h
            | cons hd tl ih =>
              intro e r h; simp only [Own.Plain.lookupJ] at h
              split at h
              · rename_i hid'; simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hid'
              · exact ih h
          exact haux ownedJoins ownedLookup
        have huokJ : ArrayUniq.UOk Γb (ArrayUniq.joinEntryUniq eo.params (jUniqs.getD eo.id [])) := by
          rw [params, heoid]; exact ArrayUniq.UOk.joinEntry hparamU
        have huniqSetsJ : ArrayUniq.UniqSetsOk uniqs F.ctors jUniqs
            ((arrUniqSetsOf F bodies borrows uniqs).getD after.fn .leaf)
            (ArrayUniq.joinEntryUniq eo.params (jUniqs.getD eo.id [])) eo.body := by
          rw [sameFn]; exact before.joinsUniqOk eo hmemO.1
        have hjoinsUniqJ : ∀ je ∈ eo.after resto,
            ArrayUniq.UniqSetsOk uniqs F.ctors jUniqs
              ((arrUniqSetsOf F bodies borrows uniqs).getD after.fn .leaf)
              (ArrayUniq.joinEntryUniq je.params (jUniqs.getD je.id [])) je.body := by
          intro je hje; rw [sameFn]
          rcases hmemO.2.2 je hje with hmem | rfl
          · exact before.joinsUniqOk je hmem
          · exact before.joinsUniqOk eo hmemO.1
        have hdecsJ : DropUniq.UniqDecsOkSome uniqs F.ctors jUniqs
            ((arrUniqSetsOf F bodies borrows uniqs).decs.getD after.fn .leaf)
            (ArrayUniq.joinEntryUniq eo.params (jUniqs.getD eo.id [])) eo.body := by
          rw [sameFn]; exact before.joinsDecsOk eo hmemO.1
        have hjoinsDecsJ : ∀ je ∈ eo.after resto,
            DropUniq.UniqDecsOkSome uniqs F.ctors jUniqs
              ((arrUniqSetsOf F bodies borrows uniqs).decs.getD after.fn .leaf)
              (ArrayUniq.joinEntryUniq je.params (jUniqs.getD je.id [])) je.body := by
          intro je hje; rw [sameFn]
          rcases hmemO.2.2 je hje with hmem | rfl
          · exact before.joinsDecsOk je hmem
          · exact before.joinsDecsOk eo hmemO.1
        have activation : ArrActivation F P pairs
            (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H addresses memory
            external (lexd ++ entry.params) Γb Δb (Fir.bindAll entry.env entry.params ws)
            (Own.bindAll eo.env eo.params vs) owned' lexb (entry.after rest) (eo.after resto)
            eo.body (funcFirst bodies after.fn sourceFunction) function after final
            borrows uniqs retUniq priv .leaf [] jUniqs (arrUniqSetsOf F bodies borrows uniqs)
            (ArrayUniq.joinEntryUniq eo.params (jUniqs.getD eo.id []))
            (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
          ⟨state, typed, afterLayout, by simpa only [sameFn] using afterFrame, hshapeJ,
            by rw [erased]; exact scope, running, fused,
            fun hno => by rw [erased]; exact (lookupJ_hasToList (before.joinsNoToList hno) found).1,
            fun hno => (lookupJ_hasToList (before.joinsNoToList hno) found).2,
            huokJ, huniqSetsJ, hjoinsUniqJ, hdecsJ, hjoinsDecsJ, hpnuJ _, SlotsNonArr.empty⟩
        have heap' : ArrHeapState P pairs H addresses memory external (owned' ++ [])
            context base bump limit regionBytes slots lists :=
          ⟨by simpa only [List.append_nil] using (by rw [← holdRoots_sameRefs refs]; simpa using heap.ready),
            heap.ordered, heap.compatible, heap.extent⟩
        have lookupAfter : F.fun? after.fn = some sourceFunction := by
          simpa only [sameFn] using sourceLookup
        have hreach : Own.Plain.ReachablePreserved H H external :=
          Own.Plain.ReachablePreserved.refl H external
        have hpriv : Own.Plain.PrivPreserved H H priv :=
          Own.Plain.PrivPreserved.refl
        have history : HeapHistory H.size addresses H.size addresses :=
          ⟨Nat.le_refl _, fun _ _ => rfl⟩
        simp only [Fir.jumpTo, ite_eq_left length]
        rw [← erased]
        cases isCharged : entry.charged with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hnext := next entry rest found isCharged eo.body erased H addresses external retUniq priv
            .leaf [] jUniqs retDun jDuns (ArrayUniq.joinEntryUniq eo.params (jUniqs.getD eo.id []))
            (lexd ++ entry.params) Γb Δb _ _ owned' lexb _ sourceFunction function
            after final memory context base bump limit regionBytes slots lists callers
            lookupAfter activation heap'
          rw [sameFn] at hnext
          exact ArrResultAt.prefix trace hreach hpriv history (LiveBack.refl H)
            ⟨memory, rfl, arrKindsPreserved_refl H addresses memory⟩ (by omega) hnext
        | true =>
          simp only [↓reduceIte]
          have hcost1 : 1 ≤ cost := by simpa only [charged, isCharged, Bool.toNat_true] using costBound
          cases clock with
          | zero =>
            simp only [Sem.later_zero, Nat.zero_div]
            exact Sem.Forward.TimeoutOrFail.star trace (fun h => by omega)
          | succ k =>
            simp only [Sem.later_succ]
            have hnext := smaller k (Nat.lt_succ_self _) (entry.after rest) eo.body H addresses external retUniq priv
              .leaf [] jUniqs retDun jDuns (ArrayUniq.joinEntryUniq eo.params (jUniqs.getD eo.id []))
              (lexd ++ entry.params) Γb Δb _ _ owned' lexb _ sourceFunction function
              after final memory context base bump limit regionBytes slots lists callers
              lookupAfter activation heap'
            rw [sameFn] at hnext
            have hdiv := PtrEq.div_scale_succ_le k (PtrEq.ptrClockScale F (arrLayoutOf F).cert regionBytes)
              (PtrEq.ptrClockScale_pos F (arrLayoutOf F).cert regionBytes)
            exact ArrResultAt.prefix trace hreach hpriv history (LiveBack.refl H)
              ⟨memory, rfl, arrKindsPreserved_refl H addresses memory⟩ (by omega) hnext
      · exact ArrResultAt.of_fails failure
    · simp only [Fir.jumpTo, ite_eq_right length]; trivial

end JumpStep

/-! ## Section 5: Non-Tail Calls and Tail Calls (`arr_call_result`, `arr_tail_result`) -/

/-- Self-tail back-edge re-entry into block 0 on the certified RC array route (via `CursorRaw.jump_step`). -/
theorem arr_self_entry_activation {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    (hparts : ArrLayoutOkParts F (arrLayoutOf F))
    {pairs : List (Nat × Cfg.Fun)}
    (consuming : ArrayNative.consumeAll P (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs) = .ok pairs)
    {lp : Lir.Program}
    {H : Heap} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat} {priv : Nat → Prop}
    {source : Cfg.Frame} {target : Lir.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {rslots : Src.NatMap Own.RVal}
    {args : List Fir.Arg} {sourceFunction : Fir.Fun} {function : Cfg.Fun}
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (sourceState : At F P source ρ saved (.tcall source.fn args) rslots)
    (frame : ArrFrameState F P pairs lp addresses H.size (funcFirst bodies source.fn sourceFunction)
      function source target (arrUniqSetsOf F bodies borrows uniqs))
    {fields : List RVal} {logical : List Fir.Val}
    (arguments : Own.evalArgs ρ args = some fields)
    (den : Sem.Forall2 (Own.Proof.Den H) fields logical)
    (balance : Balance H external (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD source.fn []) fields →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD source.fn [])
        (uniqs.getD source.fn ([], false)).1 fields →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD source.fn [])
        (Own.Plain.zipAnd (uniqs.getD source.fn ([], false)).1 ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD source.fn ([], false)).1) fields →
      Own.Plain.DunVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hprivC : Own.Plain.IsoClosed H priv)
    (hprivArgs : ∀ l, priv l → ∀ v, v ∈ fields → v ≠ .loc l)
    (hvalsOk : Fir.Shape.ValsOk (arrLayoutOf F).cert Fir.Shape.arrEnc
      ((arrLayoutOf F).cert.fn source.fn).params logical)
    (hrepsOk : Sem.Forall2 (RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses mem))
      ((arrLayoutOf F).cert.fn source.fn).params fields)
    (arity : fields.length = sourceFunction.params.length)
    (hloopGuard : ∀ fnLir starts,
      lp.funcs[source.fn]? = some fnLir →
      LoweredRaw (arrRawTablesOf F P pairs) source.fn function fnLir starts →
      ∀ blk0, function.blocks[0]? = some blk0 →
      LoopGuardAtRaw function fnLir blk0 starts →
      ∀ (pfx : Nat) (wds : List Lir.Word),
        RawW.SlotsRelW addresses
          ((blk0.params.map Prod.fst).map ((arrRawTablesOf F P pairs).varWidth source.fn))
          fields wds →
        wds.length = pfx + 2 →
        ∃ wa wb, wds[pfx]? = some wa ∧ wds[pfx + 1]? = some wb ∧ wa ≠ wb)
    (running : target.dsts = []) (context : Lir.Word)
    (sourceCallers : List (Cfg.Frame × Fir.Var)) (callers : List Lir.Frame) :
    let bs := borrows.getD source.fn []
    let us := (uniqs.getD source.fn ([], false)).1
    let retU := (uniqs.getD source.fn ([], false)).2
    (∃ after final cost body,
      Own.Plain.eraseCode body = sourceFunction.body ∧
      ArrActivation F P pairs lp H addresses mem external (sourceFunction.params.map Prod.fst)
        (Ctx.entryWith (sourceFunction.params.map Prod.fst) bs us ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD source.fn ([], false)).1) .leaf
        (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical)
        (Own.bindAll .leaf (sourceFunction.params.map Prod.fst) fields)
        (Own.Plain.selectOwnedVals bs fields) [] [] []
        body (funcFirst bodies source.fn sourceFunction) function after final
        borrows uniqs retU priv .leaf []
        ((Own.Plain.ownSigs F bodies borrows uniqs).jUniqs.getD source.fn .leaf)
        (arrUniqSetsOf F bodies borrows uniqs)
        (ArrayUniq.funEntryUniq (sourceFunction.params.map Prod.fst) bs us)
        (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs).duns ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD source.fn ([], false)).2
        ((Own.Plain.ownSigs F bodies borrows uniqs).jDuns.getD source.fn .leaf) ∧
      after.fn = source.fn ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        { mem, ctx := context, stack := final :: callers } ∧ 1 ≤ cost) ∨
    Sem.Fails (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } := by
  obtain ⟨fd, scopeNames, params, acc, next, supply, low, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, names, vb, rc, joins⟩ := sourceState
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let edge : Cfg.Edge := { target := 0, args, back := true }
  let block : Cfg.Block := { params, body := acc.reverse, term := .jump edge }
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Proof.tcallTerm, ↓reduceIte, Cfg.Fun.block?]
      using layout
  have member : edge ∈ block.term.edges := by simp [block, Cfg.Term.edges]
  have programSize : P.base.size = F.size :=
    generate_size (checkProgram_parts (checkScopedProgram_parts checked).1).2
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using range
  obtain ⟨body, _, bodyLookup, erased, typed, fresh, sourceScope⟩ :=
    arr_checked_owned_body checked sourceLookup
  obtain ⟨entryFd, entryBlock, entryLookup, entryBlockLookup, entryParams, entryLength, _, bounds⟩ :=
    checked_entry_block checked range sourceLookup bodyLookup
  have sameEntry : entryFd = fd := Option.some.inj (entryLookup.symm.trans lookup)
  subst entryFd
  obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ :=
    arrConsumeAll_entry consuming nativeRange
  have sameOriginal : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  have sameActual : actual = function := Option.some.inj (actualLookup.symm.trans frame.lookup)
  subst actual
  obtain ⟨_, _, actualBlockLookup⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  obtain ⟨entryBody, entryMapping, actualEntryLookup⟩ :=
    (arrConsume_function_parts receipt).2.2.2.2.2 entryBlockLookup
  obtain ⟨restInstrs, consumeRest, rawCursor⟩ := frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst restInstrs
  have hsrc : { source with rest := [] } = source := by cases source; simp_all
  rw [hsrc] at rawCursor
  have real := arrChecked_consumed_sup checked range sourceLookup lookup receipt
  have frameArgs := Cfg.Proof.evalArgs_sub sub arguments
  have hpw : (arrRawTablesOf F P pairs).paramWidths source.fn edge.target =
      (({ entryBlock with body := entryBody }.params).map Prod.fst).map
        ((arrRawTablesOf F P pairs).varWidth source.fn) := by
    rw [List.map_map]
    exact arrRawTablesOf_paramWidths_lt F P pairs nativeRange frame.lookup actualEntryLookup
  obtain ⟨hpsOk, _⟩ := hparts.checked.funs source.fn sourceFunction sourceLookup
  have hfit : WantsFit ((arrRawTablesOf F P pairs).paramWidths source.fn edge.target) fields := by
    rw [hpw]
    change WantsFit ((entryBlock.params.map Prod.fst).map ((arrLayoutOf F).varWidth source.fn)) fields
    rw [entryParams]
    exact arrShape_wantsFit_params hparts sourceLookup (FsRefines.refl _) hpsOk hvalsOk den
  have length : entryBlock.params.length = fields.length := entryLength.trans arity.symm
  have hpsReal : ∀ p ∈ ({ entryBlock with body := entryBody } : Cfg.Block).params,
      p.1 < funcFirst bodies source.fn sourceFunction := by
    intro p hp
    exact functionBounds_params bounds entryBlockLookup p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rcases CursorRaw.jump_step frame.lookup actualBlockLookup rawCursor finished rfl actualEntryLookup
      frame.words frame.raws real frameArgs hpw hfit length hpsReal
      (fun fnLir starts hfn hlay _ hlg =>
        hloopGuard fnLir starts hfn hlay _ actualEntryLookup hlg)
      running mem context callers with
    ⟨cost, targetEnv, offset, costBound, trace, nextCursor, nextWords, nextRaws⟩ | failure
  · have compatible := frame.compatible.args (edge_live actualBlockLookup member) frameArgs
    obtain ⟨sourceStep, entryAt⟩ := checked_entry_at checked range sourceLookup bodyLookup
      lookup entryBlockLookup fields arity sourceCallers H
    have entryAt' := entryAt.extend (Cfg.Proof.Sub.bindAll (Cfg.Proof.sub_leaf source.env)
      (sourceFunction.params.map Prod.fst) fields)
    rw [entryParams] at nextCursor nextWords nextRaws
    let after : Cfg.Frame := {
      fn := source.fn
      blk := 0
      rest := entryBlock.body
      env := Own.bindAll source.env (sourceFunction.params.map Prod.fst) fields }
    let final : Lir.Frame := { fn := source.fn, label := offset, pos := 0, env := targetEnv }
    have hshape := arrShape_entry (bs := borrows.getD source.fn [])
      (us := (uniqs.getD source.fn ([], false)).1)
      (ds := ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD source.fn ([], false)).1)
      hparts sourceLookup erased hvalsOk hrepsOk
    refine .inl ⟨after, final, cost, body, erased, ?_, rfl, trace, costBound⟩
    refine ⟨Own.Plain.ownedState_entryDun_exact (Own.Plain.signatures F) H external _
        (borrows.getD source.fn []) (uniqs.getD source.fn ([], false)).1
        ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD source.fn ([], false)).1 fields logical den
        (by simpa using arity) fresh balance hbrw borrows uniqs
        (uniqs.getD source.fn ([], false)).2 F.ctors F.known priv
        (!Own.Plain.mapHasEnsureUnique bodies) huniq hdun hprivC hprivArgs
        ((Own.Plain.ownSigs F bodies borrows uniqs).jUniqs.getD source.fn .leaf)
        (Own.Plain.ownSigs F bodies borrows uniqs).duns
        ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD source.fn ([], false)).2
        ((Own.Plain.ownSigs F bodies borrows uniqs).jDuns.getD source.fn .leaf),
      typed, entryAt', ⟨frame.lookup, ⟨entryBody, entryMapping, nextCursor⟩, nextWords, nextRaws,
        frame.bounded.bindAll _ (Own.Plain.dens_bounded den),
        frame.compatible.bindAll _ _ compatible⟩, hshape, sourceScope, rfl, ?_,
      (fun hno => by rw [erased]; exact program_hasToList_fun hno range sourceLookup),
      (fun _ _ h => nomatch h),
      (fun _ hx => Or.inr hx),
      ArrayUniq.collectProgram_sound F bodies borrows uniqs (Own.Plain.ownSigs F bodies borrows uniqs)
      range sourceLookup bodyLookup,
      (fun _ h => nomatch h),
      ⟨_, DropUniq.collectAll_sound F bodies borrows uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs) range sourceLookup bodyLookup⟩,
      (fun _ h => nomatch h),
      ProjNotIn.entryWith _ _ _ _ _, SlotsNonArr.empty⟩
    intro consumedTarget foundTarget
    rw [foundTarget] at actualEntryLookup; cases actualEntryLookup
    intro init condition left right fused empty
    have originalEmpty : entryBlock.body = [] := empty
    have actualEmpty : entryBody = [] := by
      simpa only [originalEmpty, List.mapM_nil, pure, Except.pure, Except.ok.injEq] using entryMapping.symm
    obtain ⟨_, _, _, _, nonempty, _⟩ := fusable_some fused
    simp [actualEmpty] at nonempty
  · exact .inr failure

private theorem arr_evalArgs_mem_arg {ρo : Own.Env} :
    ∀ {args : List Fir.Arg} {vs : List RVal}, Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs → (∃ a, a ∈ args ∧ Own.evalArg ρo a = some v)
  | [], _, hev, _, hm => by simp [Own.evalArgs] at hev; subst hev; cases hm
  | a :: as, vs, hev, v, hm => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨a', hm'', ha'⟩ := arr_evalArgs_mem_arg has v hm'
          exact ⟨a', List.mem_cons_of_mem _ hm'', ha'⟩

private theorem arr_evalArgs_mem_split {ρo : Own.Env} :
    ∀ (bs : List Bool) (args : List Fir.Arg) (vs : List RVal),
      Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs →
        v ∈ Own.Plain.selectOwnedVals bs vs ∨
        ∃ a, a ∈ (bs.zip args).filterMap (fun p => if p.1 then some p.2 else none) ∧
          Own.evalArg ρo a = some v
  | _, [], _, hev, _, hm => by simp [Own.evalArgs] at hev; subst hev; cases hm
  | [], a :: as, _, hev, v, hm => by
    left; rw [Own.Plain.selectOwnedVals_nil_left]; exact hm
  | b :: bs, a :: as, vs, hev, v, hm => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        cases b with
        | false =>
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inl List.mem_cons_self
          · rcases arr_evalArgs_mem_split bs as vs' has v hm' with h1 | ⟨a', h2, h3⟩
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, h2], h3⟩
        | true =>
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inr ⟨a, by simp [List.zip_cons_cons], ha⟩
          · rcases arr_evalArgs_mem_split bs as vs' has v hm' with h1 | ⟨a', h2, h3⟩
            · exact Or.inl h1
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, h2], h3⟩

private theorem arr_checkCallBorrowed_zip {Γ : Ctx} :
    ∀ {bs : List Bool} {args : List Fir.Arg},
      Γ.checkCallBorrowed bs args = .ok () →
      ∀ x, Fir.Arg.var x ∈ (bs.zip args).filterMap (fun p => if p.1 then some p.2 else none) →
        Γ.borrowable x = true
  | [], _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, hm => by simp at hm
  | false :: bs, _ :: as, h, x, hm => by
    simp only [Own.Plain.Ctx.checkCallBorrowed] at h
    simp only [List.zip_cons_cons, List.filterMap_cons, Bool.false_eq_true, ↓reduceIte] at hm
    exact arr_checkCallBorrowed_zip h x hm
  | true :: bs, a :: as, h, x, hm => by
    simp only [List.zip_cons_cons, List.filterMap_cons, ↓reduceIte, List.mem_cons] at hm
    cases a with
    | var y =>
      simp only [Own.Plain.Ctx.checkCallBorrowed] at h
      cases hb : Γ.borrowable y with
      | false => simp [hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | true =>
        simp only [hb, ↓reduceIte] at h
        rcases hm with hEq | hm'
        · cases hEq; exact hb
        · exact arr_checkCallBorrowed_zip h x hm'
    | lit _ | erased =>
      simp only [Own.Plain.Ctx.checkCallBorrowed] at h
      rcases hm with hEq | hm'
      · cases hEq
      · exact arr_checkCallBorrowed_zip h x hm'

private theorem rhsOk_call_inv {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {g : Fir.FunId} {args : List Fir.Arg} {τ : Shape.Shape}
    (h : Fir.Shape.RhsOk F cert fs (.call g args) τ) :
    Fir.Shape.ArgsOk fs args (cert.fn g).params ∧
    (∀ w, Fir.Shape.ValOk cert Fir.Shape.arrEnc (cert.fn g).ret w →
      Fir.Shape.ValOk cert Fir.Shape.arrEnc τ w) ∧
    ShapeLeRep (cert.fn g).ret τ := by
  generalize hr : Fir.Rhs.call g args = r at h
  induction h with
  | call hargs => cases hr; exact ⟨hargs, fun _ hv => hv, ShapeLeRep.refl _⟩
  | weaken _ hle ih =>
    obtain ⟨hargs, hv, hrp⟩ := ih hr
    exact ⟨hargs, fun w hw => Fir.Proof.Shape.leSound Fir.Shape.arrEnc cert _ _ w hle (hv w hw),
      ShapeLeRep.trans hrp (ShapeLeRep.of_le hle)⟩
  | _ => cases hr

section CallSteps
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {duns : Own.Plain.DunSigs}

private theorem arr_forall2_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, Sem.Forall2 R xs ys →
      ∀ {i : Nat} {x : α} {y : β}, xs[i]? = some x → ys[i]? = some y → R x y
  | _, _, .nil, _, _, _, hx, _ => by simp at hx
  | _, _, .cons hxy hrest, 0, _, _, hx, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
    subst hx hy; exact hxy
  | _, _, .cons _ hrest, i + 1, _, _, hx, hy =>
    arr_forall2_getElem? hrest hx hy

private theorem arr_slotsRelW_getElem? {addresses : AddressMap} :
    ∀ {ws : List (Option Src.Width)} {vs : List Own.RVal} {wds : List Lir.Word},
      RawW.SlotsRelW addresses ws vs wds →
      ∀ {i : Nat} {v : Own.RVal} {u : Lir.Word},
        vs[i]? = some v → wds[i]? = some u → RawW.SlotValW addresses (ws.getD i none) v u
  | _, _, _, .nil _, _, _, _, hv, _ => by simp at hv
  | ws, _, _, .cons h0 hrest, 0, _, _, hv, hw => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv hw
    subst hv hw
    cases ws <;> simpa using h0
  | ws, _, _, .cons _ hrest, i + 1, _, _, hv, hw => by
    have ih := arr_slotsRelW_getElem? hrest hv hw
    cases ws with
    | nil => simpa using ih
    | cons _ ws' => simpa using ih

private theorem arr_paramsOk_getElem? {fs : Fir.Shape.FunShapes} :
    ∀ {ps : List Fir.Var} {σs : List Shape.Shape},
      Fir.Shape.ParamsOk fs ps σs →
      ∀ {i : Nat} {p : Fir.Var} {σ : Shape.Shape},
        ps[i]? = some p → σs[i]? = some σ → fs.var p = σ
  | _, _, .nil, _, _, _, hp, _ => by simp at hp
  | _, _, .cons hrest, 0, _, _, hp, hσ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hσ
    subst hp hσ; rfl
  | _, _, .cons hrest, i + 1, _, _, hp, hσ =>
    arr_paramsOk_getElem? hrest hp hσ

private theorem arr_valsOk_getElem? {cert : Fir.Shape.ShapeCert} :
    ∀ {σs : List Shape.Shape} {vs : List Fir.Val},
      Fir.Shape.ValsOk cert Fir.Shape.arrEnc σs vs →
      ∀ {i : Nat} {σ : Shape.Shape} {v : Fir.Val},
        σs[i]? = some σ → vs[i]? = some v → Fir.Shape.ValOk cert Fir.Shape.arrEnc σ v
  | _, _, .nil, _, _, _, hσ, _ => by simp at hσ
  | _, _, .cons hv _, 0, _, _, hσ, hvi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hσ hvi
    subst hσ hvi; exact hv
  | _, _, .cons _ hrest, i + 1, _, _, hσ, hvi =>
    arr_valsOk_getElem? hrest hσ hvi

private theorem arr_valsOk_length {cert : Fir.Shape.ShapeCert} :
    ∀ {σs : List Shape.Shape} {vs : List Fir.Val},
      Fir.Shape.ValsOk cert Fir.Shape.arrEnc σs vs → σs.length = vs.length
  | _, _, .nil => rfl
  | _, _, .cons _ hrest => congrArg Nat.succ (arr_valsOk_length hrest)

/-- Fast-path execution of a certified `PtrEq`-guarded function on identical words (`w_a = w_b`):
proves `Fir.evalCall` either returns `.ok (.ctor trueInfo [])` or times out below `ptrClockScale`,
and runs Block `0 → 1 → decStmts → ret` to build a complete `ArrReturned` witness directly. -/
private theorem arr_ptrEq_fastPath_prep
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {f : Nat} {calleeSource : Fir.Fun} {e : PtrEq.PtrEqEntry}
    (calleeLookup : F.fun? f = some calleeSource)
    (he : PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e)
    {H : Own.Heap} {addresses : AddressMap} {memory : X86.Memory} {ext : Nat → Nat}
    {priv : Nat → Prop} {retU retD : Bool}
    {fields : List Own.RVal} {logical : List Fir.Val} {argumentWords : List Lir.Word} {w : Lir.Word}
    {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (den : Sem.Forall2 (Own.Proof.Den H) fields logical)
    (represented : RawW.SlotsRelW addresses
      ((calleeSource.params.map Prod.fst).map ((arrLayoutOf F).varWidth f)) fields argumentWords)
    (compatible : ∀ value ∈ fields, ArrValueCtorOk (arrTablesOf P pairs) value)
    (hvalsOk : Fir.Shape.ValsOk (arrLayoutOf F).cert Fir.Shape.arrEnc
      ((arrLayoutOf F).cert.fn f).params logical)
    (fieldsArity : fields.length = calleeSource.params.length)
    (calleeHeap : ArrHeapState P pairs H addresses memory ext
      (Own.Plain.selectOwnedVals (borrows.getD f []) fields ++ [])
      context base bump limit regionBytes slots lists)
    (hwa : argumentWords[e.prefixLen]? = some w)
    (hwb : argumentWords[e.prefixLen + 1]? = some w) :
    let lp := arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll
    ∃ trueInfo,
      calleeSource.params.length = e.prefixLen + 2 ∧
      (Fir.evalCall F clock f logical = .ok (.ctor trueInfo []) ∨
        (Fir.evalCall F clock f logical = .timeout ∧
          clock < PtrEq.ptrClockScale F (arrLayoutOf F).cert regionBytes) ∨
        Fir.evalCall F clock f logical = .stuck) ∧
      (∀ idx ∈ e.ownedTaggedIdx, idx < calleeSource.params.length) ∧
      (∀ idx ∈ e.ownedTaggedIdx, ∀ v u,
        fields[idx]? = some v → argumentWords[idx]? = some u → valueWord addresses v = some u) ∧
      (∀ loc, refsIn loc (Own.Plain.selectOwnedVals (borrows.getD f []) fields) =
        refsIn loc (e.ownedTaggedIdx.filterMap fun idx => fields[idx]?)) ∧
      (∀ {H' mem' slots' lists' retFrame},
        H'.size = H.size →
        UnifiedAllocatorReady H' addresses mem' ext context base bump limit slots' lists' →
        Own.Rc.HeapOk H' →
        Own.Plain.ReachablePreserved H H' ext →
        Own.Plain.PrivPreserved H H' priv →
        ArrKindsPreserved H H' addresses addresses memory mem' →
        (∀ loc rc m b, H'.cell? loc = some (.live rc m b) →
          ∃ rc0, H.cell? loc = some (.live rc0 m b)) →
        Rt.Proof.RetAt lp retFrame (Rt.ctor0Word e.trueTag) →
        ∃ (returned : ArrReturned P pairs lp H addresses ext context base limit regionBytes
            (.ctor trueInfo []) F.ctors retU priv ((arrLayoutOf F).retWidth f) (some memory)
            (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn f).ret))
            (!Own.Plain.mapHasEnsureUnique bodies) retD),
          returned.memory = mem' ∧ returned.frame = retFrame) := by
  dsimp only
  let lp := arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll
  have hparts := admission.arrLayoutParts
  have hgen := (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
  have hctorsEq : P.base.ctors = F.ctors := generate_ctors hgen
  have hknownEq : P.base.known = F.known := congrArg Own.Tables.known (generate_tables hgen)
  obtain ⟨_, hctorsOk, hfidEq, cand, hcandMem, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
  obtain ⟨hfid', hpfx', htrueCtor', _, _, _, _, fd', pa, pb, σaVar, retInd, retKs, trueInfo,
      hfdLkp, hlenFd, hdropFd, hwaNone, hwbNone, hwrNone, hvaEq, hwordInj, hretEnum, hnoMeas,
      henumSome, hmemKs, htagSome, hciSome, hneArr, hnz, hns, hkeyEq, harity0, hfieldless,
      htagEq, htagLe, hownedIdx, _⟩ := PtrEq.buildEntry?_spec hbuild
  have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
  have hfdSame : fd' = calleeSource := Option.some.inj ((hcfEq ▸ hfdLkp).symm.trans calleeLookup)
  subst fd'
  have hlenLog : logical.length = calleeSource.params.length :=
    den.length.symm.trans fieldsArity
  obtain ⟨hpsOk, _⟩ := hparts.checked.funs f calleeSource calleeLookup
  have hlenMap : (calleeSource.params.map Prod.fst).length = cand.prefixLen + 2 := by
    rw [List.length_map, hlenFd]
  obtain ⟨pa', pb', hdropFd', hpaIdx, hpbIdx⟩ := PtrEq.drop_eq_pair_getElem? hlenMap
  rw [hdropFd, List.cons.injEq, List.cons.injEq] at hdropFd'
  obtain ⟨rfl, rfl, _⟩ := hdropFd'
  have hfieldsPfx : fields.length = cand.prefixLen + 2 := fieldsArity.trans hlenFd
  have hlogPfx : logical.length = cand.prefixLen + 2 := hlenLog.trans hlenFd
  obtain ⟨va, vb, _, hvaF, hvbF⟩ := PtrEq.drop_eq_pair_getElem? hfieldsPfx
  obtain ⟨lva, lvb, _, hlva, hlvb⟩ := PtrEq.drop_eq_pair_getElem? hlogPfx
  have hdenA : Own.Proof.Den H va lva := arr_forall2_getElem? den hvaF hlva
  have hdenB : Own.Proof.Den H vb lvb := arr_forall2_getElem? den hvbF hlvb
  have hslotA := arr_slotsRelW_getElem? represented hvaF (hpfx' ▸ hwa)
  have hslotB := arr_slotsRelW_getElem? represented hvbF (hpfx' ▸ hwb)
  have hgetWa : ((calleeSource.params.map Prod.fst).map ((arrLayoutOf F).varWidth f)).getD cand.prefixLen none = none := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpaIdx]
    simpa [hcfEq] using hwaNone
  have hgetWb : ((calleeSource.params.map Prod.fst).map ((arrLayoutOf F).varWidth f)).getD (cand.prefixLen + 1) none = none := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpbIdx]
    simpa [hcfEq] using hwbNone
  rw [hgetWa] at hslotA
  rw [hgetWb] at hslotB
  have hσLen : ((arrLayoutOf F).cert.fn f).params.length = cand.prefixLen + 2 := by
    have := arr_valsOk_length hvalsOk
    omega
  obtain ⟨σa, σb, _, hσa, hσb⟩ := PtrEq.drop_eq_pair_getElem? hσLen
  have hvalOkA0 : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc σa lva :=
    arr_valsOk_getElem? hvalsOk hσa hlva
  have hvalOkB0 : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc σb lvb :=
    arr_valsOk_getElem? hvalsOk hσb hlvb
  have hσaEq : σa = ((arrLayoutOf F).cert.fn cand.fid).var pa := by
    have h1 := arr_paramsOk_getElem? hpsOk hpaIdx hσa
    rw [hcfEq]; exact h1.symm
  have hσbEq : σb = ((arrLayoutOf F).cert.fn cand.fid).var pb := by
    have h1 := arr_paramsOk_getElem? hpsOk hpbIdx hσb
    rw [hcfEq]; exact h1.symm
  have hwordInjVal :
      (∃ d, Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc (.data d) lva ∧
        Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc (.data d) lvb ∧
        PtrEq.dataWordInj F (arrLayoutOf F).cert d = true) ∨
      PtrEq.entryCaseWordInj F calleeSource pa pb = true := by
    rcases hwordInj with ⟨d, hda, hdb, hinj⟩ | hent
    · left
      have hda' : ((arrLayoutOf F).cert.fn cand.fid).var pa = .data d := hvaEq.trans hda
      exact ⟨d, (hσaEq.trans hda') ▸ hvalOkA0, (hσbEq.trans hdb) ▸ hvalOkB0, hinj⟩
    · exact .inr hent
  have hctorCompat : ∀ {v : Own.RVal}, ArrValueCtorOk (arrTablesOf P pairs) v →
      ∀ c, v = .ctor0 c → c.key ≠ .arr →
        F.ctorInfo? c.key = some c ∧ c.fieldless = true ∧ c.tag ≤ Rt.maxTag := by
    intro v hv c hvEq hne
    subst hvEq
    rcases hv with ⟨hcOk, hfl⟩ | harr
    · refine ⟨?_, hfl, hcOk.tag⟩
      have h1 := hcOk.1
      rw [arrTablesOf_ctors, hctorsEq] at h1
      exact h1
    · exfalso; rw [harr] at hne; exact hne rfl
  have hheapCtors : ∀ l r m b, H.cell? l = some (.live r m b) →
      ((b.ctor.key = .arr ∨ F.ctorInfo? b.ctor.key = some b.ctor) ∧
        ∀ u ∈ b.fields, ∀ c, u = .ctor0 c → c.key = .arr ∨ F.ctorInfo? c.key = some c) := by
    intro l r m b hc
    obtain ⟨hb1, hb2⟩ := calleeHeap.compatible l r m b hc
    refine ⟨?_, fun u hu c huEq => ?_⟩
    · rcases hb1 with ⟨hcOk, _⟩ | ⟨harr, _⟩ | ⟨n, hnat, _⟩
      · right; have h1 := hcOk.1; rw [arrTablesOf_ctors, hctorsEq] at h1; exact h1
      · left; rw [harr]; rfl
      · left; rw [hnat]; rfl
    · subst huEq
      rcases hb2 (.ctor0 c) hu with ⟨hcOk, _⟩ | harr
      · right; have h1 := hcOk.1; rw [arrTablesOf_ctors, hctorsEq] at h1; exact h1
      · left; rw [harr]; rfl
  have hvalsCtors : ∀ lv ∈ logical, PtrEq.FirValCtorsOk F lv := by
    intro lv hlv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hlv
    have hiF : i < fields.length := by omega
    have hdenI := arr_forall2_getElem? den (List.getElem?_eq_getElem hiF) (List.getElem?_eq_getElem hi)
    refine PtrEq.firValCtorsOk_of_den hheapCtors (fun c hcEq => ?_) hdenI
    have hcm := compatible fields[i] (List.getElem_mem hiF)
    rw [hcEq] at hcm
    rcases hcm with ⟨hcOk, _⟩ | harr
    · right; have h1 := hcOk.1; rw [arrTablesOf_ctors, hctorsEq] at h1; exact h1
    · left; rw [harr]; rfl
  have hdepth : PtrEq.ctorDepth lva ≤ 1 + regionBytes :=
    PtrEq.ctorDepth_le_region calleeHeap.ready calleeHeap.ordered calleeHeap.extent hdenA
  have houtcome : Fir.evalCall F clock f logical = .ok (.ctor trueInfo []) ∨
      (Fir.evalCall F clock f logical = .timeout ∧
        clock < PtrEq.ptrClockScale F (arrLayoutOf F).cert regionBytes) ∨
      Fir.evalCall F clock f logical = .stuck := by
    rw [← hcfEq]
    exact PtrEq.evalCall_refl_or_timeout_of_wordInj calleeHeap.ready
      hparts.checked hcandMem hnoMeas hctorsOk hfdLkp hlenFd hdropFd
      hciSome hneArr hlenLog (hcfEq.symm ▸ hvalsOk) hvalsCtors hlva hlvb hdenA hdenB
      (hctorCompat (compatible va (List.mem_of_getElem? hvaF)))
      (hctorCompat (compatible vb (List.mem_of_getElem? hvbF)))
      hslotA hslotB hwordInjVal hdepth
  have hidxBound : ∀ idx ∈ e.ownedTaggedIdx, idx < calleeSource.params.length := by
    intro idx hidx
    rw [hownedIdx] at hidx
    obtain ⟨⟨pv, idx'⟩, hmz, hsome⟩ := List.mem_filterMap.mp hidx
    have hlt : idx' < (calleeSource.params.map Prod.fst).length := by
      obtain ⟨j, hj, hpair⟩ := List.mem_iff_getElem.mp hmz
      simp only [List.getElem_zipIdx, Prod.mk.injEq] at hpair
      simp only [List.length_zipIdx] at hj
      omega
    have hidxEq : idx' = idx := by
      dsimp only at hsome
      split at hsome
      · cases hsome
      · split at hsome
        · cases hsome
        · split at hsome
          · cases hsome
          · exact Option.some.inj hsome
    rw [← hidxEq]
    rw [List.length_map] at hlt
    exact hlt
  have htagged : ∀ idx ∈ e.ownedTaggedIdx, ∀ v u,
      fields[idx]? = some v → argumentWords[idx]? = some u → valueWord addresses v = some u := by
    intro idx hidx v u hv hu
    rw [hownedIdx] at hidx
    obtain ⟨⟨pv, idx'⟩, hmz, hsome⟩ := List.mem_filterMap.mp hidx
    have hidxEq : idx' = idx := by
      dsimp only at hsome
      split at hsome
      · cases hsome
      · split at hsome
        · cases hsome
        · split at hsome
          · cases hsome
          · exact Option.some.inj hsome
    subst hidxEq
    have hvwNone : (arrLayoutOf F).varWidth f pv = none := by
      dsimp only at hsome
      split at hsome
      · cases hsome
      · split at hsome
        · cases hsome
        · rename_i hwF
          cases hw : (arrLayoutOf F).varWidth cand.fid pv with
          | none => rw [← hcfEq]; exact hw
          | some _ => simp [hw] at hwF
    obtain ⟨j, hj, hpair⟩ := List.mem_iff_getElem.mp hmz
    simp only [List.getElem_zipIdx, Prod.mk.injEq] at hpair
    obtain ⟨rfl, hji⟩ := hpair
    simp only [Nat.zero_add] at hji; subst hji
    simp only [List.length_zipIdx] at hj
    have hpvGet : (calleeSource.params.map Prod.fst)[j]? = some (calleeSource.params.map Prod.fst)[j] :=
      List.getElem?_eq_getElem hj
    have hslot := arr_slotsRelW_getElem? represented hv hu
    have hgetW : ((calleeSource.params.map Prod.fst).map ((arrLayoutOf F).varWidth f)).getD j none = none := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpvGet]
      simpa using hvwNone
    rw [hgetW] at hslot
    exact hslot
  have hheapShape : ∀ l r m b, H.cell? l = some (.live r m b) →
      (F.ctorInfo? b.ctor.key = some b.ctor ∧ b.ctor.fieldless = false) ∨
      (b.ctor = Fir.arrInfo b.fields.length ∧ 0 < b.fields.length) ∨
      (∃ n, b = Own.natBody n) := by
    intro l r m b hc
    obtain ⟨hb1, _⟩ := calleeHeap.compatible l r m b hc
    rcases hb1 with ⟨hcOk, hfl⟩ | harr | ⟨n, hnat, _⟩
    · left; refine ⟨?_, hfl⟩; have h1 := hcOk.1; rw [arrTablesOf_ctors, hctorsEq] at h1; exact h1
    · right; left; exact harr
    · right; right; exact ⟨n, hnat⟩
  have hrefs : ∀ loc, refsIn loc (Own.Plain.selectOwnedVals (borrows.getD f []) fields) =
      refsIn loc (e.ownedTaggedIdx.filterMap fun idx => fields[idx]?) := by
    have hkeepEq : e.ownedTaggedIdx = ((calleeSource.params.map Prod.fst).zipIdx).filterMap
        (fun (pv, idx) =>
          if (borrows.getD f []).getD idx false then none
          else if (!((arrLayoutOf F).varWidth f pv).isSome &&
            !PtrEq.isGuaranteedImmShape F (arrLayoutOf F).cert (((arrLayoutOf F).cert.fn f).var pv)) then some idx
          else none) := by
      rw [hownedIdx, hcfEq]
      congr 1; funext ⟨pv, idx⟩; dsimp only
      cases (borrows.getD f []).getD idx false <;>
        cases ((arrLayoutOf F).varWidth f pv).isSome <;>
        cases PtrEq.isGuaranteedImmShape F (arrLayoutOf F).cert (((arrLayoutOf F).cert.fn f).var pv) <;> rfl
    rw [hkeepEq]
    refine PtrEq.refsIn_filterIdx_eq
      (keep := fun pv _ => !((arrLayoutOf F).varWidth f pv).isSome &&
        !PtrEq.isGuaranteedImmShape F (arrLayoutOf F).cert (((arrLayoutOf F).cert.fn f).var pv))
      (by rw [List.length_map, fieldsArity]) (fun idx pv v hpv hv _ hskip loc => ?_)
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false'] at hskip
    rcases hskip with hraw | himm
    · cases hw : (arrLayoutOf F).varWidth f pv with
      | none => simp [hw] at hraw
      | some sw =>
        have hltW : idx < argumentWords.length := by
          have := (List.getElem?_eq_some_iff.mp hv).1
          have := represented.length_eq
          omega
        have hslot := arr_slotsRelW_getElem? represented hv (List.getElem?_eq_getElem hltW)
        have hgetW : ((calleeSource.params.map Prod.fst).map ((arrLayoutOf F).varWidth f)).getD idx none = some sw := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpv]; simp [hw]
        rw [hgetW] at hslot
        obtain ⟨n, hvEq, _⟩ := hslot.lit
        rw [hvEq]; intro h; cases h
    · have hltL : idx < logical.length := by
        have := (List.getElem?_eq_some_iff.mp hv).1; omega
      have hltS : idx < ((arrLayoutOf F).cert.fn f).params.length := by
        have := (List.getElem?_eq_some_iff.mp hv).1; omega
      have hdenI := arr_forall2_getElem? den hv (List.getElem?_eq_getElem hltL)
      have hσEq := arr_paramsOk_getElem? hpsOk hpv (List.getElem?_eq_getElem hltS)
      have hvalI := arr_valsOk_getElem? hvalsOk (List.getElem?_eq_getElem hltS) (List.getElem?_eq_getElem hltL)
      rw [← hσEq] at hvalI
      exact PtrEq.isGuaranteedImmShape_no_loc himm hdenI hvalI hheapShape loc
  refine ⟨trueInfo, by rw [hlenFd, hpfx'], houtcome, hidxBound, htagged, hrefs, ?_⟩
  intro H' mem' slots' lists' retFrame hsz' ready' hok' hreach' hpriv' hak' hback' hretAt
  have hbalRet : Own.Rc.Balance H' ext [.ctor0 trueInfo] := by
    have hb := ready'.idle.balance
    simp only [Rt.Rc.Array.unifiedCursorTokens, Option.toList_none, List.map_nil,
      List.flatten_nil, List.append_nil] at hb
    intro loc
    have := hb loc
    simp only [refsIn] at this ⊢
    exact this
  have hstateRet : ArrHeapState P pairs H' addresses mem' ext [.ctor0 trueInfo]
      context base bump limit regionBytes slots' lists' := by
    refine ⟨ready'.congr_external (funext fun loc => by simp [holdRoots, refsIn]), hok', ?_, calleeHeap.extent⟩
    intro loc r m b hc
    obtain ⟨r0, hc0⟩ := hback' loc r m b hc
    exact calleeHeap.compatible loc r0 m b hc0
  have hrepRet : RawW.SlotValW addresses ((arrLayoutOf F).retWidth f) (.ctor0 trueInfo)
      (Rt.ctor0Word e.trueTag) := by
    have hrw : (arrLayoutOf F).retWidth f = none := hcfEq ▸ hwrNone
    rw [hrw]
    simp [RawW.SlotValW, Rt.Rc.Procs.valueWord, htagEq, harity0]
    exact htagEq ▸ htagLe
  have hcompatRet : ArrValueCtorOk (arrTablesOf P pairs) (.ctor0 trueInfo) := by
    left
    refine ⟨⟨?_, ?_, htagLe⟩, hfieldless⟩
    · rw [arrTablesOf_ctors, hctorsEq, hkeyEq]; exact hciSome
    · simp [Rt.Lower.isNatKey, arrTablesOf_known, hknownEq, hkeyEq,
        beq_false_of_ne hnz, beq_false_of_ne hns]
  have huniqRet : retU = true → Own.Plain.UniqVal F.ctors H' ext [.ctor0 trueInfo]
      (.ctor0 trueInfo) (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro _ _ info hinfo
    rw [hkeyEq] at hinfo
    have hci' : Fir.CtorInfo.ofKey F.ctors cand.trueCtor = some trueInfo := hciSome
    rw [hci', Option.some.injEq] at hinfo
    subst hinfo; exact harity0
  have hdunRet : retD = true → Own.Plain.DeepUniqVal F.ctors H' ext [.ctor0 trueInfo]
      (.ctor0 trueInfo) (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro _
    refine ⟨fun _ info hinfo => ?_, fun k hr => False.elim <| by
      have hne : ∀ m, Own.Plain.ReachFromVal H' (.ctor0 trueInfo) m → False := by
        intro m hm; induction hm with
        | root h => cases h
        | step _ _ _ ih => exact ih
      exact hne k hr⟩
    rw [hkeyEq] at hinfo
    have hci' : Fir.CtorInfo.ofKey F.ctors cand.trueCtor = some trueInfo := hciSome
    rw [hci', Option.some.injEq] at hinfo
    subst hinfo; exact harity0
  have hretValOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
      ((arrLayoutOf F).cert.fn f).ret (.ctor trueInfo []) := by
    rw [← hcfEq, hretEnum]
    exact .enum henumSome (hkeyEq.symm ▸ hmemKs)
  have hretRepOk : RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H' addresses mem')
      ((arrLayoutOf F).cert.fn f).ret (.ctor0 trueInfo) := by
    rw [← hcfEq, hretEnum]
    have hneArrInfo : trueInfo ≠ Fir.arrInfo 0 := by
      intro h; have := congrArg Fir.CtorInfo.key h; rw [hkeyEq] at this; exact hneArr this
    have hbeq : (trueInfo == Fir.arrInfo 0) = false := beq_false_of_ne hneArrInfo
    exact .enum (.ctor (c := trueInfo.key) (fs := [])
      (by simp only [arrRepModel, hbeq, Bool.false_eq_true, ↓reduceIte])
      (by simp only [arrRepModel, hbeq, Bool.false_eq_true, ↓reduceIte])
      (fun _ h => by cases h))
  exact ⟨{
    heap := H', addresses := addresses, memory := mem', bump := bump
    slots := slots', lists := lists', frame := retFrame
    value := .ctor0 trueInfo, word := Rt.ctor0Word e.trueTag
    den := by simp [Own.Proof.Den, Own.Heap.value?, Own.toFir]
    balance := hbalRet, state := hstateRet, terminator := hretAt
    represented := hrepRet, bounded := trivial, compatible := hcompatRet
    preserved := Own.Plain.ReachablePreserved.externalPreserved hreach', reachable := hreach'
    history := ⟨Nat.le_of_eq hsz'.symm, fun _ _ => rfl⟩
    privPreserved := hpriv', retNoPriv := fun _ _ h => by cases h
    uniqRet := huniqRet, dunRet := hdunRet
    liveBack := ⟨Nat.le_of_eq hsz'.symm, fun loc r m b _ hc => hback' loc r m b hc⟩
    arrKinds := hak', retValOk := hretValOk, retRepOk := hretRepOk }, rfl, rfl⟩

theorem arr_ptrEq_fastPath_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {f : Nat} {calleeSource : Fir.Fun} {e : PtrEq.PtrEqEntry}
    (calleeLookup : F.fun? f = some calleeSource)
    (he : PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e)
    {H : Own.Heap} {addresses : AddressMap} {memory : X86.Memory} {ext : Nat → Nat}
    {priv : Nat → Prop} {retU retD : Bool}
    {fields : List Own.RVal} {logical : List Fir.Val} {argumentWords : List Lir.Word} {w : Lir.Word}
    {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (den : Sem.Forall2 (Own.Proof.Den H) fields logical)
    (hprivClosed : Own.Plain.IsoClosed H priv)
    (hprivArgs : ∀ l, priv l → ∀ v, v ∈ fields → v ≠ .loc l)
    (represented : RawW.SlotsRelW addresses
      ((calleeSource.params.map Prod.fst).map ((arrLayoutOf F).varWidth f)) fields argumentWords)
    (compatible : ∀ value ∈ fields, ArrValueCtorOk (arrTablesOf P pairs) value)
    (hvalsOk : Fir.Shape.ValsOk (arrLayoutOf F).cert Fir.Shape.arrEnc
      ((arrLayoutOf F).cert.fn f).params logical)
    (fieldsArity : fields.length = calleeSource.params.length)
    (calleeHeap : ArrHeapState P pairs H addresses memory ext
      (Own.Plain.selectOwnedVals (borrows.getD f []) fields ++ [])
      context base bump limit regionBytes slots lists)
    (hwa : argumentWords[e.prefixLen]? = some w)
    (hwb : argumentWords[e.prefixLen + 1]? = some w)
    (callers' : List Lir.Frame) :
    let lp := arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll
    ∃ callee trueInfo,
      Lir.enter lp f argumentWords = some callee ∧
      (Fir.evalCall F clock f logical = .ok (.ctor trueInfo []) ∨
        (Fir.evalCall F clock f logical = .timeout ∧
          clock < PtrEq.ptrClockScale F (arrLayoutOf F).cert regionBytes) ∨
        Fir.evalCall F clock f logical = .stuck) ∧
      ∃ (returned : ArrReturned P pairs lp H addresses ext context base limit regionBytes
          (.ctor trueInfo []) F.ctors retU priv ((arrLayoutOf F).retWidth f) (some memory)
          (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn f).ret))
          (!Own.Plain.mapHasEnsureUnique bodies) retD)
        (cost : Nat),
        Sem.Star (Lir.semStep lp)
          { mem := memory, ctx := context, stack := callee :: callers' } cost
          { mem := returned.memory, ctx := context, stack := returned.frame :: callers' } := by
  dsimp only
  let lp := arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll
  obtain ⟨trueInfo, hsrcLen, houtcome, hidxBound0, htagged, hrefs, mkRet⟩ :=
    arr_ptrEq_fastPath_prep (clock := clock) (main := main) (retU := retU) (retD := retD)
      admission calleeLookup he den represented compatible hvalsOk fieldsArity calleeHeap hwa hwb
  have hgen := (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
  obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
  obtain ⟨hfid', _, _, hfidLt, _⟩ := PtrEq.buildEntry?_spec hbuild
  have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
  have hrangeP : f < P.base.size := by rw [generate_size hgen]; exact hcfEq ▸ hfidLt
  obtain ⟨bodyCallee, rangeF, bodyCalleeLkp, _, _, freshCallee, _⟩ :=
    arr_checked_owned_body admission.scopedProgram calleeLookup
  obtain ⟨fdC, blkC, lkpC, blkCLkp, paramsEqC, lenEqC, _, _⟩ :=
    checked_entry_block admission.scopedProgram rangeF calleeLookup bodyCalleeLkp
  obtain ⟨origC, consumedFd, starts, origCLkp, rcptC, _, targetLkp, layout, _, hrawNe, hbaseGt, _⟩ :=
    arrSource_ptrEq_layout admission.scopedProgram admission.consuming admission.lowering main hrangeP ll
  have horigSame : origC = fdC := Option.some.inj (origCLkp.symm.trans lkpC)
  subst horigSame
  obtain ⟨_, _, entryBlock⟩ := (arrConsume_function_parts rcptC).2.2.2.2.2 blkCLkp
  let origFunc := arrRawSource config F P pairs f
  have hinstFunc : arrPtrEqSource config F P borrows pairs f =
      PtrEq.instrumentFuncAtBase (layoutOf P) e (arrPtrEqBase config F P pairs f) origFunc := by
    simp [arrPtrEqSource, PtrEq.instrumentAtBase, he, origFunc]
  have hfnLkp : lp.funcs[f]? =
      some (PtrEq.instrumentFuncAtBase (layoutOf P) e (arrPtrEqBase config F P pairs f) origFunc) := by
    rw [← hinstFunc]; exact targetLkp
  have horigParamsLen : origFunc.params.length = e.prefixLen + 2 := by
    have hpe : (arrPtrEqSource config F P borrows pairs f).params = origFunc.params := by
      rw [hinstFunc, PtrEq.instrumentFuncAtBase_params]
    rw [← hpe]
    obtain ⟨_, _, h1 | h2 | ⟨_, _, _, h3 | h4⟩ | h5⟩ := layout.entry entryBlock
    · rw [h1.2.2, List.length_map, lenEqC, hsrcLen]
    · rw [h2.2.2.2.2.2, lenEqC, hsrcLen]
    · rw [h3.2.2, List.length_map, lenEqC, hsrcLen]
    · rw [h4.2.2.2.2.2, lenEqC, hsrcLen]
    · rw [h5.2.2.2.2.2.1, lenEqC, hsrcLen]
  have horigParamsNd : origFunc.params.Nodup := by
    have hpe : (arrPtrEqSource config F P borrows pairs f).params = origFunc.params := by
      rw [hinstFunc, PtrEq.instrumentFuncAtBase_params]
    rw [← hpe]
    obtain ⟨_, _, h1 | h2 | ⟨_, _, _, h3 | h4⟩ | h5⟩ := layout.entry entryBlock
    · rw [h1.2.2, paramsEqC]; exact Own.Plain.fresh_nodup_append List.nodup_nil freshCallee
    · exact h2.2.2.2.1
    · rw [h3.2.2, paramsEqC]; exact Own.Plain.fresh_nodup_append List.nodup_nil freshCallee
    · exact h4.2.2.2.1
    · exact h5.2.2.2.1
  have hlenFields : fields.length = origFunc.params.length := by
    rw [fieldsArity, hsrcLen, horigParamsLen]
  have hlenWords : argumentWords.length = origFunc.params.length :=
    represented.length_eq.symm.trans hlenFields
  obtain ⟨initEnv, hbindInit⟩ := Rt.Proof.bindParams_some ({} : Lir.Env)
    (ps := origFunc.params) (ws := argumentWords) hlenWords.symm
  have henter : Lir.enter lp f argumentWords = some { fn := f, label := 0, pos := 0, env := initEnv } := by
    simp [Lir.enter, hfnLkp, PtrEq.instrumentFuncAtBase_params, hbindInit]
  have hlenStage : ((List.range P.base.size).map (arrPtrEqSource config F P borrows pairs)).length =
      (layoutOf P).sourceCount := by simp [layoutOf]
  have hwrap : lp.funcs[(layoutOf P).decWrapper]? =
      some (decrementWrapper (layoutOf P).decProc) :=
    arrRaw_dec_wrapper hlenStage main ll
  have hproc : lp.funcs[(layoutOf P).decProc]? = some Rt.Rc.Gen.decArr :=
    arrRaw_dec_proc hlenStage main ll
  have hready0 : UnifiedAllocatorReady H addresses memory
      (fun loc => ext loc + refsIn loc (Own.Plain.selectOwnedVals (borrows.getD f []) fields))
      context base bump limit slots lists := by
    have hr := calleeHeap.ready
    simp only [List.append_nil] at hr
    exact hr
  obtain ⟨H', mem', slots', lists', cost, retFrame, _, hsz', ready', hok', hreach', hpriv',
      hak', hback', hstar, hretAt⟩ :=
    PtrEq.ptrEq_fastPath_star (callers := callers') hfnLkp hwrap hproc hrawNe horigParamsLen horigParamsNd hbaseGt
      hlenFields hlenWords (fun idx hi => by rw [horigParamsLen, ← hsrcLen]; exact hidxBound0 idx hi)
      henter hwa hwb htagged hrefs (fun v hv loc hpl => hprivArgs loc hpl v hv) hready0
      calleeHeap.ordered hprivClosed
  obtain ⟨returned, hmemEq, hfrEq⟩ := mkRet hsz' ready' hok' hreach' hpriv' hak' hback' hretAt
  exact ⟨_, trueInfo, henter, houtcome, returned, cost, by rw [hmemEq, hfrEq]; exact hstar⟩

/-- Fast-path execution from Block `1` (the loop-header guard) of a certified self-tail-recursive
`PtrEq`-guarded function on identical words (`w_a = w_b`) on the plain-RC route. -/
theorem arr_ptrEq_loopFastPath_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {f : Nat} {calleeSource : Fir.Fun} {e : PtrEq.PtrEqEntry}
    {prior env1 : Lir.Env}
    (calleeLookup : F.fun? f = some calleeSource)
    (he : PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e)
    (hfnLkp : (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll).funcs[f]? =
      some (PtrEq.instrumentFuncAtBase (layoutOf P) e (arrPtrEqBase config F P pairs f)
        (arrRawSource config F P pairs f)))
    (hloop : PtrEq.isLoopGuard e (arrRawSource config F P pairs f) = true)
    (horigParamsLen : (arrRawSource config F P pairs f).params.length = e.prefixLen + 2)
    {H : Own.Heap} {addresses : AddressMap} {memory : X86.Memory} {ext : Nat → Nat}
    {priv : Nat → Prop} {retU retD : Bool}
    {fields : List Own.RVal} {logical : List Fir.Val} {argumentWords : List Lir.Word} {w : Lir.Word}
    {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (den : Sem.Forall2 (Own.Proof.Den H) fields logical)
    (hprivClosed : Own.Plain.IsoClosed H priv)
    (hprivArgs : ∀ l, priv l → ∀ v, v ∈ fields → v ≠ .loc l)
    (represented : RawW.SlotsRelW addresses
      ((calleeSource.params.map Prod.fst).map ((arrLayoutOf F).varWidth f)) fields argumentWords)
    (compatible : ∀ value ∈ fields, ArrValueCtorOk (arrTablesOf P pairs) value)
    (hvalsOk : Fir.Shape.ValsOk (arrLayoutOf F).cert Fir.Shape.arrEnc
      ((arrLayoutOf F).cert.fn f).params logical)
    (fieldsArity : fields.length = calleeSource.params.length)
    (calleeHeap : ArrHeapState P pairs H addresses memory ext
      (Own.Plain.selectOwnedVals (borrows.getD f []) fields ++ [])
      context base bump limit regionBytes slots lists)
    (hbind1 : Lir.bindParams prior
      ((List.range (arrRawSource config F P pairs f).params.length).map
        (arrPtrEqBase config F P pairs f + ·))
      argumentWords = some env1)
    (hwa : argumentWords[e.prefixLen]? = some w)
    (hwb : argumentWords[e.prefixLen + 1]? = some w)
    (callers' : List Lir.Frame) :
    let lp := arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll
    ∃ trueInfo,
      (Fir.evalCall F clock f logical = .ok (.ctor trueInfo []) ∨
        (Fir.evalCall F clock f logical = .timeout ∧
          clock < PtrEq.ptrClockScale F (arrLayoutOf F).cert regionBytes) ∨
        Fir.evalCall F clock f logical = .stuck) ∧
      ∃ (returned : ArrReturned P pairs lp H addresses ext context base limit regionBytes
          (.ctor trueInfo []) F.ctors retU priv ((arrLayoutOf F).retWidth f) (some memory)
          (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn f).ret))
          (!Own.Plain.mapHasEnsureUnique bodies) retD)
        (cost : Nat),
        Sem.Star (Lir.semStep lp)
          { mem := memory, ctx := context,
            stack := { fn := f, label := 1, pos := 0, env := env1 } :: callers' } cost
          { mem := returned.memory, ctx := context, stack := returned.frame :: callers' } := by
  dsimp only
  let lp := arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll
  obtain ⟨trueInfo, hsrcLen, houtcome, hidxBound0, htagged, hrefs, mkRet⟩ :=
    arr_ptrEq_fastPath_prep (clock := clock) (main := main) (retU := retU) (retD := retD)
      admission calleeLookup he den represented compatible hvalsOk fieldsArity calleeHeap hwa hwb
  have hlenFields : fields.length = (arrRawSource config F P pairs f).params.length := by
    rw [fieldsArity, hsrcLen, horigParamsLen]
  have hlenWords : argumentWords.length = (arrRawSource config F P pairs f).params.length :=
    represented.length_eq.symm.trans hlenFields
  have hlenStage : ((List.range P.base.size).map (arrPtrEqSource config F P borrows pairs)).length =
      (layoutOf P).sourceCount := by simp [layoutOf]
  have hwrap : lp.funcs[(layoutOf P).decWrapper]? =
      some (decrementWrapper (layoutOf P).decProc) :=
    arrRaw_dec_wrapper hlenStage main ll
  have hproc : lp.funcs[(layoutOf P).decProc]? = some Rt.Rc.Gen.decArr :=
    arrRaw_dec_proc hlenStage main ll
  have hready0 : UnifiedAllocatorReady H addresses memory
      (fun loc => ext loc + refsIn loc (Own.Plain.selectOwnedVals (borrows.getD f []) fields))
      context base bump limit slots lists := by
    have hr := calleeHeap.ready
    simp only [List.append_nil] at hr
    exact hr
  obtain ⟨H', mem', slots', lists', cost, retFrame, _, hsz', ready', hok', hreach', hpriv',
      hak', hback', hstar, hretAt⟩ :=
    PtrEq.ptrEq_loopFastPath_star (callers := callers') hfnLkp hwrap hproc hloop horigParamsLen
      hlenFields hlenWords
      (fun idx hi => by rw [horigParamsLen, ← hsrcLen]; exact hidxBound0 idx hi)
      hbind1 hwa hwb htagged hrefs (fun v hv loc hpl => hprivArgs loc hpl v hv) hready0
      calleeHeap.ordered hprivClosed
  obtain ⟨returned, hmemEq, hfrEq⟩ := mkRet hsz' ready' hok' hreach' hpriv' hak' hback' hretAt
  exact ⟨trueInfo, houtcome, returned, cost, by rw [hmemEq, hfrEq]; exact hstar⟩

set_option maxHeartbeats 800000 in
/-- **`.bind x (.call f args) k`** on the certified RC array route (via `CursorRaw.step_call`). -/
theorem arr_call_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (smaller : ∀ k, k < clock → ArrPhysicalAtClock F P config pairs main k borrows bodies uniqs ll
      (duns := (Own.Plain.ownSigs F bodies borrows uniqs).duns))
    {x f : Nat} {args : List Fir.Arg} {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll
      (duns := (Own.Plain.ownSigs F bodies borrows uniqs).duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.call f args) k)
      borrows bodies uniqs ll (duns := (Own.Plain.ownSigs F bodies borrows uniqs).duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.call f args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv _ _ _ _ _
  have scopeParts : x ∉ live ∧
      ((Own.Plain.signatures F).lookup f = some args.length ∧ args.all (Own.Plain.argIn live) = true) ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Own.Plain.rhsIn, Bool.and_eq_true, and_assoc]
      using before.scope
  obtain ⟨fresh, ⟨signature, _⟩, bodyScope⟩ := scopeParts
  obtain ⟨calleeSource, sourceRange, calleeLookup, calleeArity⟩ :=
    Own.Plain.signatures_lookup signature
  have programSize : P.base.size = F.size :=
    generate_size (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
  have range : f < P.base.size := by simpa only [programSize] using sourceRange
  obtain ⟨Γ', hbind0, typed⟩ := Own.Plain.checkCode_bindStep before.typed
  have hdA : Γ.dunArgs ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).1
      (borrows.getD f []) args = true := Own.Plain.checkCode_bind_dunArgs before.typed
  have hbind : Own.Plain.bindCtx Γ x (.call f args) borrows uniqs F.ctors
      (Own.Plain.ownSigs F bodies borrows uniqs).duns = .ok Γ' := hbind0
  simp only [Own.Plain.bindCtx] at hbind
  obtain ⟨Γ₁, taken, hrest⟩ := Own.Plain.except_bind_ok hbind
  obtain ⟨_, hcb, hΓ⟩ := Own.Plain.except_bind_ok hrest
  have hΓ := Own.Plain.except_pure_ok hΓ
  subst hΓ
  have hbindOrig : Own.Plain.bindStep Γ x (.call f args) borrows uniqs F.ctors =
      .ok (if (uniqs.getD f ([], false)).2 then
            (Γ₁.clearBorrowedUniq (borrows.getD f []) args).release.addUniqOwn x
          else (Γ₁.clearBorrowedUniq (borrows.getD f []) args).release.addOwn x 1) := by
    show Own.Plain.bindCtx Γ x (.call f args) borrows uniqs F.ctors = _
    (simp only [Own.Plain.bindCtx, taken, hcb, bind, Except.bind, pure, Except.pure]) <;> rfl
  let bs := borrows.getD f []
  let us := (uniqs.getD f ([], false)).1
  let retU := (uniqs.getD f ([], false)).2
  obtain ⟨fields, logical, owned₁, ownArgs, sourceArgs, den, inv₁, refs, weaker, hbrw, huniq, havArgs⟩ :=
    Own.Plain.takeOwnedUniqueArgs_call_sem before.owned taken hcb
  have hle₁ : ∀ l, refsIn l owned₁ ≤ refsIn l roots := fun l => by
    have := refs l; rw [refsIn_append] at this; omega
  have hdunCall : ∀ v, v ∈ Own.Plain.selectUniqueVals bs
      (Own.Plain.zipAnd us ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).1)
      fields →
      Own.Plain.DunVal F.ctors H (holdRoots external (owned₁ ++ slotVals))
        (Own.Plain.selectOwnedVals bs fields) v (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro v hv
    obtain ⟨hvU, hvD⟩ := Own.Plain.selectUniqueVals_zipAnd _ _ _ fields v hv
    obtain ⟨a, ha, hev⟩ := Own.Plain.Ctx.dunArgs_vals hdA ownArgs v hvD
    exact (before.owned.argDun_val ha hev).hold before.owned.counts hle₁ (huniq v hvU)
  have hwkClr := Own.Plain.Ctx.clearBorrowedUniq_weaker Γ₁ bs args
  have hownClr := Own.Plain.Ctx.clearBorrowedUniq_own Γ₁ bs args
  obtain ⟨toks₁, htok₁, hroots₁⟩ := inv₁.roots
  have hrootsClr : ∃ toks, Own.Plain.Ctx.Tokens (Γ₁.clearBorrowedUniq bs args) toks ∧
      Own.Plain.EnvRoots ownedEnv toks owned₁ :=
    ⟨toks₁, htok₁.same hownClr.1 hownClr.2, hroots₁⟩
  have pre₁ := before.owned.pre.weaker (hwkClr.trans weaker) hrootsClr hle₁
  have pre₂ := pre₁.release
  have refsAll : Own.Plain.SameRefs (roots ++ slotVals)
      (Own.Plain.selectOwnedVals bs fields ++ (owned₁ ++ slotVals)) := by
    intro l
    have h1 := refs l
    simp only [refsIn_append] at h1 ⊢; dsimp only [bs]; omega
  have balance : Balance H (holdRoots external (owned₁ ++ slotVals))
      (Own.Plain.selectOwnedVals bs fields) :=
    balance_hold.mp (refsAll.balance before.owned.counts)
  have hprivArgs : ∀ l, pre₂.localPriv l → ∀ v, v ∈ fields → v ≠ .loc l := by
    intro l hl v hv hEq; subst hEq
    rcases hl with hp | ⟨s, cls, u, hrs, hsl⟩ | ⟨z, huz, hiz, hvz⟩ | ⟨z, vz, _, hzd, hzi, hvz, hrz⟩
    · obtain ⟨a, hma, ha⟩ := arr_evalArgs_mem_arg ownArgs (.loc l) hv
      cases a with
      | lit _ | erased => simp [Own.evalArg] at ha
      | var y => exact before.owned.privNoVar l hp y (havArgs y hma) ha
    · rcases arr_evalArgs_mem_split bs args fields ownArgs (.loc l) hv with hownV | ⟨a, hma, ha⟩
      · obtain ⟨skeys, hsk, hsroots⟩ := before.owned.slotRoots
        have hrs0 : Γ.rset.get? s = some (cls, u) := by
          rw [← (hwkClr.trans weaker).rset]; exact hrs
        obtain ⟨sv, hsv, hcase⟩ := before.owned.rsetOk s cls u hrs0
        have : sv = .loc l := Option.some.inj (hsv.symm.trans hsl); subst this
        rcases hcase with ⟨hc0, _⟩ | ⟨_, _, hEq', _, _, _, _, _, hrefsL⟩
        · cases hc0
        · cases hEq'
          have hmS : RVal.loc l ∈ slotVals :=
            hsroots.member ((hsk.mem s).mpr (by simp [Src.NatMap.contains, hrs0])) hsv
          have hp1 := Own.Rc.refsIn_pos hmS
          have hp2 := Own.Rc.refsIn_pos hownV
          rw [refsIn_append, refs l, refsIn_append] at hrefsL; dsimp only [bs] at hp2; omega
      · cases a with
        | lit _ | erased => simp [Own.evalArg] at ha
        | var y =>
          have hbrwY := arr_checkCallBorrowed_zip hcb y hma
          obtain ⟨skeys, hsk, hsroots⟩ := before.owned.slotRoots
          have hrs0 : Γ.rset.get? s = some (cls, u) := by
            rw [← (hwkClr.trans weaker).rset]; exact hrs
          obtain ⟨sv, hsv, hcase⟩ := before.owned.rsetOk s cls u hrs0
          have : sv = .loc l := Option.some.inj (hsv.symm.trans hsl); subst this
          rcases hcase with ⟨hc0, _⟩ | ⟨_, _, hEq', _, _, _, hextL, hedgeL, hrefsL⟩
          · cases hc0
          · cases hEq'
            have hmS : RVal.loc l ∈ slotVals :=
              hsroots.member ((hsk.mem s).mpr (by simp [Src.NatMap.contains, hrs0])) hsv
            have hpS := Own.Rc.refsIn_pos hmS
            simp only [Own.Plain.Ctx.borrowable_eq, Bool.or_eq_true, decide_eq_true_eq] at hbrwY
            rcases hbrwY with (hi | hpb) | htk
            · obtain ⟨u', hu', himm⟩ := before.owned.immOk y (by rw [← weaker.isImm y]; exact hi)
              have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
              exact himm l rfl
            · obtain ⟨u', hu', hreach⟩ := before.owned.pbrwOk y (by rw [← weaker.isPbrw y]; exact hpb)
              have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
              exact Own.Plain.ReachableFrom.not_of_zero hextL hedgeL hreach
            · have hpO := Own.Rc.refsIn_pos (hroots₁.member (htok₁.mem htk) ha)
              rw [refsIn_append, refs l, refsIn_append] at hrefsL; omega
    · rcases arr_evalArgs_mem_split bs args fields ownArgs (.loc l) hv with hownV | ⟨a, hma, ha⟩
      · obtain ⟨hmeta, v', hv', hvu⟩ := pre₂.uniqOk z huz
        have : v' = .loc l := Option.some.inj (hv'.symm.trans hvz); subst this
        obtain ⟨_, _, _, _, hrefsL⟩ := hvu
        have hrefs0 : refsIn l (roots ++ slotVals) = 1 := by
          obtain ⟨_, v0, hv0, hvu0⟩ := before.owned.uniqOk z ((hwkClr.trans weaker).isUniq z huz)
          have : v0 = .loc l := Option.some.inj (hv0.symm.trans hvz); subst this
          obtain ⟨_, _, _, _, hr0⟩ := hvu0; exact hr0
        have hp1 := Own.Rc.refsIn_pos hownV
        rw [refsIn_append, refs l, refsIn_append] at hrefs0
        rw [refsIn_append] at hrefsL; dsimp only [bs] at hp1; omega
      · cases a with
        | lit _ | erased => simp [Own.evalArg] at ha
        | var y =>
          have hneYZ : y ≠ z := fun hEq => by
            subst hEq
            exact Own.Plain.Ctx.clearBorrowedUniq_avoids Γ₁ bs args huz hiz (.var y) hma rfl
          have hbrwY := arr_checkCallBorrowed_zip hcb y hma
          obtain ⟨hmeta, v', hv', hvu⟩ := pre₂.uniqOk z huz
          have : v' = .loc l := Option.some.inj (hv'.symm.trans hvz); subst this
          obtain ⟨_, _, hextL, hedgeL, hrefsL⟩ := hvu
          simp only [Own.Plain.Ctx.borrowable_eq, Bool.or_eq_true, decide_eq_true_eq] at hbrwY
          rcases hbrwY with (hi | hpb) | htk
          · obtain ⟨u', hu', himm⟩ := before.owned.immOk y (by rw [← weaker.isImm y]; exact hi)
            have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
            exact himm l rfl
          · obtain ⟨u', hu', hreach⟩ := before.owned.pbrwOk y (by rw [← weaker.isPbrw y]; exact hpb)
            have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
            exact Own.Plain.ReachableFrom.not_of_zero hextL hedgeL hreach
          · have hyMem : y ∈ toks₁ := htok₁.mem htk
            have hzTok : Γ₁.tokens z = 1 := by
              have h1 := (hmeta hiz).1
              change (Γ₁.clearBorrowedUniq bs args).tokens z = 1 at h1
              rw [Own.Plain.Ctx.tokens_eq, hownClr.1] at h1; exact h1
            have hzMem : z ∈ toks₁ := htok₁.mem (by omega)
            have h2 := Own.Plain.envRoots_distinct_ne hroots₁ hneYZ hyMem hzMem ha hvz
            rw [refsIn_append] at hrefsL; omega
    · have hzd₁ : (Γ₁.clearBorrowedUniq bs args).isDun z = true := hzd
      have hzi₁ : (Γ₁.clearBorrowedUniq bs args).isImm z = false := hzi
      rcases arr_evalArgs_mem_split bs args fields ownArgs (.loc l) hv with hownV | ⟨a, hma, ha⟩
      · exact before.owned.callArg_avoid_dun (hwkClr.trans weaker)
          (htok₁.same hownClr.1 hownClr.2) hroots₁
          (fun k => by have := refs k; rw [refsIn_append] at this; exact this)
          hzd₁ hzi₁ hvz hrz hownV
      · cases a with
        | lit _ | erased => simp [Own.evalArg] at ha
        | var y =>
          have hiy := Own.Plain.Ctx.clearBorrowedUniq_dun_imm Γ₁ bs args hzd₁ hzi₁ y hma
          obtain ⟨u', hu', himm⟩ := before.owned.immOk y (by rw [← weaker.isImm y]; exact hiy)
          have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
          exact himm l rfl
  have frameArgs : Own.evalArgs source.env args = some fields :=
    Cfg.Proof.evalArgs_sub before.lexical.1 ownArgs
  obtain ⟨sourceTail, callHead, resume⟩ := before.layout.bind_continuation
  have head : source.rest = .bind x (.fir (.call f args)) :: sourceTail := callHead
  have ordinary : reserved P.base.size (.bind x (.fir (.call f args))) = false := by
    simp [reserved, show f ≠ P.base.size by omega, show f ≠ P.base.size + 1 by omega]
  have nonReuse : isReuseOp P.base.size (.bind x (.fir (.call f args))) = false := by
    simp [isReuseOp, show f ≠ P.base.size + 2 by omega, show f ≠ P.base.size + 3 by omega]
  have destination := checked_bind_real admission.scopedProgram before.layout sourceLookup
    ordinary nonReuse
  have arity := source_call_arity signature calleeLookup sourceArgs
  rw [Fir.eval_bindCall, sourceArgs]
  simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
  rw [Fir.evalCall_of F clock calleeLookup logical]
  unfold Fir.callFun
  rw [ite_eq_left arity]
  -- Shape & width-fit facts for the call arguments and return value
  have hparts := admission.arrLayoutParts
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
  cases hcodeOk with | bind hrhsOk hkOk =>
  obtain ⟨hargsOk, hretValFn, hretLeRep⟩ := rhsOk_call_inv hrhsOk
  have hflows := before.shape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
    Bool.and_eq_true] at hflows
  have hvalsOk : Fir.Shape.ValsOk (arrLayoutOf F).cert Fir.Shape.arrEnc
      ((arrLayoutOf F).cert.fn f).params logical :=
    arrShape_args_valOk henvFs hargsOk sourceArgs
  have hrepsOk : Sem.Forall2 (RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory))
      ((arrLayoutOf F).cert.fn f).params fields :=
    arrShape_args_valRepOk hparts before.shape href hargsOk hflows.1.1 ownArgs havArgs
  obtain ⟨hpsCallee, _⟩ := hparts.checked.funs f calleeSource calleeLookup
  obtain ⟨bodyCallee, _, bodyCalleeLkp, _, _, _⟩ :=
    checked_body_shape (nc := false) admission.scopedProgram calleeLookup
  obtain ⟨fdCallee, blkCallee, lkpCallee, blkCalleeLkp, calleeParamsEq, _, _, _⟩ :=
    checked_entry_block admission.scopedProgram sourceRange calleeLookup bodyCalleeLkp
  obtain ⟨origCallee, actCallee, origCalleeLkp, rcptCallee, actCalleeLkp⟩ :=
    arrConsumeAll_entry admission.consuming range
  have hCalleeEq : origCallee = fdCallee := Option.some.inj (origCalleeLkp.symm.trans lkpCallee)
  subst origCallee
  obtain ⟨_, _, actBlkCalleeLkp⟩ := (arrConsume_function_parts rcptCallee).2.2.2.2.2 blkCalleeLkp
  have hpwCallee : (arrRawTablesOf F P pairs).paramWidths f 0 =
      (calleeSource.params.map Prod.fst).map ((arrLayoutOf F).varWidth f) := by
    rw [arrRawTablesOf_paramWidths_lt F P pairs range actCalleeLkp actBlkCalleeLkp]
    rw [← calleeParamsEq, List.map_map]; rfl
  have hfitArgs : WantsFit ((arrRawTablesOf F P pairs).paramWidths f 0) fields := by
    rw [hpwCallee]
    exact arrShape_wantsFit_params hparts calleeLookup (FsRefines.refl _) hpsCallee hvalsOk den
  have hcons := arrConsume_user_call (P := P) (l := layoutOf P) (L := arrLayoutOf F)
    (f := source.fn) (x := x) (args := args) (arrUniqSetsOf F bodies borrows uniqs) true range
  obtain ⟨actual, restTail, hactEq, hrestTail, rawCursor⟩ := before.frame.cursor.next head
  rw [hcons] at hactEq; cases hactEq
  have hsrcRange : source.fn < F.size := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hr, _⟩ := before.layout; exact hr
  have hsup := arrChecked_sup_of_lookup admission.scopedProgram admission.consuming hsrcRange
    sourceLookup before.frame.lookup
  have hsame := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
  rcases CursorRaw.step_call (source := { source with rest := .bind x (.fir (.call f args)) :: restTail })
      before.frame.lookup rawCursor before.frame.words before.frame.raws
      hsup rfl destination frameArgs hfitArgs memory context callers with called | failure
  · obtain ⟨lbl, pos, dst, las, argumentWords, ρl₁, nativeFunction, output, hpos, traceCo,
      functionLookup, outputLookup, statement, evaluated, represented, hkeep1, hcont⟩ := called
    have liveArgs := arrConsumed_call_live before.frame.cursor head hcons before.frame.lookup
    have compatible := before.frame.compatible.args liveArgs frameArgs
    have fieldsArity : fields.length = calleeSource.params.length :=
      (Own.evalArgs_length ownedEnv ownArgs).trans calleeArity.symm
    let saved : Lir.Frame := { fn := target.fn, label := lbl, pos := pos + 1, env := ρl₁, dsts := [dst] }
    rw [hpwCallee] at represented
    have fused : ∀ value block, function.blocks[source.blk]? = some block →
        Rt.Proof.FusedDone (arrTablesOf P pairs) function block
          { source with rest := sourceTail, env := source.env.insert x value } :=
      fun value => arrConsumed_call_done before.frame.lookup before.frame.cursor head
        hcons (source.env.insert x value)
    have nested : holdRoots external (roots ++ slotVals) =
        holdRoots (holdRoots external (owned₁ ++ slotVals))
          (Own.Plain.selectOwnedVals bs fields ++ []) := by
      rw [holdRoots_sameRefs refsAll]
      funext location
      simp only [holdRoots, refsIn_append, List.append_nil, bs]
      omega
    have calleeHeap : ArrHeapState P pairs H addresses memory (holdRoots external (owned₁ ++ slotVals))
        (Own.Plain.selectOwnedVals bs fields ++ []) context base bump limit regionBytes slots lists :=
      ⟨by rw [← nested]; exact heap.ready, heap.ordered, heap.compatible, heap.extent⟩
    have handleOk : ∀ (value : Fir.Val) (callee : Lir.Frame)
        (traceCall : Sem.Star (Lir.semStep (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll))
          { mem := memory, ctx := context, stack := target :: callers } 1
          { mem := memory, ctx := context, stack := callee :: saved :: callers })
        (returned : ArrReturned P pairs
          (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H addresses
          (holdRoots external (owned₁ ++ slotVals)) context base limit regionBytes value F.ctors
          retU pre₂.localPriv ((arrLayoutOf F).retWidth f) (some memory)
          (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn f).ret))
          (!Own.Plain.mapHasEnsureUnique bodies)
          ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).2)
        (calleeCost : Nat)
        (calleeTrace : Sem.Star (Lir.semStep (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll))
          { mem := memory, ctx := context, stack := callee :: saved :: callers } calleeCost
          { mem := returned.memory, ctx := context, stack := returned.frame :: saved :: callers }),
        ArrResultAt P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
          H addresses external context base limit regionBytes
          (clock / PtrEq.ptrClockScale F (arrLayoutOf F).cert regionBytes)
          { mem := memory, ctx := context, stack := target :: callers } callers
          (Fir.eval F clock (sourceEnv.insert x value) sourceJoins (Own.Plain.eraseCode k))
          F.ctors retUniq priv ((arrLayoutOf F).retWidth source.fn) (some memory)
          (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn source.fn).ret))
          (!Own.Plain.mapHasEnsureUnique bodies) retDun := by
      intro value callee traceCall returned calleeCost calleeTrace
      have reachCallee : Own.Plain.ReachablePreserved H returned.heap
          (holdRoots external (owned₁ ++ slotVals)) := returned.reachable
      have pre₃ := pre₂.call (Own.Plain.release_borrowed pre₁.epochs) reachCallee
        returned.privPreserved
      have hbalAfter : Balance returned.heap external ((returned.value :: owned₁) ++ slotVals) := by
        have hr' := Own.Plain.balance_resume returned.balance
        refine Own.Plain.SameRefs.balance ?_ hr'
        intro l; simp only [List.cons_append, refsIn_append, refsIn]; omega
      have hvalOkXFs : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
          (fs.var x) value :=
        hretValFn value returned.retValOk
      have hvalOkX : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
          (((arrLayoutOf F).cert.fn source.fn).var x) value :=
        Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert _ _ value
          (href.var_le x) hvalOkXFs
      have hrepOkX : RawW.ValRepOk (arrLayoutOf F).cert
          (arrRepModel returned.heap returned.addresses returned.memory)
          (((arrLayoutOf F).cert.fn source.fn).var x) returned.value :=
        flowOkRep_sound_rep hparts.allBoxedOk
          (ShapeLeRep.trans hretLeRep (ShapeLeRep.of_le (href.var_le x)))
          hflows.1.2 returned.retRepOk
      have hfitX : WantFit ((arrLayoutOf F).varWidth source.fn x) returned.value :=
        arrShape_wantFit_var hparts sourceLookup returned.den hvalOkX
      have returnStep : Lir.step (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
          { mem := returned.memory, ctx := context, stack := returned.frame :: saved :: callers } =
          .next (Lir.atState returned.memory context target.fn lbl (pos + 1)
            (ρl₁.insert dst returned.word) callers) false := by
        obtain ⟨hretRun, fnR, blkR, opR, hfnR, hblkR, hposR, htermR, hevalR⟩ := returned.terminator
        have hevalArgsR : Lir.evalArgs returned.frame.env [opR] = some [returned.word] := by
          simp [Lir.evalArgs, hevalR]
        have hbindR : Lir.bindParams saved.env saved.dsts [returned.word] =
            some (saved.env.insert dst returned.word) := by
          simp [saved, Lir.bindParams]
        exact Lir.step_ret_caller hfnR hblkR hposR htermR hevalArgsR hbindR
      have hwords1 : FusedWords returned.addresses
          (RawW.OmitW ((arrRawTablesOf F P pairs).varWidth source.fn)
            (Rt.Proof.Fused (arrTablesOf P pairs) function))
          (funcFirst bodies source.fn sourceFunction) source.env ρl₁ :=
        (returned.history.words before.frame.words before.frame.bounded).agree fun hlkp _ =>
          hkeep1 _ (before.frame.words.dom hlkp)
      have hraws1 : RawW.RawWordsW ((arrRawTablesOf F P pairs).varWidth source.fn) source.env ρl₁ :=
        before.frame.raws.agree fun hlkp _ => hkeep1 _ (before.frame.words.dom hlkp)
      have hretEqF : (arrRawTablesOf F P pairs).retWidth f = (arrLayoutOf F).retWidth f :=
        arrRawTablesOf_retWidth_lt F P pairs range
      have hrepF : RawW.SlotValW returned.addresses ((arrRawTablesOf F P pairs).retWidth f)
          returned.value returned.word := by
        rw [hretEqF]; exact returned.represented
      rcases hcont hrepF hfitX hwords1 hraws1 with
        ⟨finalTarget, hfinalRun, tracePost, nextCursor, nextWords, nextRaws⟩ | failPost
      · let finalSource : Cfg.Frame :=
          { source with rest := sourceTail, env := source.env.insert x returned.value }
        have resumedFrame : ArrFrameState F P pairs
            (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
            returned.addresses returned.heap.size (funcFirst bodies source.fn sourceFunction)
            function finalSource finalTarget (arrUniqSetsOf F bodies borrows uniqs) :=
          ⟨before.frame.lookup, ⟨restTail, hrestTail, nextCursor⟩, nextWords, nextRaws,
            (before.frame.bounded.mono returned.history.growth).insert x returned.bounded,
            before.frame.compatible.bind x returned.compatible⟩
        have rootEq : holdRoots (holdRoots external (owned₁ ++ slotVals)) [returned.value] =
            holdRoots external ((returned.value :: owned₁) ++ slotVals) := by
          funext location
          simp only [holdRoots, List.cons_append, refsIn_append, refsIn]
          omega
        have resumedHeap : ArrHeapState P pairs returned.heap returned.addresses returned.memory
            external ((returned.value :: owned₁) ++ slotVals) context base returned.bump limit
            regionBytes returned.slots returned.lists :=
          ⟨by rw [← rootEq]; exact returned.state.ready, returned.state.ordered,
            returned.state.compatible, returned.state.extent⟩
        have hreach : Own.Plain.ReachablePreserved H returned.heap external :=
          reachCallee.of_holdRoots
        have hpriv' : Own.Plain.PrivPreserved H returned.heap priv :=
          returned.privPreserved.mono (fun _ h => Or.inl h)
        have hfinalState : Lir.atState returned.memory context finalTarget.fn finalTarget.label
            finalTarget.pos finalTarget.env callers =
            { mem := returned.memory, ctx := context, stack := finalTarget :: callers } :=
          (arr_state_eq hfinalRun).symm
        rw [hfinalState] at tracePost
        have allTrace := traceCall.trans (calleeTrace.trans ((Lir.star_of_step returnStep).trans tracePost))
        have hrelAvail : ∀ z, ((Γ₁.clearBorrowedUniq bs args).release).avail z = true →
            Γ.avail z = true := fun z hz => by
          apply (hwkClr.trans weaker).avail
          simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.release, Own.Plain.Ctx.tokens_eq,
            Own.Plain.Ctx.borrowed_eq, Bool.or_eq_true] at hz ⊢
          rcases hz with ((h1 | h2) | h3) | h4
          · exact .inl (.inl (.inl h1))
          · exact .inl (.inl (.inr h2))
          · exfalso
            have hlt := pre₁.epochs z _ (by simpa using h3)
            omega
          · exact .inr h4
        have huokAll : ArrayUniq.UOk
            (if (uniqs.getD f ([], false)).2 then (Γ₁.clearBorrowedUniq bs args).release.addUniqOwn x
             else (Γ₁.clearBorrowedUniq bs args).release.addOwn x 1)
            (ArrayUniq.stepUniqBind uniqVars x (.call f args) uniqs F.ctors) :=
          before.uok.bindStep hbindOrig (fun y hu hi => (before.owned.uniqOk y hu).1 hi)
        cases hru : (uniqs.getD f ([], false)).2 with
        | true =>
          simp only [hru, ↓reduceIte, Bool.and_true] at typed huokAll
          have hvU : Own.Plain.UniqVal F.ctors returned.heap external
              ((returned.value :: owned₁) ++ slotVals) returned.value
              (!Own.Plain.mapHasEnsureUnique bodies) := by
            have hvU0 := returned.uniqRet hru
            cases hvEq : returned.value with
            | lit _ | erased => trivial
            | ctor0 c => simpa [hvEq, Own.Plain.UniqVal] using hvU0
            | loc l =>
              rw [hvEq] at hvU0
              obtain ⟨b, hc, hextH, hedge, _⟩ := hvU0
              simp only [holdRoots, refsIn_append] at hextH
              exact ⟨b, hc, by omega, hedge,
                by simp only [List.cons_append, refsIn_append, refsIn, ↓reduceIte]; omega⟩
          have state := (pre₃.bindUniqOwned fresh returned.den hbalAfter hvU
            (fun l hl => returned.retNoPriv l
              (pre₂.localPrivK_of_privPreserved pre₃ returned.privPreserved hl))).markDun
            (d := ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).2) (fun hd =>
              ⟨by simp [Own.Plain.Ctx.isUniq_addUniqOwn], _, Src.NatMap.get?_insert_self ..,
                Own.Plain.DunVal.of_balance hbalAfter ⟨hvU, fun q hq => by
                  obtain ⟨b, hc, he, hl⟩ := (returned.dunRet hd).2 q hq
                  exact ⟨b, hc, by simp only [holdRoots] at he; omega, hl⟩⟩⟩)
          have hshape' := arrShape_bind_update
            (Γ' := ((Γ₁.clearBorrowedUniq bs args).release.addUniqOwn x).markDun x
              ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).2)
            before.shape heap.ready heap.ordered
            returned.arrKinds returned.liveBack before.lexical.2.2.2.1
            ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkXFs⟩
            hvalOkX hrepOkX
            (fun z hne hz => by
              have hz' : ((Γ₁.clearBorrowedUniq bs args).release).avail z = true := by
                simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.markDun, Own.Plain.Ctx.addUniqOwn,
                  Own.Plain.Ctx.addOwn, Own.Plain.Ctx.tokens_eq, Own.Plain.Ctx.borrowed_eq,
                  Src.NatMap.get?_insert, hne, ↓reduceIte] at hz ⊢
                exact hz
              exact hrelAvail z hz')
            (fun z v hne hz hv => by
              obtain ⟨v', w', hv', _, hden'⟩ := state.den z hz
              rw [Src.NatMap.get?_insert, ite_eq_right hne] at hv'
              have : v' = v := Option.some.inj (hv'.symm.trans hv); subst this
              exact ⟨w', hden'⟩)
          have resumed : ArrActivation F P pairs
              (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) returned.heap
              returned.addresses returned.memory external (live ++ [x])
              (((Γ₁.clearBorrowedUniq bs args).release.addUniqOwn x).markDun x
                ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).2) Δ
              (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
              (returned.value :: owned₁) lex sourceJoins ownedJoins k
              (funcFirst bodies source.fn sourceFunction) function
              finalSource finalTarget borrows uniqs retUniq priv rslots slotVals
              jUniqs (arrUniqSetsOf F bodies borrows uniqs)
              (ArrayUniq.stepUniqBind uniqVars x (.call f args) uniqs F.ctors)
              (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs).duns
              retDun jDuns :=
            ⟨state, typed, resume returned.value, resumedFrame, hshape', bodyScope, hfinalRun,
              fused returned.value, fun hno => (code_hasToList_bind (before.noToList hno)).2,
              before.joinsNoToList, huokAll, before.uniqSetsOk.2, before.joinsUniqOk, before.uniqDecsOk.bind, before.joinsDecsOk,
              before.projNotIn.of_insert
                (projOf_clearBorrowedUniq.trans (Own.Plain.Ctx.takeOwnedUniqueArgs_weaker taken).projOf)
                (projOf_none_of_fresh before.owned fresh).1 (fun _ hz => ProjNotIn.stepUniqBind_sub hz),
              before.slotsNonArr.of_liveBack_owned before.owned returned.liveBack (fun s hs => by
                have hcb : ∀ (Γc : Ctx) (bs' : List Bool) (as' : List Fir.Arg),
                    (Γc.clearBorrowedUniq bs' as').rset = Γc.rset := fun Γc bs' as' => by
                  induction bs' generalizing Γc as' with
                  | nil => cases as' <;> simp only [Own.Plain.Ctx.clearBorrowedUniq]
                  | cons b bs'' ih =>
                    cases as' with
                    | nil => simp only [Own.Plain.Ctx.clearBorrowedUniq]
                    | cons a as'' =>
                      cases b with
                      | false => simp only [Own.Plain.Ctx.clearBorrowedUniq]; exact ih _ _
                      | true =>
                        cases a with
                        | var _ => simp only [Own.Plain.Ctx.clearBorrowedUniq]; split <;> exact ih _ _
                        | lit _ | erased => simp only [Own.Plain.Ctx.clearBorrowedUniq]; exact ih _ _
                have hr : (((Γ₁.clearBorrowedUniq bs args).release.addUniqOwn x).markDun x
                    ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).2).rset = Γ.rset := by
                  simpa [Own.Plain.Ctx.markDun, Ctx.addUniqOwn, Ctx.addOwn, Ctx.release, hcb Γ₁ bs args] using
                    (Own.Plain.Ctx.takeOwnedUniqueArgs_weaker taken).rset
                rw [hr] at hs; exact hs)⟩
          exact ArrResultAt.prefix allTrace hreach hpriv' returned.history returned.liveBack
            ⟨returned.memory, rfl, returned.arrKinds⟩ (by omega)
            (next returned.heap returned.addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
              (ArrayUniq.stepUniqBind uniqVars x (.call f args) uniqs F.ctors)
              (live ++ [x]) (((Γ₁.clearBorrowedUniq bs args).release.addUniqOwn x).markDun x
                ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).2) Δ
              (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
              (returned.value :: owned₁) lex ownedJoins sourceFunction function finalSource
              finalTarget returned.memory context base returned.bump limit regionBytes
              returned.slots returned.lists callers sourceLookup resumed resumedHeap)
        | false =>
          simp only [hru, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Own.Plain.Ctx.markDun_false] at typed huokAll
          have state := pre₃.bindOwned fresh returned.den hbalAfter
            (fun l hl => returned.retNoPriv l
              (pre₂.localPrivK_of_privPreserved pre₃ returned.privPreserved hl))
          have hshape' := arrShape_bind_update
            (Γ' := (Γ₁.clearBorrowedUniq bs args).release.addOwn x 1)
            before.shape heap.ready heap.ordered
            returned.arrKinds returned.liveBack before.lexical.2.2.2.1
            ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkXFs⟩
            hvalOkX hrepOkX
            (fun z hne hz => by
              have hz' : ((Γ₁.clearBorrowedUniq bs args).release).avail z = true := by
                simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.addOwn,
                  Own.Plain.Ctx.tokens_eq, Own.Plain.Ctx.borrowed_eq,
                  Src.NatMap.get?_insert, hne, ↓reduceIte] at hz ⊢
                exact hz
              exact hrelAvail z hz')
            (fun z v hne hz hv => by
              obtain ⟨v', w', hv', _, hden'⟩ := state.den z hz
              rw [Src.NatMap.get?_insert, ite_eq_right hne] at hv'
              have : v' = v := Option.some.inj (hv'.symm.trans hv); subst this
              exact ⟨w', hden'⟩)
          have resumed : ArrActivation F P pairs
              (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) returned.heap
              returned.addresses returned.memory external (live ++ [x])
              ((Γ₁.clearBorrowedUniq bs args).release.addOwn x 1) Δ
              (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
              (returned.value :: owned₁) lex sourceJoins ownedJoins k
              (funcFirst bodies source.fn sourceFunction) function
              finalSource finalTarget borrows uniqs retUniq priv rslots slotVals
              jUniqs (arrUniqSetsOf F bodies borrows uniqs)
              (ArrayUniq.stepUniqBind uniqVars x (.call f args) uniqs F.ctors)
              (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs).duns
              retDun jDuns :=
            ⟨state, typed, resume returned.value, resumedFrame, hshape', bodyScope, hfinalRun,
              fused returned.value, fun hno => (code_hasToList_bind (before.noToList hno)).2,
              before.joinsNoToList, huokAll, before.uniqSetsOk.2, before.joinsUniqOk, before.uniqDecsOk.bind, before.joinsDecsOk,
              before.projNotIn.of_insert
                (projOf_clearBorrowedUniq.trans (Own.Plain.Ctx.takeOwnedUniqueArgs_weaker taken).projOf)
                (projOf_none_of_fresh before.owned fresh).1 (fun _ hz => ProjNotIn.stepUniqBind_sub hz),
              before.slotsNonArr.of_liveBack_owned before.owned returned.liveBack (fun s hs => by
                have hcb : ∀ (Γc : Ctx) (bs' : List Bool) (as' : List Fir.Arg),
                    (Γc.clearBorrowedUniq bs' as').rset = Γc.rset := fun Γc bs' as' => by
                  induction bs' generalizing Γc as' with
                  | nil => cases as' <;> simp only [Own.Plain.Ctx.clearBorrowedUniq]
                  | cons b bs'' ih =>
                    cases as' with
                    | nil => simp only [Own.Plain.Ctx.clearBorrowedUniq]
                    | cons a as'' =>
                      cases b with
                      | false => simp only [Own.Plain.Ctx.clearBorrowedUniq]; exact ih _ _
                      | true =>
                        cases a with
                        | var _ => simp only [Own.Plain.Ctx.clearBorrowedUniq]; split <;> exact ih _ _
                        | lit _ | erased => simp only [Own.Plain.Ctx.clearBorrowedUniq]; exact ih _ _
                have hr : ((Γ₁.clearBorrowedUniq bs args).release.addOwn x 1).rset = Γ.rset := by
                  simpa [Ctx.addOwn, Ctx.release, hcb Γ₁ bs args] using
                    (Own.Plain.Ctx.takeOwnedUniqueArgs_weaker taken).rset
                rw [hr] at hs; exact hs)⟩
          exact ArrResultAt.prefix allTrace hreach hpriv' returned.history returned.liveBack
            ⟨returned.memory, rfl, returned.arrKinds⟩ (by omega)
            (next returned.heap returned.addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
              (ArrayUniq.stepUniqBind uniqVars x (.call f args) uniqs F.ctors)
              (live ++ [x]) ((Γ₁.clearBorrowedUniq bs args).release.addOwn x 1) Δ
              (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
              (returned.value :: owned₁) lex ownedJoins sourceFunction function finalSource
              finalTarget returned.memory context base returned.bump limit regionBytes
              returned.slots returned.lists callers sourceLookup resumed resumedHeap)
      · exact ArrResultAt.of_fails
          (fails_prefix (traceCall.trans (calleeTrace.trans (Lir.star_of_step returnStep))) failPost)
    by_cases hfast : ∃ e w, PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e ∧
        argumentWords[e.prefixLen]? = some w ∧ argumentWords[e.prefixLen + 1]? = some w
    · obtain ⟨e, w, he, hwa, hwb⟩ := hfast
      obtain ⟨callee, trueInfo, entered, houtcome, returned, calleeCost, calleeTrace⟩ :=
        arr_ptrEq_fastPath_result (clock := clock) (main := main) (retU := retU)
          (retD := ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).2)
          admission calleeLookup he den pre₂.localPriv_closed hprivArgs represented compatible
          hvalsOk fieldsArity calleeHeap hwa hwb (saved :: callers)
      have calledStep : Lir.step (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
          (Lir.atState memory context target.fn lbl pos ρl₁ callers) =
          .next { mem := memory, ctx := context, stack := callee :: saved :: callers } true := by
        simpa [Lir.atState, saved] using Lir.step_call
          (fr := { fn := target.fn, label := lbl, pos := pos, env := ρl₁ })
          (mem := memory) (ctx := context) (rest := callers)
          functionLookup outputLookup hpos statement evaluated entered
      have trace0 : Sem.Star (Lir.semStep (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll))
          { mem := memory, ctx := context, stack := target :: callers } 1
          { mem := memory, ctx := context, stack := callee :: saved :: callers } := by
        rw [hsame]
        simpa using traceCo.trans (Lir.star_of_step calledStep)
      have hevalEq : Sem.later clock
          (Fir.eval F · (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical) [] calleeSource.body) =
          Fir.evalCall F clock f logical := by
        rw [Fir.evalCall_of F clock calleeLookup logical, Fir.callFun, ite_eq_left arity]
      rw [hevalEq]
      rcases houtcome with hok | ⟨hto, hlt⟩ | hst
      · rw [hok]; simp only [Sem.Result.bind_ok]
        exact handleOk (.ctor trueInfo []) callee trace0 returned calleeCost calleeTrace
      · rw [hto]; simp only [Sem.Result.bind]
        exact .inl (Sem.Reaches.timeout_of_star trace0 (by rw [PtrEq.div_scale_eq_zero hlt]; omega))
      · rw [hst]; simp only [Sem.Result.bind]; trivial
    · have hguardSlow : ∀ e, PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e →
          argumentWords[e.prefixLen]? ≠ argumentWords[e.prefixLen + 1]? := by
        intro e he hEq
        obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
        obtain ⟨hfid', hpfx', _, _, _, _, _, fd', _, _, _, _, _, _, hfdLkp, hlenFd, _⟩ :=
          PtrEq.buildEntry?_spec hbuild
        have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
        have hfdSame : fd' = calleeSource := Option.some.inj ((hcfEq ▸ hfdLkp).symm.trans calleeLookup)
        subst fd'
        have hwaLen : argumentWords.length = e.prefixLen + 2 := by
          rw [represented.length_eq.symm, fieldsArity, hlenFd, hpfx']
        obtain ⟨wa, _, _, hwa, _⟩ := PtrEq.drop_eq_pair_getElem? hwaLen
        exact hfast ⟨e, wa, he, hwa, hEq.symm.trans hwa⟩
      obtain ⟨fd, block, consumedFd, callee, targetEnv, offset, body, lookup, blockLookup, erased,
        entered, traceEntry, _, activation⟩ :=
        arr_entry_activation admission.scopedProgram hparts admission.consuming admission.lowering main
          calleeLookup (priv := pre₂.localPriv) den balance hbrw huniq hdunCall
          pre₂.localPriv_closed
          hprivArgs represented compatible hvalsOk hrepsOk fieldsArity
          (({ source with rest := sourceTail }, x) :: []) context (saved :: callers) ll hguardSlow
      have calledStep : Lir.step (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
          (Lir.atState memory context target.fn lbl pos ρl₁ callers) =
          .next { mem := memory, ctx := context, stack := callee :: saved :: callers } true := by
        simpa [Lir.atState, saved] using Lir.step_call
          (fr := { fn := target.fn, label := lbl, pos := pos, env := ρl₁ })
          (mem := memory) (ctx := context) (rest := callers)
          functionLookup outputLookup hpos statement evaluated entered
      have trace0 : Sem.Star (Lir.semStep (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll))
          { mem := memory, ctx := context, stack := target :: callers } 1
          { mem := memory, ctx := context, stack := callee :: saved :: callers } := by
        rw [hsame]
        simpa using traceCo.trans (Lir.star_of_step calledStep)
      have trace := trace0.trans traceEntry
      simp only [Nat.add_zero] at trace
      cases clock with
      | zero =>
        simp only [Sem.later_zero, Sem.Result.bind, Nat.zero_div]
        exact .inl (Sem.Reaches.timeout_of_star trace (by omega))
      | succ smallerClock =>
        simp only [Sem.later_succ]
        let calleeCfg : Cfg.Frame := {
          fn := f
          blk := 0
          rest := block.body
          env := Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields }
        let calleeNative : Lir.Frame := { fn := f, label := offset, pos := 0, env := targetEnv }
        have execution := smaller smallerClock (Nat.lt_succ_self _) [] body H addresses
          (holdRoots external (owned₁ ++ slotVals)) retU pre₂.localPriv .leaf []
          ((Own.Plain.ownSigs F bodies borrows uniqs).jUniqs.getD f .leaf)
          ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).2
          ((Own.Plain.ownSigs F bodies borrows uniqs).jDuns.getD f .leaf)
          (ArrayUniq.funEntryUniq (calleeSource.params.map Prod.fst) bs us)
          (calleeSource.params.map Prod.fst)
          (Ctx.entryWith (calleeSource.params.map Prod.fst) bs us
            ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).1) .leaf
          (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical)
          (Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields)
          (Own.Plain.selectOwnedVals bs fields) [] []
          calleeSource consumedFd calleeCfg calleeNative memory context base bump limit regionBytes
          slots lists (saved :: callers) calleeLookup activation calleeHeap
        rw [erased] at execution
        cases result : Fir.eval F smallerClock
            (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical) [] calleeSource.body with
        | ok value =>
          rw [result] at execution
          simp only [Sem.Result.bind]
          rcases execution with ⟨returned, calleeCost, calleeTrace⟩ | failed
          · exact handleOk value callee trace0 returned (0 + calleeCost) (traceEntry.trans calleeTrace)
          · exact ArrResultAt.of_fails (fails_prefix trace failed)
        | timeout =>
          rw [result] at execution
          simp only [Sem.Result.bind]
          have hdiv := PtrEq.div_scale_succ_le smallerClock
            (PtrEq.ptrClockScale F (arrLayoutOf F).cert regionBytes)
            (PtrEq.ptrClockScale_pos F (arrLayoutOf F).cert regionBytes)
          exact Sem.Forward.TimeoutOrFail.star trace fun enough => execution.down (by omega)
        | resource resource =>
          rw [result] at execution
          simp only [Sem.Result.bind]
          exact fails_prefix trace execution
        | trap =>
          rw [result] at execution
          simp only [Sem.Result.bind]
          rcases execution with ⟨cost, terminal, calleeTrace, trapped⟩ | failed
          · exact .inl ⟨_, terminal, trace.trans calleeTrace, trapped⟩
          · exact .inr (fails_prefix trace failed)
        | stuck => trivial
  · exact ArrResultAt.of_fails (by rw [hsame]; exact failure)

private theorem slotValW_same_rawness {F : Fir.Program} {srcFn calleeFn : Nat} {srcFd : Fir.Fun}
    {H : Own.Heap} {addresses : AddressMap} {outVal : Fir.Val} {v : Own.RVal} {w : Lir.Word}
    (hparts : ArrLayoutOkParts F (arrLayoutOf F)) (hsrc : F.fun? srcFn = some srcFd)
    (hden : Own.Proof.Den H v outVal)
    (hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc ((arrLayoutOf F).cert.fn srcFn).ret outVal)
    (hsame : ((arrLayoutOf F).retWidth srcFn).isSome = ((arrLayoutOf F).retWidth calleeFn).isSome)
    (hrep : RawW.SlotValW addresses ((arrLayoutOf F).retWidth calleeFn) v w) :
    RawW.SlotValW addresses ((arrLayoutOf F).retWidth srcFn) v w := by
  cases h1 : (arrLayoutOf F).retWidth srcFn <;> cases h2 : (arrLayoutOf F).retWidth calleeFn
  · rw [h2] at hrep; exact hrep
  · simp [h1, h2] at hsame
  · simp [h1, h2] at hsame
  · rename_i w1 w2
    rw [h2] at hrep
    obtain ⟨n, hvEq, hn2, hwEq⟩ := hrep.lit
    obtain ⟨n', hvEq', hn1⟩ := ValOk_of_den_natFit hden hvalOk (hparts.retOk hsrc h1).2
    subst hvEq; cases hvEq'
    exact ⟨WantFit.lt_size hn1 (Nat.lt_of_lt_of_le hn2 (IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW.width_size_le_u64 w2)), hwEq⟩

set_option maxHeartbeats 800000 in
/-- **`.tcall f args`** on the certified RC array route (self-tail via `CursorRaw.jump_step`,
cross-function tail via `CursorRaw.tail_step`). -/
theorem arr_tail_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    (smaller : ∀ k, k < clock → ArrPhysicalAtClock F P config pairs main k borrows bodies uniqs ll
      (duns := (Own.Plain.ownSigs F bodies borrows uniqs).duns))
    {f : Fir.FunId} {args : List Fir.Arg} :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.tcall f args) borrows bodies uniqs ll
      (duns := (Own.Plain.ownSigs F bodies borrows uniqs).duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins (.tcall f args))
    F.ctors retUniq priv _ _ _ _ _
  have scope : (Own.Plain.signatures F).lookup f = some args.length ∧
      args.all (Own.Plain.argIn live) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true] using before.scope
  obtain ⟨calleeSource, calleeRange, calleeLookup, calleeArity⟩ :=
    Own.Plain.signatures_lookup scope.1
  obtain ⟨hretU, Γ', taken, htb, closed⟩ := Own.Plain.checkCode_tcall before.typed
  obtain ⟨hretD, hdA⟩ := Own.Plain.checkCode_tcall_dun before.typed
  let bs := borrows.getD f []
  let us := (uniqs.getD f ([], false)).1
  let retU := (uniqs.getD f ([], false)).2
  obtain ⟨fields, logical, owned₁, ownArgs, sourceArgs, den, inv₁, refs, hw₁, hbrw, huniq, havArgs⟩ :=
    Own.Plain.takeOwnedUniqueArgs_tail_sem before.owned taken htb closed
  have hdunCall : ∀ v, v ∈ Own.Plain.selectUniqueVals bs
      (Own.Plain.zipAnd us ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).1)
      fields →
      Own.Plain.DunVal F.ctors H external (Own.Plain.selectOwnedVals bs fields) v
        (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro v hv
    obtain ⟨hvU, hvD⟩ := Own.Plain.selectUniqueVals_zipAnd _ _ _ fields v hv
    obtain ⟨a, ha, hev⟩ := Own.Plain.Ctx.dunArgs_vals hdA ownArgs v hvD
    exact (before.owned.argDun_val ha hev).of_uniqVal (huniq v hvU)
  obtain ⟨toks₁, tokens₁, roots₁⟩ := inv₁.roots
  have none := Own.Plain.closed_nil tokens₁ closed
  subst none
  have empty := Own.Plain.EnvRoots.nil_inv roots₁
  subst empty
  obtain ⟨skeys, hsk, hsr⟩ := before.owned.slotRoots
  have hsnil := (hsk.same hw₁.rset).closed_nil (Own.Plain.closed_rset closed)
  subst hsnil
  have hsv := Own.Plain.EnvRoots.nil_inv hsr
  subst hsv
  have hprivArgs : ∀ l, priv l → ∀ v, v ∈ fields → v ≠ .loc l := by
    intro l hl v hv hEq; subst hEq
    obtain ⟨a, hma, ha⟩ := arr_evalArgs_mem_arg ownArgs (.loc l) hv
    cases a with
    | lit _ | erased => simp [Own.evalArg] at ha
    | var y => exact before.owned.privNoVar l hl y (havArgs y hma) ha
  have refs' : Own.Plain.SameRefs roots (Own.Plain.selectOwnedVals bs fields) := by simpa using refs
  have balance : Balance H external (Own.Plain.selectOwnedVals bs fields) :=
    refs'.balance (by simpa using before.owned.counts)
  have calleeHeap : ArrHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals bs fields ++ []) context base bump limit regionBytes slots lists :=
    ⟨by simpa only [List.append_nil] using (by rw [← holdRoots_sameRefs refs']; simpa using heap.ready),
      heap.ordered, heap.compatible, heap.extent⟩
  have arity := source_call_arity scope.1 calleeLookup sourceArgs
  have fieldsArity : fields.length = calleeSource.params.length :=
    (Own.evalArgs_length ownedEnv ownArgs).trans calleeArity.symm
  have frameArgs : Own.evalArgs source.env args = some fields :=
    Cfg.Proof.evalArgs_sub before.lexical.1 ownArgs
  have hreach : Own.Plain.ReachablePreserved H H external :=
    Own.Plain.ReachablePreserved.refl H external
  have hpriv : Own.Plain.PrivPreserved H H priv :=
    Own.Plain.PrivPreserved.refl
  have history : HeapHistory H.size addresses H.size addresses := ⟨Nat.le_refl _, fun _ _ => rfl⟩
  have hparts := admission.arrLayoutParts
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
  cases hcodeOk with | tcall hargsOk hretLe =>
  rw [href.retEq] at hretLe
  have hflows := before.shape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Bool.and_eq_true] at hflows
  have hvalsOk : Fir.Shape.ValsOk (arrLayoutOf F).cert Fir.Shape.arrEnc
      ((arrLayoutOf F).cert.fn f).params logical :=
    arrShape_args_valOk henvFs hargsOk sourceArgs
  have hrepsOk : Sem.Forall2 (RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory))
      ((arrLayoutOf F).cert.fn f).params fields :=
    arrShape_args_valRepOk hparts before.shape href hargsOk hflows.1 ownArgs havArgs
  rw [Fir.eval_tcall, sourceArgs]
  simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
  rw [Fir.evalCall_of F clock calleeLookup logical]
  unfold Fir.callFun
  rw [ite_eq_left arity]
  have entryLayout := before.layout
  obtain ⟨fd, scopeNames, params, acc, next, supply, low, slotBase, lookup, sourceRange, layout, cursor,
    sub, below, loSlot, slotSub, names, vb, rc, saved⟩ := before.layout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let sourceBlock : Cfg.Block :=
    { params, body := acc.reverse, term := Cfg.Proof.tcallTerm source.fn f args }
  have blockLookup : fd.blocks[source.blk]? = some sourceBlock := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Fun.block?] using layout
  have programSize : P.base.size = F.size :=
    generate_size (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using sourceRange
  by_cases self : f = source.fn
  · subst f
    have sameCallee : calleeSource = sourceFunction :=
      Option.some.inj (calleeLookup.symm.trans sourceLookup)
    subst calleeSource
    by_cases hfast : ∃ e w,
        PtrEq.lookupEntry (arrPtrEqPlan F borrows) source.fn = some e ∧
        e.hasSelfTail = true ∧
        (fields[e.prefixLen]?.bind (valueWord addresses)) = some w ∧
        (fields[e.prefixLen + 1]?.bind (valueWord addresses)) = some w
    · obtain ⟨e, w, he, hselfTail, hwaF, hwbF⟩ := hfast
      let edge : Cfg.Edge := { target := 0, args, back := true }
      have hblockEq : sourceBlock = { params, body := acc.reverse, term := .jump edge } := by
        simp [sourceBlock, Cfg.Proof.tcallTerm, edge]
      have member : edge ∈ sourceBlock.term.edges := by rw [hblockEq]; simp [Cfg.Term.edges]
      obtain ⟨bodyS, _, bodySLkp, _, _, _, _⟩ :=
        arr_checked_owned_body admission.scopedProgram sourceLookup
      obtain ⟨entryFd, entryBlock, entryLookup, entryBlockLookup, entryParams, entryLength, _, _⟩ :=
        checked_entry_block admission.scopedProgram sourceRange sourceLookup bodySLkp
      have sameEntry : entryFd = fd := Option.some.inj (entryLookup.symm.trans lookup)
      subst entryFd
      obtain ⟨origS, actS, _, origSLkp, rcptS, actSLkp, targetLkpS, layoutS, _, _, _, hselfLoopS⟩ :=
        arrSource_ptrEq_layout admission.scopedProgram admission.consuming admission.lowering main
          nativeRange ll
      have sameOrig : origS = fd := Option.some.inj (origSLkp.symm.trans lookup)
      subst origS
      have sameAct : actS = function := Option.some.inj (actSLkp.symm.trans before.frame.lookup)
      subst actS
      obtain ⟨cSourceBody, _, actualBlockLookup⟩ := (arrConsume_function_parts rcptS).2.2.2.2.2 blockLookup
      obtain ⟨entryBody, _, actualEntryLookup⟩ :=
        (arrConsume_function_parts rcptS).2.2.2.2.2 entryBlockLookup
      obtain ⟨restInstrs, consumeRest, rawCursor⟩ := before.frame.cursor
      rw [finished] at consumeRest
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
      subst restInstrs
      have hsrc : { source with rest := [] } = source := by cases source; simp_all
      rw [hsrc] at rawCursor
      have real := arrChecked_consumed_sup admission.scopedProgram sourceRange sourceLookup lookup rcptS
      have hpw : (arrRawTablesOf F P pairs).paramWidths source.fn 0 =
          (({ entryBlock with body := entryBody }.params).map Prod.fst).map
            ((arrRawTablesOf F P pairs).varWidth source.fn) := by
        rw [List.map_map]
        exact arrRawTablesOf_paramWidths_lt F P pairs nativeRange before.frame.lookup actualEntryLookup
      obtain ⟨hpsOk, _⟩ := hparts.checked.funs source.fn sourceFunction sourceLookup
      have hfit : WantsFit ((arrRawTablesOf F P pairs).paramWidths source.fn 0) fields := by
        rw [hpw]
        change WantsFit ((entryBlock.params.map Prod.fst).map ((arrLayoutOf F).varWidth source.fn)) fields
        rw [entryParams]
        exact arrShape_wantsFit_params hparts sourceLookup (FsRefines.refl _) hpsOk hvalsOk den
      have hlen : entryBlock.params.length = fields.length := entryLength.trans fieldsArity.symm
      obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
      obtain ⟨hfid', hpfx', _, _, _, _, _, fd', pa, pb, _, _, _, _, hfdLkp, hlenFd, hdropFd,
          hwaNone, hwbNone, _⟩ := PtrEq.buildEntry?_spec hbuild
      have hcfEq : cand.fid = source.fn := hfid'.symm.trans hfidEq
      have hfdSame : fd' = sourceFunction :=
        Option.some.inj ((hcfEq ▸ hfdLkp).symm.trans sourceLookup)
      subst fd'
      let origFunc := arrRawSource config F P pairs source.fn
      have hinstFunc : arrPtrEqSource config F P borrows pairs source.fn =
          PtrEq.instrumentFuncAtBase (layoutOf P) e (arrPtrEqBase config F P pairs source.fn) origFunc := by
        simp [arrPtrEqSource, PtrEq.instrumentAtBase, he, origFunc]
      have hloop : PtrEq.isLoopGuard e origFunc = true := by
        simp [PtrEq.isLoopGuard, hselfTail, origFunc, hselfLoopS e he hselfTail]
      have hpe : (arrPtrEqSource config F P borrows pairs source.fn).params = origFunc.params := by
        rw [hinstFunc, PtrEq.instrumentFuncAtBase_params]
      have horigParamsLen : origFunc.params.length = e.prefixLen + 2 := by
        rw [← hpe]
        obtain ⟨_, _, h1 | h2 | ⟨_, _, _, h3 | h4⟩ | h5⟩ := layoutS.entry actualEntryLookup
        · rw [h1.2.2, List.length_map, entryLength, hlenFd, hpfx']
        · rw [h2.2.2.2.2.2, entryLength, hlenFd, hpfx']
        · rw [h3.2.2, List.length_map, entryLength, hlenFd, hpfx']
        · rw [h4.2.2.2.2.2, entryLength, hlenFd, hpfx']
        · rw [h5.2.2.2.2.2.1, entryLength, hlenFd, hpfx']
      obtain ⟨pa', pb', hdrop', _, _⟩ := PtrEq.drop_eq_pair_getElem? horigParamsLen
      obtain ⟨hblk0, hblk1, _, _⟩ := PtrEq.instrumentFuncAtBase_blocks_getElem?_loop (layoutOf P) e
        (arrPtrEqBase config F P pairs source.fn) origFunc hloop hdrop'
      rw [← hinstFunc] at hblk0 hblk1
      rw [← hpe] at hblk0
      have hb1len : ((List.range origFunc.params.length).map
          (arrPtrEqBase config F P pairs source.fn + ·)).length =
          ({ entryBlock with body := entryBody } : Cfg.Block).params.length := by
        simp [horigParamsLen, entryLength, hlenFd, hpfx']
      have htermJump : ({ sourceBlock with body := cSourceBody } : Cfg.Block).term = .jump edge := by
        rw [hblockEq]
      rcases CursorRaw.jump_to_loop_guard before.frame.lookup actualBlockLookup actualEntryLookup
          targetLkpS hblk0 hblk1 rawCursor finished htermJump rfl hb1len
          before.frame.words before.frame.raws real frameArgs hfit hlen
          before.running memory context callers with
        ⟨costJ, wds, ρ1, ρg, hcost1, hslots, hbindG, traceJump⟩ | failure
      · have hlenMap : (sourceFunction.params.map Prod.fst).length = cand.prefixLen + 2 := by
          rw [List.length_map, hlenFd]
        obtain ⟨pa'', pb'', hdropFd', hpaIdx, hpbIdx⟩ := PtrEq.drop_eq_pair_getElem? hlenMap
        rw [hdropFd, List.cons.injEq, List.cons.injEq] at hdropFd'
        obtain ⟨rfl, rfl, _⟩ := hdropFd'
        have hfieldsPfx : fields.length = e.prefixLen + 2 := by omega
        have hwdsPfx : wds.length = e.prefixLen + 2 := hslots.length_eq.symm.trans hfieldsPfx
        obtain ⟨va, vb, _, hvaF', hvbF'⟩ := PtrEq.drop_eq_pair_getElem? hfieldsPfx
        obtain ⟨wa, wb, _, hwaW, hwbW⟩ := PtrEq.drop_eq_pair_getElem? hwdsPfx
        have hslotsM : RawW.SlotsRelW addresses
            ((sourceFunction.params.map Prod.fst).map ((arrLayoutOf F).varWidth source.fn))
            fields wds := by
          have h1 := hslots
          rw [hpw] at h1
          change RawW.SlotsRelW addresses
            ((entryBlock.params.map Prod.fst).map ((arrLayoutOf F).varWidth source.fn))
            fields wds at h1
          rwa [entryParams] at h1
        have hslotA := arr_slotsRelW_getElem? hslotsM hvaF' hwaW
        have hslotB := arr_slotsRelW_getElem? hslotsM hvbF' hwbW
        have hgetWa : ((sourceFunction.params.map Prod.fst).map ((arrLayoutOf F).varWidth source.fn)).getD
            e.prefixLen none = none := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpfx', hpaIdx]
          simpa [hcfEq] using hwaNone
        have hgetWb : ((sourceFunction.params.map Prod.fst).map ((arrLayoutOf F).varWidth source.fn)).getD
            (e.prefixLen + 1) none = none := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpfx', hpbIdx]
          simpa [hcfEq] using hwbNone
        rw [hgetWa] at hslotA
        rw [hgetWb] at hslotB
        have hwaEq : wa = w := by
          rw [hvaF', Option.bind_some, hslotA] at hwaF
          exact Option.some.inj hwaF
        have hwbEq : wb = w := by
          rw [hvbF', Option.bind_some, hslotB] at hwbF
          exact Option.some.inj hwbF
        subst hwaEq hwbEq
        have compatible := before.frame.compatible.args (edge_live actualBlockLookup member) frameArgs
        have hfnInstLkp : (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll).funcs[source.fn]? =
            some (PtrEq.instrumentFuncAtBase (layoutOf P) e (arrPtrEqBase config F P pairs source.fn) origFunc) := by
          rw [← hinstFunc]; exact targetLkpS
        obtain ⟨trueInfo, houtcome, returned, costF, traceFast⟩ :=
          arr_ptrEq_loopFastPath_result (clock := clock) (main := main) (retU := retUniq) (retD := retDun)
            admission sourceLookup he hfnInstLkp hloop horigParamsLen den before.owned.privClosed
            hprivArgs hslotsM compatible hvalsOk fieldsArity calleeHeap hbindG hwaW hwbW callers
        have hevalEq : Sem.later clock
            (Fir.eval F · (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical) [] sourceFunction.body) =
            Fir.evalCall F clock source.fn logical := by
          rw [Fir.evalCall_of F clock sourceLookup logical, Fir.callFun, ite_eq_left arity]
        rw [hevalEq]
        rcases houtcome with hok | ⟨hto, hlt⟩ | hst
        · rw [hok]; exact .inl ⟨returned, _, traceJump.trans traceFast⟩
        · rw [hto]
          exact Sem.Forward.TimeoutOrFail.star traceJump (by rw [PtrEq.div_scale_eq_zero hlt]; omega)
        · rw [hst]; trivial
      · exact ArrResultAt.of_fails failure
    · have hloopGuard : ∀ fnLir starts,
          (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll).funcs[source.fn]? = some fnLir →
          LoweredRaw (arrRawTablesOf F P pairs) source.fn function fnLir starts →
          ∀ blk0, function.blocks[0]? = some blk0 →
          LoopGuardAtRaw function fnLir blk0 starts →
          ∀ (pfx : Nat) (wds : List Lir.Word),
            RawW.SlotsRelW addresses
              ((blk0.params.map Prod.fst).map ((arrRawTablesOf F P pairs).varWidth source.fn))
              fields wds →
            wds.length = pfx + 2 →
            ∃ wa wb, wds[pfx]? = some wa ∧ wds[pfx + 1]? = some wb ∧ wa ≠ wb := by
        intro fnLir starts hfnLkp _ blk0 hblk0Lkp hlg pfx wds hslots hlenW
        obtain ⟨bodyS, _, bodySLkp, _, _, _, _⟩ :=
          arr_checked_owned_body admission.scopedProgram sourceLookup
        obtain ⟨entryFd, entryBlock, entryLookup, entryBlockLookup, entryParams, entryLength, _, _⟩ :=
          checked_entry_block admission.scopedProgram sourceRange sourceLookup bodySLkp
        have sameEntry : entryFd = fd := Option.some.inj (entryLookup.symm.trans lookup)
        subst entryFd
        obtain ⟨origS, actS, _, origSLkp, rcptS, actSLkp, targetLkpS, layoutS, hungS, hrawNeS, _, _⟩ :=
          arrSource_ptrEq_layout admission.scopedProgram admission.consuming admission.lowering main
            nativeRange ll
        have sameOrig : origS = fd := Option.some.inj (origSLkp.symm.trans lookup)
        subst origS
        have sameAct : actS = function := Option.some.inj (actSLkp.symm.trans before.frame.lookup)
        subst actS
        have hfnEq : fnLir = arrPtrEqSource config F P borrows pairs source.fn :=
          Option.some.inj (hfnLkp.symm.trans targetLkpS)
        subst hfnEq
        obtain ⟨entryBody, _, actualEntryLookup⟩ :=
          (arrConsume_function_parts rcptS).2.2.2.2.2 entryBlockLookup
        have hblk0Same : blk0 = { entryBlock with body := entryBody } :=
          Option.some.inj (hblk0Lkp.symm.trans actualEntryLookup)
        subst hblk0Same
        cases he : PtrEq.lookupEntry (arrPtrEqPlan F borrows) source.fn with
        | none =>
          exact False.elim ((hungS he).2 function _ actualEntryLookup
            (loopGuardAtRaw_of_lowered actualEntryLookup layoutS hlg))
        | some e =>
          obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
          obtain ⟨hfid', hpfx', _, _, _, _, _, fd', pa, pb, _, _, _, _, hfdLkp, hlenFd, hdropFd,
              hwaNone, hwbNone, _⟩ := PtrEq.buildEntry?_spec hbuild
          have hcfEq : cand.fid = source.fn := hfid'.symm.trans hfidEq
          have hfdSame : fd' = sourceFunction :=
            Option.some.inj ((hcfEq ▸ hfdLkp).symm.trans sourceLookup)
          subst fd'
          have hpfxEq : pfx = e.prefixLen := by
            have := hslots.length_eq
            omega
          subst hpfxEq
          let origFunc := arrRawSource config F P pairs source.fn
          have hinstFunc : arrPtrEqSource config F P borrows pairs source.fn =
              PtrEq.instrumentFuncAtBase (layoutOf P) e (arrPtrEqBase config F P pairs source.fn) origFunc := by
            simp [arrPtrEqSource, PtrEq.instrumentAtBase, he, origFunc]
          have hselfTail : e.hasSelfTail = true := by
            cases hst : e.hasSelfTail with
            | true => rfl
            | false =>
              have hnoLoop : PtrEq.isLoopGuard e origFunc = false := by
                simp [PtrEq.isLoopGuard, hst]
              have horigLen : origFunc.params.length = e.prefixLen + 2 := by
                have hpe : (arrPtrEqSource config F P borrows pairs source.fn).params = origFunc.params := by
                  rw [hinstFunc, PtrEq.instrumentFuncAtBase_params]
                rw [← hpe, hlg.2.2.2.2.2.1, entryLength, hlenFd, hpfx']
              obtain ⟨pa', pb', hdrop', _, _⟩ := PtrEq.drop_eq_pair_getElem? horigLen
              obtain ⟨hbr0, _, _⟩ := PtrEq.instrumentFuncAtBase_blocks_getElem? (layoutOf P) e
                (arrPtrEqBase config F P pairs source.fn) origFunc hrawNeS hdrop' hnoLoop
              rw [← hinstFunc] at hbr0
              rw [hlg.2.2.1] at hbr0
              cases hbr0
          have hlenMap : (sourceFunction.params.map Prod.fst).length = cand.prefixLen + 2 := by
            rw [List.length_map, hlenFd]
          obtain ⟨pa', pb', hdropFd', hpaIdx, hpbIdx⟩ := PtrEq.drop_eq_pair_getElem? hlenMap
          rw [hdropFd, List.cons.injEq, List.cons.injEq] at hdropFd'
          obtain ⟨rfl, rfl, _⟩ := hdropFd'
          have hfieldsPfx : fields.length = e.prefixLen + 2 := by omega
          obtain ⟨va, vb, _, hvaF', hvbF'⟩ := PtrEq.drop_eq_pair_getElem? hfieldsPfx
          obtain ⟨wa, wb, _, hwaW, hwbW⟩ := PtrEq.drop_eq_pair_getElem? hlenW
          have hslotsM : RawW.SlotsRelW addresses
              ((sourceFunction.params.map Prod.fst).map ((arrLayoutOf F).varWidth source.fn))
              fields wds := by
            have h1 := hslots
            change RawW.SlotsRelW addresses
              ((entryBlock.params.map Prod.fst).map ((arrLayoutOf F).varWidth source.fn))
              fields wds at h1
            rwa [entryParams] at h1
          have hslotA := arr_slotsRelW_getElem? hslotsM hvaF' hwaW
          have hslotB := arr_slotsRelW_getElem? hslotsM hvbF' hwbW
          have hgetWa : ((sourceFunction.params.map Prod.fst).map ((arrLayoutOf F).varWidth source.fn)).getD
              e.prefixLen none = none := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpfx', hpaIdx]
            simpa [hcfEq] using hwaNone
          have hgetWb : ((sourceFunction.params.map Prod.fst).map ((arrLayoutOf F).varWidth source.fn)).getD
              (e.prefixLen + 1) none = none := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpfx', hpbIdx]
            simpa [hcfEq] using hwbNone
          rw [hgetWa] at hslotA
          rw [hgetWb] at hslotB
          refine ⟨wa, wb, hwaW, hwbW, fun hEq => ?_⟩
          subst hEq
          exact hfast ⟨e, wa, he, hselfTail,
            by rw [hvaF', Option.bind_some]; exact hslotA,
            by rw [hvbF', Option.bind_some]; exact hslotB⟩
      rcases arr_self_entry_activation admission.scopedProgram hparts admission.consuming sourceLookup
          entryLayout before.frame ownArgs den balance hbrw huniq hdunCall
          before.owned.privClosed hprivArgs hvalsOk hrepsOk fieldsArity hloopGuard
          before.running context [] callers with entered | failure
      · obtain ⟨after, final, cost, body, erased, activation, sameFn, trace, charged⟩ := entered
        cases clock with
        | zero =>
          simp only [Sem.later_zero, Nat.zero_div]
          exact Sem.Forward.TimeoutOrFail.star trace (fun h => by omega)
        | succ next' =>
          simp only [Sem.later_succ]
          have execution := smaller next' (Nat.lt_succ_self _) [] body H addresses external retU priv .leaf []
            ((Own.Plain.ownSigs F bodies borrows uniqs).jUniqs.getD source.fn .leaf)
            ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD source.fn ([], false)).2
            ((Own.Plain.ownSigs F bodies borrows uniqs).jDuns.getD source.fn .leaf)
            (ArrayUniq.funEntryUniq (sourceFunction.params.map Prod.fst) bs us)
            (sourceFunction.params.map Prod.fst)
            (Ctx.entryWith (sourceFunction.params.map Prod.fst) bs us
              ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD source.fn ([], false)).1) .leaf
            (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical)
            (Own.bindAll .leaf (sourceFunction.params.map Prod.fst) fields)
            (Own.Plain.selectOwnedVals bs fields) [] [] sourceFunction
            function after final memory context base bump limit regionBytes slots lists callers
            (by rw [sameFn]; exact sourceLookup) (by simpa only [sameFn] using activation) calleeHeap
          rw [erased, sameFn] at execution
          have hdiv := PtrEq.div_scale_succ_le next'
            (PtrEq.ptrClockScale F (arrLayoutOf F).cert regionBytes)
            (PtrEq.ptrClockScale_pos F (arrLayoutOf F).cert regionBytes)
          exact ArrResultAt.prefix trace hreach hpriv history (LiveBack.refl H)
            ⟨memory, rfl, arrKindsPreserved_refl H addresses memory⟩ (by omega)
            (ArrResultAt.weaken (fun hr => ⟨hretU hr, rfl, rfl⟩)
              (fun hr => ⟨hretD hr, rfl, rfl⟩) (fun _ h => h) execution (.inr rfl) (.inr rfl))
      · exact ArrResultAt.of_fails failure
  · have terminal : sourceBlock.term = .tcall f args := by
      simp [sourceBlock, Cfg.Proof.tcallTerm, self]
    obtain ⟨original, actual, originalLookup, receipt, consumedLookup⟩ :=
      arrConsumeAll_entry admission.consuming nativeRange
    have sameOriginal : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
    subst original
    have sameActual : actual = function :=
      Option.some.inj (consumedLookup.symm.trans before.frame.lookup)
    subst actual
    obtain ⟨consumedBody, _, consumedBlock⟩ :=
      (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
    have argsLive : ∀ arg ∈ args, Rt.Proof.LiveArg (Rt.Proof.Fused (arrTablesOf P pairs) function) arg :=
      fused_term_live consumedBlock (fun x member => by
        simp only [Rt.Proof.otherUses, List.mem_append]
        exact .inr (by simpa [sourceBlock, Cfg.Proof.tcallTerm, self, Cfg.Check.termVars]
          using Rt.Proof.argVars_of_mem member))
    have compatible := before.frame.compatible.args argsLive frameArgs
    obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
    rw [finished] at consumeRest
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
    subst rest
    have hsrc : { source with rest := [] } = source := by cases source; simp_all
    rw [hsrc] at position
    have hsup := arrChecked_consumed_sup admission.scopedProgram sourceRange sourceLookup lookup receipt
    have rangeF : f < P.base.size := by simpa only [programSize] using calleeRange
    obtain ⟨hpsCallee, _⟩ := hparts.checked.funs f calleeSource calleeLookup
    obtain ⟨bodyCallee, _, bodyCalleeLkp, _, _, _⟩ :=
      checked_body_shape (nc := false) admission.scopedProgram calleeLookup
    obtain ⟨fdCallee, blkCallee, lkpCallee, blkCalleeLkp, calleeParamsEq, _, _, _⟩ :=
      checked_entry_block admission.scopedProgram calleeRange calleeLookup bodyCalleeLkp
    obtain ⟨origCallee, actCallee, origCalleeLkp, rcptCallee, actCalleeLkp⟩ :=
      arrConsumeAll_entry admission.consuming rangeF
    have hCalleeEq : origCallee = fdCallee := Option.some.inj (origCalleeLkp.symm.trans lkpCallee)
    subst origCallee
    obtain ⟨_, _, actBlkCalleeLkp⟩ := (arrConsume_function_parts rcptCallee).2.2.2.2.2 blkCalleeLkp
    have hpwCallee : (arrRawTablesOf F P pairs).paramWidths f 0 =
        (calleeSource.params.map Prod.fst).map ((arrLayoutOf F).varWidth f) := by
      rw [arrRawTablesOf_paramWidths_lt F P pairs rangeF actCalleeLkp actBlkCalleeLkp]
      rw [← calleeParamsEq, List.map_map]; rfl
    have hfitArgs : WantsFit ((arrRawTablesOf F P pairs).paramWidths f 0) fields := by
      rw [hpwCallee]
      exact arrShape_wantsFit_params hparts calleeLookup (FsRefines.refl _) hpsCallee hvalsOk den
    rcases CursorRaw.tail_step before.frame.lookup consumedBlock position finished terminal
        before.frame.words before.frame.raws hsup frameArgs hfitArgs
        before.running memory context callers with success | failure
    · obtain ⟨argumentWords, represented, hdispatch⟩ := success
      rw [hpwCallee] at represented
      have hretEqSrc : (arrRawTablesOf F P pairs).retWidth source.fn = (arrLayoutOf F).retWidth source.fn :=
        arrRawTablesOf_retWidth_lt F P pairs nativeRange
      have hretEqF : (arrRawTablesOf F P pairs).retWidth f = (arrLayoutOf F).retWidth f :=
        arrRawTablesOf_retWidth_lt F P pairs rangeF
      by_cases hfast : ∃ e w, PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e ∧
          argumentWords[e.prefixLen]? = some w ∧ argumentWords[e.prefixLen + 1]? = some w
      · obtain ⟨e, w, he, hwa, hwb⟩ := hfast
        have hevalEq : Sem.later clock
            (Fir.eval F · (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical) [] calleeSource.body) =
            Fir.evalCall F clock f logical := by
          rw [Fir.evalCall_of F clock calleeLookup logical, Fir.callFun, ite_eq_left arity]
        obtain ⟨callee, trueInfo, entered, houtcome, retdDirect, costDirect, traceC_direct⟩ :=
          arr_ptrEq_fastPath_result (clock := clock) (main := main) (retU := retU)
            (retD := ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).2)
            admission calleeLookup he den before.owned.privClosed hprivArgs represented compatible
            hvalsOk fieldsArity calleeHeap hwa hwb callers
        rw [hevalEq]
        rcases hdispatch entered with ⟨hsameRaw, traceDirect⟩ | ⟨callerFrame, traceWrap, hwrapPost⟩
        · rcases houtcome with hok | ⟨hto, hlt⟩ | hst
          · rw [hok]
            have hretValOk' : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
                ((arrLayoutOf F).cert.fn source.fn).ret (.ctor trueInfo []) :=
              Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert
                ((arrLayoutOf F).cert.fn f).ret ((arrLayoutOf F).cert.fn source.fn).ret
                (.ctor trueInfo []) hretLe retdDirect.retValOk
            have hretRepOk' : RawW.ValRepOk (arrLayoutOf F).cert
                (arrRepModel retdDirect.heap retdDirect.addresses retdDirect.memory)
                ((arrLayoutOf F).cert.fn source.fn).ret retdDirect.value :=
              flowOkRep_sound_rep hparts.allBoxedOk (ShapeLeRep.of_le hretLe) hflows.2 retdDirect.retRepOk
            have hslot' : RawW.SlotValW retdDirect.addresses ((arrLayoutOf F).retWidth source.fn)
                retdDirect.value retdDirect.word :=
              slotValW_same_rawness hparts sourceLookup retdDirect.den hretValOk'
                (by rw [← hretEqSrc, ← hretEqF]; exact hsameRaw) retdDirect.represented
            let retd' : ArrReturned P pairs
                (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H addresses external
                context base limit regionBytes (.ctor trueInfo []) F.ctors retUniq priv
                ((arrLayoutOf F).retWidth source.fn) (some memory)
                (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn source.fn).ret))
                (!Own.Plain.mapHasEnsureUnique bodies) retDun := {
              heap := retdDirect.heap, addresses := retdDirect.addresses, memory := retdDirect.memory
              bump := retdDirect.bump, slots := retdDirect.slots, lists := retdDirect.lists
              frame := retdDirect.frame, value := retdDirect.value, word := retdDirect.word
              den := retdDirect.den, balance := retdDirect.balance, state := retdDirect.state
              terminator := retdDirect.terminator, represented := hslot'
              bounded := retdDirect.bounded, compatible := retdDirect.compatible
              preserved := retdDirect.preserved, reachable := retdDirect.reachable
              history := retdDirect.history, privPreserved := retdDirect.privPreserved
              retNoPriv := retdDirect.retNoPriv
              uniqRet := fun hr => retdDirect.uniqRet (hretU hr)
              dunRet := fun hr => retdDirect.dunRet (hretD hr)
              liveBack := retdDirect.liveBack, arrKinds := retdDirect.arrKinds
              retValOk := hretValOk', retRepOk := hretRepOk' }
            exact .inl ⟨retd', _, traceDirect.trans traceC_direct⟩
          · rw [hto]
            exact Sem.Forward.TimeoutOrFail.star traceDirect (by rw [PtrEq.div_scale_eq_zero hlt]; omega)
          · rw [hst]; trivial
        · obtain ⟨callee', trueInfo', entered', houtcome', retd, costC, traceC⟩ :=
            arr_ptrEq_fastPath_result (clock := clock) (main := main) (retU := retU)
              (retD := ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).2)
              admission calleeLookup he den before.owned.privClosed hprivArgs represented compatible
              hvalsOk fieldsArity calleeHeap hwa hwb (callerFrame :: callers)
          have hce : callee' = callee := Option.some.inj (entered'.symm.trans entered)
          subst hce
          rcases houtcome' with hok | ⟨hto, hlt⟩ | hst
          · rw [hok]
            have hretValOk' : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
                ((arrLayoutOf F).cert.fn source.fn).ret (.ctor trueInfo' []) :=
              Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert
                ((arrLayoutOf F).cert.fn f).ret ((arrLayoutOf F).cert.fn source.fn).ret
                (.ctor trueInfo' []) hretLe retd.retValOk
            have hretRepOk' : RawW.ValRepOk (arrLayoutOf F).cert
                (arrRepModel retd.heap retd.addresses retd.memory)
                ((arrLayoutOf F).cert.fn source.fn).ret retd.value :=
              flowOkRep_sound_rep hparts.allBoxedOk (ShapeLeRep.of_le hretLe) hflows.2 retd.retRepOk
            have hfitRet : WantFit ((arrRawTablesOf F P pairs).retWidth source.fn) retd.value := by
              rw [hretEqSrc]
              exact arrShape_wantFit_ret hparts sourceLookup retd.den hretValOk'
            have hrepF : RawW.SlotValW retd.addresses ((arrRawTablesOf F P pairs).retWidth f)
                retd.value retd.word := by
              rw [hretEqF]; exact retd.represented
            rcases hwrapPost retd.terminator hrepF hfitRet with
              ⟨finalFrame, finalW, tracePost, retAtPost, hslotPost⟩ | failPost
            · rw [hretEqSrc] at hslotPost
              let retd' : ArrReturned P pairs
                  (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H addresses external
                  context base limit regionBytes (.ctor trueInfo' []) F.ctors retUniq priv
                  ((arrLayoutOf F).retWidth source.fn) (some memory)
                  (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn source.fn).ret))
                  (!Own.Plain.mapHasEnsureUnique bodies) retDun := {
                heap := retd.heap, addresses := retd.addresses, memory := retd.memory
                bump := retd.bump, slots := retd.slots, lists := retd.lists
                frame := finalFrame, value := retd.value, word := finalW
                den := retd.den, balance := retd.balance, state := retd.state
                terminator := retAtPost, represented := hslotPost
                bounded := retd.bounded, compatible := retd.compatible
                preserved := retd.preserved, reachable := retd.reachable
                history := retd.history, privPreserved := retd.privPreserved
                retNoPriv := retd.retNoPriv
                uniqRet := fun hr => retd.uniqRet (hretU hr)
                dunRet := fun hr => retd.dunRet (hretD hr)
                liveBack := retd.liveBack, arrKinds := retd.arrKinds
                retValOk := hretValOk', retRepOk := hretRepOk' }
              exact .inl ⟨retd', _, (traceWrap.trans traceC).trans tracePost⟩
            · exact .inr (fails_prefix (traceWrap.trans traceC) failPost)
          · rw [hto]
            exact Sem.Forward.TimeoutOrFail.star traceWrap (by rw [PtrEq.div_scale_eq_zero hlt]; omega)
          · rw [hst]; trivial
      · have hguardSlow : ∀ e, PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e →
            argumentWords[e.prefixLen]? ≠ argumentWords[e.prefixLen + 1]? := by
          intro e he hEq
          obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
          obtain ⟨hfid', hpfx', _, _, _, _, _, fd', _, _, _, _, _, _, hfdLkp, hlenFd, _⟩ :=
            PtrEq.buildEntry?_spec hbuild
          have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
          have hfdSame : fd' = calleeSource := Option.some.inj ((hcfEq ▸ hfdLkp).symm.trans calleeLookup)
          subst fd'
          have hwaLen : argumentWords.length = e.prefixLen + 2 := by
            rw [represented.length_eq.symm, fieldsArity, hlenFd, hpfx']
          obtain ⟨wa, _, _, hwa, _⟩ := PtrEq.drop_eq_pair_getElem? hwaLen
          exact hfast ⟨e, wa, he, hwa, hEq.symm.trans hwa⟩
        obtain ⟨originalFd, block, consumedFd, callee, targetEnv, offset, body, calleeCfgLookup,
          calleeBlockLookup, erased, entered, traceEntryDirect, _, activationDirect⟩ :=
          arr_entry_activation admission.scopedProgram hparts admission.consuming admission.lowering main
            calleeLookup (priv := priv) den balance hbrw huniq hdunCall
            before.owned.privClosed hprivArgs represented compatible
            hvalsOk hrepsOk fieldsArity [] context callers ll hguardSlow
        rcases hdispatch entered with ⟨hsameRaw, traceDirect⟩ | ⟨callerFrame, traceWrap, hwrapPost⟩
        · -- Case 1: Direct tail call (same raw-ness of return widths)
          have trace := traceDirect.trans traceEntryDirect
          simp only [Nat.add_zero] at trace
          cases clock with
          | zero =>
            simp only [Sem.later_zero, Nat.zero_div]
            exact Sem.Forward.TimeoutOrFail.star trace (fun h => by omega)
          | succ next' =>
            simp only [Sem.later_succ]
            have execution := smaller next' (Nat.lt_succ_self _) [] body H addresses external retU priv .leaf []
              ((Own.Plain.ownSigs F bodies borrows uniqs).jUniqs.getD f .leaf)
              ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).2
              ((Own.Plain.ownSigs F bodies borrows uniqs).jDuns.getD f .leaf)
              (ArrayUniq.funEntryUniq (calleeSource.params.map Prod.fst) bs us)
              (calleeSource.params.map Prod.fst)
              (Ctx.entryWith (calleeSource.params.map Prod.fst) bs us
                ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).1) .leaf
              (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical)
              (Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields)
              (Own.Plain.selectOwnedVals bs fields) [] [] calleeSource
              consumedFd
              { fn := f, blk := 0, rest := block.body,
                env := Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields }
              { fn := f, label := offset, pos := 0, env := targetEnv }
              memory context base bump limit regionBytes slots lists callers
              calleeLookup activationDirect calleeHeap
            rw [erased] at execution
            cases hres : Fir.eval F next'
                (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical) [] calleeSource.body with
            | ok outVal =>
              rw [hres] at execution
              rcases execution with ⟨retd, costC, traceC⟩ | failed
              · have hretValOk' : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
                    ((arrLayoutOf F).cert.fn source.fn).ret outVal :=
                  Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert
                    ((arrLayoutOf F).cert.fn f).ret ((arrLayoutOf F).cert.fn source.fn).ret
                    outVal hretLe retd.retValOk
                have hretRepOk' : RawW.ValRepOk (arrLayoutOf F).cert
                    (arrRepModel retd.heap retd.addresses retd.memory)
                    ((arrLayoutOf F).cert.fn source.fn).ret retd.value :=
                  flowOkRep_sound_rep hparts.allBoxedOk (ShapeLeRep.of_le hretLe) hflows.2 retd.retRepOk
                have hslot' : RawW.SlotValW retd.addresses ((arrLayoutOf F).retWidth source.fn)
                    retd.value retd.word :=
                  slotValW_same_rawness hparts sourceLookup retd.den hretValOk'
                    (by rw [← hretEqSrc, ← hretEqF]; exact hsameRaw) retd.represented
                let retd' : ArrReturned P pairs
                    (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H addresses external
                    context base limit regionBytes outVal F.ctors retUniq priv
                    ((arrLayoutOf F).retWidth source.fn) (some memory)
                    (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn source.fn).ret))
                    (!Own.Plain.mapHasEnsureUnique bodies) retDun := {
                  heap := retd.heap, addresses := retd.addresses, memory := retd.memory
                  bump := retd.bump, slots := retd.slots, lists := retd.lists
                  frame := retd.frame, value := retd.value, word := retd.word
                  den := retd.den, balance := retd.balance, state := retd.state
                  terminator := retd.terminator, represented := hslot'
                  bounded := retd.bounded, compatible := retd.compatible
                  preserved := retd.preserved, reachable := retd.reachable
                  history := retd.history, privPreserved := retd.privPreserved
                  retNoPriv := retd.retNoPriv
                  uniqRet := fun hr => retd.uniqRet (hretU hr)
                  dunRet := fun hr => retd.dunRet (hretD hr)
                  liveBack := retd.liveBack, arrKinds := retd.arrKinds
                  retValOk := hretValOk', retRepOk := hretRepOk' }
                exact .inl ⟨retd', _, trace.trans traceC⟩
              · exact .inr (fails_prefix trace failed)
            | trap =>
              rw [hres] at execution
              rcases execution with ⟨costC, finalSt, traceC, htr⟩ | failed
              · exact .inl ⟨_, finalSt, trace.trans traceC, htr⟩
              · exact .inr (fails_prefix trace failed)
            | timeout =>
              rw [hres] at execution
              have hdiv := PtrEq.div_scale_succ_le next'
                (PtrEq.ptrClockScale F (arrLayoutOf F).cert regionBytes)
                (PtrEq.ptrClockScale_pos F (arrLayoutOf F).cert regionBytes)
              exact Sem.Forward.TimeoutOrFail.star trace fun enough => execution.down (by omega)
            | resource _ =>
              rw [hres] at execution
              exact fails_prefix trace execution
            | stuck => trivial
        · -- Case 2: Coercion-wrapped tail call (`.call [t] f las` + coerce + `.ret`)
          obtain ⟨_, block', consumedFd', callee', targetEnv', offset', body', _, _, erased',
            entered', traceEntry, _, activation⟩ :=
            arr_entry_activation admission.scopedProgram hparts admission.consuming admission.lowering main
              calleeLookup (priv := priv) den balance hbrw huniq hdunCall
              before.owned.privClosed hprivArgs represented compatible
              hvalsOk hrepsOk fieldsArity [] context (callerFrame :: callers) ll hguardSlow
          have hce : callee' = callee := Option.some.inj (entered'.symm.trans entered)
          subst hce
          have trace := traceWrap.trans traceEntry
          simp only [Nat.add_zero] at trace
          cases clock with
          | zero =>
            simp only [Sem.later_zero, Nat.zero_div]
            exact Sem.Forward.TimeoutOrFail.star trace (fun h => by omega)
          | succ next' =>
            simp only [Sem.later_succ]
            have execution := smaller next' (Nat.lt_succ_self _) [] body' H addresses external retU priv .leaf []
              ((Own.Plain.ownSigs F bodies borrows uniqs).jUniqs.getD f .leaf)
              ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).2
              ((Own.Plain.ownSigs F bodies borrows uniqs).jDuns.getD f .leaf)
              (ArrayUniq.funEntryUniq (calleeSource.params.map Prod.fst) bs us)
              (calleeSource.params.map Prod.fst)
              (Ctx.entryWith (calleeSource.params.map Prod.fst) bs us
                ((Own.Plain.ownSigs F bodies borrows uniqs).duns.getD f ([], false)).1) .leaf
              (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical)
              (Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields)
              (Own.Plain.selectOwnedVals bs fields) [] [] calleeSource
              consumedFd'
              { fn := f, blk := 0, rest := block'.body,
                env := Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields }
              { fn := f, label := offset', pos := 0, env := targetEnv' }
              memory context base bump limit regionBytes slots lists (callerFrame :: callers)
              calleeLookup activation calleeHeap
            rw [erased'] at execution
            cases hres : Fir.eval F next'
                (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical) [] calleeSource.body with
            | ok outVal =>
              rw [hres] at execution
              rcases execution with ⟨retd, costC, traceC⟩ | failed
              · have hretValOk' : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
                    ((arrLayoutOf F).cert.fn source.fn).ret outVal :=
                  Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert
                    ((arrLayoutOf F).cert.fn f).ret ((arrLayoutOf F).cert.fn source.fn).ret
                    outVal hretLe retd.retValOk
                have hretRepOk' : RawW.ValRepOk (arrLayoutOf F).cert
                    (arrRepModel retd.heap retd.addresses retd.memory)
                    ((arrLayoutOf F).cert.fn source.fn).ret retd.value :=
                  flowOkRep_sound_rep hparts.allBoxedOk (ShapeLeRep.of_le hretLe) hflows.2 retd.retRepOk
                have hfitRet : WantFit ((arrRawTablesOf F P pairs).retWidth source.fn) retd.value := by
                  rw [hretEqSrc]
                  exact arrShape_wantFit_ret hparts sourceLookup retd.den hretValOk'
                have hrepF : RawW.SlotValW retd.addresses ((arrRawTablesOf F P pairs).retWidth f)
                    retd.value retd.word := by
                  rw [hretEqF]; exact retd.represented
                rcases hwrapPost retd.terminator hrepF hfitRet with
                  ⟨finalFrame, finalW, tracePost, retAtPost, hslotPost⟩ | failPost
                · rw [hretEqSrc] at hslotPost
                  let retd' : ArrReturned P pairs
                      (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H addresses external
                      context base limit regionBytes outVal F.ctors retUniq priv
                      ((arrLayoutOf F).retWidth source.fn) (some memory)
                      (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn source.fn).ret))
                      (!Own.Plain.mapHasEnsureUnique bodies) retDun := {
                    heap := retd.heap, addresses := retd.addresses, memory := retd.memory
                    bump := retd.bump, slots := retd.slots, lists := retd.lists
                    frame := finalFrame, value := retd.value, word := finalW
                    den := retd.den, balance := retd.balance, state := retd.state
                    terminator := retAtPost, represented := hslotPost
                    bounded := retd.bounded, compatible := retd.compatible
                    preserved := retd.preserved, reachable := retd.reachable
                    history := retd.history, privPreserved := retd.privPreserved
                    retNoPriv := retd.retNoPriv
                    uniqRet := fun hr => retd.uniqRet (hretU hr)
                    dunRet := fun hr => retd.dunRet (hretD hr)
                    liveBack := retd.liveBack, arrKinds := retd.arrKinds
                    retValOk := hretValOk', retRepOk := hretRepOk' }
                  exact .inl ⟨retd', _, (trace.trans traceC).trans tracePost⟩
                · exact .inr (fails_prefix (trace.trans traceC) failPost)
              · exact .inr (fails_prefix trace failed)
            | trap =>
              rw [hres] at execution
              rcases execution with ⟨costC, finalSt, traceC, htr⟩ | failed
              · exact .inl ⟨_, finalSt, trace.trans traceC, htr⟩
              · exact .inr (fails_prefix trace failed)
            | timeout =>
              rw [hres] at execution
              have hdiv := PtrEq.div_scale_succ_le next'
                (PtrEq.ptrClockScale F (arrLayoutOf F).cert regionBytes)
                (PtrEq.ptrClockScale_pos F (arrLayoutOf F).cert regionBytes)
              exact Sem.Forward.TimeoutOrFail.star trace fun enough => execution.down (by omega)
            | resource _ =>
              rw [hres] at execution
              exact fails_prefix trace execution
            | stuck => trivial
    · exact ArrResultAt.of_fails failure

end CallSteps

end IxCC.Cfg.Rc.Proof.Array

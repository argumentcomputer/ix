module

public import IxCK.Kernel.Verify.Rename.BlockRenRecA
public import IxCK.Kernel.Verify.Rename.BlockRenRecGen
public import IxCK.Kernel.Verify.Rename.BlockRenRecTgt

@[expose] public section

/-!
# The renaming walk through the generated-recursor stage (`BlockRenRec`)

`genRecCheck` (`IxCK/Kernel/Inductives/GenRec.lean`) at a renamed block over
related environments: every success of the original is a success of the
renamed run, with the generated family renamed, the bare recursor environments
related and the stream's checked recursors renamed. The constructor reading
(`classFieldsAgree`, `classCtorOf`, `classCtorsOf`, `classesCtors`), the class
formers, the recursor types (`classRecTyOk`, `classRecTysOk`) and the rules
(`classRulesOk`, `classRecsRulesOk`) are walked here, on top of the scans
(`BlockRenRecA`), the term builders (`BlockRenRecGen`) and the target matches
(`BlockRenRecTgt`).
-/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace Ix.Kernel.RenRec

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}
variable {L : Env md → Env md' → Prop} [LinkPush P f L]
variable {ops : (CheckerOps md) (CheckM md)} {ops' : (CheckerOps md') (CheckM md')}

/-! ## Small list facts -/

theorem getD_map_expr (l : List (Expr md)) (n : Nat) :
    (l.map (Expr.mapKeys f)).getD n default = (l.getD n default).mapKeys f := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> rfl

theorem getD_good_expr {l : List (Expr md)} (h : Expr.GoodList P l) (n : Nat) :
    (l.getD n default).Good P := by
  simp only [List.getD_eq_getElem?_getD]
  cases hn : l[n]? with
  | none => exact trivial
  | some x => exact h x (List.mem_of_getElem? hn)

theorem getD_map_ctors (l : List (List (ClassCtor md))) (n : Nat) :
    (l.map (·.map (ClassCtor.mapKeys f))).getD n [] = (l.getD n []).map (ClassCtor.mapKeys f) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> rfl

theorem getD_good_ctors {l : List (List (ClassCtor md))} (h : ∀ xs ∈ l, ∀ x ∈ xs, x.Good P)
    (n : Nat) : ∀ x ∈ l.getD n [], x.Good P := by
  simp only [List.getD_eq_getElem?_getD]
  cases hn : l[n]? with
  | none => exact fun _ h => nomatch h
  | some xs => exact h xs (List.mem_of_getElem? hn)

theorem formerTys_map (cvs : List (ConstantVal md)) :
    (cvs.map (ConstantVal.mapKeys f)).map (·.type) = (cvs.map (·.type)).map (Expr.mapKeys f) := by
  simp only [List.map_map]
  rfl

theorem formerTys_good {cvs : List (ConstantVal md)} (h : ∀ cv ∈ cvs, cv.Good P) :
    Expr.GoodList P (cvs.map (·.type)) := by
  intro t ht
  obtain ⟨cv, hcv, rfl⟩ := List.mem_map.mp ht
  exact (h cv hcv).2

theorem filter_ctor_map (hf : InjOn f P) {nfs : List (NestCtorNf md)} (h : ∀ e ∈ nfs, e.Good P)
    {C : Key md} (hC : C.Good P) :
    (nfs.map (NestCtorNf.mapKeys f)).filter (·.ctor == C.map f) =
      (nfs.filter (·.ctor == C)).map (NestCtorNf.mapKeys f) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro e he
  simp only [Function.comp, NestCtorNf.mapKeys_ctor, Key.map_beq hf (h e he).1 hC]

theorem classLeafAt_map (hf : InjOn f P) {M : TargetMajor md} (hM : M.Good P) {e : Expr md}
    (he : e.Good P) : classLeafAt (M.mapKeys f) (e.mapKeys f) = classLeafAt M e := by
  unfold classLeafAt
  rw [← Expr.mapKeys_getAppFn]
  have hg := he.getAppFn
  cases h : e.getAppFn with
  | const I us =>
    rw [h] at hg
    simp only [Expr.mapKeys, TargetMajor.mapKeys_ind, Key.map_beq hf hg hM.1]
  | _ => rfl

theorem classGen_mk_map_nil (nP : Nat) (ps : List (Expr md)) (cls : List (TargetMajor md))
    (fts : List (Expr md)) (slots : List (ClassSlot md)) (ctors : List (List (ClassCtor md)))
    (elim : Level) :
    (⟨nP, ps.map (Expr.mapKeys f), cls.map (TargetMajor.mapKeys f), fts.map (Expr.mapKeys f),
        slots.map (ClassSlot.mapKeys f), ctors.map (·.map (ClassCtor.mapKeys f)), elim, []⟩ :
        ClassGen md') =
      (⟨nP, ps, cls, fts, slots, ctors, elim, []⟩ : ClassGen md).mapKeys f := rfl

theorem classGen_mk_map (nP : Nat) (ps : List (Expr md)) (cls : List (TargetMajor md))
    (fts : List (Expr md)) (slots : List (ClassSlot md)) (ctors : List (List (ClassCtor md)))
    (elim : Level) (pre : List (Expr md × BinderMeta)) :
    (⟨nP, ps.map (Expr.mapKeys f), cls.map (TargetMajor.mapKeys f), fts.map (Expr.mapKeys f),
        slots.map (ClassSlot.mapKeys f), ctors.map (·.map (ClassCtor.mapKeys f)), elim,
        Expr.mapBinders f pre⟩ : ClassGen md') =
      (⟨nP, ps, cls, fts, slots, ctors, elim, pre⟩ : ClassGen md).mapKeys f := rfl

/-! ## The constructors' readings -/

theorem classFieldsAgree_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {p : BlockShape md} (hp : p.Good P) {fts : List (Expr md)}
    (hft : Expr.GoodList P fts) {Ms : List (TargetMajor md)} (hMs : ∀ M ∈ Ms, M.Good P)
    {fvs : List (Expr md)} (hfvs : Expr.GoodList P fvs) (C : Key md) {E : List (NestCtorNf md)}
    (hEs : ∀ e ∈ E, e.Good P) :
    ∀ (i : Nat) (ks : List ClassField),
      SimV (classFieldsAgree ops env p fts Ms fvs C E i ks)
        (classFieldsAgree ops' env' (p.mapKeys f) (fts.map (Expr.mapKeys f))
          (Ms.map (TargetMajor.mapKeys f)) (fvs.map (Expr.mapKeys f)) (C.map f)
          (E.map (NestCtorNf.mapKeys f)) i ks)
  | _, [] => SimV.pureT ()
  | i, .ordinary :: ks => by
    simp only [classFieldsAgree]
    exact classFieldsAgree_sim hops hE hp hft hMs hfvs C hEs (i + 1) ks
  | i, .recursive t _ :: ks => by
    simp only [classFieldsAgree, getD_map_expr, ← Expr.mapKeys_fvarTypeD, Expr.piBinders_mapKeys,
      getD_map_targetMajor]
    have hfv : (fvs.getD i default).fvarTypeD.Good P := (getD_good_expr hfvs i).fvarTypeD
    have hpb := Expr.piBinders_good hfv
    rcases hpbe : (fvs.getD i default).fvarTypeD.piBinders with ⟨tele, majDom⟩
    rw [hpbe] at hpb
    have hMc := getD_good_targetMajor hE.pre hMs t
    simp only [Expr.mapTele, classLeafAt_map hE.inj hMc hpb.2]
    refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
    refine SimE.bind (SimV.forIn_unit (NestCtorNf.mapKeys f) E (fun e he u => ?_) PUnit.unit)
      (fun _ _ => classFieldsAgree_sim hops hE hp hft hMs hfvs C hEs (i + 1) ks)
    simp only [NestCtorNf.mapKeys_ty, RenRecGen.targetPiDomsWith_map]
    refine SimE.bind (SimE.unwrapOr' (G := Expr.GoodList P)
      (fun ws h => RenRecGen.targetPiDomsWith_good hfvs (hEs e he).2.2 h)) (fun ws hws => ?_)
    rw [getD_map_expr]
    refine SimE.bind (RenRecTgt.targetK53_sim hops hE hp hft hMc hpb.1 hpb.2 (getD_good_expr hws i))
      (fun b _ => ?_)
    exact SimE.ite Iff.rfl (fun _ => SimV.pureT _) (fun _ => SimE.throw_bind)

theorem classCtorOf_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {p : BlockShape md} (hp : p.Good P) {params : List (Expr md)}
    (hps : Expr.GoodList P params) {aux : List (AuxClassEntry md)} (haux : ∀ a ∈ aux, a.Good P)
    {fts : List (Expr md)} (hft : Expr.GoodList P fts) {rd : ClassRead md} (hrd : rd.Good P)
    {Ms : List (TargetMajor md)} (hMs : ∀ M ∈ Ms, M.Good P) (c : Nat)
    {cA : ConstantVal md × Nat} (hcA : cA.1.Good P) :
    SimE (ClassCtor.Good P) (ClassCtor.mapKeys f)
      (classCtorOf ops env p params aux fts rd Ms c cA)
      (classCtorOf ops' env' (p.mapKeys f) (params.map (Expr.mapKeys f))
        (aux.map (AuxClassEntry.mapKeys f)) (fts.map (Expr.mapKeys f)) (rd.mapKeys f)
        (Ms.map (TargetMajor.mapKeys f)) c (cA.1.mapKeys f, cA.2)) := by
  unfold classCtorOf
  simp only [ConstantVal.mapKeys_name]
  refine SimE.bind (classMinorSlot_sim hE.inj hrd c hcA.1) (fun r _ => ?_)
  obtain ⟨_, ihs⟩ := r
  have hM := getD_good_targetMajor hE.pre hMs c
  simp only [id, getD_map_targetMajor, TargetMajor.mapKeys_nfs,
    filter_ctor_map hE.inj hM.2.2.2.2 hcA.1, List.head?_map]
  refine SimE.bind (SimE.unwrapOr' (G := NestCtorNf.Good P)
    (fun e0 h => hM.2.2.2.2 e0 (List.mem_filter.mp (List.mem_of_mem_head? h)).1))
    (fun e0 he0 => ?_)
  simp only [NestCtorNf.mapKeys_ty, openPisAtFvars_mapKeys, BlockShape.mapKeys_nP,
    BlockShape.mapKeys_k]
  refine SimE.bind (SimE.unwrapOr'
    (G := fun q : List (Expr md) × Expr md => Expr.GoodList P q.1 ∧ q.2.Good P)
    (fun q hq => Expr.openPisAtFvars_good he0.2.2 hq)) (fun q hq => ?_)
  obtain ⟨fvs, _⟩ := q
  simp only [Expr.mapDoms]
  refine SimE.bind (classFieldsOf_sim hE.inj hp hps haux ihs 0 fvs hq.1) (fun kinds _ => ?_)
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  refine SimE.bind (classFieldsAgree_sim hops hE hp hft hMs hq.1 _
    (fun e he => hM.2.2.2.2 e (List.mem_filter.mp he).1) 0 kinds) (fun _ _ => ?_)
  simp only [TargetMajor.mapKeys_ds, RenRecTgt.targetCtorAt_map, instPisWith_map]
  refine SimE.bind (SimE.unwrapOr' (G := Expr.Good P)
    (fun t ht => instPisWith_good hM.2.1 (RenRecTgt.targetCtorAt_good _ hcA) ht))
    (fun tyD htyD => ?_)
  exact SimE.pure' ⟨hcA, htyD, he0.2.2⟩ rfl

theorem classCtorsOf_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {p : BlockShape md} (hp : p.Good P) {params : List (Expr md)}
    (hps : Expr.GoodList P params) {aux : List (AuxClassEntry md)} (haux : ∀ a ∈ aux, a.Good P)
    {fts : List (Expr md)} (hft : Expr.GoodList P fts) {rd : ClassRead md} (hrd : rd.Good P)
    {Ms : List (TargetMajor md)} (hMs : ∀ M ∈ Ms, M.Good P) (c : Nat) :
    ∀ (cs : List (ConstantVal md × Nat)), CtorsGood P cs →
      SimE (fun xs => ∀ x ∈ xs, x.Good P) (List.map (ClassCtor.mapKeys f))
        (classCtorsOf ops env p params aux fts rd Ms c cs)
        (classCtorsOf ops' env' (p.mapKeys f) (params.map (Expr.mapKeys f))
          (aux.map (AuxClassEntry.mapKeys f)) (fts.map (Expr.mapKeys f)) (rd.mapKeys f)
          (Ms.map (TargetMajor.mapKeys f)) c (ctorsMap f cs))
  | [], _ => SimE.pure' (fun _ h => nomatch h) rfl
  | cA :: cs, h => by
    rw [ctorsGood_cons] at h
    simp only [ctorsMap_cons, classCtorsOf]
    refine SimE.bind (classCtorOf_sim hops hE hp hps haux hft hrd hMs c h.1) (fun x hx => ?_)
    refine SimE.bind (classCtorsOf_sim hops hE hp hps haux hft hrd hMs c cs h.2)
      (fun xs hxs => ?_)
    exact SimE.pure' (List.forall_mem_cons.mpr ⟨hx, hxs⟩) rfl

theorem classesCtors_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {p : BlockShape md} (hp : p.Good P) {params : List (Expr md)}
    (hps : Expr.GoodList P params) {aux : List (AuxClassEntry md)} (haux : ∀ a ∈ aux, a.Good P)
    {fts : List (Expr md)} (hft : Expr.GoodList P fts) {rd : ClassRead md} (hrd : rd.Good P)
    {Ms : List (TargetMajor md)} (hMs : ∀ M ∈ Ms, M.Good P) :
    ∀ (c : Nat) (Ms₂ : List (TargetMajor md)), (∀ M ∈ Ms₂, M.Good P) →
      SimE (fun xss => ∀ xs ∈ xss, ∀ x ∈ xs, x.Good P) (List.map (·.map (ClassCtor.mapKeys f)))
        (classesCtors ops env p params aux fts rd Ms c Ms₂)
        (classesCtors ops' env' (p.mapKeys f) (params.map (Expr.mapKeys f))
          (aux.map (AuxClassEntry.mapKeys f)) (fts.map (Expr.mapKeys f)) (rd.mapKeys f)
          (Ms.map (TargetMajor.mapKeys f)) c (Ms₂.map (TargetMajor.mapKeys f)))
  | _, [], _ => SimE.pure' (fun _ h => nomatch h) rfl
  | c, M :: rest, h => by
    simp only [List.map_cons, classesCtors, TargetMajor.mapKeys_ctors]
    refine SimE.bind (classCtorsOf_sim hops hE hp hps haux hft hrd hMs c M.ctors
      (h M List.mem_cons_self).2.2.1) (fun xs hxs => ?_)
    refine SimE.bind (classesCtors_sim hops hE hp hps haux hft hrd hMs (c + 1) rest
      (fun M' hM' => h M' (List.mem_cons_of_mem _ hM'))) (fun xss hxss => ?_)
    exact SimE.pure' (List.forall_mem_cons.mpr ⟨hxs, hxss⟩) rfl

/-! ## The class formers -/

theorem mapM_classFormerTy_sim {env : Env md} {env' : Env md'} (hE : EnvRelG P f L env env')
    {cvTas : List (ConstantVal md)} (hcv : ∀ cv ∈ cvTas, cv.Good P) :
    ∀ (Ms : List (TargetMajor md)), (∀ M ∈ Ms, M.Good P) →
      SimE (Expr.GoodList P) (List.map (Expr.mapKeys f))
        (Ms.mapM (classFormerTy (m := CheckM md) (mkFEnv env) cvTas))
        ((Ms.map (TargetMajor.mapKeys f)).mapM
          (classFormerTy (m := CheckM md') (mkFEnv env') (cvTas.map (ConstantVal.mapKeys f))))
  | [], _ => by
    simp only [List.map_nil, List.mapM_nil]
    exact SimE.pure' Expr.goodList_nil rfl
  | M :: Ms, h => by
    simp only [List.map_cons, List.mapM_cons]
    refine SimE.bind (classFormerTy_sim hE hcv (h M List.mem_cons_self)) (fun t ht => ?_)
    refine SimE.bind (mapM_classFormerTy_sim hE hcv Ms
      (fun M' hM' => h M' (List.mem_cons_of_mem _ hM'))) (fun ts hts => ?_)
    exact SimE.pure' (Expr.goodList_cons.mpr ⟨ht, hts⟩) rfl

/-! ## The recursor types -/

theorem classRecTyOk_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {g : ClassGen md} (hg : g.Good P) (k : Nat)
    {rc : RecShape md} (hrc : rc.Good P) {cvRi : ConstantVal md} (hcvRi : cvRi.Good P) (c : Nat) :
    SimE (ConstantVal.Good P) (ConstantVal.mapKeys f)
      (classRecTyOk ops (mkFEnv env) g k rc cvRi c)
      (classRecTyOk ops' (mkFEnv env') (g.mapKeys f) k (rc.mapKeys f) (cvRi.mapKeys f) c) := by
  unfold classRecTyOk
  simp only [ClassGen.mapKeys_cls, getD_map_targetMajor, TargetMajor.mapKeys_member,
    TargetMajor.mapKeys_nIdx, RecShape.mapKeys_tgt, RecShape.mapKeys_rP, RecShape.mapKeys_mI,
    ClassGen.mapKeys_nP, ClassGen.mapKeys_slots, List.length_map, RenRecGen.classGenRecTy_map]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  refine SimE.bind (SimE.unwrapOr' (G := Expr.Good P)
    (fun t ht => RenRecGen.classGenRecTy_good hE.pre hg ht)) (fun gty hgty => ?_)
  simp only [checkConstantValF_eq, RecShape.mapKeys_cvR]
  rw [← ConstantVal.mapKeys_withType]
  refine SimE.bind (checkConstantVal_sim hops hE (cv := { rc.cvR with type := gty })
    ⟨hrc.1.1, hgty⟩) (fun cvG hcvG => ?_)
  simp only [mkFEnv_env, ConstantVal.mapKeys_type, Expr.mapKeys_beq hE.inj hcvG.2 hgty,
    exprEqPW_map hE.inj hgty hcvG.2]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  refine SimE.bind (hops.isDefEq hE 0 _ _ hcvRi.2 hcvG.2) (fun b _ => ?_)
  exact SimE.ite Iff.rfl (fun _ => SimE.pure' hcvG rfl) (fun _ => SimE.throw_bind)

theorem classRecTysOk_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {g : ClassGen md} (hg : g.Good P) (k : Nat) :
    ∀ (rcs : List (RecShape md)) (cvs : List (ConstantVal md)) (cs : List Nat),
      (∀ rc ∈ rcs, rc.Good P) → (∀ cv ∈ cvs, cv.Good P) →
      SimE (fun xs => ∀ x ∈ xs, x.Good P) (List.map (ConstantVal.mapKeys f))
        (classRecTysOk ops (mkFEnv env) g k rcs cvs cs)
        (classRecTysOk ops' (mkFEnv env') (g.mapKeys f) k (rcs.map (RecShape.mapKeys f))
          (cvs.map (ConstantVal.mapKeys f)) cs)
  | rc :: rcs, cv :: cvs, c :: cs, hr, hc => by
    simp only [List.map_cons, classRecTysOk]
    refine SimE.bind (classRecTyOk_sim hops hE hg k (hr rc List.mem_cons_self)
      (hc cv List.mem_cons_self) c) (fun x hx => ?_)
    refine SimE.bind (classRecTysOk_sim hops hE hg k rcs cvs cs
      (fun r h => hr r (List.mem_cons_of_mem _ h)) (fun r h => hc r (List.mem_cons_of_mem _ h)))
      (fun xs hxs => ?_)
    exact SimE.pure' (List.forall_mem_cons.mpr ⟨hx, hxs⟩) rfl
  | [], [], [], _, _ => SimE.pure' (fun _ h => nomatch h) rfl
  | [], [], _ :: _, _, _ => SimE.throw'
  | [], _ :: _, _, _, _ => SimE.throw'
  | _ :: _, [], _, _, _ => SimE.throw'
  | _ :: _, _ :: _, [], _, _ => SimE.throw'

/-! ## The rules -/

theorem classRulesOk_sim (hops : OpsSim P f L ops ops') {eT eR : Env md} {eT' eR' : Env md'}
    (hT : EnvRelG P f L eT eT') (hR : EnvRelG P f L eR eR') {g : ClassGen md} (hg : g.Good P)
    {recOf : Nat → Option (Key md)} {recOf' : Nat → Option (Key md')}
    (hrec : ∀ t, recOf' t = (recOf t).map (Key.map f))
    (hrecG : ∀ t r, recOf t = some r → r.Good P) (cvR : ConstantVal md) (pw : PropWhen) (c : Nat) :
    ∀ (xs : List (ClassCtor md)), (∀ x ∈ xs, x.Good P) →
      SimE (Expr.GoodList P) (List.map (Expr.mapKeys f))
        (classRulesOk ops StructWalkers.plain (mkFEnv eT) (mkFEnv eR) g recOf cvR pw c xs)
        (classRulesOk ops' StructWalkers.plain (mkFEnv eT') (mkFEnv eR') (g.mapKeys f) recOf'
          (cvR.mapKeys f) pw c (xs.map (ClassCtor.mapKeys f)))
  | [], _ => SimE.pure' Expr.goodList_nil rfl
  | x :: xs, h => by
    simp only [List.map_cons, classRulesOk, ConstantVal.mapKeys_levelParams,
      RenRecGen.classGenRule_map hT.inj hg hrec _ c (h x List.mem_cons_self)]
    refine SimE.bind (SimE.unwrapOr' (G := Expr.Good P)
      (fun r hr => RenRecGen.classGenRule_good hg hrecG (h x List.mem_cons_self) hr))
      (fun gen hgen => ?_)
    simp only [ClassGen.mapKeys_nP, ClassGen.mapKeys_slots, List.length_map,
      ClassCtor.mapKeys_nF]
    refine SimE.bind (classRuleOk_sim hops hT hR pw _ hgen) (fun r hr => ?_)
    refine SimE.bind (classRulesOk_sim hops hT hR hg hrec hrecG cvR pw c xs
      (fun y hy => h y (List.mem_cons_of_mem _ hy))) (fun rs hrs => ?_)
    exact SimE.pure' (Expr.goodList_cons.mpr ⟨hr, hrs⟩) rfl

theorem classRecsRulesOk_sim (hops : OpsSim P f L ops ops') {eT eR : Env md} {eT' eR' : Env md'}
    (hT : EnvRelG P f L eT eT') (hR : EnvRelG P f L eR eR') {g : ClassGen md} (hg : g.Good P)
    {recOf : Nat → Option (Key md)} {recOf' : Nat → Option (Key md')}
    (hrec : ∀ t, recOf' t = (recOf t).map (Key.map f))
    (hrecG : ∀ t r, recOf t = some r → r.Good P) (pw : PropWhen) :
    ∀ (cvGs : List (ConstantVal md)) (cs : List Nat), (∀ cv ∈ cvGs, cv.Good P) →
      SimE (RecOutGood P) (recOutMap f)
        (classRecsRulesOk ops StructWalkers.plain (mkFEnv eT) (mkFEnv eR) g recOf pw cvGs cs)
        (classRecsRulesOk ops' StructWalkers.plain (mkFEnv eT') (mkFEnv eR') (g.mapKeys f) recOf'
          pw (cvGs.map (ConstantVal.mapKeys f)) cs)
  | cvG :: cvs, c :: cs, h => by
    simp only [List.map_cons, classRecsRulesOk, ClassGen.mapKeys_ctors, getD_map_ctors,
      ClassGen.mapKeys_cls, getD_map_targetMajor]
    refine SimE.bind (classRulesOk_sim hops hT hR hg hrec hrecG cvG pw c _
      (getD_good_ctors hg.2.2.2.2.1 c)) (fun rhss hrhss => ?_)
    refine SimE.bind (classRecsRulesOk_sim hops hT hR hg hrec hrecG pw cvs cs
      (fun cv hcv => h cv (List.mem_cons_of_mem _ hcv))) (fun xs hxs => ?_)
    refine SimE.pure' ?_ rfl
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨h cvG List.mem_cons_self, getD_good_targetMajor hT.pre hg.2.1 c, hrhss⟩
    · exact hxs y hy
  | [], _, _ => SimE.pure' (fun _ h => nomatch h) rfl
  | _ :: _, [], _ => SimE.pure' (fun _ h => nomatch h) rfl

end Ix.Kernel.RenRec

namespace Ix.Kernel

open RenRec

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}
variable {L : Env md → Env md' → Prop} [LinkPush P f L]
variable {ops : (CheckerOps md) (CheckM md)} {ops' : (CheckerOps md') (CheckM md')}

/-- **The generated-recursor stage at a renamed block**: every success of the
original is a success of the renamed run, with the generated family renamed
(and good), the bare recursor environments related, and the stream's checked
recursors renamed (and good). -/
theorem genRecCheck_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {p : BlockShape md} (hp : p.Good P) (nestedBit sub : Bool)
    {params : List (Expr md)} (hps : Expr.GoodList P params) {tbl : List (NestCtorNf md)}
    (htbl : ∀ e ∈ tbl, e.Good P) {rd : ClassRead md} (hrd : rd.Good P)
    {Ms : List (TargetMajor md)} (hMs : ∀ M ∈ Ms, M.Good P) {auxList : List (AuxClassEntry md)}
    (haux : ∀ a ∈ auxList, a.Good P) {cvTas : List (ConstantVal md)}
    (hcv : ∀ cv ∈ cvTas, cv.Good P) {block : List (ConstantInfo md)}
    {block' : List (ConstantInfo md')}
    (htp : SimV (targetRecPins (m := CheckM md) p block)
      (targetRecPins (m := CheckM md') (p.mapKeys f) block')) :
    SimR (fun r r' => r'.1 = recOutMap f r.1 ∧ RecOutGood P r.1 ∧
        (∃ e e', r.2.1 = mkFEnv e ∧ r'.2.1 = mkFEnv e' ∧ EnvRelG P f L e e') ∧
        r'.2.2 = r.2.2.map (ConstantVal.mapKeys f) ∧ ∀ cv ∈ r.2.2, cv.Good P)
      (genRecCheck (ShadowOps.ofOps ops) (mkFEnv env) p nestedBit sub params tbl rd Ms auxList
        cvTas block)
      (genRecCheck (ShadowOps.ofOps ops') (mkFEnv env') (p.mapKeys f) nestedBit sub
        (params.map (Expr.mapKeys f)) (tbl.map (NestCtorNf.mapKeys f)) (rd.mapKeys f)
        (Ms.map (TargetMajor.mapKeys f)) (auxList.map (AuxClassEntry.mapKeys f))
        (cvTas.map (ConstantVal.mapKeys f)) block') := by
  have hf := hE.inj
  have hpre := hE.pre
  have hft := formerTys_good hcv
  unfold genRecCheck
  simp only [ShadowOps.ofOps_opsAt, ShadowOps.ofOps_opsRuleR, ShadowOps.ofOps_flush,
    ShadowOps.ofOps_walkers]
  refine SimR.bindE htp (fun _ _ => ?_)
  simp only [BlockShape.mapKeys_recs]
  refine SimR.bindE (classStreamRecs_sim hops hE p.recs hp.2) (fun cvRis hcvRis => ?_)
  simp only [BlockShape.mapKeys_k, blockElimOnlyAtZero_map, List.length_map, List.isEmpty_map,
    BlockShape.mapKeys_large, mkFEnv_env, formerTys_map]
  refine SimR.ite Iff.rfl (fun _ => ?_) (fun _ => SimR.throw_bind)
  refine SimR.ite Iff.rfl (fun _ => ?_) (fun _ => ?_)
  rotate_left
  · split <;> exact SimR.throw_bind
  refine SimR.bindE (RenRecTgt.classesNfs_sim hops hE hp hft htbl Ms hMs) (fun Ms₁ hMs₁ => ?_)
  refine SimR.bindE (classesCtors_sim hops hE hp hps haux hft hrd hMs₁ 0 Ms₁ hMs₁)
    (fun ctors hctors => ?_)
  simp only [ClassRead.mapKeys_slots, minorCount_map, List.map_map, Function.comp_def,
    List.length_map]
  refine SimR.ite Iff.rfl (fun _ => ?_) (fun _ => SimR.throw_bind)
  refine SimR.bindE (mapM_classFormerTy_sim hE hcv Ms₁ hMs₁) (fun fTC hfTC => ?_)
  simp only [BlockShape.mapKeys_elim, BlockShape.mapKeys_nP, classGen_mk_map_nil]
  have hg0 : (⟨p.nP, params, Ms₁, fTC, rd.slots, ctors, structElimLevel p.elim p.large, []⟩ :
      ClassGen md).Good P :=
    ⟨hps, hMs₁, hfTC, hrd, hctors, fun _ h => nomatch h⟩
  rw [RenRecGen.prefixBinders_map hf hg0]
  refine SimR.bindE (SimE.unwrapOr' (G := Expr.BindersGood P)
    (fun bs h => RenRecGen.prefixBinders_good hpre hg0 h)) (fun pre hpre' => ?_)
  simp only [classGen_mk_map, ClassRead.mapKeys_recCls]
  have hg : (⟨p.nP, params, Ms₁, fTC, rd.slots, ctors, structElimLevel p.elim p.large, pre⟩ :
      ClassGen md).Good P :=
    ⟨hps, hMs₁, hfTC, hrd, hctors, hpre'⟩
  refine SimR.bindE (classRecTysOk_sim hops hE hg p.k p.recs cvRis rd.recCls hp.2 hcvRis)
    (fun cvGs hcvGs => ?_)
  rw [classFeR_eq, classFeR_eq, feRList_map]
  have hER := consBlockRecsBare_rel (f := f) (L := L) p 0 (feRList Ms₁ cvGs rd.recCls)
    (feRList_good (Ms := Ms₁) hcvGs rd.recCls) hE
  refine SimR.bindE (SimV.pureT ()) (fun _ _ => ?_)
  refine SimR.bindE (classRecsRulesOk_sim hops hE hER hg (recOf := classRecOf rd.recCls cvGs)
    (classRecOf_map rd.recCls cvGs) (fun t r h => classRecOf_good hpre rd.recCls hcvGs t h) _
    cvGs rd.recCls hcvGs) (fun out hout => ?_)
  refine SimR.bindE (SimV.pureT ()) (fun _ _ => ?_)
  exact SimR.pure' ⟨rfl, hout, ⟨_, _, rfl, rfl, hER⟩, rfl, hcvRis⟩

end Ix.Kernel

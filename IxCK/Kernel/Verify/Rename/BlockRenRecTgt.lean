module

public import IxCK.Kernel.Verify.Rename.BlockBase

@[expose] public section

/-!
# The renaming walk through the uniform installer: target matching (`BlockRenRecTgt`)

Commutation and goodness of member abstraction (`targetAbs`, `targetAbsMemo`),
frame holes (`targetHoles`), parameter canonicalisation (`targetCanonParams`),
and constructor instantiation (`targetCtorAt`); simulation of level-list
equivalence (`targetLevelsEquiv`), abstracted parameter defeq
(`targetParamsDefEq`), class-parameter matching (`targetClassMatch`), table
filtering (`targetMajorNfs`, `classesNfs`), and K.53′ node agreement
(`targetK53`).
-/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace Ix.Kernel.RenRecTgt

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}
variable {L : Env md → Env md' → Prop} [LinkPush P f L]
variable {ops : (CheckerOps md) (CheckM md)} {ops' : (CheckerOps md') (CheckM md')}

/-! ## Local list and binder helpers -/

private theorem list_getD_map {α β : Type} (g : α → β) (l : List α) (i : Nat) (d : α) :
    (l.map g).getD i (g d) = g (l.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

private theorem binders_mapKeys_inj (hf : InjOn f P) :
    ∀ {as bs : List (Expr md × BinderMeta)}, Expr.BindersGood P as → Expr.BindersGood P bs →
      Expr.mapBinders f as = Expr.mapBinders f bs → as = bs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [Expr.mapBinders] at h
  | _ :: _, [], _, _, h => by simp [Expr.mapBinders] at h
  | (a, ma) :: as, (b, mb) :: bs, ha, hb, h => by
    simp only [Expr.mapBinders_cons, List.cons.injEq, Prod.mk.injEq] at h
    have ha₁ : a.Good P := ha (a, ma) List.mem_cons_self
    have hb₁ : b.Good P := hb (b, mb) List.mem_cons_self
    have ha₂ : Expr.BindersGood P as := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    have hb₂ : Expr.BindersGood P bs := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    rw [Expr.mapKeys_inj hf ha₁ hb₁ h.1.1, h.1.2, binders_mapKeys_inj hf ha₂ hb₂ h.2]

private theorem binders_beq_mapKeys (hf : InjOn f P)
    {as bs : List (Expr md × BinderMeta)} (ha : Expr.BindersGood P as)
    (hb : Expr.BindersGood P bs) :
    (Expr.mapBinders f as == Expr.mapBinders f bs) = (as == bs) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨binders_mapKeys_inj hf ha hb, fun h => h ▸ rfl⟩

private theorem mapBinders_eraseFvarTypes (bs : List (Expr md × BinderMeta)) :
    (Expr.mapBinders f bs).map (fun b => (b.1.eraseFvarTypes, b.2)) =
      Expr.mapBinders f (bs.map (fun b => (b.1.eraseFvarTypes, b.2))) := by
  simp only [Expr.mapBinders, List.map_map]
  congr 1
  funext b
  simp only [Function.comp_def, Expr.eraseFvarTypes_mapKeys]

private theorem bindersGood_eraseFvarTypes {bs : List (Expr md × BinderMeta)}
    (h : Expr.BindersGood P bs) :
    Expr.BindersGood P (bs.map (fun b => (b.1.eraseFvarTypes, b.2))) := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  exact (h b hb).eraseFvarTypes

private theorem map_eraseFvarTypes_mapKeys (es : List (Expr md)) :
    (es.map (Expr.mapKeys f)).map Expr.eraseFvarTypes =
      (es.map Expr.eraseFvarTypes).map (Expr.mapKeys f) := by
  simp only [List.map_map]
  congr 1
  funext e
  exact Expr.eraseFvarTypes_mapKeys e

private theorem goodList_eraseFvarTypes {es : List (Expr md)} (h : Expr.GoodList P es) :
    Expr.GoodList P (es.map Expr.eraseFvarTypes) := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  exact (h e he).eraseFvarTypes

/-! ## Member abstraction, holes, and parameter canonicalisation -/

theorem targetAbs_map (hf : InjOn f P) {names : List (Key md)} (hn : ∀ k ∈ names, k.Good P)
    (lvls : List Level) (holes : List (Expr md)) :
    ∀ {e : Expr md}, e.Good P →
      targetAbs (names.map (Key.map f)) lvls (holes.map (Expr.mapKeys f)) (e.mapKeys f) =
        (targetAbs names lvls holes e).mapKeys f
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit _, _ => rfl
  | .const n us, he => by
    simp only [Expr.mapKeys, targetAbs]
    split
    · rw [findIdx?_beq_map hf hn he]
      cases names.findIdx? (· == n) with
      | none => rfl
      | some t => exact list_getD_map (Expr.mapKeys f) holes t (.const n us)
    · rfl
  | .app a b, he => by
    simp only [Expr.mapKeys, targetAbs, targetAbs_map hf hn lvls holes he.1,
      targetAbs_map hf hn lvls holes he.2]
  | .lam ty body bm, he => by
    simp only [Expr.mapKeys, targetAbs, targetAbs_map hf hn lvls holes he.1,
      targetAbs_map hf hn lvls holes he.2]
  | .forallE ty body bm, he => by
    simp only [Expr.mapKeys, targetAbs, targetAbs_map hf hn lvls holes he.1,
      targetAbs_map hf hn lvls holes he.2]
  | .letE ty v body lm, he => by
    simp only [Expr.mapKeys, targetAbs, targetAbs_map hf hn lvls holes he.1,
      targetAbs_map hf hn lvls holes he.2.1, targetAbs_map hf hn lvls holes he.2.2]
  | .proj s i sub, he => by
    simp only [Expr.mapKeys, targetAbs, targetAbs_map hf hn lvls holes he.2]

theorem targetAbs_good {names : List (Key md)} {lvls : List Level} {holes : List (Expr md)}
    (hh : Expr.GoodList P holes) :
    ∀ {e : Expr md}, e.Good P → (targetAbs names lvls holes e).Good P
  | .bvar _, _ | .sort _, _ => trivial
  | .fvar _ _, he | .lit _, he => he
  | .const n us, he => by
    simp only [targetAbs]
    split
    · cases names.findIdx? (· == n) with
      | none => exact he
      | some t =>
        simp only [List.getD_eq_getElem?_getD]
        cases ht : holes[t]? with
        | none => exact he
        | some h => exact hh h (List.mem_of_getElem? ht)
    · exact he
  | .app _ _, he => ⟨targetAbs_good hh he.1, targetAbs_good hh he.2⟩
  | .lam _ _ _, he => ⟨targetAbs_good hh he.1, targetAbs_good hh he.2⟩
  | .forallE _ _ _, he => ⟨targetAbs_good hh he.1, targetAbs_good hh he.2⟩
  | .letE _ _ _ _, he =>
    ⟨targetAbs_good hh he.1, targetAbs_good hh he.2.1, targetAbs_good hh he.2.2⟩
  | .proj _ _ _, he => ⟨he.1, targetAbs_good hh he.2⟩

theorem targetAbsMemo_map (hf : InjOn f P) {names : List (Key md)} (hn : ∀ k ∈ names, k.Good P)
    (lvls : List Level) (holes : List (Expr md)) {e : Expr md} (he : e.Good P) :
    targetAbsMemo (names.map (Key.map f)) lvls (holes.map (Expr.mapKeys f)) (e.mapKeys f) =
      (targetAbsMemo names lvls holes e).mapKeys f := by
  rw [targetAbsMemo_eq, targetAbsMemo_eq]
  exact targetAbs_map hf hn lvls holes he

theorem targetAbsMemo_good {names : List (Key md)} {lvls : List Level} {holes : List (Expr md)}
    (hh : Expr.GoodList P holes) {e : Expr md} (he : e.Good P) :
    (targetAbsMemo names lvls holes e).Good P := by
  rw [targetAbsMemo_eq]
  exact targetAbs_good hh he

theorem targetHoles_map (fts : List (Expr md)) (base : Nat) :
    targetHoles (fts.map (Expr.mapKeys f)) base = (targetHoles fts base).map (Expr.mapKeys f) := by
  simp only [targetHoles, List.length_map, List.map_map]
  congr 1
  funext t
  simp only [Function.comp_def, Expr.mapKeys]
  congr 1
  exact list_getD_map (Expr.mapKeys f) fts t default

theorem targetHoles_good {fts : List (Expr md)} (hft : Expr.GoodList P fts) (base : Nat) :
    Expr.GoodList P (targetHoles fts base) := by
  intro e he
  simp only [targetHoles, List.mem_map] at he
  obtain ⟨t, _, rfl⟩ := he
  simp only [Expr.Good, List.getD_eq_getElem?_getD]
  cases ht : fts[t]? with
  | none => exact trivial
  | some ty => exact hft ty (List.mem_of_getElem? ht)

theorem targetCanonParams_map (ps : List (Expr md)) (e : Expr md) :
    targetCanonParams (ps.map (Expr.mapKeys f)) (e.mapKeys f) =
      (targetCanonParams ps e).mapKeys f := by
  unfold targetCanonParams
  apply Expr.replaceFVarsMemo_map
  intro i
  simp only [List.length_map, List.getElem?_map]
  split <;> rfl

theorem targetCanonParams_good {ps : List (Expr md)} (hps : Expr.GoodList P ps)
    {e : Expr md} (he : e.Good P) : (targetCanonParams ps e).Good P := by
  unfold targetCanonParams
  apply Expr.replaceFVarsMemo_good _ he
  intro i r hr
  split at hr
  · exact hps r (List.mem_of_getElem? hr)
  · exact nomatch hr

/-! ## Level equivalence and parameter matching -/

theorem targetLevelsEquiv_sim : ∀ (us vs : List Level),
    SimV (targetLevelsEquiv (m := CheckM md) us vs) (targetLevelsEquiv (m := CheckM md') us vs)
  | [], [] => SimV.pureT true
  | [], _ :: _ => SimV.pureT false
  | _ :: _, [] => SimV.pureT false
  | u :: us, v :: vs => by
    simp only [targetLevelsEquiv]
    refine SimE.bind (SimE.liftFueled _ _) (fun ok _ => ?_)
    exact SimE.ite Iff.rfl (fun _ => targetLevelsEquiv_sim us vs) (fun _ => SimV.pureT false)

theorem targetParamsDefEq_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {p : BlockShape md} (hp : p.Good P)
    {fts : List (Expr md)} (hft : Expr.GoodList P fts) (dep : Nat) :
    ∀ (xs ys : List (Expr md)), Expr.GoodList P xs → Expr.GoodList P ys →
      SimV (targetParamsDefEq ops env p fts dep xs ys)
        (targetParamsDefEq ops' env' (p.mapKeys f) (fts.map (Expr.mapKeys f)) dep
          (xs.map (Expr.mapKeys f)) (ys.map (Expr.mapKeys f)))
  | [], [], _, _ => SimV.pureT true
  | [], _ :: _, _, _ => SimV.pureT false
  | _ :: _, [], _, _ => SimV.pureT false
  | x :: xs, y :: ys, hxs, hys => by
    simp only [Expr.goodList_cons] at hxs hys
    simp only [List.map_cons, targetParamsDefEq, BlockShape.mapKeys_memberNames,
      BlockShape.mapKeys_lps, BlockShape.mapKeys_k, targetHoles_map]
    rw [targetAbsMemo_map hE.inj hp.memberNames _ _ hxs.1,
      targetAbsMemo_map hE.inj hp.memberNames _ _ hys.1]
    have hholes : Expr.GoodList P (targetHoles fts dep) := targetHoles_good hft dep
    have hax : (targetAbsMemo p.memberNames (p.lps.map .param) (targetHoles fts dep) x).Good P :=
      targetAbsMemo_good hholes hxs.1
    have hay : (targetAbsMemo p.memberNames (p.lps.map .param) (targetHoles fts dep) y).Good P :=
      targetAbsMemo_good hholes hys.1
    refine SimE.bind (hops.isDefEq hE (dep + p.k) _ _ hax hay) (fun ok _ => ?_)
    exact SimE.ite Iff.rfl (fun _ => targetParamsDefEq_sim hops hE hp hft dep xs ys hxs.2 hys.2)
      (fun _ => SimV.pureT false)

theorem targetClassMatch_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {p : BlockShape md} (hp : p.Good P)
    {fts : List (Expr md)} (hft : Expr.GoodList P fts)
    {pfvs : List (Expr md)} (hpf : Expr.GoodList P pfvs)
    (lvls₁ : List Level) {ds₁ : List (Expr md)} (hd₁ : Expr.GoodList P ds₁)
    (lvls₂ : List Level) {ds₂ : List (Expr md)} (hd₂ : Expr.GoodList P ds₂) :
    SimV (targetClassMatch ops env p fts pfvs lvls₁ ds₁ lvls₂ ds₂)
      (targetClassMatch ops' env' (p.mapKeys f) (fts.map (Expr.mapKeys f))
        (pfvs.map (Expr.mapKeys f)) lvls₁ (ds₁.map (Expr.mapKeys f))
        lvls₂ (ds₂.map (Expr.mapKeys f))) := by
  unfold targetClassMatch
  refine SimE.bind (targetLevelsEquiv_sim lvls₁ lvls₂) (fun ok _ => ?_)
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimV.pureT false)
  have hcanon : (ds₂.map (Expr.mapKeys f)).map (targetCanonParams (pfvs.map (Expr.mapKeys f))) =
      (ds₂.map (targetCanonParams pfvs)).map (Expr.mapKeys f) := by
    simp only [List.map_map]
    congr 1
    funext e
    exact targetCanonParams_map pfvs e
  have hcanonG : Expr.GoodList P (ds₂.map (targetCanonParams pfvs)) := by
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨d, hd, rfl⟩ := he
    exact targetCanonParams_good hpf (hd₂ d hd)
  simp only [List.length_map, hcanon]
  exact targetParamsDefEq_sim hops hE hp hft pfvs.length ds₁ _ hd₁ hcanonG

/-! ## Table filtering -/

theorem targetMajorNfs_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {p : BlockShape md} (hp : p.Good P)
    {fts : List (Expr md)} (hft : Expr.GoodList P fts)
    {pfvs : List (Expr md)} (hpf : Expr.GoodList P pfvs)
    (lvls : List Level) {ds : List (Expr md)} (hds : Expr.GoodList P ds)
    {ctors : List (ConstantVal md × Nat)} (hcs : CtorsGood P ctors) :
    ∀ (tbl : List (NestCtorNf md)), (∀ e ∈ tbl, e.Good P) →
      SimE (fun es => ∀ e ∈ es, e.Good P) (List.map (NestCtorNf.mapKeys f))
        (targetMajorNfs ops env p fts pfvs lvls ds ctors tbl)
        (targetMajorNfs ops' env' (p.mapKeys f) (fts.map (Expr.mapKeys f))
          (pfvs.map (Expr.mapKeys f)) lvls (ds.map (Expr.mapKeys f))
          (ctorsMap f ctors) (tbl.map (NestCtorNf.mapKeys f)))
  | [], _ => SimE.pure' (fun _ h => nomatch h) rfl
  | e :: es, htbl => by
    simp only [List.mem_cons, forall_eq_or_imp] at htbl
    obtain ⟨he, hes⟩ := htbl
    simp only [List.map_cons, targetMajorNfs]
    have hany : (ctorsMap f ctors).any (·.1.name == e.ctor.map f) =
        ctors.any (·.1.name == e.ctor) := by
      simp only [ctorsMap, List.any_map]
      apply List.any_congr_mem'
      intro c hc
      simp only [Function.comp_def, ConstantVal.mapKeys_name]
      exact Key.map_beq hE.inj (hcs c hc).1 he.1
    refine SimE.ite (by rw [NestCtorNf.mapKeys_ctor, hany]) (fun _ => ?_) (fun _ => ?_)
    · simp only [NestCtorNf.mapKeys_lvls, NestCtorNf.mapKeys_ds]
      refine SimE.bind (targetClassMatch_sim hops hE hp hft hpf lvls hds e.lvls he.2.1)
        (fun hit _ => ?_)
      refine SimE.bind (targetMajorNfs_sim hops hE hp hft hpf lvls hds hcs es hes)
        (fun rest hrest => ?_)
      cases hit with
      | false => exact SimE.pure' hrest rfl
      | true =>
        simp only [ite_true]
        refine SimE.pure' ?_ rfl
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact he
        · exact hrest x hx
    · simp only [pure_bind, Bool.false_eq_true, ite_false, bind_pure]
      exact targetMajorNfs_sim hops hE hp hft hpf lvls hds hcs es hes

theorem classesNfs_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {p : BlockShape md} (hp : p.Good P)
    {fts : List (Expr md)} (hft : Expr.GoodList P fts)
    {tbl : List (NestCtorNf md)} (htbl : ∀ e ∈ tbl, e.Good P) :
    ∀ (Ms : List (TargetMajor md)), (∀ M ∈ Ms, M.Good P) →
      SimE (fun Ms => ∀ M ∈ Ms, M.Good P) (List.map (TargetMajor.mapKeys f))
        (classesNfs ops env p fts tbl Ms)
        (classesNfs ops' env' (p.mapKeys f) (fts.map (Expr.mapKeys f))
          (tbl.map (NestCtorNf.mapKeys f)) (Ms.map (TargetMajor.mapKeys f)))
  | [], _ => SimE.pure' (fun _ h => nomatch h) rfl
  | M :: Ms, hMs => by
    simp only [List.mem_cons, forall_eq_or_imp] at hMs
    obtain ⟨hM, hMs⟩ := hMs
    simp only [List.map_cons, classesNfs, TargetMajor.mapKeys_pfvs, TargetMajor.mapKeys_lvls,
      TargetMajor.mapKeys_ds, TargetMajor.mapKeys_ctors]
    refine SimE.bind
      (targetMajorNfs_sim hops hE hp hft hM.2.2.2.1 M.lvls hM.2.1 hM.2.2.1 tbl htbl)
      (fun es hes => ?_)
    refine SimE.bind (classesNfs_sim hops hE hp hft htbl Ms hMs) (fun rest hrest => ?_)
    refine SimE.pure' ?_ rfl
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hes⟩
    · exact hrest x hx

/-! ## K.53′ node agreement and constructor instantiation -/

theorem targetK53_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {p : BlockShape md} (hp : p.Good P)
    {fts : List (Expr md)} (hft : Expr.GoodList P fts)
    {Mc : TargetMajor md} (hMc : Mc.Good P)
    {tele : List (Expr md × BinderMeta)} (htele : Expr.BindersGood P tele)
    {majDom : Expr md} (hmaj : majDom.Good P)
    {w : Expr md} (hw : w.Good P) :
    SimV (targetK53 ops env p fts Mc tele majDom w)
      (targetK53 ops' env' (p.mapKeys f) (fts.map (Expr.mapKeys f))
        (Mc.mapKeys f) (Expr.mapBinders f tele) (majDom.mapKeys f) (w.mapKeys f)) := by
  unfold targetK53
  simp only [Expr.mapBinders_length, Expr.stripPis_mapKeys]
  cases hstrip : w.stripPis tele.length with
  | none => exact SimV.pureT false
  | some q =>
    obtain ⟨teleW, leafW⟩ := q
    obtain ⟨hteleW, hleafW⟩ := Expr.stripPis_good hw hstrip
    simp only [Option.map_some, Expr.mapTele]
    have hbne : ((Expr.mapBinders f teleW).map (fun b => (b.1.eraseFvarTypes, b.2)) !=
        (Expr.mapBinders f tele).map (fun b => (b.1.eraseFvarTypes, b.2))) =
        (teleW.map (fun b => (b.1.eraseFvarTypes, b.2)) !=
          tele.map (fun b => (b.1.eraseFvarTypes, b.2))) := by
      simp only [bne, mapBinders_eraseFvarTypes,
        binders_beq_mapKeys hE.inj (bindersGood_eraseFvarTypes hteleW)
          (bindersGood_eraseFvarTypes htele)]
    rw [hbne]
    refine SimE.ite Iff.rfl (fun _ => SimV.pureT false) (fun _ => ?_)
    rw [← Expr.mapKeys_getAppFn, ← Expr.mapKeys_getAppFn]
    have hfnW : leafW.getAppFn.Good P := hleafW.getAppFn
    have hfnM : majDom.getAppFn.Good P := hmaj.getAppFn
    generalize leafW.getAppFn = fnW at hfnW ⊢
    generalize majDom.getAppFn = fnM at hfnM ⊢
    cases fnW with
    | const I' us' =>
      cases fnM with
      | const I us =>
        simp only [Expr.mapKeys, TargetMajor.mapKeys_nPc, TargetMajor.mapKeys_pfvs,
          TargetMajor.mapKeys_lvls, TargetMajor.mapKeys_ds, BlockShape.mapKeys_memberNames,
          Expr.getAppArgs_mapKeys, List.length_map, ← List.map_drop, ← List.map_take]
        rw [Key.map_beq hE.inj hfnW hfnM, map_eraseFvarTypes_mapKeys, map_eraseFvarTypes_mapKeys,
          list_beq_mapKeys hE.inj (goodList_eraseFvarTypes (hleafW.getAppArgs.drop Mc.nPc))
            (goodList_eraseFvarTypes (hmaj.getAppArgs.drop Mc.nPc))]
        have hmk : Expr.mkAppN (Expr.const (I'.map f) us')
            ((leafW.getAppArgs.take Mc.nPc).map (Expr.mapKeys f)) =
            (Expr.mkAppN (Expr.const I' us') (leafW.getAppArgs.take Mc.nPc)).mapKeys f :=
          (Expr.mapKeys_mkAppN (Expr.const I' us') (leafW.getAppArgs.take Mc.nPc)).symm
        rw [hmk, Expr.nestOccMemo_map hE.inj hp.memberNames 0 0
          (Expr.Good.mkAppN hfnW (hleafW.getAppArgs.take Mc.nPc))]
        refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimV.pureT false)
        exact targetClassMatch_sim hops hE hp hft hMc.2.2.2.1 Mc.lvls hMc.2.1 us'
          (hleafW.getAppArgs.take Mc.nPc)
      | _ => exact SimV.pureT false
    | _ => exact SimV.pureT false

theorem targetCtorAt_map (M : TargetMajor md) (c : ConstantVal md) :
    targetCtorAt (M.mapKeys f) (c.mapKeys f) = (targetCtorAt M c).mapKeys f := by
  unfold targetCtorAt
  simp only [TargetMajor.mapKeys_member, TargetMajor.mapKeys_lvls, ConstantVal.mapKeys_type,
    ConstantVal.mapKeys_levelParams]
  cases M.member with
  | some _ => rfl
  | none => exact (Expr.mapKeys_instantiateLevelParams c.levelParams M.lvls c.type).symm

theorem targetCtorAt_good (M : TargetMajor md) {c : ConstantVal md} (hc : c.Good P) :
    (targetCtorAt M c).Good P := by
  unfold targetCtorAt
  cases M.member with
  | some _ => exact hc.2
  | none => exact hc.2.instantiateLevelParams c.levelParams M.lvls

end Ix.Kernel.RenRecTgt

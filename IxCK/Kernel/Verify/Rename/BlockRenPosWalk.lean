module

public import IxCK.Kernel.Verify.Rename.BlockRenPosTerm

@[expose] public section

/-!
# The renaming walk through block positivity: the walk (`BlockRenPosWalk`)

The positivity walk of `IxCK/Kernel/Inductives/Positivity.lean` (`nestInstType`,
`nestFields`, `nestCtors`, `nestGroupCtors`, `nestGrowGroup`, `nestFrame`, `nestContNew`,
`nestContKey`, `nestCont`, `nestPos`, `nestRoot`) at renamed arguments, over related operation
records, related environments and related contexts: every success of the original walk is a
success of the renamed walk with the renamed results (`RecSim`, by induction on the fuel).
-/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace Ix.Kernel.RenPos

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}
variable {L : Env md → Env md' → Prop} [LinkPush P f L]
variable {ops : (CheckerOps md) (CheckM md)} {ops' : (CheckerOps md') (CheckM md')}
variable {ctx : NestCtx md} {ctx' : NestCtx md'}

/-- Peel one bind whose first run is simulated relationally, into a functional simulation. -/
theorem SimE_bindR {ε ε' α α' β β' : Type} {R : α → α' → Prop} {G : β → Prop} {m : β → β'}
    {x : Except ε α} {x' : Except ε' α'} {k : α → Except ε β} {k' : α' → Except ε' β'}
    (hx : SimR R x x') (hk : ∀ a a', R a a' → SimE G m (k a) (k' a')) :
    SimE G m (x >>= k) (x' >>= k') := by
  intro b hb
  cases hxa : x with
  | error e => rw [hxa] at hb; exact nomatch hb
  | ok a =>
    rw [hxa] at hb
    obtain ⟨a', hx', hR⟩ := hx a hxa
    rw [hx']
    exact hk a a' hR b hb

theorem mem_mapIdx_of {α β : Type} {l : List α} {F : Nat → α → β} {b : β} (hb : b ∈ l.mapIdx F) :
    ∃ i, ∃ a ∈ l, F i a = b := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
  rw [List.getElem?_mapIdx] at hi
  cases ha : l[i]? with
  | none => rw [ha] at hi; nomatch hi
  | some a => rw [ha] at hi; cases hi; exact ⟨i, a, List.mem_of_getElem? ha, rfl⟩

theorem map_beq_quotName (n : Key md) : (n.map f == (quotName : Key md')) = (n == quotName) :=
  Key.map_beq_role

theorem all_bvarB_fvarB_map (l : List (Expr md)) (b : Nat) :
    (l.map (Expr.mapKeys f)).all (fun x => x.bvarB == 0 && x.fvarB ≤ b) =
      l.all (fun x => x.bvarB == 0 && x.fvarB ≤ b) := by
  simp only [List.all_map, Function.comp_def, Expr.bvarB_mapKeys, Expr.fvarB_mapKeys]

/-- A walker of the positivity walk. -/
abbrev Walker (md : Mode) :=
  List (NestHole md) → Nat → Nat → Expr md → NestState md →
    CheckM md (NestFieldKind × Expr md × NestState md)

/-- **Related walkers**: on good holes, a good term and a good state, every success of the
original walker is the renamed walker's, renamed, with a good term and state. -/
def RecSim (P : KeyScope md) (f : md.Id → md'.Id) (rec : Walker md) (rec' : Walker md') : Prop :=
  ∀ (prog : List (NestHole md)) (dep kb : Nat) (e : Expr md) (st : NestState md),
    (∀ hh ∈ prog, hh.Good P) → e.Good P → st.Good P →
    SimE (fun r : NestFieldKind × Expr md × NestState md => r.2.1.Good P ∧ r.2.2.Good P)
      (fun r => (r.1, r.2.1.mapKeys f, r.2.2.mapKeys f))
      (rec prog dep kb e st)
      (rec' (prog.map (NestHole.mapKeys f)) dep kb (e.mapKeys f) (st.mapKeys f))

/-! ## The container's former -/

theorem nestInstType_sim (h : NestCtxRel P f ctx ctx') (hi : Nat) {key : NestKey md}
    (hk : key.Good P) :
    SimE (fun r : Nat × Expr md => r.2.Good P) (fun r => (r.1, r.2.mapKeys f))
      (nestInstType (m := CheckM md) ctx hi key)
      (nestInstType (m := CheckM md') ctx' hi (key.mapKeys f)) := by
  unfold nestInstType
  simp only [NestKey.mapKeys_cname, h.find _ hk.1]
  cases hf : ctx.find? key.cname with
  | none => exact SimE.throw_bind
  | some c =>
    cases c with
    | indInfo cvC caps =>
      have hcg : cvC.Good P := (h.good _ _ hk.1 hf).1
      simp only [Option.map_some, ConstantInfo.mapKeys]
      refine SimE.bind (SimE.unwrapOr' (G := ConstantVal.Good P) (o := some cvC)
        (fun a ha => by cases ha; exact hcg)) (fun cv hcv => ?_)
      simp only [NestKey.mapKeys_lvls, NestKey.mapKeys_ds, ConstantVal.mapKeys_levelParams,
        ConstantVal.mapKeys_type, List.length_map, Expr.stripPis_mapKeys, Option.isSome_map]
      refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
      refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
      rw [← Expr.mapKeys_instantiateLevelParams, instPisWith_map]
      refine SimE.bind (SimE.unwrapOr' (G := Expr.Good P)
        (fun t ht => instPisWith_good hk.2 (hcv.2.instantiateLevelParams _ _) ht))
        (fun ty hty => ?_)
      simp only [Expr.piBinders_mapKeys, Expr.mapTele, h.names, h.nP, h.sort]
      have hpb := Expr.piBinders_good hty
      cases hr : ty.piBinders.2 with
      | sort s =>
        refine SimE.bind (SimE.unwrapOr' (G := fun _ => True) (g := id) (o := some s)
          (fun _ _ => trivial)) (fun s' _ => ?_)
        rw [any_binders_nestOcc_map h.inj h.namesGood _ _ hpb.1]
        refine SimE.ite Iff.rfl (fun _ => SimE.throw_bind) (fun _ => ?_)
        refine SimE.bind (SimE.liftFueled _ _) (fun b _ => ?_)
        refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
        exact SimE.pure' hty (by simp [Expr.mapBinders])
      | _ => exact SimE.throw_bind
    | _ => exact SimE.throw_bind

/-! ## The fields and the constructors -/

theorem nestFields_sim {rec : Walker md} {rec' : Walker md'} (hrec : RecSim P f rec rec')
    {prog : List (NestHole md)} (hp : ∀ hh ∈ prog, hh.Good P) (base : Nat) (err : CheckError md)
    (err' : CheckError md') :
    ∀ (nF j : Nat) {cur : Expr md} {st : NestState md}, cur.Good P → st.Good P →
      SimE (fun r : List NestFieldKind × List (Expr md × BinderMeta) × Expr md × NestState md =>
          Expr.BindersGood P r.2.1 ∧ r.2.2.1.Good P ∧ r.2.2.2.Good P)
        (fun r => (r.1, Expr.mapBinders f r.2.1, r.2.2.1.mapKeys f, r.2.2.2.mapKeys f))
        (nestFields rec prog base err nF j cur st)
        (nestFields rec' (prog.map (NestHole.mapKeys f)) base err' nF j (cur.mapKeys f)
          (st.mapKeys f))
  | 0, j, cur, st, hc, hs => SimE.pure' ⟨(fun _ h => nomatch h), hc, hs⟩ rfl
  | nF + 1, j, cur, st, hc, hs => by
    cases cur with
    | forallE a b bm =>
      simp only [nestFields, Expr.mapKeys]
      refine SimE.bind (hrec prog (base + j) 0 a st hp hc.1 hs) (fun r hr => ?_)
      obtain ⟨k, nd, st1⟩ := r
      have hrec2 := nestFields_sim hrec hp base err err' nF (j + 1)
        (cur := b.instantiate1 (.fvar (base + j) a)) (st := st1)
        (Expr.Good.instantiate1 (v := Expr.fvar (base + j) a) hc.2 hc.1 0) hr.2
      simp only [Expr.mapKeys_instantiate1, Expr.mapKeys] at hrec2
      refine SimE.bind hrec2 (fun r2 hr2 => ?_)
      obtain ⟨ks, nds, res, st2⟩ := r2
      refine SimE.pure' ⟨?_, hr2.2.1, hr2.2.2⟩ rfl
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hr.1
      · exact hr2.1 x hx
    | _ => simp only [nestFields]; exact SimE.throw'

theorem nestCtors_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') (h : NestCtxRel P f ctx ctx')
    {rec : Expr md → Walker md} {rec' : Expr md' → Walker md'}
    (hrec : ∀ crest : Expr md, crest.Good P → RecSim P f (rec crest) (rec' (crest.mapKeys f)))
    {prog : List (NestHole md)} (hp : ∀ hh ∈ prog, hh.Good P) (hi : Nat) (us : List Level)
    {ds : List (Expr md)} (hds : Expr.GoodList P ds) {names : List (Key md)}
    (hn : ∀ k ∈ names, k.Good P) {holes : List (Expr md)} (hholes : Expr.GoodList P holes) :
    ∀ {cs : List (ConstantVal md × Nat)}, CtorsGood P cs → ∀ {st : NestState md}, st.Good P →
      SimE (fun r : List (List NestFieldKind × Expr md) × NestState md =>
          (∀ o ∈ r.1, o.2.Good P) ∧ r.2.Good P)
        (fun r => (r.1.map (fun o => (o.1, o.2.mapKeys f)), r.2.mapKeys f))
        (nestCtors ctx ops env rec prog hi us ds names holes cs st)
        (nestCtors ctx' ops' env' rec' (prog.map (NestHole.mapKeys f)) hi us
          (ds.map (Expr.mapKeys f)) (names.map (Key.map f)) (holes.map (Expr.mapKeys f))
          (ctorsMap f cs) (st.mapKeys f))
  | [], _, st, hs => SimE.pure' ⟨(fun _ h => nomatch h), hs⟩ rfl
  | (cv, nF) :: cs, hcs, st, hs => by
    rw [ctorsGood_cons] at hcs
    have hcv : cv.Good P := hcs.1
    simp only [ctorsMap_cons, nestCtors, ConstantVal.mapKeys_type, ConstantVal.mapKeys_levelParams]
    rw [← Expr.mapKeys_instantiateLevelParams,
      nestCrest_map h.inj hn us ds holes (hcv.2.instantiateLevelParams _ _)]
    refine SimE.bind (SimE.unwrapOr' (G := Expr.Good P)
      (fun c hc => nestCrest_good hds hholes (hcv.2.instantiateLevelParams _ _) hc))
      (fun crest hcrest => ?_)
    refine SimE.bind (hops.inferType hE hi crest hcrest) (fun ty hty => ?_)
    refine SimE.bind (hops.ensureSort hE hi ty hty) (fun _ _ => ?_)
    refine SimE.bind (nestFields_sim (hrec crest hcrest) hp hi _ _ nF 0 hcrest hs)
      (fun r hr => ?_)
    obtain ⟨ks, nds, cur, st1⟩ := r
    obtain ⟨hnds, hcur, hst1⟩ := hr
    simp only [closeTelescope_mapKeys, structUsedLater_map]
    refine SimE.ite Iff.rfl (fun _ => SimE.throw_bind) (fun _ => ?_)
    rw [nestResHead_map, Expr.getAppArgs_mapKeys, h.names, h.nP,
      all_nestOcc_map h.inj h.namesGood _ _ hcur.getAppArgs]
    refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
    rw [all_binders_memberFree_map h.inj h.namesGood hnds,
      all_memberFree_map h.inj h.namesGood hcur.getAppArgs]
    refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
    rw [nestCtorNf_map h hp]
    have hnf := nestCtorNf_good h.namesGood h.paramsGood hp hi us hds hcv hnds hcur
    have hst2 : NestState.Good P
        { st1 with ctorNfs := st1.ctorNfs.push (nestCtorNf ctx prog hi us ds cv nds cur) } := by
      refine ⟨hst1.1, hst1.2.1, ?_⟩
      intro e he
      rcases Array.mem_push.mp he with he | rfl
      · exact hst1.2.2 e he
      · exact hnf
    refine SimE.bind (SimE.congr ?_ (nestCtors_sim hops hE h hrec hp hi us hds hn hholes hcs.2 hst2))
      (fun r2 hr2 => ?_)
    · simp only [NestState.mapKeys, Array.map_push]
    obtain ⟨os, st3⟩ := r2
    refine SimE.pure' ⟨?_, hr2.2⟩ rfl
    intro o ho
    simp only [List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact closeTelescope_good hi hnds hcur
    · exact hr2.1 o ho

/-! ## The container frames -/

theorem nestGroupCtors_sim (h : NestCtxRel P f ctx ctx') (nPc : Nat) :
    ∀ {cs : List (Key md)}, (∀ c ∈ cs, c.Good P) →
      SimE (CtorsGood P) (ctorsMap f) (nestGroupCtors (m := CheckM md) ctx nPc cs)
        (nestGroupCtors (m := CheckM md') ctx' nPc (cs.map (Key.map f)))
  | [], _ => SimE.pure' CtorsGood.nil rfl
  | c :: cs, hcs => by
    have hc := hcs c List.mem_cons_self
    simp only [List.map_cons, nestGroupCtors, nestContainer_map h hc]
    refine SimE.bind (SimE.unwrapOr' (G := fun q => CtorsGood P q.2)
      (fun q hq => nestContainer_good h hc hq)) (fun q hq => ?_)
    obtain ⟨nPc', ctors⟩ := q
    simp only [show (ctorsMap f ctors).isEmpty = ctors.isEmpty from List.isEmpty_map]
    refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
    refine SimE.bind (nestGroupCtors_sim h nPc (fun c' h' => hcs c' (List.mem_cons_of_mem _ h')))
      (fun rest hrest => ?_)
    exact SimE.pure' (ctorsGood_append.mpr ⟨hq, hrest⟩) (ctorsMap_append _ _).symm

theorem nestGrowGroup_sim (h : NestCtxRel P f ctx ctx') (hi : Nat) (us : List Level)
    {ds : List (Expr md)} (hds : Expr.GoodList P ds) :
    ∀ {cs : List (Key md)}, (∀ c ∈ cs, c.Good P) → ∀ {grp : List (Key md × Expr md)},
      (∀ p ∈ grp, p.1.Good P ∧ p.2.Good P) →
      SimE (fun g : List (Key md × Expr md) =>
          (∀ p ∈ g, p.1.Good P ∧ p.2.Good P) ∧ grp.length ≤ g.length)
        (List.map (fun p => (p.1.map f, p.2.mapKeys f)))
        (nestGrowGroup (m := CheckM md) ctx hi us ds cs grp)
        (nestGrowGroup (m := CheckM md') ctx' hi us (ds.map (Expr.mapKeys f)) (cs.map (Key.map f))
          (grp.map (fun p => (p.1.map f, p.2.mapKeys f))))
  | [], _, grp, hg => SimE.pure' ⟨hg, Nat.le_refl _⟩ rfl
  | c :: cs, hcs, grp, hg => by
    simp only [List.map_cons, nestGrowGroup]
    have hk : (NestKey.mk c us ds).Good P := ⟨hcs c List.mem_cons_self, hds⟩
    refine SimE.bind (nestInstType_sim h hi hk) (fun r hr => ?_)
    obtain ⟨n, cty⟩ := r
    have hrec := nestGrowGroup_sim h hi us hds (cs := cs)
      (fun c' h' => hcs c' (List.mem_cons_of_mem _ h')) (grp := grp ++ [(c, cty)]) (by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hg p hp
        · simp only [List.mem_singleton] at hp; subst hp; exact ⟨hcs c List.mem_cons_self, hr⟩)
    simp only [List.map_append, List.map_cons, List.map_nil] at hrec
    refine SimE.mono (fun g hg' => ⟨hg'.1, ?_⟩) hrec
    have := hg'.2
    simp only [List.length_append, List.length_singleton] at this
    omega

theorem nestFrame_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') (h : NestCtxRel P f ctx ctx') {rec : Walker md}
    {rec' : Walker md'} (hrec : RecSim P f rec rec') {prog : List (NestHole md)}
    (hp : ∀ hh ∈ prog, hh.Good P) (hi : Nat) (us : List Level) {ds : List (Expr md)}
    (hds : Expr.GoodList P ds) (nPc : Nat) {grp : List (Key md × Expr md)}
    (hg : ∀ p ∈ grp, p.1.Good P ∧ p.2.Good P) (hne : grp ≠ []) {st : NestState md}
    (hs : st.Good P) :
    SimE (NestState.Good P) (NestState.mapKeys f)
      (nestFrame ctx ops env rec prog hi us ds nPc grp st)
      (nestFrame ctx' ops' env' rec' (prog.map (NestHole.mapKeys f)) hi us
        (ds.map (Expr.mapKeys f)) nPc (grp.map (fun p => (p.1.map f, p.2.mapKeys f)))
        (st.mapKeys f)) := by
  have hhd : ((grp.map (fun p => (p.1.map f, p.2.mapKeys f))).headD default).1 =
      (grp.headD default).1.map f := by
    cases grp <;> rfl
  have hhg : (grp.headD default).1.Good P := by
    cases grp with
    | nil => exact absurd rfl hne
    | cons a l => exact (hg a List.mem_cons_self).1
  have hks : (grp.map (fun p => (p.1.map f, p.2.mapKeys f))).map (·.1) =
      (grp.map (·.1)).map (Key.map f) := by
    simp only [List.map_map]
    rfl
  have hksg : ∀ c ∈ grp.map (·.1), c.Good P := by
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨p, hp', rfl⟩ := hc
    exact (hg p hp').1
  unfold nestFrame
  rw [hhd, hks, List.length_map,
    show Expr.mkAppN (.const ((grp.headD default).1.map f) us) (ds.map (Expr.mapKeys f)) =
      (Expr.mkAppN (.const (grp.headD default).1 us) ds).mapKeys f by simp]
  refine SimE.bind (hops.inferType hE hi _ (Expr.Good.mkAppN hhg hds)) (fun _ _ => ?_)
  refine SimE.bind (nestGroupCtors_sim h nPc hksg) (fun ctors hctors => ?_)
  refine SimE.bind (SimE.congr ?_ (nestCtors_sim hops hE h (rec := fun _ => rec)
    (rec' := fun _ => rec') (fun _ _ => hrec) ?_ _ us hds hksg ?_ hctors hs)) (fun r hr => ?_)
  · congr 1
    · rw [List.map_append, List.map_reverse]
      congr 2
      refine (mapIdx_map_comm (fun i a => ?_)).symm
      obtain ⟨c, t⟩ := a
      rfl
    · refine (mapIdx_map_comm (fun i a => ?_)).symm
      obtain ⟨c, t⟩ := a
      rfl
  · intro hh hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨i, ⟨c, t⟩, hm', rfl⟩ := mem_mapIdx_of (List.mem_reverse.mp hm)
      exact ⟨(hg (c, t) hm').1, hds⟩
    · exact hp hh hm
  · intro x hx
    obtain ⟨i, ⟨c, t⟩, hm, rfl⟩ := mem_mapIdx_of hx
    exact (hg (c, t) hm).2
  obtain ⟨os, st2⟩ := r
  exact SimE.pure' hr.2 rfl

theorem nestContNew_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') (h : NestCtxRel P f ctx ctx') {rec : Walker md}
    {rec' : Walker md'} (hrec : RecSim P f rec rec') {prog : List (NestHole md)}
    (hp : ∀ hh ∈ prog, hh.Good P) (kb : Nat) {n : Key md} (hn : n.Good P) (us : List Level)
    {ds : List (Expr md)} (hds : Expr.GoodList P ds) (nPc : Nat) {cty : Expr md}
    (hcty : cty.Good P) {st : NestState md} (hs : st.Good P) :
    SimE (fun r : NestFieldKind × NestState md => r.2.Good P) (fun r => (r.1, r.2.mapKeys f))
      (nestContNew ctx ops env rec prog kb n us ds nPc cty st)
      (nestContNew ctx' ops' env' rec' (prog.map (NestHole.mapKeys f)) kb (n.map f) us
        (ds.map (Expr.mapKeys f)) nPc (cty.mapKeys f) (st.mapKeys f)) := by
  simp only [nestContNew, nestWalkStack_map h, List.length_map, h.hiAt, nestFrameMates_map h hn]
  have hwp := nestWalkStack_good (ctx := ctx) hp ds
  refine SimE.bind (nestGrowGroup_sim h _ us hds (nestFrameMates_good h hn)
    (grp := [(n, cty)]) ?_) (fun grp hgrp => ?_)
  · intro p hp'
    simp only [List.mem_singleton] at hp'
    subst hp'
    exact ⟨hn, hcty⟩
  obtain ⟨hgg, hglen⟩ := hgrp
  have hne : grp ≠ [] := by
    intro he
    subst he
    simp at hglen
  have hst1 : NestState.Good P
      { st with active := grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey md)) ++
        st.active } := by
    refine ⟨hs.1, ?_, hs.2.2⟩
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · simp only [List.mem_map] at hk
      obtain ⟨p, hp', rfl⟩ := hk
      exact ⟨(hgg p hp').1, hds⟩
    · exact hs.2.1 k hk
  refine SimE.bind (SimE.congr ?_ (nestFrame_sim hops hE h hrec hwp _ us hds nPc hgg hne hst1))
    (fun st2 hst2 => ?_)
  · simp only [NestState.mapKeys, List.map_append, List.map_map, Function.comp_def,
      NestKey.mapKeys]
  refine SimE.pure' ⟨?_, hs.2.1, hst2.2.2⟩ ?_
  · split
    · exact nestAcceptGroup_good us hds (fun p hp => (hgg p hp).1) hst2.1
    · exact hst2.1
  · simp only [all_fvarB_map]
    by_cases hc : (ds.all fun x => decide (x.fvarB ≤ ctx.hiAt 0)) = true
    · simp only [hc, ↓reduceIte, NestState.mapKeys,
        nestAcceptGroup_map h.inj us hds (fun p hp => (hgg p hp).1) hst2.1]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, NestState.mapKeys]

theorem nestContKey_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') (h : NestCtxRel P f ctx ctx') {rec : Walker md}
    {rec' : Walker md'} (hrec : RecSim P f rec rec') {prog : List (NestHole md)}
    (hp : ∀ hh ∈ prog, hh.Good P) (kb : Nat) {n : Key md} (hn : n.Good P) (us : List Level)
    {ds : List (Expr md)} (hds : Expr.GoodList P ds) (nPc : Nat) {cty : Expr md}
    (hcty : cty.Good P) {st : NestState md} (hs : st.Good P) :
    SimE (fun r : NestFieldKind × NestState md => r.2.Good P) (fun r => (r.1, r.2.mapKeys f))
      (nestContKey ctx ops env rec prog kb n us ds nPc cty st)
      (nestContKey ctx' ops' env' rec' (prog.map (NestHole.mapKeys f)) kb (n.map f) us
        (ds.map (Expr.mapKeys f)) nPc (cty.mapKeys f) (st.mapKeys f)) := by
  have hk : (NestKey.mk n us ds).Good P := ⟨hn, hds⟩
  have hmk : (⟨n.map f, us, ds.map (Expr.mapKeys f)⟩ : NestKey md') =
      (NestKey.mk n us ds).mapKeys f := rfl
  unfold nestContKey
  rw [hmk, NestState.mapKeys_active, NestState.mapKeys_keys, contains_map_nestKey h.inj hs.2.1 hk,
    contains_map_nestKey_arr h.inj hs.1 hk, all_fvarB_map, h.hiAt]
  refine SimE.ite Iff.rfl (fun _ => SimE.throw') (fun _ => ?_)
  refine SimE.ite Iff.rfl (fun _ => SimE.pure' hs rfl) (fun _ => ?_)
  exact nestContNew_sim hops hE h hrec hp kb hn us hds nPc hcty hs

theorem nestCont_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') (h : NestCtxRel P f ctx ctx') {rec : Walker md}
    {rec' : Walker md'} (hrec : RecSim P f rec rec') {prog : List (NestHole md)}
    (hp : ∀ hh ∈ prog, hh.Good P) (kb : Nat) {n : Key md} (hn : n.Good P) (us : List Level)
    {args : List (Expr md)} (hargs : Expr.GoodList P args) {st : NestState md} (hs : st.Good P) :
    SimE (fun r : NestFieldKind × NestState md => r.2.Good P) (fun r => (r.1, r.2.mapKeys f))
      (nestCont ctx ops env rec prog kb n us args st)
      (nestCont ctx' ops' env' rec' (prog.map (NestHole.mapKeys f)) kb (n.map f) us
        (args.map (Expr.mapKeys f)) (st.mapKeys f)) := by
  unfold nestCont
  rw [nestContainer_map h hn]
  refine SimE.bind (SimE.unwrapOr' (G := fun q => CtorsGood P q.2)
    (fun q hq => nestContainer_good h hn hq)) (fun q _ => ?_)
  obtain ⟨nPc, ctors⟩ := q
  have hdrop : Expr.GoodList P (args.drop nPc) := fun x hx => hargs x (List.mem_of_mem_drop hx)
  have htake : Expr.GoodList P (args.take nPc) := fun x hx => hargs x (List.mem_of_mem_take hx)
  simp only [List.length_map, ← List.map_drop, ← List.map_take, h.hiAt, h.names, h.nP]
  rw [all_nestOcc_map h.inj h.namesGood _ _ hdrop]
  refine SimE.ite Iff.rfl (fun _ => SimE.throw_bind) (fun _ => ?_)
  rw [map_beq_quotName]
  refine SimE.ite Iff.rfl (fun _ => SimE.throw_bind) (fun _ => ?_)
  rw [all_bvarB_fvarB_map]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  refine SimE.bind (nestInstType_sim h _ (key := ⟨n, us, args.take nPc⟩) ⟨hn, htake⟩)
    (fun ni hni => ?_)
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  exact nestContKey_sim hops hE h hrec hp kb hn us htake nPc hni hs

/-! ## The walk -/

theorem nestPos_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') (h : NestCtxRel P f ctx ctx') :
    ∀ fuel, RecSim P f (nestPos ops env ctx fuel) (nestPos ops' env' ctx' fuel)
  | 0 => fun _ _ _ _ _ _ _ _ => SimE.throw'
  | fuel + 1 => by
    intro prog dep kb e st hp he hs
    simp only [nestPos, List.length_map, h.hiAt, h.names, h.nP]
    refine SimE.bind (hops.whnf hE dep e he) (fun w hw => ?_)
    rw [Expr.nestOccMemo_map h.inj h.namesGood _ _ hw, Expr.nestOccMemo_map h.inj h.namesGood _ _ he]
    refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => ?_)
    · refine SimE.pure' ⟨?_, hs⟩ ?_
      · split
        · exact hw
        · exact he
      · by_cases hc : e.nestOccMemo ctx.names ctx.nP (ctx.hiAt prog.length) = true
        · simp only [hc, ↓reduceIte]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    · generalize hw' : Expr.mapKeys f w = w'
      split
      · subst hw'
        simp only [Expr.mapKeys]
        rw [Expr.nestOccMemo_map h.inj h.namesGood _ _ hw.1]
        refine SimE.ite Iff.rfl (fun _ => SimE.throw_bind) (fun _ => ?_)
        have hrec := nestPos_sim hops hE h fuel prog (dep + 1) (kb + 1) _ st hp
          (Expr.Good.instantiate1 (v := Expr.fvar dep _) hw.2 hw.1 0) hs
        simp only [Expr.mapKeys_instantiate1, Expr.mapKeys] at hrec
        refine SimE.bind hrec (fun r hr => ?_)
        obtain ⟨k, nb, st1⟩ := r
        exact SimE.pure' ⟨⟨hw.1, hr.1.abstract1 dep 0⟩, hr.2⟩
          (by simp only [Expr.mapKeys, Expr.mapKeys_abstract1])
      · rename_i hnf
        cases w' with
        | forallE a' b' bm' =>
          exfalso
          cases w with
          | forallE a b bm => exact hnf a b bm rfl
          | _ => simp at hw'
        | _ =>
          simp only []
          rw [← hw', Expr.getAppArgs_mapKeys, ← Expr.mapKeys_getAppFn]
          have hfn := hw.getAppFn
          have hargs := hw.getAppArgs
          generalize w.getAppFn = fn at hfn ⊢
          cases fn with
          | fvar i t =>
            simp only [Expr.mapKeys]
            rw [nestHoleAt_map h prog i]
            cases hh : nestHoleAt ctx prog i with
            | none => exact SimE.throw'
            | some hole =>
              have hhg := nestHoleAt_good h hp hh
              simp only [Option.map_some, NestHole.mapKeys_key, NestKey.mapKeys_ds,
                NestKey.mapKeys_cname, List.length_map, nestArity_map h hhg.1,
                all_nestOcc_map h.inj h.namesGood _ _ hargs]
              exact SimE.ite Iff.rfl (fun _ => SimE.pure' ⟨hw, hs⟩ rfl) (fun _ => SimE.throw')
          | const n us =>
            simp only [Expr.mapKeys]
            rw [contains_map_ren h.inj h.namesGood hfn]
            refine SimE.ite Iff.rfl (fun _ => SimE.throw_bind) (fun _ => ?_)
            refine SimE.bind (nestCont_sim hops hE h (nestPos_sim hops hE h fuel) hp kb hfn us
              hargs hs) (fun r hr => ?_)
            obtain ⟨k, st1⟩ := r
            exact SimE.pure' ⟨hw, hr⟩ rfl
          | _ => exact SimE.throw'

theorem nestRoot_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') (h : NestCtxRel P f ctx ctx') {holes : List (Expr md)}
    (hholes : Expr.GoodList P holes) :
    ∀ {css : List (List (ConstantVal md × Nat))}, (∀ cs ∈ css, CtorsGood P cs) →
      ∀ {st : NestState md}, st.Good P →
      SimE (fun r : List (List (List NestFieldKind × Expr md)) × NestState md =>
          (∀ os ∈ r.1, ∀ o ∈ os, o.2.Good P) ∧ r.2.Good P)
        (fun r => (r.1.map (·.map (fun o => (o.1, o.2.mapKeys f))), r.2.mapKeys f))
        (nestRoot ops env ctx holes css st)
        (nestRoot ops' env' ctx' (holes.map (Expr.mapKeys f)) (css.map (ctorsMap f))
          (st.mapKeys f))
  | [], _, st, hs => SimE.pure' ⟨(fun _ h => nomatch h), hs⟩ rfl
  | cs :: css, hcss, st, hs => by
    simp only [List.map_cons, nestRoot]
    refine SimE.bind (SimE.congr ?_ (nestCtors_sim hops hE h
      (rec := fun crest => nestPos ops env ctx (whnfWalkFuel crest))
      (rec' := fun crest => nestPos ops' env' ctx' (whnfWalkFuel crest))
      (fun crest _ => by simp only [whnfWalkFuel_mapKeys]; exact nestPos_sim hops hE h _)
      (prog := []) (fun _ h => nomatch h) (ctx.hiAt 0) (ctx.lps.map .param) h.paramsGood
      h.namesGood hholes (hcss cs List.mem_cons_self) hs)) (fun r hr => ?_)
    · simp only [List.map_nil, h.hiAt, h.lps, h.params, h.names]
    obtain ⟨o, st1⟩ := r
    refine SimE.bind (nestRoot_sim hops hE h hholes
      (fun cs' h' => hcss cs' (List.mem_cons_of_mem _ h')) hr.2) (fun r2 hr2 => ?_)
    obtain ⟨os, st2⟩ := r2
    refine SimE.pure' ⟨?_, hr2.2⟩ rfl
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hr.1
    · exact hr2.1 x hx

/-! ## The sorts of the abstracted constructors -/

theorem checkAbsCtorSorts_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') (h : NestCtxRel P f ctx ctx') :
    ∀ {cs : List (ConstantVal md × Nat)} {os : List (List NestFieldKind × Expr md)},
      (∀ o ∈ os, o.2.Good P) →
      SimV (checkAbsCtorSorts ops env ctx cs os)
        (checkAbsCtorSorts ops' env' ctx' (ctorsMap f cs) (os.map (fun o => (o.1, o.2.mapKeys f))))
  | [], _, _ => SimV.pureT ()
  | _ :: _, [], _ => SimV.pureT ()
  | c :: cs, o :: os, hos => by
    simp only [ctorsMap_cons, List.map_cons, checkAbsCtorSorts, Expr.allLevelParamsDefined_mapKeys,
      h.lps, h.hiAt, h.sort, openPisAtFvars_mapKeys]
    refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
    refine SimE.bind (SimE.unwrapOr' (G := fun q : List (Expr md) × Expr md => Expr.GoodList P q.1)
      (fun q hq => (Expr.openPisAtFvars_good (hos o List.mem_cons_self) hq).1)) (fun xq hxq => ?_)
    refine SimE.bind (checkStructFieldSortsI_sim hops hE _ false _ _ hxq Expr.goodList_nil c.2)
      (fun _ _ => ?_)
    exact checkAbsCtorSorts_sim hops hE h (fun o' h' => hos o' (List.mem_cons_of_mem _ h'))

theorem checkAbsCtorSortsAll_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') (h : NestCtxRel P f ctx ctx') :
    ∀ {css : List (List (ConstantVal md × Nat))} {oss : List (List (List NestFieldKind × Expr md))},
      (∀ os ∈ oss, ∀ o ∈ os, o.2.Good P) →
      SimV (checkAbsCtorSortsAll ops env ctx css oss)
        (checkAbsCtorSortsAll ops' env' ctx' (css.map (ctorsMap f))
          (oss.map (·.map (fun o => (o.1, o.2.mapKeys f)))))
  | [], _, _ => SimV.pureT ()
  | _ :: _, [], _ => SimV.pureT ()
  | cs :: css, os :: oss, hoss => by
    simp only [List.map_cons, checkAbsCtorSortsAll]
    refine SimE.bind (checkAbsCtorSorts_sim hops hE h (hoss os List.mem_cons_self)) (fun _ _ => ?_)
    exact checkAbsCtorSortsAll_sim hops hE h (fun os' h' => hoss os' (List.mem_cons_of_mem _ h'))

end Ix.Kernel.RenPos

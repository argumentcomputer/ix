module

public import IxCK.Kernel.Verify.Rename.BlockRenPosWalk

@[expose] public section

/-!
# The renaming walk through block positivity (`BlockRenPos`)

The positivity stage of the uniform inductive installer
(`IxCK/Kernel/Inductives/BlockInstall.lean`: `blockNestCtx`, `checkBlockPositivity`) and the
outside-class seed walk (`IxCK/Kernel/Inductives/Positivity.lean`: `nestSeeds`) at renamed
arguments, over related operation records and related environments: every success of the
original run is a success of the renamed run with the renamed results. The pure helpers are in
`BlockRenPosTerm` (with `classSeeds_map`, `classSeeds_good`), the walk in `BlockRenPosWalk`.
-/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace Ix.Kernel

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}
variable {L : Env md → Env md' → Prop} [LinkPush P f L]
variable {ops : (CheckerOps md) (CheckM md)} {ops' : (CheckerOps md') (CheckM md')}

open RenPos in
/-- **The positivity walk's context at related environments**: the renamed context is related
to the original one, the renamed holes are the renamed original holes, and they are good. -/
theorem blockNestCtx_sim {env : Env md} {env' : Env md'} (hE : EnvRelG P f L env env')
    {p : BlockShape md} (hp : p.Good P) {cvTas : List (ConstantVal md)}
    (hcv : ∀ cv ∈ cvTas, cv.Good P) :
    SimR (fun (a : NestCtx md × List (Expr md)) (a' : NestCtx md' × List (Expr md')) =>
        NestCtxRel P f a.1 a'.1 ∧ a'.2 = a.2.map (Expr.mapKeys f) ∧ Expr.GoodList P a.2)
      (blockNestCtx (m := CheckM md) p cvTas env.find?)
      (blockNestCtx (m := CheckM md') (p.mapKeys f) (cvTas.map (ConstantVal.mapKeys f))
        env'.find?) := by
  unfold blockNestCtx
  rw [List.head?_map]
  refine SimR.bindE (SimE.unwrapOr' (G := ConstantVal.Good P)
    (fun cv h' => hcv cv (List.mem_of_mem_head? h'))) (fun cv0 hcv0 => ?_)
  rw [ConstantVal.mapKeys_type, BlockShape.mapKeys_nP, openPisAtFvars_mapKeys]
  refine SimR.bindE (SimE.unwrapOr' (G := fun q : List (Expr md) × Expr md => Expr.GoodList P q.1)
    (fun q hq => (Expr.openPisAtFvars_good hcv0.2 hq).1)) (fun pq hpq => ?_)
  have hrel := BlockShape.nestCtx_rel hE hp hpq
  simp only [Expr.mapDoms]
  rw [nestHoles_map hrel]
  refine SimR.bindE (SimE.unwrapOr' (G := Expr.GoodList P) (fun hs hhs => nestHoles_good hrel hhs))
    (fun holes hholes => ?_)
  exact SimR.pure' ⟨hrel, rfl, hholes⟩

open RenPos in
/-- **Block positivity at renamed arguments** (`checkBlockPositivity`): Gate G2 on the raw and
the annotated constructors, the root-frame walk and the abstracted constructors' sorts. -/
theorem checkBlockPositivity_sim (hops : OpsSim P f L ops ops') {env₁ : Env md} {env₁' : Env md'}
    (hE : EnvRelG P f L env₁ env₁') {p : BlockParts md} (hp : p.Good P)
    {cvTas : List (ConstantVal md)} (hcv : ∀ cv ∈ cvTas, cv.Good P)
    {ctorsAs : List (List (ConstantVal md × Nat))} (hcs : ∀ cs ∈ ctorsAs, CtorsGood P cs) :
    SimE (fun r : List (List (List NestFieldKind)) × List (List (Expr md)) × NestState md =>
        (∀ l ∈ r.2.1, Expr.GoodList P l) ∧ r.2.2.Good P)
      (fun r => (r.1, r.2.1.map (·.map (Expr.mapKeys f)), r.2.2.mapKeys f))
      (checkBlockPositivity ops env₁ env₁.find? p cvTas ctorsAs)
      (checkBlockPositivity ops' env₁' env₁'.find? (p.mapKeys f) (cvTas.map (ConstantVal.mapKeys f))
        (ctorsAs.map (ctorsMap f))) := by
  unfold checkBlockPositivity
  refine SimE_bindR (blockNestCtx_sim hE hp hcv) (fun a a' ha => ?_)
  obtain ⟨ctx, holes⟩ := a
  obtain ⟨ctx', holes'⟩ := a'
  obtain ⟨hrel, hh', hholes⟩ := ha
  simp only at hrel hh' hholes
  subst hh'
  have hmem : ∀ cs ∈ p.members.map (·.ctors), CtorsGood P cs := by
    intro cs hm
    simp only [List.mem_map] at hm
    obtain ⟨ms, hms, rfl⟩ := hm
    exact (hp.1 ms hms).2
  have hmm : (p.mapKeys f).members.map (·.ctors) = (p.members.map (·.ctors)).map (ctorsMap f) := by
    simp only [BlockParts.mapKeys_members, List.map_map]
    rfl
  simp only []
  rw [hmm]
  refine SimE.bind (nestUniform_sim hrel hmem) (fun _ _ => ?_)
  refine SimE.bind (nestUniform_sim hrel hcs) (fun _ _ => ?_)
  refine SimE.bind (SimE.congr ?_ (nestRoot_sim hops hE hrel hholes hcs NestState.good_empty))
    (fun r hr => ?_)
  · rw [NestState.mapKeys_empty]
  obtain ⟨outs, st⟩ := r
  refine SimE.bind (checkAbsCtorSortsAll_sim hops hE hrel hr.1) (fun _ _ => ?_)
  refine SimE.pure' ⟨?_, hr.2⟩ ?_
  · intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨os, hos, rfl⟩ := hl
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨o, ho, rfl⟩ := he
    exact hr.1 os hos o ho
  · simp only [List.map_map, Function.comp_def]

open RenPos in
theorem nestSeeds_sim' (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {ctx : NestCtx md} {ctx' : NestCtx md'}
    (hctx : NestCtxRel P f ctx ctx') :
    ∀ {ks : List (NestKey md × Nat)}, (∀ k ∈ ks, k.1.Good P) → ∀ {st : NestState md}, st.Good P →
      SimE (NestState.Good P) (NestState.mapKeys f) (nestSeeds ops env ctx ks st)
        (nestSeeds ops' env' ctx' (ks.map fun k => (k.1.mapKeys f, k.2)) (st.mapKeys f))
  | [], _, st, hs => SimE.pure' hs rfl
  | (key, nPc) :: ks, hks, st, hs => by
    have hk : key.Good P := hks _ List.mem_cons_self
    simp only [List.map_cons, nestSeeds, NestKey.mapKeys_cname, NestKey.mapKeys_lvls,
      NestKey.mapKeys_ds, List.foldl_map, whnfWalkFuel_mapKeys, hctx.hiAt,
      hctx.names, all_bvarB_fvarB_map, all_memberFree_map hE.inj hctx.namesGood hk.2]
    refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
    refine SimE.bind (nestInstType_sim hctx _ hk) (fun r hr => ?_)
    obtain ⟨_, cty⟩ := r
    refine SimE.bind (nestContKey_sim hops hE hctx (nestPos_sim hops hE hctx _) (prog := [])
      (fun _ h => nomatch h) 0 hk.1 key.lvls hk.2 nPc hr hs) (fun r2 hr2 => ?_)
    obtain ⟨_, st1⟩ := r2
    exact nestSeeds_sim' hops hE hctx (fun k h' => hks k (List.mem_cons_of_mem _ h')) hr2

/-- **The outside-class seed walk at renamed arguments** (`nestSeeds`). -/
theorem nestSeeds_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {ctx : NestCtx md} {ctx' : NestCtx md'}
    (hctx : NestCtxRel P f ctx ctx') {ks : List (NestKey md × Nat)} (hks : ∀ k ∈ ks, k.1.Good P)
    {st : NestState md} (hst : st.Good P) :
    SimE (NestState.Good P) (NestState.mapKeys f) (nestSeeds ops env ctx ks st)
      (nestSeeds ops' env' ctx' (ks.map fun k => (k.1.mapKeys f, k.2)) (st.mapKeys f)) :=
  nestSeeds_sim' hops hE hctx hks hst

end Ix.Kernel

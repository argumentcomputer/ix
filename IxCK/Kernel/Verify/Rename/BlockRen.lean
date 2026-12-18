module

public import IxCK.Kernel.Verify.Rename.BlockRenParts
public import IxCK.Kernel.Verify.Rename.BlockRenInst
public import IxCK.Kernel.Verify.Rename.BlockRenPos
public import IxCK.Kernel.Verify.Rename.BlockRenCls
public import IxCK.Kernel.Verify.Rename.BlockRenRec
public import IxCK.Kernel.Verify.Rename.BlockRenTail

@[expose] public section

/-!
# The renaming walk through the uniform installer (`checkBlock_sim`)

`checkBlock` (`IxCK/Kernel/Inductives/BlockTail.lean`) at a renamed block and
renamed recogniser output, over related environments and related operation
records: every success of the original is a success of the renamed run, the
two environments related. Assembled from the stages' simulations
(`Rename/BlockRen{Parts,Inst,Pos,Cls,Rec,Tail}.lean`): the pass
(`checkBlockPass_sim`, related by `BlockPassRel`), the tail
(`checkBlockTail_sim`) and the entry guards. A block the recogniser does not
read never installs (`checkShapeless_sim`).
-/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace Ix.Kernel

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}
variable {L : Env md → Env md' → Prop} [LinkPush P f L]
variable {ops : (CheckerOps md) (CheckM md)} {ops' : (CheckerOps md') (CheckM md')}

/-! ## Small helpers -/

private theorem zip_map_map {α β α' β' : Type} (g : α → α') (h : β → β') :
    ∀ (as : List α) (bs : List β),
      (as.map g).zip (bs.map h) = (as.zip bs).map fun x => (g x.1, h x.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by simp [zip_map_map g h as bs]

private theorem zip3_map {α β γ α' β' : Type} (g : α → α') (h : β → β') :
    ∀ (as : List α) (bs : List β) (cs : List γ),
      (as.map g).zip ((bs.map h).zip cs) = (as.zip (bs.zip cs)).map fun x => (g x.1, h x.2.1, x.2.2)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | a :: as, b :: bs, c :: cs => by simp [zip3_map g h as bs cs]

private theorem contains_role_map {l : List (Key md)} {r : Role} :
    (l.map (Key.map f)).contains (Key.role r) = l.contains (Key.role r) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.contains_cons, ih]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Key.role_eq_map_iff]

/-! ## The pass -/

/-- **Two passes, one the renaming of the other.** -/
structure BlockPassRel (P : KeyScope md) (f : md.Id → md'.Id) (L : Env md → Env md' → Prop)
    (q : BlockPass md (Env md)) (q' : BlockPass md' (Env md')) : Prop where
  env : EnvRelG P f L q.env₁ q'.env₁
  cvTas : q'.cvTas = q.cvTas.map (ConstantVal.mapKeys f)
  p : q'.p = q.p.mapKeys f
  ctorsAs : q'.ctorsAs = q.ctorsAs.map (ctorsMap f)
  sortsss : q'.sortsss = q.sortsss
  sub : q'.singleCtorSub = q.singleCtorSub
  kinds : q'.kinds = q.kinds
  params : q'.params = q.params.map (Expr.mapKeys f)
  rd : q'.rd = q.rd.mapKeys f
  cls : q'.cls = q.cls.map (TargetMajor.mapKeys f)
  auxList : q'.auxList = q.auxList.map (AuxClassEntry.mapKeys f)
  tbl : q'.tbl = q.tbl.map (NestCtorNf.mapKeys f)
  gcv : ∀ cv ∈ q.cvTas, cv.Good P
  gp : q.p.Good P
  gcs : ∀ cs ∈ q.ctorsAs, CtorsGood P cs
  gparams : Expr.GoodList P q.params
  grd : q.rd.Good P
  gcls : ∀ M ∈ q.cls, M.Good P
  gaux : ∀ a ∈ q.auxList, a.Good P
  gtbl : ∀ e ∈ q.tbl, e.Good P

theorem checkBlockPass_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {p₀ : BlockParts md} (hp : p₀.Good P) (isRec : Bool) :
    SimR (BlockPassRel P f L) (checkBlockPass ops env p₀ isRec)
      (checkBlockPass ops' env' (p₀.mapKeys f) isRec) := by
  have hf := hE.inj
  unfold checkBlockPass
  refine SimR.bind (checkBlockInds_sim hops hE hp isRec) ?_
  rintro ⟨env₁, cvTas, p₁⟩ ⟨env₁', cvTas', p₁'⟩ ⟨hE₁, hcv', hp₁', hcv, hp₁⟩
  dsimp only at hcv' hp₁' hcv hp₁ hE₁ ⊢
  subst hcv' hp₁'
  rw [BlockParts.mapKeys_complete]
  have hpC : (p₀.complete p₁).Good P := hp₁
  have hzip : ∀ x ∈ (p₀.complete p₁).members.zip cvTas, x.1.Good P ∧ x.2.Good P := fun x hx =>
    ⟨hpC.member (List.of_mem_zip hx).1, hcv _ (List.of_mem_zip hx).2⟩
  rw [BlockParts.mapKeys_toBlockShape, BlockShape.mapKeys_members, zip_map_map]
  refine SimR.bindE (checkBlockCtors_sim hops hE hE₁ hpC _ hzip) ?_
  rintro ⟨ctorsAs, sortsss, sub⟩ hcs
  dsimp only at hcs ⊢
  refine SimR.bind (blockNestCtx_sim hE₁ hpC hcv) ?_
  rintro ⟨ctx, holes⟩ ⟨ctx', holes'⟩ ⟨hctx, hholes', hholes⟩
  dsimp only at hctx hholes' hholes ⊢
  subst hholes'
  rw [hctx.params]
  refine SimR.bindE (checkBlockClasses_sim hops hE₁ hpC hctx.paramsGood hcs) ?_
  rintro ⟨rd, Ms, auxList⟩ ⟨hrd, hMs, haux⟩
  dsimp only
  refine SimR.bindE (checkBlockPositivity_sim hops hE₁ hpC hcv hcs) ?_
  rintro ⟨kinds, nfs, pos⟩ ⟨hnfs, hpos⟩
  dsimp only
  rw [classSeeds_map hctx holes hMs]
  refine SimR.bindE (nestSeeds_sim hops hE₁ hctx (classSeeds_good hctx.paramsGood hholes hMs) hpos) ?_
  intro st hst
  refine SimR.pure' ⟨hE₁, rfl, rfl, rfl, rfl, rfl, rfl, (hctx.params).symm ▸ rfl, rfl, rfl, rfl,
    ?_, hcv, hpC, hcs, hctx.paramsGood, hrd, hMs, haux, ?_⟩
  · simp only [NestState.mapKeys_ctorNfs]
  · exact hst.2.2

/-! ## The tail -/

theorem checkBlockTail_sim (hops : OpsSim P f L ops ops') {block : List (ConstantInfo md)}
    (hb : ∀ c ∈ block, c.Good P) {q : BlockPass md (Env md)} {q' : BlockPass md' (Env md')}
    (hq : BlockPassRel P f L q q') :
    SimR (EnvRelG P f L) (checkBlockTail ops block q)
      (checkBlockTail ops' (block.map (ConstantInfo.mapKeys f)) q') := by
  have hf := hq.env.inj
  obtain ⟨env₁', cvTas', p', ctorsAs', sortsss', sub', kinds', nfs', params', rd', cls', aux',
    tbl'⟩ := q'
  obtain ⟨hE₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hcv, hp, hcs, hps, hrd, hcls, haux,
    htbl⟩ := hq
  dsimp only at hE₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  unfold checkBlockTail
  dsimp only
  have hzip : ∀ x ∈ q.p.members.zip q.cvTas, x.1.Good P ∧ x.2.Good P := fun x hx =>
    ⟨hp.member (List.of_mem_zip hx).1, hcv _ (List.of_mem_zip hx).2⟩
  rw [BlockParts.mapKeys_toBlockShape, BlockShape.mapKeys_members, zip_map_map]
  refine SimR.bindE (checkBlockIdxSorts_sim hops hE₁ hp _ hzip) (fun _ _ => ?_)
  have hE₂ := consBlockCtors_rel (L := L) q.p.nP q.ctorsAs hcs hE₁
  rw [BlockShape.mapKeys_nP]
  unfold checkBlockRec
  rw [BlockParts.mapKeys_toBlockShape, blockNestedBit_map, Array.toList_map]
  refine SimR.bind (genRecCheck_sim hops hE₂ hp _ _ hps (fun e he => htbl e (by simpa using he))
    hrd hcls haux hcv (targetRecPins_sim hf hp hb)) ?_
  rintro ⟨out, feR, cvRis⟩ ⟨out', feR', cvRis'⟩ ⟨hout', hout, ⟨e, e', rfl, rfl, hEe⟩, -, -⟩
  dsimp only at hout' hout ⊢
  subst hout'
  rw [List.length_map]
  refine SimR.bindE (streamRecsCheck_sim hops hEe hp _ (fun rc hrc => hp.rec hrc) hout)
    (fun _ _ => ?_)
  rw [zip3_map]
  refine checkBlockTables_sim hp _ ?_ (consBlockRecsT_rel hE₂ hp 0 out hout hE₂)
  intro x hx
  obtain ⟨hx1, hx2⟩ := List.of_mem_zip hx
  exact ⟨hp.member hx1, hcs _ (List.of_mem_zip hx2).1⟩

/-! ## The entry point -/

/-- **The renaming walk through the uniform installer.** -/
theorem checkBlock_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {block : List (ConstantInfo md)} (hb : ∀ c ∈ block, c.Good P)
    {p : BlockParts md} (hp : p.Good P) :
    SimR (EnvRelG P f L) (checkBlock ops env block p)
      (checkBlock ops' env' (block.map (ConstantInfo.mapKeys f)) (p.mapKeys f)) := by
  have hf := hE.inj
  unfold checkBlock
  have hn1 : (((p.mapKeys f).allCtors.map (·.1.name)).Nodup ∧ (p.mapKeys f).memberNames.Nodup) ↔
      ((p.allCtors.map (·.1.name)).Nodup ∧ p.memberNames.Nodup) := by
    have hc : ∀ k ∈ p.allCtors.map (·.1.name), k.Good P := by
      intro k hk
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
      exact (hp.allCtors c hc).1
    rw [BlockParts.mapKeys_toBlockShape, BlockShape.mapKeys_allCtors,
      BlockShape.mapKeys_memberNames]
    have : (ctorsMap f p.allCtors).map (·.1.name) = (p.allCtors.map (·.1.name)).map (Key.map f) := by
      simp [ctorsMap, Function.comp_def]
    rw [this, nodup_map_ren hf hc, nodup_map_ren hf hp.memberNames]
  dsimp only
  refine SimR.ite hn1.symm (fun _ => ?_) (fun _ => SimR.throw_bind)
  have hn2 : (!(p.mapKeys f).memberNames.contains boolTrueName &&
      !(p.mapKeys f).memberNames.contains boolFalseName) =
      (!p.memberNames.contains boolTrueName && !p.memberNames.contains boolFalseName) := by
    rw [BlockParts.mapKeys_toBlockShape, BlockShape.mapKeys_memberNames]
    simp only [boolTrueName, boolFalseName, roleKey, contains_role_map]
  rw [hn2]
  refine SimR.ite Iff.rfl (fun _ => ?_) (fun _ => SimR.throw_bind)
  rw [blockRawRec_map hf hp]
  exact SimR.bind (checkBlockPass_sim hops hE hp _) (fun q q' hq => checkBlockTail_sim hops hb hq)

/-! ## Unrecognised blocks -/

private theorem checkShapeless_ne_ok (ops : (CheckerOps md) (CheckM md)) (env : Env md)
    (block : List (ConstantInfo md)) (e : Env md) : checkShapeless ops env block ≠ .ok e := by
  unfold checkShapeless
  intro h
  simp only [Bind.bind, Except.bind] at h
  split at h <;> exact nomatch h

/-- **A block the recogniser does not read never installs**, so it simulates anything. -/
theorem checkShapeless_sim {env : Env md} {env' : Env md'} {block : List (ConstantInfo md)}
    {block' : List (ConstantInfo md')} :
    SimR (EnvRelG P f L) (checkShapeless ops env block) (checkShapeless ops' env' block') :=
  SimR.of_fail (checkShapeless_ne_ok ops env block)

end Ix.Kernel

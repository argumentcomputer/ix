module

public import IxCK.Kernel.Verify.Rename.BlockBase

@[expose] public section

/-!
# The renaming walk through the uniform installer: formers and constructors (`BlockRenInst`)

The formers' stage (`checkBlockTele(s)`, `checkBlockDomsAt`, `checkBlockAgree`,
`consBlockInds`, `checkBlockInds`), the capability record (`blockCapsAt`) and
official's raw syntactic `is_rec` (`blockRawRec`), the constructors' stage
(`checkBlockFieldSorts`, `checkBlockCtor`, `checkBlockMemberCtors`,
`checkBlockCtors`), the index sorts (`checkBlockIdxSorts`) and the
constructors' conses (`consBlockCtors`) of
`IxCK/Kernel/Inductives/BlockInstall.lean`, at renamed arguments over related
environments.
-/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace Ix.Kernel

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}
variable {L : Env md → Env md' → Prop} [LinkPush P f L]
variable {ops : (CheckerOps md) (CheckM md)} {ops' : (CheckerOps md') (CheckM md')}

namespace RenInst

theorem getD_ctors (p : BlockShape md) (mi : Nat) :
    ((p.mapKeys f).members.getD mi default).ctors =
      ctorsMap f (p.members.getD mi default).ctors := by
  simp only [BlockShape.mapKeys_members, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p.members[mi]? <;> rfl

theorem getD_nIdx (p : BlockShape md) (mi : Nat) :
    ((p.mapKeys f).members.getD mi default).nIdx = (p.members.getD mi default).nIdx := by
  simp only [BlockShape.mapKeys_members, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p.members[mi]? <;> rfl

theorem getD_ctors_good {p : BlockShape md} (hp : p.Good P) (mi : Nat) :
    CtorsGood P (p.members.getD mi default).ctors := by
  rw [List.getD_eq_getElem?_getD]
  cases h : p.members[mi]? with
  | none => exact CtorsGood.nil
  | some ms => exact (hp.1 ms (List.mem_of_getElem? h)).2

theorem any_map_congr {α β : Type} {l : List α} {g : α → β} {p : β → Bool} {q : α → Bool}
    (h : ∀ a ∈ l, p (g a) = q a) : (l.map g).any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.any_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem piDomsMentionAny_map (hf : InjOn f P) {names : List (Key md)}
    (hn : ∀ k ∈ names, k.Good P) :
    ∀ {e : Expr md}, e.Good P →
      (e.mapKeys f).piDomsMentionAny (names.map (Key.map f)) = e.piDomsMentionAny names
  | .forallE ty b _, he => by
    simp only [Expr.mapKeys, Expr.piDomsMentionAny, Expr.mentionsAnyConstMemo_map hf hn he.1,
      piDomsMentionAny_map hf hn he.2]
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .app _ _, _ | .lam _ _ _, _
  | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl

end RenInst

/-! ## The capability record and the raw `is_rec` -/

theorem blockCapsAt_map (p : BlockShape md) (mi : Nat) (isRec : Bool) :
    blockCapsAt (p.mapKeys f) mi isRec = (blockCapsAt p mi isRec).mapKeys f := by
  unfold blockCapsAt
  rw [RenInst.getD_ctors, RenInst.getD_nIdx]
  generalize (p.members.getD mi default).ctors = cs
  generalize (p.members.getD mi default).nIdx = n
  rcases cs with _ | ⟨c, _ | ⟨c₂, cs⟩⟩ <;>
    simp [IndCaps.mapKeys, ctorsMap, List.map_map, Function.comp_def]

theorem blockCapsAt_good {p : BlockShape md} (hp : p.Good P) (mi : Nat) (isRec : Bool) :
    (blockCapsAt p mi isRec).Good P := by
  have hc := RenInst.getD_ctors_good hp mi
  unfold blockCapsAt
  generalize (p.members.getD mi default).ctors = cs at hc
  generalize (p.members.getD mi default).nIdx = n
  have hcs : ∀ k ∈ cs.map (·.1.name), k.Good P := by
    intro k hk
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hk
    exact (hc c hc').1
  rcases cs with _ | ⟨c, _ | ⟨c₂, cs⟩⟩
  · exact ⟨(fun _ h => nomatch h), hp.memberNames, hcs⟩
  · refine ⟨fun k hk => ?_, hp.memberNames, hcs⟩
    simp only [Option.mem_def, Option.some.injEq] at hk
    subst hk
    exact hcs _ List.mem_cons_self
  · exact ⟨(fun _ h => nomatch h), hp.memberNames, hcs⟩

theorem blockRawRec_map (hf : InjOn f P) {p : BlockParts md} (hp : p.Good P) :
    blockRawRec (p.mapKeys f) = blockRawRec p := by
  unfold blockRawRec
  simp only [BlockParts.mapKeys_members, BlockParts.mapKeys_toBlockShape,
    BlockShape.mapKeys_memberNames]
  refine RenInst.any_map_congr fun ms hms => ?_
  simp only [MemberShape.mapKeys_ctors, ctorsMap]
  refine RenInst.any_map_congr fun c hc => ?_
  simp only [ConstantVal.mapKeys_type]
  exact RenInst.piDomsMentionAny_map hf (BlockShape.Good.memberNames hp)
    ((hp.1 ms hms).2 c hc).2

/-! ## Stage 1: the formers -/

namespace RenInst

theorem checkBlockTele_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') (nP : Nat) {ms : MemberShape md} (hms : ms.Good P) :
    SimE (fun r : ConstantVal md × Level => r.1.Good P) (fun r => (r.1.mapKeys f, r.2))
      (checkBlockTele ops env nP ms) (checkBlockTele ops' env' nP (ms.mapKeys f)) := by
  unfold checkBlockTele
  simp only [MemberShape.mapKeys_cvT, MemberShape.mapKeys_nIdx]
  refine SimE.bind (checkConstantVal_sim hops hE hms.1) (fun cvTa₀ h₀ => ?_)
  refine SimE.bind (checkSumTele_sim hops hE hms.1 h₀ _) (fun r hr => ?_)
  obtain ⟨cvTa, s⟩ := r
  simp only [ConstantVal.mapKeys_type, Expr.stripPis_mapKeys]
  refine SimE.bind (SimE.unwrapOr' (G := fun q : List (Expr md × BinderMeta) × Expr md => q.2.Good P)
    (fun q hq => (Expr.stripPis_good hr.2 hq).2)) (fun q hq => ?_)
  obtain ⟨_, tbody⟩ := q
  simp only [Expr.mapTele]
  have htb : (tbody.mapKeys f == Expr.sort s) = (tbody == Expr.sort s) := by
    rw [show (Expr.sort s : Expr md') = (Expr.sort s : Expr md).mapKeys f from rfl,
      Expr.mapKeys_beq hE.inj hq (show (Expr.sort s : Expr md).Good P from trivial)]
  refine SimE.ite (by rw [htb]) (fun _ => ?_) (fun _ => SimE.throw_bind)
  exact SimE.pure' hr rfl

theorem checkBlockTeles_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') (nP : Nat) :
    ∀ (l : List (MemberShape md)), (∀ ms ∈ l, ms.Good P) →
      SimE (fun rs : List (ConstantVal md × Level) => ∀ r ∈ rs, r.1.Good P)
        (fun rs => rs.map fun r => (r.1.mapKeys f, r.2))
        (checkBlockTeles ops env nP l)
        (checkBlockTeles ops' env' nP (l.map (MemberShape.mapKeys f)))
  | [], _ => SimE.pure' (fun _ h => nomatch h) rfl
  | ms :: rest, hl => by
    simp only [List.map_cons, checkBlockTeles]
    refine SimE.bind (checkBlockTele_sim hops hE nP (hl ms List.mem_cons_self)) (fun r hr => ?_)
    refine SimE.bind (checkBlockTeles_sim hops hE nP rest
      (fun m h => hl m (List.mem_cons_of_mem _ h))) (fun rs hrs => ?_)
    refine SimE.pure' ?_ rfl
    intro r' hr'
    simp only [List.mem_cons] at hr'
    rcases hr' with rfl | hr'
    · exact hr
    · exact hrs r' hr'

theorem checkBlockDomsAt_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') (off : Nat) {fvs doms : List (Expr md)}
    (hfvs : Expr.GoodList P fvs) (hdoms : Expr.GoodList P doms) :
    ∀ n, SimV (checkBlockDomsAt ops env off fvs doms n)
      (checkBlockDomsAt ops' env' off (fvs.map (Expr.mapKeys f)) (doms.map (Expr.mapKeys f)) n)
  | 0 => SimV.pureT ()
  | j + 1 => by
    simp only [checkBlockDomsAt, List.getElem?_map]
    refine SimE.bind (SimE.unwrapOr' (G := Expr.Good P)
      (fun a h => hfvs a (List.mem_of_getElem? h))) (fun a ha => ?_)
    refine SimE.bind (SimE.unwrapOr' (G := Expr.Good P)
      (fun b h => hdoms b (List.mem_of_getElem? h))) (fun b hb => ?_)
    rw [← Expr.mapKeys_fvarTypeD]
    refine SimE.bind (hops.isDefEq hE (off + j) _ b ha.fvarTypeD hb) (fun c _ => ?_)
    refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
    exact checkBlockDomsAt_sim hops hE off hfvs hdoms j

theorem checkBlockAgree_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') (nP : Nat) {cvTa0 : ConstantVal md} (h0 : cvTa0.Good P)
    (s0 : Level) :
    ∀ (l : List (ConstantVal md × Level)), (∀ r ∈ l, r.1.Good P) →
      SimV (checkBlockAgree ops env nP cvTa0 s0 l)
        (checkBlockAgree ops' env' nP (cvTa0.mapKeys f) s0 (l.map fun r => (r.1.mapKeys f, r.2)))
  | [], _ => SimV.pureT ()
  | (cvTa, s) :: rest, hl => by
    have hcv : cvTa.Good P := hl _ List.mem_cons_self
    simp only [List.map_cons, checkBlockAgree, ConstantVal.mapKeys_type, openPisAtFvars_mapKeys]
    refine SimE.bind (SimE.unwrapOr'
      (G := fun q : List (Expr md) × Expr md => Expr.GoodList P q.1 ∧ q.2.Good P)
      (fun q hq => Expr.openPisAtFvars_good h0.2 hq)) (fun tq0 htq0 => ?_)
    refine SimE.bind (SimE.unwrapOr'
      (G := fun q : List (Expr md) × Expr md => Expr.GoodList P q.1 ∧ q.2.Good P)
      (fun q hq => Expr.openPisAtFvars_good hcv.2 hq)) (fun tq htq => ?_)
    obtain ⟨fvs0, b0⟩ := tq0
    obtain ⟨fvs, b⟩ := tq
    simp only [Expr.mapDoms, List.length_map, map_fvarTypeD_mapKeys]
    refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
    refine SimE.bind (checkBlockDomsAt_sim hops hE 0 htq.1 htq0.1.map_fvarTypeD nP)
      (fun _ _ => ?_)
    refine SimE.bind (SimE.liftFueled _ _) (fun ok _ => ?_)
    refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
    exact checkBlockAgree_sim hops hE nP h0 s0 rest (fun r h => hl r (List.mem_cons_of_mem _ h))

theorem consBlockInds_rel {p₁ : BlockShape md} (hp : p₁.Good P) (isRec : Bool) :
    ∀ (l : List (ConstantVal md)), (∀ cv ∈ l, cv.Good P) → ∀ (i : Nat) {env : Env md}
      {env' : Env md'}, EnvRelG P f L env env' →
        EnvRelG P f L (consBlockInds p₁ isRec l i env)
          (consBlockInds (p₁.mapKeys f) isRec (l.map (ConstantVal.mapKeys f)) i env')
  | [], _, _, _, _, hE => hE
  | cv :: rest, hl, i, env, env', hE => by
    simp only [List.map_cons, consBlockInds, blockCapsAt_map]
    exact consBlockInds_rel hp isRec rest (fun c h => hl c (List.mem_cons_of_mem _ h)) (i + 1)
      (hE.push (c := .indInfo cv (blockCapsAt p₁ i isRec))
        ⟨hl cv List.mem_cons_self, blockCapsAt_good hp i isRec⟩)

end RenInst

/-- **Stage 1 at a renamed block**: the environment holding the formers stays
related, the checked formers and the completed shape are the renamed ones. -/
theorem checkBlockInds_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') {p : BlockParts md} (hp : p.Good P) (isRec : Bool) :
    SimR (fun (a : Env md × List (ConstantVal md) × BlockShape md) a' =>
        EnvRelG P f L a.1 a'.1 ∧ a'.2.1 = a.2.1.map (ConstantVal.mapKeys f) ∧
          a'.2.2 = a.2.2.mapKeys f ∧ (∀ cv ∈ a.2.1, cv.Good P) ∧ a.2.2.Good P)
      (checkBlockInds ops env p isRec) (checkBlockInds ops' env' (p.mapKeys f) isRec) := by
  unfold checkBlockInds
  rw [BlockParts.mapKeys_members]
  cases h : p.members with
  | nil => exact SimR.throw'
  | cons ms0 rest =>
    have h0 : ms0.Good P := hp.1 ms0 (by rw [h]; exact List.mem_cons_self)
    have hr : ∀ ms ∈ rest, ms.Good P := fun ms hm => hp.1 ms (by rw [h]; exact List.mem_cons_of_mem _ hm)
    simp only [List.map_cons, BlockParts.mapKeys_nP]
    refine SimR.bindE (RenInst.checkBlockTele_sim hops hE p.nP h0) (fun r hr0 => ?_)
    obtain ⟨cvTa0, s0⟩ := r
    refine SimR.bindE (RenInst.checkBlockTeles_sim hops hE p.nP rest hr) (fun cvs hcvs => ?_)
    refine SimR.bindE (RenInst.checkBlockAgree_sim hops hE p.nP hr0 s0 cvs hcvs) (fun _ _ => ?_)
    simp only [BlockParts.mapKeys_toBlockShape, BlockShape.mapKeys_withSort]
    have hgood : ∀ cv ∈ cvTa0 :: cvs.map (·.1), cv.Good P := by
      intro cv hcv
      simp only [List.mem_cons, List.mem_map] at hcv
      rcases hcv with rfl | ⟨r, hr', rfl⟩
      · exact hr0
      · exact hcvs r hr'
    have hl : (cvTa0.mapKeys f :: (cvs.map fun r => (r.1.mapKeys f, r.2)).map (·.1)) =
        (cvTa0 :: cvs.map (·.1)).map (ConstantVal.mapKeys f) := by
      simp [List.map_map, Function.comp_def]
    refine SimR.pure' ?_
    dsimp only
    rw [hl]
    exact ⟨RenInst.consBlockInds_rel (BlockShape.Good.withSort hp s0) isRec _ hgood 0 hE, rfl, rfl,
      hgood, BlockShape.Good.withSort hp s0⟩

/-! ## Stage 1b: the constructors -/

namespace RenInst

theorem checkBlockFieldSorts_sim (hops : OpsSim P f L ops ops') {env : Env md} {env' : Env md'}
    (hE : EnvRelG P f L env env') (isProp : Bool) (s : Level) (nP : Nat)
    {fvs idxArgs : List (Expr md)} (hfvs : Expr.GoodList P fvs) (hidx : Expr.GoodList P idxArgs) :
    ∀ n, SimV (checkBlockFieldSorts ops env isProp s nP fvs idxArgs n)
      (checkBlockFieldSorts ops' env' isProp s nP (fvs.map (Expr.mapKeys f))
        (idxArgs.map (Expr.mapKeys f)) n)
  | 0 => SimV.pureT ([], true)
  | j + 1 => by
    simp only [checkBlockFieldSorts, List.getElem?_map]
    refine SimE.bind (SimE.unwrapOr' (G := Expr.Good P)
      (fun a h => hfvs a (List.mem_of_getElem? h))) (fun fv hfv => ?_)
    rw [← Expr.mapKeys_fvarTypeD]
    refine SimE.bind (hops.inferType hE (nP + j) _ hfv.fvarTypeD) (fun ty hty => ?_)
    refine SimE.bind (hops.ensureSort hE (nP + j) ty hty) (fun u _ => ?_)
    have hcont := checkBlockFieldSorts_sim hops hE isProp s nP hfvs hidx j
    rw [contains_mapKeys_ren hE.inj hidx hfv]
    split
    · refine SimE.bind (hops.leqLevel u s) (fun ok _ => ?_)
      refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
      refine SimE.bind hcont (fun r _ => ?_)
      obtain ⟨rest, restSub⟩ := r
      exact SimV.pureT _
    · refine SimE.bind hcont (fun r _ => ?_)
      obtain ⟨rest, restSub⟩ := r
      exact SimV.pureT _

theorem checkBlockCtor_sim (hops : OpsSim P f L ops ops') {env₀ env₁ : Env md}
    {env₀' env₁' : Env md'} (hE₀ : EnvRelG P f L env₀ env₀') (hE₁ : EnvRelG P f L env₁ env₁')
    {p : BlockShape md} (hp : p.Good P) {ms : MemberShape md} (hms : ms.Good P)
    {cvTa : ConstantVal md} (hTa : cvTa.Good P) {cvC : ConstantVal md} (hC : cvC.Good P)
    (nF : Nat) :
    SimE (fun r : ConstantVal md × List Level × Bool => r.1.Good P)
      (fun r => (r.1.mapKeys f, r.2.1, r.2.2))
      (checkBlockCtor ops env₀ env₁ p ms cvTa cvC nF)
      (checkBlockCtor ops' env₀' env₁' (p.mapKeys f) (ms.mapKeys f) (cvTa.mapKeys f)
        (cvC.mapKeys f) nF) := by
  have hT : ms.cvT.name.Good P := hms.1.1
  have hn : ∀ k ∈ p.memberNames, k.Good P := hp.memberNames
  unfold checkBlockCtor
  simp only [BlockShape.mapKeys_nP, BlockShape.mapKeys_lps, BlockShape.mapKeys_isProp,
    BlockShape.mapKeys_resSort, BlockShape.mapKeys_memberNames, MemberShape.mapKeys_cvT,
    MemberShape.mapKeys_nIdx, ConstantVal.mapKeys_name]
  refine SimE.bind (checkConstantVal_sim hops hE₁ hC) (fun cvCa hCa => ?_)
  simp only [ConstantVal.mapKeys_type, Expr.stripPis_mapKeys, openPisAtFvars_mapKeys]
  refine SimE.bind (SimE.unwrapOr'
    (G := fun q : List (Expr md × BinderMeta) × Expr md => q.2.Good P)
    (fun q hq => (Expr.stripPis_good hCa.2 hq).2)) (fun q hq => ?_)
  obtain ⟨_, cbody⟩ := q
  simp only [Expr.mapTele, structCtorResidOk_map hE₁.inj hT p.lps p.nP nF ms.nIdx hq]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  refine SimE.bind (SimE.unwrapOr'
    (G := fun q : List (Expr md) × Expr md => Expr.GoodList P q.1 ∧ q.2.Good P)
    (fun q hq => Expr.openPisAtFvars_good hCa.2 hq)) (fun cq hcq => ?_)
  refine SimE.bind (SimE.unwrapOr'
    (G := fun q : List (Expr md) × Expr md => Expr.GoodList P q.1 ∧ q.2.Good P)
    (fun q hq => Expr.openPisAtFvars_good hTa.2 hq)) (fun tq htq => ?_)
  obtain ⟨cfvs, crest⟩ := cq
  obtain ⟨tfvs, trest⟩ := tq
  simp only [Expr.mapDoms, map_fvarTypeD_mapKeys]
  refine SimE.bind (checkStructDomsAt_sim hops hE₁ 0 hcq.1 htq.1.map_fvarTypeD p.nP)
    (fun _ _ => ?_)
  rw [openPisAtFvars_mapKeys]
  refine SimE.bind (SimE.unwrapOr'
    (G := fun q : List (Expr md) × Expr md => Expr.GoodList P q.1 ∧ q.2.Good P)
    (fun q hq => Expr.openPisAtFvars_good hcq.2 hq)) (fun xq hxq => ?_)
  obtain ⟨xfvs, xres⟩ := xq
  simp only [Expr.mapDoms, ← Expr.mapKeys_getAppFn, Expr.getAppArgs_mapKeys, ← List.map_take,
    List.length_map]
  have hfn : (Expr.const (ms.cvT.name.map f) (p.lps.map Level.param) : Expr md') =
      (Expr.const ms.cvT.name (p.lps.map Level.param) : Expr md).mapKeys f := rfl
  rw [hfn, Expr.mapKeys_beq hE₁.inj hxq.2.getAppFn
      (show Expr.Good P (Expr.const ms.cvT.name _) from hT),
    list_beq_mapKeys hE₁.inj (hxq.2.getAppArgs.take p.nP) hcq.1]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  have hall1 : (xfvs.map (Expr.mapKeys f)).all (fun x => x.fvarTypeD.constsResolve env₁') =
      xfvs.all (fun x => x.fvarTypeD.constsResolve env₁) := by
    rw [List.all_map]
    exact List.all_congr_mem' fun x hx => by
      simp only [Function.comp, ← Expr.mapKeys_fvarTypeD]
      exact constsResolve_ren hE₁ (hxq.1 x hx).fvarTypeD
  rw [hall1]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  have hall2 : ((xres.getAppArgs.map (Expr.mapKeys f)).drop p.nP).all
      (fun e => e.constsResolve env₀' && e.memberFree (p.memberNames.map (Key.map f))) =
      (xres.getAppArgs.drop p.nP).all
        (fun e => e.constsResolve env₀ && e.memberFree p.memberNames) := by
    rw [← List.map_drop, List.all_map]
    exact List.all_congr_mem' fun x hx => by
      simp only [Function.comp]
      rw [constsResolve_ren hE₀ (hxq.2.getAppArgs.drop p.nP x hx),
        Expr.memberFree_map hE₀.inj hn (hxq.2.getAppArgs.drop p.nP x hx)]
  rw [hall2]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.throw_bind)
  rw [← List.map_drop]
  refine SimE.bind (checkBlockFieldSorts_sim hops hE₁ p.isProp p.resSort p.nP hxq.1
    (hxq.2.getAppArgs.drop p.nP) nF) (fun r _ => ?_)
  obtain ⟨sorts, sub⟩ := r
  exact SimE.pure' hCa rfl

theorem checkBlockMemberCtors_sim (hops : OpsSim P f L ops ops') {env₀ env₁ : Env md}
    {env₀' env₁' : Env md'} (hE₀ : EnvRelG P f L env₀ env₀') (hE₁ : EnvRelG P f L env₁ env₁')
    {p : BlockShape md} (hp : p.Good P) {ms : MemberShape md} (hms : ms.Good P)
    {cvTa : ConstantVal md} (hTa : cvTa.Good P) :
    ∀ (cs : List (ConstantVal md × Nat)), CtorsGood P cs →
      SimE (fun r : List (ConstantVal md × Nat) × List (List Level) × Bool => CtorsGood P r.1)
        (fun r => (ctorsMap f r.1, r.2.1, r.2.2))
        (checkBlockMemberCtors ops env₀ env₁ p ms cvTa cs)
        (checkBlockMemberCtors ops' env₀' env₁' (p.mapKeys f) (ms.mapKeys f) (cvTa.mapKeys f)
          (ctorsMap f cs))
  | [], _ => SimE.pure' CtorsGood.nil rfl
  | c :: cs, hcs => by
    rw [ctorsGood_cons] at hcs
    simp only [ctorsMap_cons, checkBlockMemberCtors]
    refine SimE.bind (checkBlockCtor_sim hops hE₀ hE₁ hp hms hTa hcs.1 c.2) (fun r hr => ?_)
    obtain ⟨cvCa, sorts, sub⟩ := r
    refine SimE.bind (checkBlockMemberCtors_sim hops hE₀ hE₁ hp hms hTa cs hcs.2)
      (fun r' hr' => ?_)
    obtain ⟨rest, srest, subRest⟩ := r'
    exact SimE.pure' (ctorsGood_cons.mpr ⟨hr, hr'⟩) rfl

end RenInst

/-- The members zipped with their checked formers, renamed. -/
theorem blockZip_map : ∀ (ms : List (MemberShape md)) (cvs : List (ConstantVal md)),
    (ms.map (MemberShape.mapKeys f)).zip (cvs.map (ConstantVal.mapKeys f)) =
      (ms.zip cvs).map fun x => (x.1.mapKeys f, x.2.mapKeys f)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | m :: ms, c :: cs => by
    simp only [List.map_cons, List.zip_cons_cons, blockZip_map ms cs]

theorem blockZip_good {ms : List (MemberShape md)} {cvs : List (ConstantVal md)}
    (hms : ∀ m ∈ ms, m.Good P) (hcvs : ∀ cv ∈ cvs, cv.Good P) :
    ∀ x ∈ ms.zip cvs, x.1.Good P ∧ x.2.Good P := by
  intro x hx
  obtain ⟨a, b⟩ := x
  obtain ⟨ha, hb⟩ := List.of_mem_zip hx
  exact ⟨hms a ha, hcvs b hb⟩

/-- **Stage 1b at a renamed block**: every constructor of every member. -/
theorem checkBlockCtors_sim (hops : OpsSim P f L ops ops') {env₀ env₁ : Env md}
    {env₀' env₁' : Env md'} (hE₀ : EnvRelG P f L env₀ env₀') (hE₁ : EnvRelG P f L env₁ env₁')
    {p : BlockShape md} (hp : p.Good P) :
    ∀ (l : List (MemberShape md × ConstantVal md)), (∀ x ∈ l, x.1.Good P ∧ x.2.Good P) →
      SimE (fun r : List (List (ConstantVal md × Nat)) × List (List (List Level)) × Bool =>
          ∀ cs ∈ r.1, CtorsGood P cs)
        (fun r => (r.1.map (ctorsMap f), r.2.1, r.2.2))
        (checkBlockCtors ops env₀ env₁ p l)
        (checkBlockCtors ops' env₀' env₁' (p.mapKeys f)
          (l.map fun x => (x.1.mapKeys f, x.2.mapKeys f)))
  | [], _ => SimE.pure' (fun _ h => nomatch h) rfl
  | (ms, cvTa) :: rest, hl => by
    have h0 := hl _ List.mem_cons_self
    simp only [List.map_cons, checkBlockCtors, MemberShape.mapKeys_ctors]
    refine SimE.bind (RenInst.checkBlockMemberCtors_sim hops hE₀ hE₁ hp h0.1 h0.2 ms.ctors h0.1.2)
      (fun r hr => ?_)
    obtain ⟨ctorsA, sortss, sub⟩ := r
    refine SimE.bind (checkBlockCtors_sim hops hE₀ hE₁ hp rest
      (fun x h => hl x (List.mem_cons_of_mem _ h))) (fun r' hr' => ?_)
    obtain ⟨restC, restS, restSub⟩ := r'
    refine SimE.pure' ?_ rfl
    intro cs hcs
    simp only [List.mem_cons] at hcs
    rcases hcs with rfl | hcs
    · exact hr
    · exact hr' cs hcs

/-! ## Stage 2: index sorts and the constructors' conses -/

/-- The index sorts at a renamed block. -/
theorem checkBlockIdxSorts_sim (hops : OpsSim P f L ops ops') {env₁ : Env md} {env₁' : Env md'}
    (hE : EnvRelG P f L env₁ env₁') {p : BlockShape md} (hp : p.Good P) :
    ∀ (l : List (MemberShape md × ConstantVal md)), (∀ x ∈ l, x.1.Good P ∧ x.2.Good P) →
      SimV (checkBlockIdxSorts ops env₁ p l)
        (checkBlockIdxSorts ops' env₁' (p.mapKeys f)
          (l.map fun x => (x.1.mapKeys f, x.2.mapKeys f)))
  | [], _ => SimV.pureT []
  | (ms, cvTa) :: rest, hl => by
    have h0 := hl _ List.mem_cons_self
    simp only [List.map_cons, checkBlockIdxSorts, MemberShape.mapKeys_nIdx, BlockShape.mapKeys_nP,
      BlockShape.mapKeys_resSort, ConstantVal.mapKeys_type, openPisAtFvars_mapKeys]
    refine SimE.bind (SimE.unwrapOr'
      (G := fun q : List (Expr md) × Expr md => Expr.GoodList P q.1 ∧ q.2.Good P)
      (fun q hq => Expr.openPisAtFvars_good h0.2.2 hq)) (fun tq htq => ?_)
    obtain ⟨tfvs, trest⟩ := tq
    simp only [Expr.mapDoms, ← List.map_drop]
    refine SimE.bind (checkStructFieldSortsI_sim hops hE true false p.resSort p.nP
      (htq.1.drop p.nP) (idxArgs := []) (fun _ h => nomatch h) ms.nIdx) (fun _ _ => ?_)
    refine SimE.bind (checkBlockIdxSorts_sim hops hE hp rest
      (fun x h => hl x (List.mem_cons_of_mem _ h))) (fun _ _ => ?_)
    exact SimV.pureT _

/-- The constructors' conses keep related environments related. -/
theorem consBlockCtors_rel (nP : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))), (∀ cs ∈ css, CtorsGood P cs) →
      ∀ {env : Env md} {env' : Env md'}, EnvRelG P f L env env' →
        EnvRelG P f L (consBlockCtors nP css env) (consBlockCtors nP (css.map (ctorsMap f)) env')
  | [], _, _, _, hE => hE
  | cs :: css, hcss, env, env', hE => by
    simp only [List.map_cons, consBlockCtors]
    exact consBlockCtors_rel nP css (fun c h => hcss c (List.mem_cons_of_mem _ h))
      (consSumCtors_rel nP cs (hcss cs List.mem_cons_self) hE)

end Ix.Kernel

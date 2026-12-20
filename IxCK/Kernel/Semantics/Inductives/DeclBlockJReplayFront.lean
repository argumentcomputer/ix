module

public import IxCK.Kernel.Semantics.Inductives.DeclBlockJReplay

set_option linter.unusedSimpArgs false

@[expose] public section

/-!
# Replaying the uniform installer's front and tail stages

The stages of `DeclBlockRunJ` that are not the positivity walk, the classes or the generated
recursors, moved from an environment `E` (operations `ops`) to `E'` (operations `ops'`) along
`OpsEq ops ops' E E'`, `FindSim E.find? E'.find?` and the freshness of the names each stage
tests for absence:

* the formers (`checkBlockInds_replay`), the output environment the same cons over `E'`;
* the constructors (`checkBlockCtors_replay`), at a resolution environment and a checking
  environment;
* the index sorts (`checkBlockIdxSorts_eq`), which read only the operations;
* the walk's context (`blockNestCtx_replay`), whose output carries the lookup;
* the stored recursors' comparison (`checkStoredRecs_replay`), which reads the lookup only for
  wrapper definitions it consumes;
* the stored rules (`tgtStoredRules_sim`, `consBlockRecsT_sim`): the same rules at `E'` when
  every rule's constructor and its family are stored at `E` and the rules fire;
* the projection tables (`checkBlockTables_replay`), prepending the same tables to both
  environments.

The conses of the record prepend entries that do not depend on the base
(`consBlockInds_append`, `consBlockCtors_append`, `consBlockRecsT_append`), so lookup
simulations pass through them (`FindSim.consBlockInds`, `FindSim.consBlockCtors`,
`FindSim.consBlockRecsT`).
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Env Expr Key Level LevelParam ConstantVal ConstantInfo CheckerOps CheckM
  CheckError BlockShape BlockParts MemberShape TargetMajor RecRule IndCaps NestCtx ClassRead
  exceptBind_ok)

variable {md : Mode}

/-! ## Generic steps -/

theorem bind_ok_intro {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {a : α} {b : β}
    (hx : x = .ok a) (hf : f a = .ok b) : (x >>= f) = .ok b := by
  subst hx; exact hf

theorem find?_none_of_append {E : Env md} {n : Key md} :
    ∀ {added : List (ConstantInfo md)},
      (⟨added ++ E.consts⟩ : Env md).find? n = none → E.find? n = none
  | [], h => h
  | c :: cs, h => by
    change Env.find? ⟨c :: (cs ++ E.consts)⟩ n = none at h
    exact find?_none_of_append (find?_none_of_cons h)

/-- Freshness moves along a common prefix. -/
theorem fresh_append {E E' : Env md} {n : Key md} (h : E.find? n = none → E'.find? n = none)
    (added : List (ConstantInfo md)) :
    (⟨added ++ E.consts⟩ : Env md).find? n = none →
      (⟨added ++ E'.consts⟩ : Env md).find? n = none := fun hn =>
  find?_append_none_of_base hn (h (find?_none_of_append hn))

/-! ## The formers -/

section Front

variable {ops ops' : CheckerOps md (CheckM md)} {E E' : Env md}

theorem checkConstantVal_replay (hA : OpsEq ops ops' E E') (hF : FindSim E.find? E'.find?)
    {cv cvA : ConstantVal md} (hfr : E.find? cv.name = none → E'.find? cv.name = none)
    (h : Ix.Kernel.checkConstantVal ops E cv = .ok cvA) :
    Ix.Kernel.checkConstantVal ops' E' cv = .ok cvA := by
  unfold Ix.Kernel.checkConstantVal at h ⊢
  by_cases hdup : (E.find? cv.name).isSome = true
  · rw [ite_eq_left hdup] at h; exact nomatch h
  have hnone : E.find? cv.name = none := by
    cases hf : E.find? cv.name with
    | none => rfl
    | some _ => rw [hf] at hdup; exact absurd rfl hdup
  have hdup' : ¬ (E'.find? cv.name).isSome = true := by
    rw [hfr hnone]; exact Bool.false_ne_true
  simp only [ite_eq_right hdup, pure_bind] at h
  simp only [ite_eq_right hdup', pure_bind]
  by_cases hres : Ix.Kernel.reservedBasisNames.contains cv.name = true
  · rw [ite_eq_left hres] at h; exact nomatch h
  simp only [ite_eq_right hres, pure_bind] at h ⊢
  by_cases hpsh : cv.name.isProjFnShape = true
  · rw [ite_eq_left hpsh] at h; exact nomatch h
  simp only [ite_eq_right hpsh, pure_bind] at h ⊢
  by_cases hnd : Ix.Kernel.LevelParam.nodup cv.levelParams = true
  case neg => rw [ite_eq_right hnd] at h; exact nomatch h
  simp only [ite_eq_left hnd, pure_bind] at h ⊢
  by_cases hlb : cv.type.looseBVarsBounded 0 = true
  case neg => rw [ite_eq_right hlb] at h; exact nomatch h
  simp only [ite_eq_left hlb, pure_bind] at h ⊢
  by_cases hfv : cv.type.hasFvar = true
  · rw [ite_eq_left hfv] at h; exact nomatch h
  simp only [ite_eq_right hfv, pure_bind] at h ⊢
  obtain ⟨type', hty, h⟩ := exceptBind_ok h
  rw [hA.annotate]
  refine bind_ok_intro hty ?_
  by_cases hlp : (cv.type.allLevelParamsDefined cv.levelParams &&
      type'.allLevelParamsDefined cv.levelParams) = true
  case neg => rw [ite_eq_right hlp] at h; exact nomatch h
  simp only [ite_eq_left hlp, pure_bind] at h ⊢
  by_cases hcr : type'.constsResolve E = true
  case neg => rw [ite_eq_right hcr] at h; exact nomatch h
  simp only [ite_eq_left hcr, pure_bind] at h
  simp only [ite_eq_left (constsResolve_sim hF hcr), pure_bind]
  obtain ⟨stype, hst, h⟩ := exceptBind_ok h
  rw [hA.inferType]
  refine bind_ok_intro hst ?_
  obtain ⟨u, hu, h⟩ := exceptBind_ok h
  rw [hA.ensureSort]
  exact bind_ok_intro hu h

theorem whnfTelescope_eq (hA : OpsEq ops ops' E E') :
    ∀ (i n : Nat) (e : Expr md),
      Ix.Kernel.whnfTelescope ops' E' i n e = Ix.Kernel.whnfTelescope ops E i n e
  | i, 0, e => by
    unfold Ix.Kernel.whnfTelescope
    rw [hA.whnf]
  | i, n + 1, e => by
    unfold Ix.Kernel.whnfTelescope
    rw [hA.whnf]
    congr 1; funext e'
    split
    · next dom body bm =>
      rw [whnfTelescope_eq hA (i + 1) n (body.instantiate1 (.fvar i dom))]
    · rfl

theorem checkSumTele_replay (hA : OpsEq ops ops' E E') (hF : FindSim E.find? E'.find?)
    {cv cvTa₀ cvTa : ConstantVal md} {n : Nat} {s : Level}
    (hfr : E.find? cv.name = none → E'.find? cv.name = none)
    (h : Ix.Kernel.checkSumTele ops E cv n cvTa₀ = .ok (cvTa, s)) :
    Ix.Kernel.checkSumTele ops' E' cv n cvTa₀ = .ok (cvTa, s) := by
  unfold Ix.Kernel.checkSumTele at h ⊢
  split at h
  · exact h
  · obtain ⟨⟨bs, s'⟩, hw, h⟩ := exceptBind_ok h
    rw [whnfTelescope_eq hA]
    refine bind_ok_intro hw ?_
    obtain ⟨cvTa', hc, h⟩ := exceptBind_ok h
    exact bind_ok_intro (checkConstantVal_replay hA hF hfr hc) h

theorem checkBlockTele_replay (hA : OpsEq ops ops' E E') (hF : FindSim E.find? E'.find?)
    {nP : Nat} {ms : MemberShape md} {r : ConstantVal md × Level}
    (hfr : E.find? ms.cvT.name = none → E'.find? ms.cvT.name = none)
    (h : Ix.Kernel.checkBlockTele ops E nP ms = .ok r) :
    Ix.Kernel.checkBlockTele ops' E' nP ms = .ok r := by
  unfold Ix.Kernel.checkBlockTele at h ⊢
  obtain ⟨cvTa₀, hc₀, h⟩ := exceptBind_ok h
  refine bind_ok_intro (checkConstantVal_replay hA hF hfr hc₀) ?_
  obtain ⟨⟨cvTa', s'⟩, htele, h⟩ := exceptBind_ok h
  exact bind_ok_intro (checkSumTele_replay hA hF hfr htele) h

theorem checkBlockTeles_replay (hA : OpsEq ops ops' E E') (hF : FindSim E.find? E'.find?)
    {nP : Nat} :
    ∀ {mss : List (MemberShape md)} {cvs : List (ConstantVal md × Level)},
      (∀ ms ∈ mss, E.find? ms.cvT.name = none → E'.find? ms.cvT.name = none) →
      Ix.Kernel.checkBlockTeles ops E nP mss = .ok cvs →
      Ix.Kernel.checkBlockTeles ops' E' nP mss = .ok cvs
  | [], _, _, h => h
  | ms :: rest, cvs, hfr, h => by
    unfold Ix.Kernel.checkBlockTeles at h ⊢
    obtain ⟨q, hq, h⟩ := exceptBind_ok h
    refine bind_ok_intro (checkBlockTele_replay hA hF (hfr ms List.mem_cons_self) hq) ?_
    obtain ⟨qs, hqs, h⟩ := exceptBind_ok h
    exact bind_ok_intro
      (checkBlockTeles_replay hA hF (fun m hm => hfr m (List.mem_cons_of_mem _ hm)) hqs) h

theorem checkBlockDomsAt_eq (hA : OpsEq ops ops' E E') (off : Nat) (fvs doms : List (Expr md)) :
    ∀ j : Nat, Ix.Kernel.checkBlockDomsAt ops' E' off fvs doms j
      = Ix.Kernel.checkBlockDomsAt ops E off fvs doms j
  | 0 => rfl
  | j + 1 => by
    unfold Ix.Kernel.checkBlockDomsAt
    simp only [hA.isDefEq, checkBlockDomsAt_eq hA off fvs doms j]

theorem checkBlockAgree_eq (hA : OpsEq ops ops' E E') (nP : Nat) (cvTa0 : ConstantVal md)
    (s0 : Level) :
    ∀ l : List (ConstantVal md × Level),
      Ix.Kernel.checkBlockAgree ops' E' nP cvTa0 s0 l = Ix.Kernel.checkBlockAgree ops E nP cvTa0 s0 l
  | [] => rfl
  | (cvTa, s) :: rest => by
    unfold Ix.Kernel.checkBlockAgree
    simp only [checkBlockDomsAt_eq hA, checkBlockAgree_eq hA nP cvTa0 s0 rest]

theorem constantValCheckJ_replay {J : Judgements md} (hF : FindSim E.find? E'.find?)
    (hM : JudgementsMove J E E') {cv cvA : ConstantVal md}
    (hfr : E.find? cv.name = none → E'.find? cv.name = none)
    (h : ConstantValCheckJ J E cv cvA) : ConstantValCheckJ J E' cv cvA := by
  obtain ⟨type', ⟨hnone, hres, hpsh, hnd, hlb, hfv, hann, hlp, hcr, stype, u, hinf, hsrt⟩, rfl⟩ := h
  exact ⟨type', ⟨Option.isNone_iff_eq_none.mpr (hfr (Option.isNone_iff_eq_none.mp hnone)),
    hres, hpsh, hnd, hlb, hfv, hM.annot hann, hlp, constsResolve_sim hF hcr,
    stype, u, hM.infer hinf, hM.sort hsrt⟩, rfl⟩

theorem blockTeleRunJ_replay {J : Judgements md} (hF : FindSim E.find? E'.find?)
    (hM : JudgementsMove J E E') {nP : Nat} {ms : MemberShape md} {cvTa : ConstantVal md}
    {s : Level} (hfr : E.find? ms.cvT.name = none → E'.find? ms.cvT.name = none)
    (h : BlockTeleRunJ J E nP ms cvTa s) : BlockTeleRunJ J E' nP ms cvTa s := by
  obtain ⟨cvT, bs, hn, hl, hccv, hstrip⟩ := h
  exact ⟨cvT, bs, hn, hl, constantValCheckJ_replay hF hM (by rwa [hn]) hccv, hstrip⟩

theorem blockTelesRunJ_replay {J : Judgements md} (hF : FindSim E.find? E'.find?)
    (hM : JudgementsMove J E E') {nP : Nat} {mss : List (MemberShape md)}
    {cvs : List (ConstantVal md × Level)}
    (hfr : ∀ ms ∈ mss, E.find? ms.cvT.name = none → E'.find? ms.cvT.name = none)
    (h : BlockTelesRunJ J E nP mss cvs) : BlockTelesRunJ J E' nP mss cvs := by
  obtain ⟨hlen, hall⟩ := h
  refine ⟨hlen, fun i ms hms => ?_⟩
  obtain ⟨q, hq, hrun⟩ := hall i ms hms
  exact ⟨q, hq, blockTeleRunJ_replay hF hM (hfr ms (List.mem_of_getElem? hms)) hrun⟩

/-- **The formers' stage (`BlockIndsRunJ`), replayed**: the same formers and record, consed
over `E'`, with both `StructDomsJ` and `SharedStructDomsJ` moved along `JudgementsMove`. -/
theorem blockIndsRunJ_replay {J : Judgements md}
    (hF : FindSim E.find? E'.find?) (hM : JudgementsMove J E E')
    {p : BlockParts md} {isRec : Bool} {env₁ : Env md} {cvTas : List (ConstantVal md)}
    {p₁ : BlockShape md}
    (hfr : ∀ ms ∈ p.members, E.find? ms.cvT.name = none → E'.find? ms.cvT.name = none)
    (h : BlockIndsRunJ J E p isRec env₁ cvTas p₁) :
    env₁ = Ix.Kernel.consBlockInds p₁ isRec cvTas 0 E ∧
    BlockIndsRunJ J E' p isRec (Ix.Kernel.consBlockInds p₁ isRec cvTas 0 E') cvTas p₁ := by
  obtain ⟨ms0, rest, cvTa0, s0, cvs, hm, hq, hcvs, hagree, rfl, rfl, rfl⟩ := h
  rw [hm] at hfr
  refine ⟨rfl, ms0, rest, cvTa0, s0, cvs, hm,
    blockTeleRunJ_replay hF hM (hfr ms0 List.mem_cons_self) hq,
    blockTelesRunJ_replay hF hM (fun m hm' => hfr m (List.mem_cons_of_mem _ hm')) hcvs,
    ?_, rfl, rfl, rfl⟩
  intro q hq'
  obtain ⟨heval, hzero, tfvs0, trest0, tfvs, trest, hop0, hopq, hlen, hdoms⟩ := hagree q hq'
  refine ⟨heval, hzero, tfvs0, trest0, tfvs, trest, hop0, hopq, hlen, ?_⟩
  rcases hdoms with hd | hs
  · refine .inl fun i hi => ?_
    obtain ⟨a, b, ha, hb, hdeq⟩ := hd i hi
    exact ⟨a, b, ha, hb, hM.defeq hdeq⟩
  · refine .inr fun i hi => ?_
    obtain ⟨a, b, a', ha, hb, heq, hdeq, hleaves⟩ := hs i hi
    exact ⟨a, b, a', ha, hb, heq, hM.defeq hdeq, hleaves⟩

/-- **The formers' stage, replayed**: the same formers and record, consed over `E'`. -/
theorem checkBlockInds_replay (hA : OpsEq ops ops' E E') (hF : FindSim E.find? E'.find?)
    {p : BlockParts md} {isRec : Bool} {env₁ : Env md} {cvTas : List (ConstantVal md)}
    {p₁ : BlockShape md}
    (hfr : ∀ ms ∈ p.members, E.find? ms.cvT.name = none → E'.find? ms.cvT.name = none)
    (h : Ix.Kernel.checkBlockInds ops E p isRec = .ok (env₁, cvTas, p₁)) :
    env₁ = Ix.Kernel.consBlockInds p₁ isRec cvTas 0 E ∧
    Ix.Kernel.checkBlockInds ops' E' p isRec
      = .ok (Ix.Kernel.consBlockInds p₁ isRec cvTas 0 E', cvTas, p₁) := by
  unfold Ix.Kernel.checkBlockInds at h ⊢
  split at h
  · exact nomatch h
  · rename_i ms0 rest hm
    rw [hm] at hfr
    obtain ⟨⟨cvTa0, s0⟩, hq, h⟩ := exceptBind_ok h
    obtain ⟨cvs, hcvs, h⟩ := exceptBind_ok h
    obtain ⟨u, hu, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    refine bind_ok_intro (checkBlockTele_replay hA hF (hfr ms0 List.mem_cons_self) hq) ?_
    refine bind_ok_intro
      (checkBlockTeles_replay hA hF (fun m hm => hfr m (List.mem_cons_of_mem _ hm)) hcvs) ?_
    rw [checkBlockAgree_eq hA]
    exact bind_ok_intro hu rfl

/-! ## The constructors and the index sorts -/

theorem checkStructDomsAt_eq (hA : OpsEq ops ops' E E') (off : Nat) (fvs doms : List (Expr md)) :
    ∀ j : Nat, Ix.Kernel.checkStructDomsAt ops' E' off fvs doms j
      = Ix.Kernel.checkStructDomsAt ops E off fvs doms j
  | 0 => rfl
  | j + 1 => by
    unfold Ix.Kernel.checkStructDomsAt
    simp only [hA.isDefEq, checkStructDomsAt_eq hA off fvs doms j]

theorem checkStructFieldSortsI_eq (hA : OpsEq ops ops' E E') (isProp large : Bool) (s : Level)
    (nP : Nat) (fvs idxArgs : List (Expr md)) :
    ∀ j : Nat, Ix.Kernel.checkStructFieldSortsI ops' E' isProp large s nP fvs idxArgs j
      = Ix.Kernel.checkStructFieldSortsI ops E isProp large s nP fvs idxArgs j
  | 0 => rfl
  | j + 1 => by
    unfold Ix.Kernel.checkStructFieldSortsI
    simp only [hA.inferType, hA.ensureSort, hA.leqLevel,
      checkStructFieldSortsI_eq hA isProp large s nP fvs idxArgs j]

/-- One constructor, replayed: `E₀` is the resolution environment, `E` the checking one. -/
theorem checkDeclCtor_replay {E₀ E₀' : Env md} (hA : OpsEq ops ops' E E')
    (hF : FindSim E.find? E'.find?) (hF₀ : FindSim E₀.find? E₀'.find?) {T : Key md}
    {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvC cvTa : ConstantVal md} {nF : Nat} {r : ConstantVal md × List Level}
    (hfr : E.find? cvC.name = none → E'.find? cvC.name = none)
    (h : Ix.Kernel.checkDeclCtor ops E₀ E T lps nP nIdx resSort isProp large cvC nF cvTa = .ok r) :
    Ix.Kernel.checkDeclCtor ops' E₀' E' T lps nP nIdx resSort isProp large cvC nF cvTa = .ok r := by
  unfold Ix.Kernel.checkDeclCtor at h ⊢
  obtain ⟨cvCa, hccv, h⟩ := exceptBind_ok h
  refine bind_ok_intro (checkConstantVal_replay hA hF hfr hccv) ?_
  obtain ⟨⟨cbs, cbody⟩, hq, h⟩ := exceptBind_ok h
  refine bind_ok_intro hq ?_
  dsimp only at h ⊢
  by_cases hc : Ix.Kernel.structCtorResidOk T lps nP nF nIdx cbody = true
  case neg => rw [ite_eq_right hc] at h; exact nomatch h
  rw [ite_eq_left hc] at h ⊢
  obtain ⟨⟨fvsP, crest⟩, hcq, h⟩ := exceptBind_ok h
  refine bind_ok_intro hcq ?_
  obtain ⟨⟨tfvs, trest⟩, htq, h⟩ := exceptBind_ok h
  refine bind_ok_intro htq ?_
  dsimp only at h ⊢
  obtain ⟨u, hu, h⟩ := exceptBind_ok h
  rw [checkStructDomsAt_eq hA]
  refine bind_ok_intro hu ?_
  obtain ⟨⟨xFvs, xrest⟩, hxq, h⟩ := exceptBind_ok h
  refine bind_ok_intro hxq ?_
  dsimp only at h ⊢
  by_cases h2 : (xrest.getAppFn == Expr.const T (lps.map .param) &&
      xrest.getAppArgs.take nP == fvsP && xrest.getAppArgs.length == nP + nIdx) = true
  case neg => rw [ite_eq_right h2] at h; exact nomatch h
  rw [ite_eq_left h2] at h ⊢
  by_cases h3 : (xFvs.all fun x => Expr.constsResolve E₀ x.fvarTypeD) = true
  case neg => rw [ite_eq_right h3] at h; exact nomatch h
  have h3' : (xFvs.all fun x => Expr.constsResolve E₀' x.fvarTypeD) = true := by
    rw [List.all_eq_true] at h3 ⊢
    exact fun x hx => constsResolve_sim hF₀ (h3 x hx)
  rw [ite_eq_left h3] at h
  rw [ite_eq_left h3']
  by_cases h4 : ((xrest.getAppArgs.drop nP).all fun e => Expr.constsResolve E₀ e) = true
  case neg => rw [ite_eq_right h4] at h; exact nomatch h
  have h4' : ((xrest.getAppArgs.drop nP).all fun e => Expr.constsResolve E₀' e) = true := by
    rw [List.all_eq_true] at h4 ⊢
    exact fun x hx => constsResolve_sim hF₀ (h4 x hx)
  rw [ite_eq_left h4] at h
  rw [ite_eq_left h4', checkStructFieldSortsI_eq hA]
  exact h

theorem checkDeclCtors_replay {E₀ E₀' : Env md} (hA : OpsEq ops ops' E E')
    (hF : FindSim E.find? E'.find?) (hF₀ : FindSim E₀.find? E₀'.find?) {T : Key md}
    {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvTa : ConstantVal md} :
    ∀ {cs : List (ConstantVal md × Nat)} {r : List (ConstantVal md × Nat) × List (List Level)},
      (∀ c ∈ cs, E.find? c.1.name = none → E'.find? c.1.name = none) →
      Ix.Kernel.checkDeclCtors ops E₀ E T lps nP nIdx resSort isProp large cvTa cs = .ok r →
      Ix.Kernel.checkDeclCtors ops' E₀' E' T lps nP nIdx resSort isProp large cvTa cs = .ok r
  | [], _, _, h => h
  | c :: cs, r, hfr, h => by
    unfold Ix.Kernel.checkDeclCtors at h ⊢
    obtain ⟨q, hq, h⟩ := exceptBind_ok h
    refine bind_ok_intro (checkDeclCtor_replay hA hF hF₀ (hfr c List.mem_cons_self) hq) ?_
    obtain ⟨qs, hqs, h⟩ := exceptBind_ok h
    exact bind_ok_intro
      (checkDeclCtors_replay hA hF hF₀ (fun x hx => hfr x (List.mem_cons_of_mem _ hx)) hqs) h

theorem fieldSortsJ_replay {J : Judgements md} (hM : JudgementsMove J E E')
    {isProp large : Bool} {s : Level} {nP : Nat} {fvs idxArgs : List (Expr md)} {n : Nat}
    {sorts : List Level} (h : FieldSortsJ J E isProp large s nP fvs idxArgs n sorts) :
    FieldSortsJ J E' isProp large s nP fvs idxArgs n sorts := by
  obtain ⟨hlen, hall⟩ := h
  refine ⟨hlen, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, hfv, hu, hinf, hsrt, hnp, hp⟩ := hall i hi
  exact ⟨fv, ty, u, hfv, hu, hM.infer hinf, hM.sort hsrt, hnp, hp⟩

/-- **One constructor (`DeclCtorRunJ`), replayed**: `E₀` is the resolution environment, `E` the
checking one, with both `StructDomsJ` and `SharedStructDomsJ` moved along `JudgementsMove`. -/
theorem declCtorRunJ_replay {J : Judgements md} {E₀ E₀' : Env md}
    (hF : FindSim E.find? E'.find?) (hF₀ : FindSim E₀.find? E₀'.find?)
    (hM : JudgementsMove J E E') {T : Key md}
    {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvC cvTa cvCa : ConstantVal md} {nF : Nat} {sorts : List Level}
    (hfr : E.find? cvC.name = none → E'.find? cvC.name = none)
    (h : DeclCtorRunJ J E₀ E T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts) :
    DeclCtorRunJ J E₀' E' T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts := by
  obtain ⟨hccv, hres, fvsP, crest, tfvs, trest, xFvs, idxArgs, h1, h2, hdoms, h3, h4, h5, h6,
    hsorts⟩ := h
  refine ⟨constantValCheckJ_replay hF hM hfr hccv, hres, fvsP, crest, tfvs, trest, xFvs, idxArgs,
    h1, h2, ?_, h3, h4, fun x hx => constsResolve_sim hF₀ (h5 x hx),
    fun e he => constsResolve_sim hF₀ (h6 e he), fieldSortsJ_replay hM hsorts⟩
  rcases hdoms with hd | hs
  · refine .inl fun i hi => ?_
    obtain ⟨a, b, ha, hb, hdeq⟩ := hd i hi
    exact ⟨a, b, ha, hb, hM.defeq hdeq⟩
  · refine .inr fun i hi => ?_
    obtain ⟨a, b, a', ha, hb, heq, hdeq, hleaves⟩ := hs i hi
    exact ⟨a, b, a', ha, hb, heq, hM.defeq hdeq, hleaves⟩

theorem declCtorsRunJ_replay {J : Judgements md} {E₀ E₀' : Env md}
    (hF : FindSim E.find? E'.find?) (hF₀ : FindSim E₀.find? E₀'.find?)
    (hM : JudgementsMove J E E') {T : Key md}
    {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvTa : ConstantVal md} {cs ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)}
    (hfr : ∀ c ∈ cs, E.find? c.1.name = none → E'.find? c.1.name = none)
    (h : DeclCtorsRunJ J E₀ E T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss) :
    DeclCtorsRunJ J E₀' E' T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss := by
  obtain ⟨hlen, hlenS, hall⟩ := h
  refine ⟨hlen, hlenS, fun j c cA hc hcA => ?_⟩
  obtain ⟨hnF, sorts, hs, hrun⟩ := hall j c cA hc hcA
  exact ⟨hnF, sorts, hs,
    declCtorRunJ_replay hF hF₀ hM (hfr c (List.mem_of_getElem? hc)) hrun⟩

/-- **The constructors' stage (`BlockCtorsRunJ`), replayed**: `E₀` is the resolution
environment, `E` the checking one; freshness at `E` of every constructor name. -/
theorem blockCtorsRunJ_replay {J : Judgements md} {E₀ E₀' : Env md}
    (hF : FindSim E.find? E'.find?) (hF₀ : FindSim E₀.find? E₀'.find?)
    (hM : JudgementsMove J E E') {q : BlockShape md}
    {l : List (MemberShape md × ConstantVal md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {sortsss : List (List (List Level))}
    (hfr : ∀ mc ∈ l, ∀ c ∈ mc.1.ctors, E.find? c.1.name = none → E'.find? c.1.name = none)
    (h : BlockCtorsRunJ J E₀ E q l ctorsAs sortsss) :
    BlockCtorsRunJ J E₀' E' q l ctorsAs sortsss := by
  obtain ⟨hlen, hlenS, hall⟩ := h
  refine ⟨hlen, hlenS, fun i mc hmc => ?_⟩
  obtain ⟨ctorsA, sortss, hcA, hs, hrun⟩ := hall i mc hmc
  exact ⟨ctorsA, sortss, hcA, hs,
    declCtorsRunJ_replay hF hF₀ hM (hfr mc (List.mem_of_getElem? hmc)) hrun⟩

/-- **The constructors' stage, replayed**: `E₀` is the resolution environment, `E` the
checking one; freshness at `E` of every constructor name. -/
theorem checkBlockCtors_replay {E₀ E₀' : Env md} (hA : OpsEq ops ops' E E')
    (hF : FindSim E.find? E'.find?) (hF₀ : FindSim E₀.find? E₀'.find?) {q : BlockShape md} :
    ∀ {l : List (MemberShape md × ConstantVal md)}
      {r : List (List (ConstantVal md × Nat)) × List (List (List Level))},
      (∀ mc ∈ l, ∀ c ∈ mc.1.ctors, E.find? c.1.name = none → E'.find? c.1.name = none) →
      Ix.Kernel.checkBlockCtors ops E₀ E q l = .ok r →
      Ix.Kernel.checkBlockCtors ops' E₀' E' q l = .ok r
  | [], _, _, h => h
  | (ms, cvTa) :: rest, r, hfr, h => by
    unfold Ix.Kernel.checkBlockCtors at h ⊢
    obtain ⟨x, hx, h⟩ := exceptBind_ok h
    refine bind_ok_intro (checkDeclCtors_replay hA hF hF₀ (hfr _ List.mem_cons_self) hx) ?_
    obtain ⟨xs, hxs, h⟩ := exceptBind_ok h
    exact bind_ok_intro
      (checkBlockCtors_replay hA hF hF₀ (fun y hy => hfr y (List.mem_cons_of_mem _ hy)) hxs) h

/-- **The index sorts' stage** reads only the operations. -/
theorem checkBlockIdxSorts_eq (hA : OpsEq ops ops' E E') (q : BlockShape md) :
    ∀ l : List (MemberShape md × ConstantVal md),
      Ix.Kernel.checkBlockIdxSorts ops' E' q l = Ix.Kernel.checkBlockIdxSorts ops E q l
  | [] => rfl
  | (ms, cvTa) :: rest => by
    unfold Ix.Kernel.checkBlockIdxSorts
    simp only [checkStructFieldSortsI_eq hA, checkBlockIdxSorts_eq hA q rest]

theorem checkBlockIdxSorts_replay (hA : OpsEq ops ops' E E') {q : BlockShape md}
    {l : List (MemberShape md × ConstantVal md)} {isorts : List (List Level)}
    (h : Ix.Kernel.checkBlockIdxSorts ops E q l = .ok isorts) :
    Ix.Kernel.checkBlockIdxSorts ops' E' q l = .ok isorts := by
  rw [checkBlockIdxSorts_eq hA]; exact h

end Front

/-! ## The walk's context -/

theorem mapM_option_sim {α β : Type} {g g' : α → Option β}
    (hg : ∀ a b, g a = some b → g' a = some b) :
    ∀ {l : List α} {bs : List β}, l.mapM g = some bs → l.mapM g' = some bs
  | [], _, h => h
  | a :: l, bs, h => by
    rw [List.mapM_cons] at h ⊢
    cases hga : g a with
    | none => rw [hga] at h; exact nomatch h
    | some b =>
      rw [hga] at h
      rw [hg a b hga]
      cases hl : l.mapM g with
      | none => rw [hl] at h; exact nomatch h
      | some bs' =>
        rw [hl] at h
        rw [mapM_option_sim hg hl]
        exact h

theorem nestHoles_sim {ctx : NestCtx md} {f' : Key md → Option (ConstantInfo md)}
    (hF : FindSim ctx.find? f') {hs : List (Expr md)} (h : Ix.Kernel.nestHoles ctx = some hs) :
    Ix.Kernel.nestHoles { ctx with find? := f' } = some hs := by
  unfold Ix.Kernel.nestHoles at h ⊢
  refine mapM_option_sim (fun a b hb => ?_) h
  dsimp only at hb ⊢
  split at hb
  · rename_i cv caps heq
    rw [hF.indInfo heq]
    exact hb
  · exact nomatch hb

/-- **The walk's context, replayed** along a lookup simulation: the same holes, and the
context with its lookup replaced. -/
theorem blockNestCtx_replay {f f' : Key md → Option (ConstantInfo md)} (hF : FindSim f f')
    {p : BlockShape md} {cvTas : List (ConstantVal md)} {ctx : NestCtx md}
    {holes : List (Expr md)}
    (h : Ix.Kernel.blockNestCtx (m := CheckM md) p cvTas f = .ok (ctx, holes)) :
    ctx.find? = f ∧
    Ix.Kernel.blockNestCtx (m := CheckM md) p cvTas f' = .ok ({ ctx with find? := f' }, holes) := by
  unfold Ix.Kernel.blockNestCtx at h ⊢
  obtain ⟨cvTa0, h0, h⟩ := exceptBind_ok h
  obtain ⟨pq, hpq, h⟩ := exceptBind_ok h
  obtain ⟨hs, hh, h⟩ := exceptBind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  refine bind_ok_intro h0 ?_
  refine bind_ok_intro hpq ?_
  have hh' := nestHoles_sim (ctx := p.nestCtx pq.1 f) (f' := f') hF
    (Ix.Kernel.unwrapOr_ok hh)
  exact bind_ok_intro (show Ix.Kernel.unwrapOr (m := CheckM md) _ _ = _ from by
    rw [show p.nestCtx pq.1 f' = { p.nestCtx pq.1 f with find? := f' } from rfl, hh']; rfl) rfl

/-! ## The stored recursors' comparison -/

/-- A wrapper definition read at `f` is read the same at `f'`. -/
def WrapSim (f f' : Key md → Option (ConstantInfo md)) : Prop :=
  ∀ (w : Key md) (k : Nat), wrapperArity f w = some k → wrapperArity f' w = some k

theorem FindSim.wrapSim {f f' : Key md → Option (ConstantInfo md)} (hF : FindSim f f') :
    WrapSim f f' := by
  intro w k h
  unfold wrapperArity at h ⊢
  split at h
  · rename_i cv v hint heq
    rw [hF.exact heq rfl]
    exact h
  · exact nomatch h

section Lean

variable {f f' : Key md → Option (ConstantInfo md)}

theorem consumeLeanOnce_sim (hm : WrapSim f f') {t a : Expr md}
    (h : consumeLeanOnce f t = some a) : consumeLeanOnce f' t = some a := by
  unfold consumeLeanOnce at h ⊢
  split at h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [ite_eq_left (by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hc.1, hm _ _ hc.2⟩)]
      exact h
    · exact nomatch h
  · exact nomatch h

theorem consumeLeanAllF_sim (hm : WrapSim f f') :
    ∀ {fuel : Nat} {t : Expr md} {r : Expr md × Nat},
      consumeLeanAllF f fuel t = some r → consumeLeanAllF f' fuel t = some r
  | 0, t, r, h => by
    simp only [consumeLeanAllF] at h ⊢
    exact h
  | fuel + 1, t, r, h => by
    simp only [consumeLeanAllF] at h ⊢
    by_cases hw : leanWrapperHead t = true
    · simp only [hw, ↓reduceIte] at h ⊢
      cases hc : consumeLeanOnce f t with
      | none => rw [hc] at h; exact nomatch h
      | some a =>
        rw [hc] at h
        rw [consumeLeanOnce_sim hm hc]
        dsimp only at h ⊢
        obtain ⟨b, hb, hbr⟩ := Option.map_eq_some_iff.mp h
        exact Option.map_eq_some_iff.mpr ⟨b, consumeLeanAllF_sim hm hb, hbr⟩
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h

theorem leanDomAddr_sim (hm : WrapSim f f') {lps : List LevelParam} {z : Bool} :
    ∀ {fuel k : Nat} {g d : Expr md} {r : Expr md × Nat},
      leanDomAddr f lps z fuel k g d = .ok r → leanDomAddr f' lps z fuel k g d = .ok r
  | 0, _, _, _, _, h => nomatch h
  | fuel + 1, k, g, d, r, h => by
    simp only [leanDomAddr] at h ⊢
    split at h
    · exact h
    · by_cases hw : leanWrapperHead g = true
      · rw [ite_eq_left hw] at h ⊢
        cases hc : consumeLeanOnce f g with
        | none => rw [hc] at h; exact nomatch h
        | some a =>
          rw [hc] at h
          rw [consumeLeanOnce_sim hm hc]
          exact leanDomAddr_sim hm h
      · rw [ite_eq_right hw] at h; exact nomatch h
    · exact nomatch h

theorem leanDom_sim (hm : WrapSim f f') {lps : List LevelParam} {z : Bool} {g d : Expr md}
    {r : Expr md × Nat} (h : leanDom f lps z g d = .ok r) : leanDom f' lps z g d = .ok r := by
  unfold leanDom at h ⊢
  split at h <;> simp_all only [↓reduceIte]
  · split at h
    · rename_i hzl
      rw [ite_eq_left hzl]
      exact leanDomAddr_sim hm h
    rename_i hzl
    rw [ite_eq_right hzl]
    split at h
    · rename_i a k ha
      unfold consumeLeanAll at ha ⊢
      rw [consumeLeanAllF_sim hm ha]
      exact h
    · exact nomatch h
  · exact leanDomAddr_sim hm h

mutual

theorem leanBinders_sim (hm : WrapSim f f') {lps : List LevelParam} {z : Bool} :
    ∀ {fuel : Nat} {ps : List LeanPos} {e : LeanEnd} {g d : Expr md}
      {r : Expr md × List (List Nat)},
      leanBinders f lps z fuel ps e g d = .ok r → leanBinders f' lps z fuel ps e g d = .ok r
  | 0, _, _, _, _, _, h => nomatch h
  | fuel + 1, [], .plain, g, d, r, h => by
    simp only [leanBinders] at h ⊢
    exact h
  | fuel + 1, [], .spine n, g, d, r, h => by
    simp only [leanBinders] at h ⊢
    exact leanSpine_sim hm h
  | fuel + 1, p :: ps, e, g, d, r, h => by
    cases g <;> cases d <;> (try simp only [leanBinders] at h ⊢) <;> (try (cases h; done))
    · obtain ⟨a, b, h1, h2, hab⟩ := leanBoth_map_ok h
      rw [leanAt_sim hm h1, leanBinders_sim hm h2]
      exact congrArg Except.ok hab
    · obtain ⟨a, b, h1, h2, hab⟩ := leanBoth_map_ok h
      rw [leanAt_sim hm h1, leanBinders_sim hm h2]
      exact congrArg Except.ok hab

theorem leanAt_sim (hm : WrapSim f f') {lps : List LevelParam} {z : Bool} :
    ∀ {fuel : Nat} {p : LeanPos} {t t' : Expr md} {r : Expr md × List Nat},
      leanAt f lps z fuel p t t' = .ok r → leanAt f' lps z fuel p t t' = .ok r
  | 0, _, _, _, _, h => nomatch h
  | fuel + 1, .lean, t, t', r, h => by
    simp only [leanAt] at h ⊢
    obtain ⟨a, ha, har⟩ := except_map_ok h
    rw [leanDom_sim hm ha]
    exact congrArg Except.ok har
  | fuel + 1, .plain, t, t', r, h => by
    simp only [leanAt] at h ⊢
    exact h
  | fuel + 1, .motive, t, t', r, h => by
    simp only [leanAt] at h ⊢
    obtain ⟨a, ha, har⟩ := except_map_ok h
    rw [leanBinders_sim hm ha]
    exact congrArg Except.ok har
  | fuel + 1, .minor n, t, t', r, h => by
    simp only [leanAt] at h ⊢
    obtain ⟨a, ha, har⟩ := except_map_ok h
    rw [leanBinders_sim hm ha]
    exact congrArg Except.ok har
  | fuel + 1, .ih, t, t', r, h => by
    simp only [leanAt] at h ⊢
    obtain ⟨a, ha, har⟩ := except_map_ok h
    rw [leanBinders_sim hm ha]
    exact congrArg Except.ok har

theorem leanSpine_sim (hm : WrapSim f f') {lps : List LevelParam} {z : Bool} :
    ∀ {fuel n : Nat} {g d : Expr md} {r : Expr md × List (List Nat)},
      leanSpine f lps z fuel n g d = .ok r → leanSpine f' lps z fuel n g d = .ok r
  | 0, _, _, _, _, h => nomatch h
  | fuel + 1, 0, g, d, r, h => by
    simp only [leanSpine] at h ⊢
    exact h
  | fuel + 1, n + 1, g, d, r, h => by
    cases g <;> cases d <;> (try simp only [leanSpine] at h ⊢) <;> (try (cases h; done))
    obtain ⟨a, b, h1, h2, hab⟩ := leanBoth_map_ok h
    rw [leanSpine_sim hm h1, leanBinders_sim hm h2]
    exact congrArg Except.ok hab

end

theorem leanRule_sim (hm : WrapSim f f') {lps : List LevelParam} {sh : LeanRecShape}
    {ct : List (List Nat)} {r : Nat × Nat} {g d x : Expr md}
    (h : leanRule f lps sh ct r g d = .ok x) : leanRule f' lps sh ct r g d = .ok x := by
  obtain ⟨s, nF⟩ := r
  unfold leanRule at h ⊢
  dsimp only at h ⊢
  split at h
  · split at h
    · rename_i x' cr hb
      rw [leanBinders_sim hm hb]
      exact h
    · exact nomatch h
  · exact nomatch h

theorem leanRules_sim (hm : WrapSim f f') {lps : List LevelParam} {sh : LeanRecShape}
    {ct : List (List Nat)} :
    ∀ {rs : List (Nat × Nat)} {gs ds xs : List (Expr md)},
      leanRules f lps sh ct rs gs ds = .ok xs → leanRules f' lps sh ct rs gs ds = .ok xs
  | [], [], [], xs, h => h
  | r :: rs, g :: gs, d :: ds, xs, h => by
    simp only [leanRules] at h ⊢
    obtain ⟨x, xs', h1, h2, hxs⟩ := leanBoth_map_ok h
    rw [leanRule_sim hm h1, leanRules_sim hm h2]
    exact congrArg Except.ok hxs
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h
  | _ :: _, _ :: _, [], _, h => nomatch h

theorem leanRecEq_sim (hm : WrapSim f f') {lps : List LevelParam} {sh : LeanRecShape}
    {gTy dTy : Expr md} {gRhss dRhss : List (Expr md)} {r : Expr md × List (Expr md)}
    (h : leanRecEq f lps sh gTy gRhss dTy dRhss = .ok r) :
    leanRecEq f' lps sh gTy gRhss dTy dRhss = .ok r := by
  unfold leanRecEq at h ⊢
  split at h
  · rename_i ty ct hb
    rw [leanBinders_sim hm hb]
    dsimp only
    obtain ⟨a, ha, har⟩ := except_map_ok h
    rw [leanRules_sim hm ha]
    exact congrArg Except.ok har
  · exact nomatch h

theorem storedLetDomAddr_sim (hm : WrapSim f f') {amount c : Nat} {d : Expr md} :
    ∀ {fuel : Nat} {t : Expr md}, Ix.Kernel.storedLetDomAddr f amount c d fuel t = true →
      Ix.Kernel.storedLetDomAddr f' amount c d fuel t = true
  | 0, _, h => h
  | fuel + 1, t, h => by
    simp only [Ix.Kernel.storedLetDomAddr] at h ⊢
    split at h
    · rename_i he
      rw [ite_eq_left he]
    · rename_i he
      rw [ite_eq_right he]
      split at h
      · rename_i hw
        rw [ite_eq_left hw]
        split at h
        · rename_i a ha
          rw [consumeLeanOnce_sim hm ha]
          exact storedLetDomAddr_sim hm h
        · exact nomatch h
      · exact nomatch h

theorem storedLetDomOk_sim (hm : WrapSim f f') {amount c : Nat} {D d : Expr md}
    (h : Ix.Kernel.storedLetDomOk f amount c D d = true) :
    Ix.Kernel.storedLetDomOk f' amount c D d = true := by
  unfold Ix.Kernel.storedLetDomOk at h ⊢
  split at h <;> simp_all only [↓reduceIte]
  · split at h
    · rename_i a k ha
      unfold consumeLeanAll at ha ⊢
      rw [consumeLeanAllF_sim hm ha]
      exact h
    · exact nomatch h
  · exact storedLetDomAddr_sim hm h

theorem storedLetDom_sim (hm : WrapSim f f') {amount c : Nat} {D d : Expr md}
    (h : Ix.Kernel.storedLetDom f amount c D d = true) :
    Ix.Kernel.storedLetDom f' amount c D d = true := by
  unfold Ix.Kernel.storedLetDom at h ⊢
  split at h
  · rename_i hl
    rw [ite_eq_left hl]
    exact storedLetDomOk_sim hm h
  · rename_i hl
    rw [ite_eq_right hl]

theorem storedLetMinor_sim (hm : WrapSim f f') {p : BlockShape md} {s : Nat} {C : Key md}
    {nIh : Nat} {d : Expr md} (h : Ix.Kernel.storedLetMinor f p s C nIh d = true) :
    Ix.Kernel.storedLetMinor f' p s C nIh d = true := by
  unfold Ix.Kernel.storedLetMinor at h ⊢
  cases hD : Ix.Kernel.declaredFields p C with
  | none => rw [hD] at h; exact nomatch h
  | some Ds =>
    simp only [hD] at h ⊢
    cases ht : Ix.Kernel.teleDoms (Ds.length + nIh) d with
    | none => rw [ht] at h; exact nomatch h
    | some r =>
      obtain ⟨ds, concl⟩ := r
      simp only [ht] at h ⊢
      simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      exact ⟨⟨fun x hx => storedLetDom_sim hm (h1 x hx), h2⟩, h3⟩

theorem storedLetPrefix_sim (hm : WrapSim f f') {p : BlockShape md} {rd : ClassRead md}
    {ds : List (Expr md)} (h : Ix.Kernel.storedLetPrefix f p rd ds = true) :
    Ix.Kernel.storedLetPrefix f' p rd ds = true := by
  unfold Ix.Kernel.storedLetPrefix at h ⊢
  cases hP : p.members.head?.bind (fun ms => ms.cvT.type.stripPis p.nP) with
  | none => rw [hP] at h; exact nomatch h
  | some r =>
    obtain ⟨Ps, _⟩ := r
    simp only [hP] at h ⊢
    simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
    refine ⟨fun x hx => storedLetDom_sim hm (h.1 x hx), fun s hs => ?_⟩
    have h2 := h.2 s hs
    revert h2
    generalize (rd.slots[s]? : Option (ClassSlot md)) = o
    rcases o with _ | ⟨_ | ⟨_, C, ihs⟩⟩
    · exact id
    · exact id
    · exact storedLetMinor_sim hm

/-- The stored `let`s' check, at any lookup reading the wrapper definitions the same. -/
theorem checkStoredLets_sim (hm : WrapSim f f') {p : BlockShape md} {rd : ClassRead md}
    {ctors : List (ConstantVal md × Nat)} {ty : Expr md} {rhss : List (Expr md)}
    (h : Ix.Kernel.checkStoredLets f p rd ctors ty rhss = true) :
    Ix.Kernel.checkStoredLets f' p rd ctors ty rhss = true := by
  unfold Ix.Kernel.checkStoredLets at h ⊢
  dsimp only at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun q hq => ?_⟩
  · revert h1
    split
    · intro h1
      simp only [Bool.and_eq_true] at h1 ⊢
      exact ⟨storedLetPrefix_sim hm h1.1, h1.2⟩
    · exact id
  · have h3 := h2 q hq
    revert h3
    obtain ⟨⟨cv, nF⟩, rhs⟩ := q
    dsimp only
    split
    · intro h3
      simp only [Bool.and_eq_true, List.all_eq_true] at h3 ⊢
      obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h3
      exact ⟨⟨⟨h4, storedLetPrefix_sim hm h5⟩, fun x hx => storedLetDom_sim hm (h6 x hx)⟩, h7⟩
    · exact id

theorem checkStoredRec_replay (hm : WrapSim f f') {p : BlockShape md} {rd : ClassRead md}
    {lets : Bool} {i : Nat} {stored : ConstantVal md × Nat × Nat × List (RecRule md)}
    {gen x : ConstantVal md × TargetMajor md × List (Expr md)}
    (hk : Ix.Kernel.kShapeOk f (p.rulePrefixAt i) gen.2.1 = true →
      Ix.Kernel.kShapeOk f' (p.rulePrefixAt i) gen.2.1 = true)
    (h : Ix.Kernel.checkStoredRec (m := CheckM md) f p rd lets i stored gen = .ok x) :
    Ix.Kernel.checkStoredRec (m := CheckM md) f' p rd lets i stored gen = .ok x := by
  obtain ⟨cvS, mI, rP, rulesS⟩ := stored
  obtain ⟨cvG, M, rhssG⟩ := gen
  unfold Ix.Kernel.checkStoredRec at h ⊢
  dsimp only at h ⊢
  by_cases hn : (cvS.name == cvG.name && cvS.levelParams == cvG.levelParams) = true
  case neg =>
    simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
    exact nomatch h
  simp only [hn, ↓reduceIte] at h ⊢
  by_cases hc : (rulesS.length == rhssG.length && rulesS.length == M.ctors.length &&
      (rulesS.zip M.ctors).all (fun (r, c) => r.ctor == c.1.name && r.nfields == c.2)) = true
  case neg =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact nomatch h
  simp only [hc, ↓reduceIte] at h ⊢
  by_cases hk0 : Ix.Kernel.kShapeOk f (p.rulePrefixAt i) M = true
  case neg =>
    simp only [hk0, Bool.false_eq_true, ↓reduceIte] at h
    exact nomatch h
  have hk1 : Ix.Kernel.kShapeOk f' (p.rulePrefixAt i) M = true := hk hk0
  simp only [hk0, hk1, ↓reduceIte] at h ⊢
  cases hsh : Ix.Kernel.storedRecShape p rd i M with
  | none => simp only [hsh] at h; exact nomatch h
  | some sh =>
    simp only [hsh] at h ⊢
    split at h
    · rename_i ty rhss heq
      rw [leanRecEq_sim hm heq]
      dsimp only at h ⊢
      split at h
      · rename_i ha
        rw [ite_eq_left ha]
        split at h
        · rename_i hb
          rw [ite_eq_left hb]
          split at h
          · rename_i hl
            rw [ite_eq_left hl]
            split at h
            · rename_i hc
              simp only [Bool.and_eq_true] at hc
              rw [ite_eq_left (by simp only [Bool.and_eq_true]; exact ⟨hc.1, checkStoredLets_sim hm hc.2⟩)]
              exact h
            · obtain ⟨_, h', -⟩ := exceptBind_ok h
              exact nomatch h'
          · rename_i hl
            rw [ite_eq_right hl]
            exact h
        · obtain ⟨_, h', -⟩ := exceptBind_ok h
          exact nomatch h'
      · rename_i ha
        rw [ite_eq_right ha]
        split at h
        · rename_i hl
          rw [ite_eq_left hl]
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true] at hc
            rw [ite_eq_left (by simp only [Bool.and_eq_true]; exact ⟨hc.1, checkStoredLets_sim hm hc.2⟩)]
            exact h
          · obtain ⟨_, h', -⟩ := exceptBind_ok h
            exact nomatch h'
        · rename_i hl
          rw [ite_eq_right hl]
          exact h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h

theorem checkStoredRecsFrom_replay (hm : WrapSim f f') {p : BlockShape md} {rd : ClassRead md}
    {lets : Bool} :
    ∀ {i : Nat} {rs : List (ConstantVal md × Nat × Nat × List (RecRule md))}
      {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))},
      (∀ t ∈ out, ∀ r, Ix.Kernel.kShapeOk f r t.2.1 = true → Ix.Kernel.kShapeOk f' r t.2.1 = true) →
      Ix.Kernel.checkStoredRecsFrom (m := CheckM md) f p rd lets i rs out = .ok out' →
      Ix.Kernel.checkStoredRecsFrom (m := CheckM md) f' p rd lets i rs out = .ok out'
  | _, [], [], _, _, h => h
  | i, s :: ss, g :: gs, out', hk, h => by
    unfold Ix.Kernel.checkStoredRecsFrom at h ⊢
    obtain ⟨x, hx, h⟩ := exceptBind_ok h
    refine bind_ok_intro (checkStoredRec_replay hm (hk g List.mem_cons_self _) hx) ?_
    obtain ⟨xs, hxs, h⟩ := exceptBind_ok h
    exact bind_ok_intro
      (checkStoredRecsFrom_replay hm (fun t ht => hk t (List.mem_cons_of_mem _ ht)) hxs) h
  | _, [], _ :: _, _, _, h | _, _ :: _, [], _, _, h => nomatch h

/-- **The stored recursors' comparison, replayed**: the lookup is read only for the wrapper
definitions the comparison consumes and for the K shape (`kShapeOk`), so any lookup reading
those the same accepts with the same family. -/
theorem checkStoredRecs_replay (hm : WrapSim f f') {p : BlockShape md} {rd : ClassRead md}
    {block : List (ConstantInfo md)}
    {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (hk : ∀ t ∈ out, ∀ r, Ix.Kernel.kShapeOk f r t.2.1 = true →
      Ix.Kernel.kShapeOk f' r t.2.1 = true)
    (h : Ix.Kernel.checkStoredRecs (m := CheckM md) f p rd block out = .ok out') :
    Ix.Kernel.checkStoredRecs (m := CheckM md) f' p rd block out = .ok out' := by
  unfold Ix.Kernel.checkStoredRecs at h ⊢
  split at h
  · exact checkStoredRecsFrom_replay hm hk h
  · exact nomatch h

/-- `checkStoredRecs_replay` along a lookup simulation. -/
theorem checkStoredRecs_replay_sim (hF : FindSim f f') {p : BlockShape md} {rd : ClassRead md}
    {block : List (ConstantInfo md)}
    {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (hk : ∀ t ∈ out, ∀ r, Ix.Kernel.kShapeOk f r t.2.1 = true →
      Ix.Kernel.kShapeOk f' r t.2.1 = true)
    (h : Ix.Kernel.checkStoredRecs (m := CheckM md) f p rd block out = .ok out') :
    Ix.Kernel.checkStoredRecs (m := CheckM md) f' p rd block out = .ok out' :=
  checkStoredRecs_replay hF.wrapSim hk h

/-- `StoredRecAccepted` replayed along a wrapper simulation. -/
theorem storedRecAccepted_replay (hm : WrapSim f f') {p : BlockShape md} {rd : ClassRead md}
    {i : Nat} {stored : ConstantVal md × Nat × Nat × List (RecRule md)}
    {gen x : ConstantVal md × TargetMajor md × List (Expr md)}
    (h : Ix.Kernel.StoredRecAccepted f p rd i stored gen x) :
    Ix.Kernel.StoredRecAccepted f' p rd i stored gen x := by
  obtain ⟨h1, h2, h3, sh, l, hsh, hx, hle, haux⟩ := h
  exact ⟨h1, h2, h3, sh, l, hsh, hx, leanRecEq_sim hm hle, haux⟩

/-- `StoredRecsRun` replayed along a lookup simulation. -/
theorem storedRecsRun_replay_sim (hF : FindSim f f') {p : BlockShape md} {rd : ClassRead md}
    {block : List (ConstantInfo md)}
    {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (hk : ∀ t ∈ out, ∀ r, Ix.Kernel.kShapeOk f r t.2.1 = true →
      Ix.Kernel.kShapeOk f' r t.2.1 = true)
    (h : Ix.Kernel.StoredRecsRun f p rd block out out') :
    Ix.Kernel.StoredRecsRun f' p rd block out out' := by
  obtain ⟨cvTs, cs, rs, hsp, hl1, hl2, hall⟩ := h
  refine ⟨cvTs, cs, rs, hsp, hl1, hl2, fun i s g x hs hg hx => ?_⟩
  obtain ⟨hacc, hk0⟩ := hall i s g x hs hg hx
  exact ⟨storedRecAccepted_replay hF.wrapSim hacc, hk g (List.mem_of_getElem? hg) _ hk0⟩

end Lean

/-! ## The stored rules -/

/-- **A rule constructor read the same at any simulating lookup**: `c` is stored at `f`, and
if it is stored as a constructor, the family its type ends in is stored too. -/
def CtorStoredAt (f : Key md → Option (ConstantInfo md)) (c : Key md) : Prop :=
  (f c).isSome = true ∧ ∀ cvj nP nF, f c = some (.ctorInfo cvj nP nF) →
    ∀ T us, cvj.type.piResult.getAppFn = .const T us → (f T).isSome = true

/-- A stored constructor whose type resolves is read the same. -/
theorem ctorStoredAt_of_resolve {E : Env md} {c : Key md} (hs : (E.find? c).isSome = true)
    (hres : ∀ cvj nP nF, E.find? c = some (.ctorInfo cvj nP nF) → cvj.type.constsResolve E = true) :
    CtorStoredAt E.find? c := by
  refine ⟨hs, fun cvj nP nF hc T us hd => ?_⟩
  have hfn := constsResolve_getAppFn (constsResolve_piResult (hres cvj nP nF hc))
  rw [hd] at hfn
  simpa only [Ix.Kernel.Expr.constsResolve] using hfn

section Rules

variable {f f' : Key md → Option (ConstantInfo md)}

theorem recRuleKOf_sim (hF : FindSim f f') {c : Key md} (hc : CtorStoredAt f c) :
    Ix.Kernel.recRuleKOf f' c = Ix.Kernel.recRuleKOf f c := by
  obtain ⟨hs, hT⟩ := hc
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hs
  unfold Ix.Kernel.recRuleKOf
  cases hp : ci.presenceOnly
  · rw [hci, hF.exact hci hp]
    cases ci with
    | ctorInfo cvj nP nF =>
      dsimp only
      cases hd : cvj.type.piResult.getAppFn with
      | const T us =>
        dsimp only
        obtain ⟨cT, hcT⟩ := Option.isSome_iff_exists.mp (hT cvj nP nF hci T us hd)
        cases hpT : cT.presenceOnly
        · rw [hcT, hF.exact hcT hpT]
        · obtain ⟨cT', h', hp'⟩ := hF.presence hcT hpT
          rw [hcT, h']
          cases cT <;> simp [ConstantInfo.presenceOnly] at hpT <;>
            cases cT' <;> simp [ConstantInfo.presenceOnly] at hp' <;> rfl
      | _ => rfl
    | _ => rfl
  · obtain ⟨ci', h', hp'⟩ := hF.presence hci hp
    rw [hci, h']
    cases ci <;> simp [ConstantInfo.presenceOnly] at hp <;>
      cases ci' <;> simp [ConstantInfo.presenceOnly] at hp' <;> rfl

/-- The K shape read the same at any simulating lookup, when every constructor of the major is
read the same. -/
theorem kShapeOk_sim (hF : FindSim f f') {M : TargetMajor md}
    (hc : ∀ c ∈ M.ctors, CtorStoredAt f c.1.name) (rP : Nat) :
    Ix.Kernel.kShapeOk f' rP M = Ix.Kernel.kShapeOk f rP M := by
  unfold Ix.Kernel.kShapeOk
  suffices h : ∀ cs : List (ConstantVal md × Nat), (∀ c ∈ cs, CtorStoredAt f c.1.name) →
      (cs.all fun c => !Ix.Kernel.recRuleKOf f' c.1.name || rP == M.nPc + 2) =
        (cs.all fun c => !Ix.Kernel.recRuleKOf f c.1.name || rP == M.nPc + 2) by
    rw [h M.ctors hc]
  intro cs hcs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons]
    rw [recRuleKOf_sim hF (hcs c List.mem_cons_self),
      ih (fun c' h' => hcs c' (List.mem_cons_of_mem _ h'))]

theorem recRuleEtaOf_sim (hF : FindSim f f') {recName c : Key md} (hc : CtorStoredAt f c) :
    Ix.Kernel.recRuleEtaOf f' recName c = Ix.Kernel.recRuleEtaOf f recName c := by
  obtain ⟨hs, hT⟩ := hc
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hs
  unfold Ix.Kernel.recRuleEtaOf
  cases hp : ci.presenceOnly
  · rw [hci, hF.exact hci hp]
    cases ci with
    | ctorInfo cvj nP nF =>
      dsimp only
      cases hd : cvj.type.piResult.getAppFn with
      | const T us =>
        dsimp only
        obtain ⟨cT, hcT⟩ := Option.isSome_iff_exists.mp (hT cvj nP nF hci T us hd)
        cases hpT : cT.presenceOnly
        · rw [hcT, hF.exact hcT hpT]
        · obtain ⟨cT', h', hp'⟩ := hF.presence hcT hpT
          rw [hcT, h']
          cases cT <;> simp [ConstantInfo.presenceOnly] at hpT <;>
            cases cT' <;> simp [ConstantInfo.presenceOnly] at hp' <;> rfl
      | _ => rfl
    | _ => rfl
  · obtain ⟨ci', h', hp'⟩ := hF.presence hci hp
    rw [hci, h']
    cases ci <;> simp [ConstantInfo.presenceOnly] at hp <;>
      cases ci' <;> simp [ConstantInfo.presenceOnly] at hp' <;> rfl

theorem sumRules_sim (hF : FindSim f f') {recName : Key md} {nP mI rP : Nat} {recTy : Expr md} :
    ∀ {cs : List (ConstantVal md × Nat)} {rhss : List (Expr md)},
      (∀ c ∈ cs, CtorStoredAt f c.1.name) →
      Ix.Kernel.sumRules f' recName nP mI rP recTy cs rhss
        = Ix.Kernel.sumRules f recName nP mI rP recTy cs rhss
  | [], _, _ => by simp only [Ix.Kernel.sumRules]
  | _ :: _, [], _ => by simp only [Ix.Kernel.sumRules]
  | c :: cs, rhs :: rhss, hc => by
    simp only [Ix.Kernel.sumRules, Ix.Kernel.recRuleBits,
      recRuleKOf_sim hF (hc c List.mem_cons_self), recRuleEtaOf_sim hF (hc c List.mem_cons_self),
      sumRules_sim hF (fun x hx => hc x (List.mem_cons_of_mem _ hx))]

end Rules

/-- The syntactic reading of a nested rule tests resolution only positively. -/
theorem nestedRuleSyn_mono {res res' : Expr md → Bool} (hres : ∀ e, res e = true → res' e = true)
    {lps : List LevelParam} {tyA : Expr md} {mI rP cnP : Nat}
    {r : List Level × List (Expr md)}
    (h : Ix.Kernel.Expr.nestedRuleSyn res lps tyA mI rP cnP = some r) :
    Ix.Kernel.Expr.nestedRuleSyn res' lps tyA mI rP cnP = some r := by
  unfold Ix.Kernel.Expr.nestedRuleSyn at h ⊢
  split at h
  · rename_i hle
    rw [ite_eq_left hle]
    split at h
    · rename_i pre dom body bm hs
      split at h
      · rename_i D lvls hfn
        dsimp only at h ⊢
        split at h
        · rename_i hcond
          rw [ite_eq_left]
          · exact h
          · refine ⟨hcond.1, hcond.2.1, hcond.2.2.1, ?_, hcond.2.2.2.2⟩
            have h4 := hcond.2.2.2.1
            rw [List.all_eq_true] at h4 ⊢
            intro q hq
            have := h4 q hq
            simp only [Bool.and_eq_true] at this ⊢
            exact ⟨⟨this.1.1, hres _ this.1.2⟩, this.2⟩
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-- **One recursor's stored rules, at a simulating lookup and a weaker resolution test**: the
same rules, when every rule constructor is read the same and every rule fires. -/
theorem tgtStoredRules_sim {f f' : Key md → Option (ConstantInfo md)} {res res' : Expr md → Bool}
    (hF : FindSim f f') (hres : ∀ e, res e = true → res' e = true) {cv : ConstantVal md}
    {mI rP : Nat} {M : TargetMajor md} {rhss : List (Expr md)}
    (hc : ∀ c ∈ M.ctors, CtorStoredAt f c.1.name)
    (hfire : ∀ rl ∈ Ix.Kernel.tgtStoredRules f res cv mI rP M rhss, rl.fire ≠ .inert) :
    Ix.Kernel.tgtStoredRules f' res' cv mI rP M rhss
      = Ix.Kernel.tgtStoredRules f res cv mI rP M rhss := by
  unfold Ix.Kernel.tgtStoredRules at hfire ⊢
  rw [sumRules_sim hF hc]
  cases hM : M.member with
  | some _ => rfl
  | none =>
    rw [hM] at hfire
    dsimp only at hfire ⊢
    cases hrs : Ix.Kernel.sumRules f cv.name M.nPc mI rP cv.type M.ctors rhss with
    | nil => rfl
    | cons rl rest =>
      rw [hrs] at hfire
      have hf := hfire _ List.mem_cons_self
      dsimp only at hf
      have hA : Ix.Kernel.auxRuleFireR res' cv mI rP M.nPc
          = Ix.Kernel.auxRuleFireR res cv mI rP M.nPc := by
        unfold Ix.Kernel.auxRuleFireR at hf ⊢
        split at hf
        · rename_i lvls pins hsyn
          rw [nestedRuleSyn_mono hres hsyn]
        · exact absurd rfl hf
      rw [hA]

/-- The firing condition and the stored rules of every recursor of a family, at a simulating
lookup and a weaker resolution test. -/
theorem tgtStoredRules_family_sim {f f' : Key md → Option (ConstantInfo md)}
    {res res' : Expr md → Bool} (hF : FindSim f f') (hres : ∀ e, res e = true → res' e = true)
    {p : BlockShape md} {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (hc : ∀ t ∈ out, ∀ c ∈ t.2.1.ctors, CtorStoredAt f c.1.name)
    (hfire : ∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)), out[j]? = some t →
      ∀ rl ∈ Ix.Kernel.tgtStoredRules f res t.1 (p.majorIdxAt j) (p.rulePrefixAt j) t.2.1 t.2.2,
        rl.fire ≠ .inert) :
    ∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)), out[j]? = some t →
      Ix.Kernel.tgtStoredRules f' res' t.1 (p.majorIdxAt j) (p.rulePrefixAt j) t.2.1 t.2.2
        = Ix.Kernel.tgtStoredRules f res t.1 (p.majorIdxAt j) (p.rulePrefixAt j) t.2.1 t.2.2 :=
  fun j t ht => tgtStoredRules_sim hF hres (hc t (List.mem_of_getElem? ht)) (hfire j t ht)

/-- **The firing condition (conjunct 9), replayed.** -/
theorem tgtStoredRules_fire_sim {f f' : Key md → Option (ConstantInfo md)}
    {res res' : Expr md → Bool} (hF : FindSim f f') (hres : ∀ e, res e = true → res' e = true)
    {p : BlockShape md} {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (hc : ∀ t ∈ out, ∀ c ∈ t.2.1.ctors, CtorStoredAt f c.1.name)
    (hfire : ∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)), out[j]? = some t →
      ∀ rl ∈ Ix.Kernel.tgtStoredRules f res t.1 (p.majorIdxAt j) (p.rulePrefixAt j) t.2.1 t.2.2,
        rl.fire ≠ .inert) :
    ∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)), out[j]? = some t →
      ∀ rl ∈ Ix.Kernel.tgtStoredRules f' res' t.1 (p.majorIdxAt j) (p.rulePrefixAt j) t.2.1 t.2.2,
        rl.fire ≠ .inert := by
  intro j t ht
  rw [tgtStoredRules_family_sim hF hres hc hfire j t ht]
  exact hfire j t ht

theorem consBlockRecsT_congr {f f' : Key md → Option (ConstantInfo md)}
    {res res' : Expr md → Bool} {p : BlockShape md} :
    ∀ {m : Nat} {out : List (ConstantVal md × TargetMajor md × List (Expr md))} {Y : Env md},
      (∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)), out[j]? = some t →
        Ix.Kernel.tgtStoredRules f' res' t.1 (p.majorIdxAt (m + j)) (p.rulePrefixAt (m + j))
            t.2.1 t.2.2
          = Ix.Kernel.tgtStoredRules f res t.1 (p.majorIdxAt (m + j)) (p.rulePrefixAt (m + j))
            t.2.1 t.2.2) →
      Ix.Kernel.consBlockRecsT f' res' p m out Y = Ix.Kernel.consBlockRecsT f res p m out Y
  | _, [], _, _ => rfl
  | m, (cv, M, rhss) :: rest, Y, h => by
    simp only [Ix.Kernel.consBlockRecsT]
    have h0 := h 0 (cv, M, rhss) rfl
    simp only [Nat.add_zero] at h0
    rw [h0]
    refine consBlockRecsT_congr (fun j t ht => ?_)
    have := h (j + 1) t (by simpa using ht)
    rwa [show m + (j + 1) = m + 1 + j by omega] at this

/-- **The installed family (conjunct 10's environment), replayed**: the family consed at
`E'`'s lookup and resolution is the one consed at `E`'s. -/
theorem consBlockRecsT_sim {E E' : Env md} (hF : FindSim E.find? E'.find?) {p : BlockShape md}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (hc : ∀ t ∈ out, ∀ c ∈ t.2.1.ctors, CtorStoredAt E.find? c.1.name)
    (hfire : ∀ (j : Nat) (t : ConstantVal md × TargetMajor md × List (Expr md)), out[j]? = some t →
      ∀ rl ∈ Ix.Kernel.tgtStoredRules E.find? (·.constsResolve E) t.1 (p.majorIdxAt j)
          (p.rulePrefixAt j) t.2.1 t.2.2,
        rl.fire ≠ .inert) (Y : Env md) :
    Ix.Kernel.consBlockRecsT E'.find? (·.constsResolve E') p 0 out Y
      = Ix.Kernel.consBlockRecsT E.find? (·.constsResolve E) p 0 out Y :=
  consBlockRecsT_congr (fun j t ht => by
    simp only [Nat.zero_add]
    exact tgtStoredRules_family_sim hF (fun _ he => constsResolve_sim hF he) hc hfire j t ht)

/-! ## The conses prepend base-independent entries -/

theorem consBlockInds_append (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat), ∃ added : List (ConstantInfo md),
      ∀ E : Env md, Ix.Kernel.consBlockInds p₁ isRec cvTas i E = ⟨added ++ E.consts⟩
  | [], _ => ⟨[], fun _ => rfl⟩
  | cv :: rest, i => by
    obtain ⟨added, h⟩ := consBlockInds_append p₁ isRec rest (i + 1)
    refine ⟨added ++ [.indInfo cv (Ix.Kernel.blockCapsAt p₁ i isRec)], fun E => ?_⟩
    simp only [Ix.Kernel.consBlockInds, h, List.append_assoc, List.singleton_append]

theorem consBlockCtors_append (nP : Nat) :
    ∀ css : List (List (ConstantVal md × Nat)), ∃ added : List (ConstantInfo md),
      ∀ E : Env md, Ix.Kernel.consBlockCtors nP css E = ⟨added ++ E.consts⟩
  | [] => ⟨[], fun _ => rfl⟩
  | cs :: rest => by
    obtain ⟨added, h⟩ := consBlockCtors_append nP rest
    refine ⟨added ++ sumCtorInfos nP cs, fun E => ?_⟩
    simp only [Ix.Kernel.consBlockCtors, h, consSumCtors_eq_append, List.append_assoc]

theorem consBlockRecsT_append (f : Key md → Option (ConstantInfo md)) (res : Expr md → Bool)
    (p : BlockShape md) :
    ∀ (m : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md))),
      ∃ added : List (ConstantInfo md),
        ∀ E : Env md, Ix.Kernel.consBlockRecsT f res p m out E = ⟨added ++ E.consts⟩
  | _, [] => ⟨[], fun _ => rfl⟩
  | m, (cv, M, rhss) :: rest => by
    obtain ⟨added, h⟩ := consBlockRecsT_append f res p (m + 1) rest
    refine ⟨added ++ [.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
      (Ix.Kernel.tgtStoredRules f res cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss)],
      fun E => ?_⟩
    simp only [Ix.Kernel.consBlockRecsT, h, List.append_assoc, List.singleton_append]

theorem FindSim.consBlockInds {E E' : Env md} (hF : FindSim E.find? E'.find?)
    (p₁ : BlockShape md) (isRec : Bool) (cvTas : List (ConstantVal md)) (i : Nat) :
    FindSim (Ix.Kernel.consBlockInds p₁ isRec cvTas i E).find?
      (Ix.Kernel.consBlockInds p₁ isRec cvTas i E').find? := by
  obtain ⟨added, h⟩ := consBlockInds_append p₁ isRec cvTas i
  rw [h E, h E']
  exact hF.append added

theorem FindSim.consBlockCtors {E E' : Env md} (hF : FindSim E.find? E'.find?) (nP : Nat)
    (css : List (List (ConstantVal md × Nat))) :
    FindSim (Ix.Kernel.consBlockCtors nP css E).find?
      (Ix.Kernel.consBlockCtors nP css E').find? := by
  obtain ⟨added, h⟩ := consBlockCtors_append nP css
  rw [h E, h E']
  exact hF.append added

theorem FindSim.consBlockRecsT {E E' : Env md} (hF : FindSim E.find? E'.find?)
    (f : Key md → Option (ConstantInfo md)) (res : Expr md → Bool) (p : BlockShape md) (m : Nat)
    (out : List (ConstantVal md × TargetMajor md × List (Expr md))) :
    FindSim (Ix.Kernel.consBlockRecsT f res p m out E).find?
      (Ix.Kernel.consBlockRecsT f res p m out E').find? := by
  obtain ⟨added, h⟩ := consBlockRecsT_append f res p m out
  rw [h E, h E']
  exact hF.append added

/-! ## The projection tables -/

/-- **One projection table, replayed**: the same table, consed over `Y'`. -/
theorem checkStructProjTable_replay {Y Y' Z : Env md} (hF : FindSim Y.find? Y'.find?)
    {T C : Key md} {lps : List LevelParam} {nP nF : Nat} {rs : Level} {guards : List Level}
    {off : Nat} {cvCa : ConstantVal md}
    (hfrT : Y.find? (Ix.Kernel.projTableName T) = none →
      Y'.find? (Ix.Kernel.projTableName T) = none)
    (hfrF : ∀ j < nF, Y.find? (Ix.Kernel.projFnName T j) = none →
      Y'.find? (Ix.Kernel.projFnName T j) = none)
    (h : Ix.Kernel.checkStructProjTable (m := CheckM md) T C lps nP nF rs guards off cvCa Y
      = .ok Z) :
    ∃ c : ConstantInfo md, Z = ⟨c :: Y.consts⟩ ∧
      Ix.Kernel.checkStructProjTable (m := CheckM md) T C lps nP nF rs guards off cvCa Y'
        = .ok ⟨c :: Y'.consts⟩ := by
  obtain ⟨bodies, hb, ⟨hsz, hall⟩, hfn, htab, rfl⟩ := Ix.Kernel.checkStructProjTable_inv h
  refine ⟨_, rfl, ?_⟩
  unfold Ix.Kernel.checkStructProjTable
  refine bind_ok_intro (show Ix.Kernel.unwrapOr (m := CheckM md) _ _ = .ok bodies by
    rw [hb]; rfl) ?_
  have hall' : bodies.all (fun b => !b.hasFvar && b.allLevelParamsDefined lps &&
      b.constsResolve Y' && b.looseBVarsBounded (nP + 1)) = true := by
    rw [Array.all_eq_true_iff_forall_mem] at hall ⊢
    intro b hb'
    have := hall b hb'
    simp only [Bool.and_eq_true] at this ⊢
    exact ⟨⟨⟨this.1.1.1, this.1.1.2⟩, constsResolve_sim hF this.1.2⟩, this.2⟩
  have hfn' : (List.range nF).all (fun j => (Y'.find? (Ix.Kernel.projFnName T j)).isNone)
      = true := by
    rw [List.all_eq_true] at hfn ⊢
    intro j hj
    have := hfn j hj
    rw [Option.isNone_iff_eq_none] at this ⊢
    exact hfrF j (List.mem_range.mp hj) this
  have htab' : (Y'.find? (Ix.Kernel.projTableName T)).isNone = true := by
    rw [hfrT htab]; rfl
  rw [ite_eq_left (⟨hsz, hall'⟩ : bodies.size = nF ∧ _)]
  simp only [pure_bind]
  rw [ite_eq_left hfn']
  try simp only [pure_bind]
  rw [ite_eq_left htab']
  rfl

/-- The names `checkBlockTables` tests for absence, at each structure-like member: its
projection table and its projection functions, moved from `Y` to `Y'`. -/
def TablesFresh (Y Y' : Env md)
    (l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level)) :
    Prop :=
  ∀ e ∈ l, ∀ cA : ConstantVal md × Nat, e.2.1 = [cA] → e.1.nIdx = 0 →
    (Y.find? (Ix.Kernel.projTableName e.1.cvT.name) = none →
      Y'.find? (Ix.Kernel.projTableName e.1.cvT.name) = none) ∧
    ∀ j < cA.2, Y.find? (Ix.Kernel.projFnName e.1.cvT.name j) = none →
      Y'.find? (Ix.Kernel.projFnName e.1.cvT.name j) = none

theorem checkBlockTables_replay_append {Y Y' : Env md} (hF : FindSim Y.find? Y'.find?)
    {p : BlockShape md} :
    ∀ {l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level)}
      {added : List (ConstantInfo md)} {Z : Env md},
      TablesFresh Y Y' l →
      Ix.Kernel.checkBlockTables (m := CheckM md) p l ⟨added ++ Y.consts⟩ = .ok Z →
      ∃ added' : List (ConstantInfo md), Z = ⟨added' ++ Y.consts⟩ ∧
        Ix.Kernel.checkBlockTables (m := CheckM md) p l ⟨added ++ Y'.consts⟩
          = .ok ⟨added' ++ Y'.consts⟩
  | [], added, Z, _, h => by
    simp only [Ix.Kernel.checkBlockTables, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨added, h.symm, rfl⟩
  | (ms, ctorsA, sortss, s) :: rest, added, Z, hfr, h => by
    unfold Ix.Kernel.checkBlockTables at h ⊢
    obtain ⟨W, hW, h⟩ := exceptBind_ok h
    have hstep : ∃ added₁ : List (ConstantInfo md), W = ⟨added₁ ++ Y.consts⟩ ∧
        (match ctorsA, sortss with
         | [cA], [sorts] =>
           if ms.nIdx == 0 then
             Ix.Kernel.checkStructProjTable (m := CheckM md) ms.cvT.name cA.1.name p.lps p.nP
               cA.2 s (Ix.Kernel.structProjGuards cA.1.type p.nP cA.2 sorts) 1 cA.1
               (⟨added ++ Y'.consts⟩ : Env md)
           else pure ⟨added ++ Y'.consts⟩
         | _, _ => pure ⟨added ++ Y'.consts⟩) = .ok ⟨added₁ ++ Y'.consts⟩ := by
      split at hW
      · rename_i cA sorts
        dsimp only
        by_cases hn : (ms.nIdx == 0) = true
        · rw [ite_eq_left hn] at hW ⊢
          obtain ⟨hT, hFn⟩ := hfr _ List.mem_cons_self cA rfl (beq_iff_eq.mp hn)
          obtain ⟨c, rfl, h'⟩ := checkStructProjTable_replay (FindSim.append hF added)
            (fresh_append hT added) (fun j hj => fresh_append (hFn j hj) added) hW
          exact ⟨c :: added, rfl, h'⟩
        · rw [ite_eq_right hn] at hW ⊢
          exact ⟨added, (Except.ok.inj hW).symm, rfl⟩
      · rename_i hne
        split
        · exact (hne _ _ rfl rfl).elim
        · exact ⟨added, (Except.ok.inj hW).symm, rfl⟩
    obtain ⟨added₁, rfl, hW'⟩ := hstep
    obtain ⟨added', hZ, h'⟩ := checkBlockTables_replay_append hF
      (fun e he => hfr e (List.mem_cons_of_mem _ he)) h
    exact ⟨added', hZ, bind_ok_intro hW' h'⟩

/-- **The projection tables, replayed**: whatever the stage prepends to `Y` it prepends to
`Y'`. -/
theorem checkBlockTables_replay {Y Y' Z : Env md} (hF : FindSim Y.find? Y'.find?)
    {p : BlockShape md}
    {l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level)}
    (hfr : TablesFresh Y Y' l) (h : Ix.Kernel.checkBlockTables (m := CheckM md) p l Y = .ok Z) :
    ∃ added : List (ConstantInfo md), Z = ⟨added ++ Y.consts⟩ ∧
      Ix.Kernel.checkBlockTables (m := CheckM md) p l Y' = .ok ⟨added ++ Y'.consts⟩ :=
  checkBlockTables_replay_append (added := []) hF hfr h

end Ix.Kernel.Semantics

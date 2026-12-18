module

public import IxCK.Kernel.Semantics.Inductives.DeclBlockJReplay
public import IxCK.Kernel.Verify.Inductives.GenRecRun
public import IxCK.Kernel.Verify.Inductives.RecStage
public import IxCK.Kernel.Verify.Inductives.BlockFastRulesJRun
public import IxCK.Kernel.Verify.CheckerF
public import IxCK.Kernel.Verify.InferLemmas
public import IxCK.Kernel.Verify.ExceptBind

set_option linter.unusedSimpArgs false

@[expose] public section

/-!
# Replaying the classes and the generated recursor stage

The classes (`checkBlockClasses`, conjunct 3 of `DeclBlockRunJ`) and the generated recursor
stage (`checkBlockRec`, conjunct 7) moved from one environment to another with the same
outputs (`checkBlockClasses_replay`, `checkBlockRec_replay`).

Both stages run over indices built by `mkFEnv`; the index facts they need (lookups through
the index, resolution through it, the rule-less recursors' index `classFeR` and its
environment) are derived here from the lookup simulation and the operations' agreement on
the underlying environments.

* The pre-pass reads an inductive's parameter count (`classNPcOf`) with a default when the
  lookup fails; it reads it only at the classes' heads, and every class whose head is no
  member is checked as a stored inductive (`targetMajorOf`), so the two readings agree
  (`classRead_congr`).
* An outside class's container is read by `targetCtorsOf`, whose constructor lookups may
  fail; the guard `nestCtorsResolved` makes every listed constructor a stored constructor,
  which the simulation keeps exactly (`targetCtorsOf_sim`).
* The generated stage tests the stream's recursor names for absence (`checkConstantValF` on
  the stream's types, `classConstOk` on the generated ones, both under `rc.cvR.name`): their
  absence is a hypothesis.
* The firing guard reads no lookup in a rule's firing mode, and the resolution test only
  positively (`tgtStoredRules_fire_replay`).
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel

variable {md : Mode}

/-! ## Binds -/

private theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

/-! ## Lookups through an index -/

/-- Resolution through an index is monotone along a lookup simulation. -/
theorem constsResolveF_sim {fe fe' : FEnv md} (hF : FindSim fe.find? fe'.find?) :
    ∀ {e : Expr md}, e.constsResolveF fe = true → e.constsResolveF fe' = true := by
  have hf : ∀ n, (fe.find? n).isSome = true → (fe'.find? n).isSome = true :=
    fun _ hn => hF.isSome hn
  intro e
  induction e with
  | bvar i => intro h; simp [Expr.constsResolveF]
  | sort u => intro h; simp [Expr.constsResolveF]
  | const n us =>
    intro h
    simp only [Expr.constsResolveF] at h ⊢
    exact hf _ h
  | lit l =>
    cases l with
    | natVal n =>
      intro h
      simp only [Expr.constsResolveF, Bool.and_eq_true] at h ⊢
      exact ⟨⟨hf _ h.1.1, hf _ h.1.2⟩, hf _ h.2⟩
    | strVal s =>
      intro h
      simp only [Expr.constsResolveF, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hf _ h.1.1.1.1.1.1.1.1.1, hf _ h.1.1.1.1.1.1.1.1.2⟩,
        hf _ h.1.1.1.1.1.1.1.2⟩, hf _ h.1.1.1.1.1.1.2⟩,
        hf _ h.1.1.1.1.1.2⟩, hf _ h.1.1.1.1.2⟩, hf _ h.1.1.1.2⟩,
        hf _ h.1.1.2⟩, hf _ h.1.2⟩, hf _ h.2⟩
  | fvar idx ty ih =>
    intro h
    simp only [Expr.constsResolveF] at h ⊢
    exact ih h
  | app f a ihf iha =>
    intro h
    simp only [Expr.constsResolveF, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, iha h.2⟩
  | lam ty body mb ihty ihbody =>
    intro h
    simp only [Expr.constsResolveF, Bool.and_eq_true] at h ⊢
    exact ⟨ihty h.1, ihbody h.2⟩
  | forallE ty body mb ihty ihbody =>
    intro h
    simp only [Expr.constsResolveF, Bool.and_eq_true] at h ⊢
    exact ⟨ihty h.1, ihbody h.2⟩
  | letE ty val body lm ihty ihval ihbody =>
    intro h
    simp only [Expr.constsResolveF, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ihty h.1.1, ihval h.1.2⟩, ihbody h.2⟩
  | proj s i e ih =>
    intro h
    simp only [Expr.constsResolveF, Bool.and_eq_true] at h ⊢
    exact ⟨hf _ h.1, ih h.2⟩

private theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congr_mem (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- A container whose every listed constructor is stored as one is read alike along a
lookup simulation: the listed constructors' entries are constructors, which the simulation
keeps exactly. -/
theorem targetCtorsOf_sim {fe fe' : FEnv md} (hF : FindSim fe.find? fe'.find?) {I : Key md}
    {q : Nat × List (ConstantVal md × Nat)} (hres : nestCtorsResolved fe.find? I = true)
    (hct : targetCtorsOf fe I = some q) : targetCtorsOf fe' I = some q := by
  obtain ⟨cv, caps, hf⟩ := targetCtorsOf_indInfo hct
  have hf' := hF.indInfo hf
  unfold nestCtorsResolved at hres
  rw [hf, List.all_eq_true] at hres
  unfold targetCtorsOf nestContainer at hct ⊢
  dsimp only at hct ⊢
  rw [hf] at hct
  rw [hf']
  dsimp only at hct ⊢
  have hcs : (caps.ctors.filterMap fun n => (fe'.find? n).bind (nestCtorEntry I)) =
      caps.ctors.filterMap fun n => (fe.find? n).bind (nestCtorEntry I) := by
    refine filterMap_congr_mem (fun n hn => ?_)
    have hs := hres n hn
    cases hfn : fe.find? n with
    | none => rw [hfn] at hs; exact nomatch hs
    | some c =>
      cases c with
      | ctorInfo cvc nPc nF => rw [hF.ctorInfo hfn]
      | _ => rw [hfn] at hs; exact nomatch hs
  rw [hcs]
  exact hct

/-- **`targetMajorOf` replayed** along a lookup simulation: a member reads no lookup, and an
outside major's container is resolved (`nestCtorsResolved`), so its reading is the
simulating index's. -/
theorem targetMajorOf_replay {fe fe' : FEnv md} (hF : FindSim fe.find? fe'.find?)
    {p : BlockShape md} {ctorsAs : List (List (ConstantVal md × Nat))}
    {pfvs fvs : List (Expr md)} {mty : Expr md} {M : TargetMajor md}
    (h : targetMajorOf (m := CheckM md) fe p ctorsAs pfvs fvs mty = .ok M) :
    targetMajorOf (m := CheckM md) fe' p ctorsAs pfvs fvs mty = .ok M := by
  obtain ⟨⟨R⟩, -⟩ := targetMajorOf_run h
  cases R with
  | member I t ms ctorsA hfn ht hms hctors hpar nfs =>
    unfold targetMajorOf at h ⊢
    rw [hfn] at h ⊢
    simp only [ht] at h ⊢
    exact h
  | outside I us nPc nIdx ctors sI hfn ht hnq hct hdsLen hdsSc hment hinst hsort nfs =>
    obtain ⟨cv, caps, hf⟩ := targetCtorsOf_indInfo hct
    have hfind : fe'.find? I = fe.find? I := by rw [hF.indInfo hf, hf]
    unfold targetMajorOf at h ⊢
    rw [hfn] at h ⊢
    simp only [ht] at h ⊢
    have hq : (I == quotName) = false := by simpa using hnq
    simp only [hq, hct, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hres : nestCtorsResolved fe.find? I = true := by
      cases hc : nestCtorsResolved fe.find? I
      · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · rfl
    have hct' : targetCtorsOf fe' I = some (nPc, ctors) := targetCtorsOf_sim hF hres hct
    have hinst' := (targetOutsideInst_congr hfind us _).trans hinst
    have hres' : nestCtorsResolved fe'.find? I = true :=
      nestCtorsResolved_congr (ctx := ⟨[], [], 0, [], [], .zero, fe.find?⟩)
        (ctx' := ⟨[], [], 0, [], [], .zero, fe'.find?⟩) hfind.symm (hct.trans hct'.symm) hres
    simp only [hct', hres, hres', ↓reduceIte] at h ⊢
    rw [hinst] at h
    rw [hinst']
    exact h

/-! ## Stages that read the environment only through the operations -/

section OpsOnly

variable {ops ops' : CheckerOps md (CheckM md)} {E E' : Env md}

theorem targetParamsDefEq_replay (hA : OpsEq ops ops' E E') (d : Nat)
    (absM : Expr md → Expr md) (pfvs : List (Expr md)) :
    ∀ as bs : List (Expr md),
      targetParamsDefEq ops' E' d absM pfvs as bs = targetParamsDefEq ops E d absM pfvs as bs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    unfold targetParamsDefEq
    simp only [hA.inferType, hA.isDefEq, targetParamsDefEq_replay hA d absM pfvs as bs]

theorem targetClassMatch_replay (hA : OpsEq ops ops' E E') (p : BlockShape md)
    (formerTys pfvs : List (Expr md)) (us : List Level) (ds : List (Expr md))
    (lvls : List Level) (eds : List (Expr md)) :
    targetClassMatch ops' E' p formerTys pfvs us ds lvls eds =
      targetClassMatch ops E p formerTys pfvs us ds lvls eds := by
  unfold targetClassMatch
  simp only [targetParamsDefEq_replay hA]

theorem targetMajorNfs_replay (hA : OpsEq ops ops' E E') (p : BlockShape md)
    (formerTys pfvs : List (Expr md)) (us : List Level) (ds : List (Expr md))
    (ctors : List (ConstantVal md × Nat)) :
    ∀ l : List (NestCtorNf md),
      targetMajorNfs ops' E' p formerTys pfvs us ds ctors l =
        targetMajorNfs ops E p formerTys pfvs us ds ctors l
  | [] => rfl
  | e :: es => by
    unfold targetMajorNfs
    simp only [targetClassMatch_replay hA, targetMajorNfs_replay hA p formerTys pfvs us ds ctors es]

theorem targetK53_replay (hA : OpsEq ops ops' E E') (p : BlockShape md)
    (formerTys : List (Expr md)) (Mc : TargetMajor md) (tele : List (Expr md × BinderMeta))
    (majDom f : Expr md) :
    targetK53 ops' E' p formerTys Mc tele majDom f = targetK53 ops E p formerTys Mc tele majDom f := by
  unfold targetK53
  split
  · rfl
  · split
    · rfl
    · split
      · split
        · exact targetClassMatch_replay hA _ _ _ _ _ _ _
        · rfl
      · rfl

theorem classNodesAgree_replay (hA : OpsEq ops ops' E E') (p : BlockShape md)
    (formerTys : List (Expr md)) (Mc : TargetMajor md) (tele : List (Expr md × BinderMeta))
    (leaf : Expr md) (fvs : List (Expr md)) (i : Nat) (ctor : Key md) :
    ∀ l : List (NestCtorNf md),
      classNodesAgree ops' E' p formerTys Mc tele leaf fvs i ctor l =
        classNodesAgree ops E p formerTys Mc tele leaf fvs i ctor l
  | [] => rfl
  | e :: es => by
    unfold classNodesAgree
    split
    · simp only [targetK53_replay hA, classNodesAgree_replay hA p formerTys Mc tele leaf fvs i ctor es]
    · rfl

theorem classFieldsAgree_replay (hA : OpsEq ops ops' E E') (p : BlockShape md)
    (formerTys : List (Expr md)) (Ms : List (TargetMajor md)) (fvs : List (Expr md))
    (ctor : Key md) (Es : List (NestCtorNf md)) :
    ∀ (i : Nat) (ks : List ClassField),
      classFieldsAgree ops' E' p formerTys Ms fvs ctor Es i ks =
        classFieldsAgree ops E p formerTys Ms fvs ctor Es i ks
  | _, [] => rfl
  | i, .ordinary :: ks => by
    unfold classFieldsAgree
    exact classFieldsAgree_replay hA p formerTys Ms fvs ctor Es (i + 1) ks
  | i, .recursive t tele :: ks => by
    unfold classFieldsAgree
    simp only [classNodesAgree_replay hA,
      classFieldsAgree_replay hA p formerTys Ms fvs ctor Es (i + 1) ks]

theorem classCtorOf_replay (hA : OpsEq ops ops' E E') (p : BlockShape md)
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md)) (c : Nat)
    (cA : ConstantVal md × Nat) :
    classCtorOf ops' E' p formerTys rd Ms c cA = classCtorOf ops E p formerTys rd Ms c cA := by
  unfold classCtorOf
  simp only [classFieldsAgree_replay hA]

theorem classCtorsOf_replay (hA : OpsEq ops ops' E E') (p : BlockShape md)
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md)) (c : Nat) :
    ∀ cs : List (ConstantVal md × Nat),
      classCtorsOf ops' E' p formerTys rd Ms c cs = classCtorsOf ops E p formerTys rd Ms c cs
  | [] => rfl
  | cA :: cs => by
    unfold classCtorsOf
    simp only [classCtorOf_replay hA, classCtorsOf_replay hA p formerTys rd Ms c cs]

theorem classesCtors_replay (hA : OpsEq ops ops' E E') (p : BlockShape md)
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md)) :
    ∀ (c : Nat) (l : List (TargetMajor md)),
      classesCtors ops' E' p formerTys rd Ms c l = classesCtors ops E p formerTys rd Ms c l
  | _, [] => rfl
  | c, M :: rest => by
    unfold classesCtors
    simp only [classCtorsOf_replay hA, classesCtors_replay hA p formerTys rd Ms (c + 1) rest]

theorem classesNfs_replay (hA : OpsEq ops ops' E E') (p : BlockShape md)
    (formerTys : List (Expr md)) (tbl : List (NestCtorNf md)) :
    ∀ l : List (TargetMajor md),
      classesNfs ops' E' p formerTys tbl l = classesNfs ops E p formerTys tbl l
  | [] => rfl
  | M :: Ms => by
    unfold classesNfs
    simp only [targetMajorNfs_replay hA, classesNfs_replay hA p formerTys tbl Ms]

theorem targetPinTys_replay (hA : OpsEq ops ops' E E') (d : Nat) :
    ∀ l : List (Expr md), targetPinTys ops' E' d l = targetPinTys ops E d l
  | [] => rfl
  | x :: xs => by
    unfold targetPinTys
    simp only [hA.inferType, targetPinTys_replay hA d xs]

theorem targetMajorPins_replay (hA : OpsEq ops ops' E E') (rP : Nat) (M : TargetMajor md) :
    targetMajorPins ops' E' rP M = targetMajorPins ops E rP M := by
  unfold targetMajorPins
  split
  · simp only [hA.inferType, targetPinTys_replay hA]
  · rfl

theorem classKeyOf_replay (hA : OpsEq ops ops' E E') (nP : Nat) (params : List (Expr md))
    (k : ClassKey md) :
    classKeyOf ops' E' nP params k = classKeyOf ops E nP params k := by
  unfold classKeyOf
  rw [show ops'.annotate E' nP = ops.annotate E nP from funext (hA.annotate nP)]

end OpsOnly

/-! ## The generated recursor stage's pieces -/

private theorem mapM_replay {ε α β : Type} {f f' : α → Except ε β}
    (hf : ∀ a b, f a = .ok b → f' a = .ok b) :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → l.mapM f' = .ok l'
  | [], l', h => by
    rw [List.mapM_nil] at h ⊢; exact h
  | a :: l, l', h => by
    rw [List.mapM_cons] at h ⊢
    obtain ⟨b, hb, h⟩ := exceptBind_ok h
    obtain ⟨bs, hbs, h⟩ := exceptBind_ok h
    rw [hf a b hb, except_ok_bind, mapM_replay hf hbs, except_ok_bind]
    exact h

section Rec

variable {ops ops' : CheckerOps md (CheckM md)}

theorem checkConstantValF_replay {fe fe' : FEnv md} (hA : OpsEq ops ops' fe.env fe'.env)
    (hF : FindSim fe.find? fe'.find?) {cv r : ConstantVal md}
    (hfr : fe.find? cv.name = none → fe'.find? cv.name = none)
    (h : checkConstantValF ops fe cv = .ok r) : checkConstantValF ops' fe' cv = .ok r := by
  unfold checkConstantValF at h ⊢
  by_cases h1 : (fe.find? cv.name).isSome = true
  · rw [if_pos h1] at h; exact nomatch h
  have h1' : ¬ (fe'.find? cv.name).isSome = true := by
    rw [hfr (by simpa using h1)]; simp
  simp only [if_neg h1, if_neg h1', pure_bind] at h ⊢
  by_cases h2 : reservedBasisNames.contains cv.name = true
  · rw [if_pos h2] at h; exact nomatch h
  simp only [if_neg h2, pure_bind] at h ⊢
  by_cases h3 : cv.name.isProjFnShape = true
  · rw [if_pos h3] at h; exact nomatch h
  simp only [if_neg h3, pure_bind] at h ⊢
  by_cases h4 : LevelParam.nodup cv.levelParams = true
  case neg => rw [if_neg h4] at h; exact nomatch h
  simp only [if_pos h4, pure_bind] at h ⊢
  by_cases h5 : cv.type.looseBVarsBounded 0 = true
  case neg => rw [if_neg h5] at h; exact nomatch h
  simp only [if_pos h5, pure_bind] at h ⊢
  by_cases h6 : cv.type.hasFvar = true
  · rw [if_pos h6] at h; exact nomatch h
  simp only [if_neg h6, pure_bind] at h ⊢
  obtain ⟨type', hann, h⟩ := exceptBind_ok h
  rw [hA.annotate, hann, except_ok_bind]
  by_cases h7 : (cv.type.allLevelParamsDefined cv.levelParams &&
      type'.allLevelParamsDefined cv.levelParams) = true
  case neg => rw [if_neg h7] at h; exact nomatch h
  simp only [if_pos h7, pure_bind] at h ⊢
  by_cases h8 : type'.constsResolveF fe = true
  case neg => rw [if_neg h8] at h; exact nomatch h
  simp only [if_pos h8, if_pos (constsResolveF_sim hF h8), pure_bind] at h ⊢
  simp only [hA.inferType, hA.ensureSort]
  exact h

theorem classConstOk_replay {fe fe' : FEnv md} (hA : OpsEq ops ops' fe.env fe'.env)
    (hF : FindSim fe.find? fe'.find?) {cv r : ConstantVal md}
    (hfr : fe.find? cv.name = none → fe'.find? cv.name = none)
    (h : classConstOk ops fe cv = .ok r) : classConstOk ops' fe' cv = .ok r := by
  unfold classConstOk at h ⊢
  by_cases h1 : (fe.find? cv.name).isSome = true
  · rw [if_pos h1] at h; exact nomatch h
  have h1' : ¬ (fe'.find? cv.name).isSome = true := by
    rw [hfr (by simpa using h1)]; simp
  simp only [if_neg h1, if_neg h1', pure_bind] at h ⊢
  by_cases h2 : reservedBasisNames.contains cv.name = true
  · rw [if_pos h2] at h; exact nomatch h
  simp only [if_neg h2, pure_bind] at h ⊢
  by_cases h3 : cv.name.isProjFnShape = true
  · rw [if_pos h3] at h; exact nomatch h
  simp only [if_neg h3, pure_bind] at h ⊢
  by_cases h4 : LevelParam.nodup cv.levelParams = true
  case neg => rw [if_neg h4] at h; exact nomatch h
  simp only [if_pos h4, pure_bind] at h ⊢
  by_cases h5 : cv.type.looseBVarsBounded 0 = true
  case neg => rw [if_neg h5] at h; exact nomatch h
  simp only [if_pos h5, pure_bind] at h ⊢
  by_cases h6 : cv.type.hasFvar = true
  · rw [if_pos h6] at h; exact nomatch h
  simp only [if_neg h6, pure_bind] at h ⊢
  by_cases h7 : cv.type.allLevelParamsDefined cv.levelParams = true
  case neg => rw [if_neg h7] at h; exact nomatch h
  simp only [if_pos h7, pure_bind] at h ⊢
  by_cases h8 : cv.type.constsResolveF fe = true
  case neg => rw [if_neg h8] at h; exact nomatch h
  simp only [if_pos h8, if_pos (constsResolveF_sim hF h8), pure_bind] at h ⊢
  simp only [hA.inferType, hA.ensureSort]
  exact h

theorem classStreamRecs_replay {fe fe' : FEnv md} (hA : OpsEq ops ops' fe.env fe'.env)
    (hF : FindSim fe.find? fe'.find?) :
    ∀ {recs : List (RecShape md)} {cvs : List (ConstantVal md)},
      (∀ rc ∈ recs, fe.find? rc.cvR.name = none → fe'.find? rc.cvR.name = none) →
      classStreamRecs ops fe recs = .ok cvs → classStreamRecs ops' fe' recs = .ok cvs
  | [], cvs, _, h => h
  | rc :: rcs, cvs, hfr, h => by
    unfold classStreamRecs at h ⊢
    obtain ⟨cv, hcv, h⟩ := exceptBind_ok h
    obtain ⟨cvs', hcvs, h⟩ := exceptBind_ok h
    rw [checkConstantValF_replay hA hF (hfr rc List.mem_cons_self) hcv, except_ok_bind,
      classStreamRecs_replay hA hF (fun r hr => hfr r (List.mem_cons_of_mem rc hr)) hcvs,
      except_ok_bind]
    exact h

theorem classRecTyOk_replay {fe fe' : FEnv md} (hA : OpsEq ops ops' fe.env fe'.env)
    (hF : FindSim fe.find? fe'.find?) {g : ClassGen md} {k : Nat} {rc : RecShape md}
    {cvRi r : ConstantVal md} {c : Nat}
    (hfr : fe.find? rc.cvR.name = none → fe'.find? rc.cvR.name = none)
    (h : classRecTyOk ops fe g k rc cvRi c = .ok r) : classRecTyOk ops' fe' g k rc cvRi c = .ok r := by
  unfold classRecTyOk at h ⊢
  by_cases h1 : (rc.tgt == (g.cls.getD c default).member.getD k) = true
  case neg => rw [if_neg h1] at h; exact nomatch h
  simp only [if_pos h1, pure_bind] at h ⊢
  by_cases h2 : (rc.rP == g.nP + g.slots.length &&
      rc.mI == rc.rP + (g.cls.getD c default).nIdx) = true
  case neg => rw [if_neg h2] at h; exact nomatch h
  simp only [if_pos h2, pure_bind] at h ⊢
  obtain ⟨gty, hg, h⟩ := exceptBind_ok h
  rw [hg, except_ok_bind]
  obtain ⟨cvG, hcg, h⟩ := exceptBind_ok h
  rw [classConstOk_replay (cv := { rc.cvR with type := gty }) hA hF hfr hcg, except_ok_bind]
  obtain ⟨b, hb, h⟩ := exceptBind_ok h
  rw [hA.isDefEq, hb, except_ok_bind]
  exact h

theorem classRecTysOk_replay {fe fe' : FEnv md} (hA : OpsEq ops ops' fe.env fe'.env)
    (hF : FindSim fe.find? fe'.find?) {g : ClassGen md} {k : Nat} :
    ∀ {rcs : List (RecShape md)} {cvs : List (ConstantVal md)} {cs : List Nat}
      {out : List (ConstantVal md)},
      (∀ rc ∈ rcs, fe.find? rc.cvR.name = none → fe'.find? rc.cvR.name = none) →
      classRecTysOk ops fe g k rcs cvs cs = .ok out → classRecTysOk ops' fe' g k rcs cvs cs = .ok out
  | rc :: rcs, cvRi :: cvs, c :: cs, out, hfr, h => by
    unfold classRecTysOk at h ⊢
    obtain ⟨x, hx, h⟩ := exceptBind_ok h
    obtain ⟨xs, hxs, h⟩ := exceptBind_ok h
    rw [classRecTyOk_replay hA hF (hfr rc List.mem_cons_self) hx, except_ok_bind,
      classRecTysOk_replay hA hF (fun r hr => hfr r (List.mem_cons_of_mem rc hr)) hxs,
      except_ok_bind]
    exact h
  | [], [], [], _, _, h => h
  | [], [], _ :: _, _, _, h => h
  | [], _ :: _, _, _, _, h => h
  | _ :: _, [], _, _, _, h => h
  | _ :: _, _ :: _, [], _, _, h => h

theorem classFormerTy_replay {fe fe' : FEnv md} (hF : FindSim fe.find? fe'.find?)
    {cvTas : List (ConstantVal md)} {M : TargetMajor md} {r : Expr md}
    (h : classFormerTy (m := CheckM md) fe cvTas M = .ok r) :
    classFormerTy (m := CheckM md) fe' cvTas M = .ok r := by
  unfold classFormerTy at h ⊢
  cases hm : M.member with
  | some t => simp only [hm] at h ⊢; exact h
  | none =>
    simp only [hm] at h ⊢
    split at h
    next cv caps hf => rw [hF.indInfo hf]; exact h
    next => exact nomatch h

theorem classRuleDatumOk_replay {E E' : Env md} (hA : OpsEq ops ops' E E') {pw : PropWhen}
    {rP : Nat} {rest ty : Expr md} (h : classRuleDatumOk ops E pw rP rest ty = .ok ()) :
    classRuleDatumOk ops' E' pw rP rest ty = .ok () := by
  simp only [classRuleDatumOk, hA.inferType, hA.ensureSort] at h ⊢
  exact h

theorem classRuleOk_replay {w : StructWalkers md} {feT feT' feR feR' : FEnv md}
    (hA : OpsEq ops ops' feR.env feR'.env)
    (hwR : ∀ e, w.resolve feR e = true → w.resolve feR' e = true)
    (hwT : ∀ e, w.resolve feT e = true → w.resolve feT' e = true)
    {cvR : ConstantVal md} {pw : PropWhen} {rP n : Nat} {gen r : Expr md}
    (h : classRuleOk ops w feT feR cvR pw rP n gen = .ok r) :
    classRuleOk ops' w feT' feR' cvR pw rP n gen = .ok r := by
  unfold classRuleOk at h ⊢
  by_cases h1 : (gen.looseBVarsBounded 0 && !gen.hasFvar) = true
  case neg => rw [if_neg h1] at h; exact nomatch h
  simp only [if_pos h1, pure_bind] at h ⊢
  by_cases h2 : gen.allLevelParamsDefined cvR.levelParams = true
  case neg => rw [if_neg h2] at h; exact nomatch h
  simp only [if_pos h2, pure_bind] at h ⊢
  by_cases h3 : w.resolve feR gen = true
  case neg => rw [if_neg h3] at h; exact nomatch h
  simp only [if_pos h3, if_pos (hwR _ h3), pure_bind] at h ⊢
  obtain ⟨⟨pfx, rest⟩, ho, h⟩ := exceptBind_ok h
  rw [ho, except_ok_bind]
  simp only at h ⊢
  obtain ⟨t, ht, h⟩ := exceptBind_ok h
  rw [hA.inferType, ht, except_ok_bind]
  obtain ⟨⟨⟩, hd, h⟩ := exceptBind_ok h
  rw [classRuleDatumOk_replay hA hd, except_ok_bind]
  obtain ⟨⟨rbs, body⟩, hs, h⟩ := exceptBind_ok h
  rw [hs, except_ok_bind]
  simp only at h ⊢
  by_cases h4 : (rbs.all fun b => w.resolve feT b.1) = true
  case neg => rw [if_neg h4] at h; exact nomatch h
  have h4' : (rbs.all fun b => w.resolve feT' b.1) = true := by
    rw [List.all_eq_true] at h4 ⊢
    exact fun b hb => hwT _ (h4 b hb)
  simp only [if_pos h4, if_pos h4', pure_bind] at h ⊢
  exact h

theorem classRulesOk_replay {w : StructWalkers md} {feT feT' feR feR' : FEnv md}
    (hA : OpsEq ops ops' feR.env feR'.env)
    (hwR : ∀ e, w.resolve feR e = true → w.resolve feR' e = true)
    (hwT : ∀ e, w.resolve feT e = true → w.resolve feT' e = true)
    {g : ClassGen md} {recOf : Nat → Option (Key md)} {cvR : ConstantVal md} {pw : PropWhen}
    {c : Nat} :
    ∀ {xs : List (ClassCtor md)} {out : List (Expr md)},
      classRulesOk ops w feT feR g recOf cvR pw c xs = .ok out →
      classRulesOk ops' w feT' feR' g recOf cvR pw c xs = .ok out
  | [], _, h => h
  | x :: xs, out, h => by
    unfold classRulesOk at h ⊢
    obtain ⟨gen, hgen, h⟩ := exceptBind_ok h
    rw [hgen, except_ok_bind]
    obtain ⟨r, hr, h⟩ := exceptBind_ok h
    rw [classRuleOk_replay hA hwR hwT hr, except_ok_bind]
    obtain ⟨rs, hrs, h⟩ := exceptBind_ok h
    rw [classRulesOk_replay hA hwR hwT hrs, except_ok_bind]
    exact h

theorem classRecsRulesOk_replay {w : StructWalkers md} {feT feT' feR feR' : FEnv md}
    (hA : OpsEq ops ops' feR.env feR'.env)
    (hwR : ∀ e, w.resolve feR e = true → w.resolve feR' e = true)
    (hwT : ∀ e, w.resolve feT e = true → w.resolve feT' e = true)
    {g : ClassGen md} {recOf : Nat → Option (Key md)} {pw : PropWhen} :
    ∀ {cvs : List (ConstantVal md)} {cs : List Nat}
      {out : List (ConstantVal md × TargetMajor md × List (Expr md))},
      classRecsRulesOk ops w feT feR g recOf pw cvs cs = .ok out →
      classRecsRulesOk ops' w feT' feR' g recOf pw cvs cs = .ok out
  | cvG :: cvs, c :: cs, out, h => by
    unfold classRecsRulesOk at h ⊢
    obtain ⟨rhss, hr, h⟩ := exceptBind_ok h
    rw [classRulesOk_replay hA hwR hwT hr, except_ok_bind]
    obtain ⟨xs, hxs, h⟩ := exceptBind_ok h
    rw [classRecsRulesOk_replay hA hwR hwT hxs, except_ok_bind]
    exact h
  | [], [], _, h => h
  | [], _ :: _, _, h => h
  | _ :: _, [], _, h => h

end Rec

/-! ## The rule-less recursors' environment -/

/-- The rule-less recursors are consed in front of whatever environment they are consed
onto. -/
theorem consBlockRecsBare_append (p : BlockShape md) :
    ∀ (m : Nat) (l : List (ConstantVal md × Nat)),
      ∃ added : List (ConstantInfo md), (∀ c ∈ added, ∀ cv caps, c ≠ .indInfo cv caps) ∧
        ∀ E : Env md, consBlockRecsBare p m l E = ⟨added ++ E.consts⟩
  | _, [] => ⟨[], ⟨fun _ hc => (by cases hc), fun _ => rfl⟩⟩
  | m, (cv, _) :: rest => by
    obtain ⟨a, hni, ha⟩ := consBlockRecsBare_append p (m + 1) rest
    refine ⟨a ++ [.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) []], fun c hc cv' caps => ?_,
      fun E => ?_⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact hni c hc cv' caps
      · rw [List.mem_singleton.mp hc]; exact fun h => nomatch h
    · simp only [consBlockRecsBare, ha, List.append_assoc, List.singleton_append]

theorem consBlockRecsBareF_env_append (p : BlockShape md) (m : Nat)
    (l : List (ConstantVal md × Nat)) :
    ∃ added : List (ConstantInfo md), (∀ c ∈ added, ∀ cv caps, c ≠ .indInfo cv caps) ∧
      ∀ fe : FEnv md, (consBlockRecsBareF p m l fe).env = ⟨added ++ fe.env.consts⟩ := by
  obtain ⟨a, hni, ha⟩ := consBlockRecsBare_append p m l
  exact ⟨a, hni, fun fe => by rw [consBlockRecsBareF_env, ha]⟩

/-- The rule-less recursors' index of `mkFEnv E` simulates that of `mkFEnv E'`. -/
theorem consBlockRecsBareF_mkFEnv_sim {E E' : Env md} (hF : FindSim E.find? E'.find?)
    (p : BlockShape md) (m : Nat) (l : List (ConstantVal md × Nat)) :
    FindSim (consBlockRecsBareF p m l (mkFEnv E)).find?
      (consBlockRecsBareF p m l (mkFEnv E')).find? := by
  obtain ⟨a, -, ha⟩ := consBlockRecsBare_append p m l
  rw [consBlockRecsBareF_mkFEnv, consBlockRecsBareF_mkFEnv, mkFEnv_find?_fun,
    mkFEnv_find?_fun, ha, ha]
  exact hF.append a

/-! ## The generated recursor stage -/

section Stage

variable {ops ops' : CheckerOps md (CheckM md)}

/-- **The generated recursor stage replayed**, over indices: the operations agree at every
pair of environments with the same non-inductive entries in front of the two indices'
environments (the stage prepends only rule-less recursors); the lookups
simulate, at the index and at its rule-less recursors' index; the stream's recursor names,
absent at the first index (`checkConstantValF`, `classConstOk`), are absent at the second. -/
theorem genRecCheck_replay {fe fe' : FEnv md}
    (hA : ∀ added : List (ConstantInfo md), (∀ c ∈ added, ∀ cv caps, c ≠ .indInfo cv caps) →
      OpsEq ops ops' ⟨added ++ fe.env.consts⟩ ⟨added ++ fe'.env.consts⟩)
    (hF : FindSim fe.find? fe'.find?) {p : BlockShape md}
    (hFR : ∀ l : List (ConstantVal md × Nat),
      FindSim (consBlockRecsBareF p 0 l fe).find? (consBlockRecsBareF p 0 l fe').find?)
    (hfr : ∀ rc ∈ p.recs, fe.find? rc.cvR.name = none → fe'.find? rc.cvR.name = none)
    {nestedBit : Bool} {params : List (Expr md)} {tbl : List (NestCtorNf md)}
    {rd : ClassRead md} {Ms : List (TargetMajor md)} {cvTas : List (ConstantVal md)}
    {block : List (ConstantInfo md)} {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : genRecCheck (ShadowOps.ofOps ops) fe p nestedBit params tbl rd Ms cvTas block = .ok out) :
    genRecCheck (ShadowOps.ofOps ops') fe' p nestedBit params tbl rd Ms cvTas block = .ok out := by
  have hA0 : OpsEq ops ops' fe.env fe'.env := hA [] (fun _ hc => by cases hc)
  unfold genRecCheck at h ⊢
  simp only [ShadowOps.ofOps] at h ⊢
  obtain ⟨u, hu, h⟩ := exceptBind_ok h
  rw [hu, except_ok_bind]
  obtain ⟨cvRis, hcv, h⟩ := exceptBind_ok h
  rw [classStreamRecs_replay hA0 hF hfr hcv, except_ok_bind]
  by_cases hk : 0 < p.k
  case neg => rw [if_neg hk] at h; exact nomatch h
  rw [if_pos hk] at h ⊢
  by_cases hl : (p.large && !blockLargeElimAllowed p
      (nestedBit || Ms.any fun x => x.member.isNone)) = true
  · rw [if_pos hl] at h; exact nomatch h
  rw [if_neg hl] at h ⊢
  rw [classesNfs_replay hA0]
  obtain ⟨Ms', hMs, h⟩ := exceptBind_ok h
  rw [hMs, except_ok_bind]
  rw [classesCtors_replay hA0]
  obtain ⟨ctors, hct, h⟩ := exceptBind_ok h
  rw [hct, except_ok_bind]
  by_cases hm : ((List.filter ClassSlot.isMinor rd.slots).length ==
      (List.map List.length ctors).sum) = true
  case neg => rw [if_neg hm] at h; exact nomatch h
  rw [if_pos hm] at h ⊢
  obtain ⟨fTys, hfT, h⟩ := exceptBind_ok h
  rw [mapM_replay (fun M r hM => classFormerTy_replay hF hM) hfT, except_ok_bind]
  obtain ⟨pre, hpre, h⟩ := exceptBind_ok h
  rw [hpre, except_ok_bind]
  obtain ⟨cvGs, hG, h⟩ := exceptBind_ok h
  rw [classRecTysOk_replay hA0 hF hfr hG, except_ok_bind]
  simp only [pure_bind] at h ⊢
  obtain ⟨out', hout, h⟩ := exceptBind_ok h
  have hAR : OpsEq ops ops' (classFeR p Ms' cvGs rd.recCls fe).env
      (classFeR p Ms' cvGs rd.recCls fe').env := by
    unfold classFeR
    obtain ⟨a, hni, ha⟩ := consBlockRecsBareF_env_append p 0
      ((cvGs.zip rd.recCls).map fun (cv, c) => (cv, (Ms'.getD c default).nIdx))
    rw [ha, ha]
    exact hA a hni
  rw [classRecsRulesOk_replay hAR (fun e he => constsResolveF_sim (hFR _) he)
    (fun e he => constsResolveF_sim hF he) hout, except_ok_bind]
  exact h

end Stage

/-! ## The firing guard -/

/-- A rule's firing mode does not read the lookup (`recRuleBits` stamps only the rescue
bits). -/
theorem sumRules_fires (find? find?' : Key md → Option (ConstantInfo md)) (recName : Key md)
    (nP mI rP : Nat) (recTy : Expr md) :
    ∀ (cs : List (ConstantVal md × Nat)) (rhss : List (Expr md)),
      (sumRules find? recName nP mI rP recTy cs rhss).map (·.fire) =
        (sumRules find?' recName nP mI rP recTy cs rhss).map (·.fire)
  | c :: cs, rhs :: rhss => by
    rw [sumRules, sumRules, List.map_cons, List.map_cons,
      sumRules_fires find? find?' recName nP mI rP recTy cs rhss]
    rfl
  | [], _ => rfl
  | _ :: _, [] => rfl

/-- The nested rule's syntactic reading is monotone in its resolution test. -/
theorem nestedRuleSyn_mono_rec {res res' : Expr md → Bool}
    (hle : ∀ e, res e = true → res' e = true) {lps : List LevelParam} {tyA : Expr md}
    {mI rP cnP : Nat} {r : List Level × List (Expr md)}
    (h : Expr.nestedRuleSyn res lps tyA mI rP cnP = some r) :
    Expr.nestedRuleSyn res' lps tyA mI rP cnP = some r := by
  unfold Expr.nestedRuleSyn at h ⊢
  by_cases hrp : rP ≤ mI
  case neg => rw [if_neg hrp] at h; exact nomatch h
  rw [if_pos hrp] at h ⊢
  split at h
  next fst dom b bm hs =>
    try dsimp only at h ⊢
    split at h
    next D lvls hD =>
      try dsimp only at h ⊢
      split at h
      next hc =>
        rw [if_pos]
        · exact h
        · refine ⟨hc.1, hc.2.1, hc.2.2.1, ?_, hc.2.2.2.2⟩
          rw [List.all_eq_true] at hc ⊢
          intro x hx
          have := hc.2.2.2.1 x hx
          simp only [Bool.and_eq_true] at this ⊢
          exact ⟨⟨this.1.1, hle _ this.1.2⟩, this.2⟩
      next => exact nomatch h
    next => exact nomatch h
  next => exact nomatch h

theorem auxRuleFireR_mono {res res' : Expr md → Bool}
    (hle : ∀ e, res e = true → res' e = true) {cv : ConstantVal md} {mI rP nPc : Nat}
    (h : auxRuleFireR res cv mI rP nPc ≠ .inert) :
    auxRuleFireR res' cv mI rP nPc = auxRuleFireR res cv mI rP nPc := by
  unfold auxRuleFireR at h ⊢
  cases hn : Expr.nestedRuleSyn res cv.levelParams cv.type mI rP nPc with
  | none => rw [hn] at h; exact absurd rfl h
  | some r => rw [nestedRuleSyn_mono_rec hle hn]

private theorem all_fire_eq (l : List (RecRule md)) :
    l.all (·.fire != .inert) = (l.map (·.fire)).all (· != .inert) := by
  rw [List.all_map]; rfl

/-- **Every stored rule fires**, replayed: the firing modes are the lookup's at a member
major and the resolution test's (monotone) at an outside major. -/
theorem tgtStoredRules_fire_replay {find? find?' : Key md → Option (ConstantInfo md)}
    {res res' : Expr md → Bool} (hle : ∀ e, res e = true → res' e = true)
    {cv : ConstantVal md} {mI rP : Nat} {M : TargetMajor md} {rhss : List (Expr md)}
    (h : (tgtStoredRules find? res cv mI rP M rhss).all (·.fire != .inert) = true) :
    (tgtStoredRules find?' res' cv mI rP M rhss).all (·.fire != .inert) = true := by
  have hfires := sumRules_fires find? find?' cv.name M.nPc mI rP cv.type M.ctors rhss
  unfold tgtStoredRules at h ⊢
  cases hm : M.member with
  | some t =>
    simp only [hm] at h ⊢
    rw [all_fire_eq] at h ⊢
    rw [← hfires]
    exact h
  | none =>
    simp only [hm] at h ⊢
    have hlen := congrArg List.length hfires
    simp only [List.length_map] at hlen
    rw [List.all_eq_true] at h ⊢
    intro rl hrl
    obtain ⟨rl0, hrl0, rfl⟩ := List.mem_map.mp hrl
    cases hr : sumRules find? cv.name M.nPc mI rP cv.type M.ctors rhss with
    | nil =>
      rw [hr] at hlen
      have h0 : sumRules find?' cv.name M.nPc mI rP cv.type M.ctors rhss = [] :=
        List.eq_nil_of_length_eq_zero (by rw [← hlen]; rfl)
      rw [h0] at hrl0
      exact nomatch hrl0
    | cons r1 rs =>
      have h1 := h _ (List.mem_map.mpr ⟨r1, by rw [hr]; exact List.mem_cons_self, rfl⟩)
      simp only [bne_iff_ne, ne_eq] at h1 ⊢
      rw [auxRuleFireR_mono hle h1]
      exact h1

theorem checkTgtRulesFire_replay {find? find?' : Key md → Option (ConstantInfo md)}
    {res res' : Expr md → Bool} (hle : ∀ e, res e = true → res' e = true) (p : BlockShape md) :
    ∀ (i : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md))) {u : Unit},
      checkTgtRulesFire (m := CheckM md) find? res p i out = .ok u →
      checkTgtRulesFire (m := CheckM md) find?' res' p i out = .ok u
  | _, [], _, h => h
  | i, (cv, M, rhss) :: rest, u, h => by
    unfold checkTgtRulesFire at h ⊢
    by_cases hc : (tgtStoredRules find? res cv (p.majorIdxAt i) (p.rulePrefixAt i) M rhss).all
        (·.fire != .inert) = true
    case neg => rw [if_neg hc] at h; exact nomatch h
    rw [if_pos hc] at h
    rw [if_pos (tgtStoredRules_fire_replay hle hc)]
    simp only [pure_bind] at h ⊢
    exact checkTgtRulesFire_replay hle p (i + 1) rest h

/-! ## Conjunct 7: the generated recursor stage, at the constructors' environment -/

section Conj7

variable {ops ops' : CheckerOps md (CheckM md)}

/-- **The generated recursor stage replayed** (`DeclBlockRunJ`'s conjunct 7, at
`E = consBlockCtors p.nP ctorsAs env₁`): operations agreeing at every pair of environments
with the same non-inductive entries in front of `E` and `E'`, lookups simulating, and the stream's
recursor names absent at `E'` wherever they are absent at `E`. -/
theorem checkBlockRec_replay {E E' : Env md}
    (hA : ∀ added : List (ConstantInfo md), (∀ c ∈ added, ∀ cv caps, c ≠ .indInfo cv caps) →
      OpsEq ops ops' ⟨added ++ E.consts⟩ ⟨added ++ E'.consts⟩)
    (hF : FindSim E.find? E'.find?) {p : BlockParts md}
    (hfr : ∀ rc ∈ p.recs, E.find? rc.cvR.name = none → E'.find? rc.cvR.name = none)
    {nested : Bool} {params : List (Expr md)} {tbl : List (NestCtorNf md)}
    {rd : ClassRead md} {Ms : List (TargetMajor md)} {block : List (ConstantInfo md)}
    {cvTas : List (ConstantVal md)} {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : checkBlockRec ops E p nested params tbl rd Ms block cvTas = .ok out) :
    checkBlockRec ops' E' p nested params tbl rd Ms block cvTas = .ok out := by
  have hF' : FindSim (mkFEnv E).find? (mkFEnv E').find? := by
    rw [mkFEnv_find?_fun, mkFEnv_find?_fun]; exact hF
  have hfr' : ∀ rc ∈ p.toBlockShape.recs,
      (mkFEnv E).find? rc.cvR.name = none → (mkFEnv E').find? rc.cvR.name = none := by
    intro rc hrc hn
    rw [mkFEnv_find?] at hn ⊢
    exact hfr rc hrc hn
  unfold checkBlockRec at h ⊢
  obtain ⟨out', hg, h⟩ := exceptBind_ok h
  rw [genRecCheck_replay (fe := mkFEnv E) (fe' := mkFEnv E') hA hF'
    (consBlockRecsBareF_mkFEnv_sim hF p.toBlockShape 0) hfr' hg, except_ok_bind]
  obtain ⟨u, hu, h⟩ := exceptBind_ok h
  rw [checkTgtRulesFire_replay (fun e he => constsResolve_sim hF he) _ _ _ hu, except_ok_bind]
  exact h

end Conj7

/-! ## Conjunct 3: the classes -/

/-- The pre-pass reads an inductive's parameter count only at its motives' heads. -/
theorem classReadSlots_congr {nPc nPc' : Key md → Nat} {np : Nat} :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) (body : Expr md) (slots : List (ClassSlot md)),
      classReadSlots nPc np n motPos d body = some slots →
      (∀ k, ClassSlot.motive k ∈ slots → nPc k.ind = nPc' k.ind) →
      classReadSlots nPc' np n motPos d body = some slots := by
  intro n
  induction n with
  | zero => intro motPos d body slots h _; exact h
  | succ n ih =>
    intro motPos d body slots h hc
    cases body with
    | forallE dom body bm =>
      simp only [classReadSlots, Option.bind_eq_bind] at h ⊢
      revert h
      cases hpr : dom.piResult with
      | sort u =>
        intro h
        dsimp only at h ⊢
        cases hx : dom.piBinders.fst.getLast? with
        | none => rw [hx] at h; exact nomatch h
        | some x =>
          rw [hx] at h
          simp only [Option.bind_some] at h ⊢
          revert h
          cases hfn : x.fst.getAppFn with
          | const I us =>
            intro h
            simp only [Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
            obtain ⟨_, rfl, rest, hrest, rfl⟩ := h
            have hk := hc _ List.mem_cons_self
            simp only at hk
            rw [← hk]
            exact ⟨_, rfl, rest,
              ih _ _ _ _ hrest (fun k hk' => hc k (List.mem_cons_of_mem _ hk')), rfl⟩
          | _ => intro h; simp at h
      | _ =>
        intro h
        dsimp only at h ⊢
        simp only [Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
        obtain ⟨slot, hslot, rest, hrest, rfl⟩ := h
        exact ⟨slot, hslot, rest,
          ih _ _ _ _ hrest (fun k hk' => hc k (List.mem_cons_of_mem _ hk')), rfl⟩
    | _ => exact h

theorem classRead_congr {nPc nPc' : Key md → Nat} {nP : Nat} {recs : List (RecShape md)}
    {rd : ClassRead md} (h : classRead nP nPc recs = some rd)
    (hc : ∀ k ∈ rd.classes, nPc k.ind = nPc' k.ind) : classRead nP nPc' recs = some rd := by
  unfold classRead at h ⊢
  simp only [Option.bind_eq_bind] at h ⊢
  cases hr : recs.head? with
  | none => rw [hr] at h; exact nomatch h
  | some rc0 =>
    rw [hr] at h
    simp only [Option.bind_some] at h ⊢
    cases ho : openPisAtFvars nP rc0.cvR.type 0 with
    | none => rw [ho] at h; exact nomatch h
    | some q =>
      obtain ⟨xs, body⟩ := q
      rw [ho] at h
      simp only [Option.bind_some] at h ⊢
      cases hs : classReadSlots nPc nP (rc0.rP - nP) [] nP body with
      | none => rw [hs] at h; exact nomatch h
      | some slots =>
        rw [hs] at h
        simp only [Option.bind_some] at h
        have hsl : rd.slots = slots := by
          simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
          obtain ⟨recCls, -, rfl⟩ := h
          rfl
        have hs' := classReadSlots_congr (nPc' := nPc') _ _ _ _ _ hs (fun k hk => hc k (by
          unfold ClassRead.classes
          rw [hsl]
          exact List.mem_filterMap.mpr ⟨_, hk, rfl⟩))
        rw [hs']
        simp only [Option.bind_some]
        exact h

private theorem mapM_ok_mem {ε α β : Type} {f : α → Except ε β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → ∀ a ∈ l, ∃ b ∈ l', f a = .ok b
  | [], _, _, _, ha => nomatch ha
  | a :: l, l', h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := exceptBind_ok h
    obtain ⟨bs, hbs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, List.mem_cons_self, hb⟩
    · obtain ⟨b', hb', hfb⟩ := mapM_ok_mem hbs x hx
      exact ⟨b', List.mem_cons_of_mem b hb', hfb⟩

section Classes

variable {ops ops' : CheckerOps md (CheckM md)}

theorem classKeyOf_ind {env : Env md} {nP : Nat} {params : List (Expr md)} {k k' : ClassKey md}
    (h : classKeyOf ops env nP params k = .ok k') : k'.ind = k.ind := by
  unfold classKeyOf at h
  simp only at h
  by_cases hg : ((classKeyCanon params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ nP) = true
  case neg => rw [if_neg hg] at h; exact nomatch h
  rw [if_pos hg] at h
  obtain ⟨ds, -, h⟩ := exceptBind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  rfl

theorem classMajors_mem {fe : FEnv md} {p : BlockShape md}
    {ctorsAs : List (List (ConstantVal md × Nat))} {pfvs : List (Expr md)} :
    ∀ {keys : List (ClassKey md)} {Ms : List (TargetMajor md)},
      classMajors ops fe p ctorsAs pfvs keys = .ok Ms → ∀ key ∈ keys,
        ∃ M, targetMajorOf (m := CheckM md) fe p ctorsAs pfvs pfvs
          (Expr.mkAppN (.const key.ind key.lvls) key.ds) = .ok M
  | [], _, _, _, hk => nomatch hk
  | key :: keys, Ms, h, x, hx => by
    unfold classMajors at h
    obtain ⟨M, hM, h⟩ := exceptBind_ok h
    obtain ⟨u, -, h⟩ := exceptBind_ok h
    obtain ⟨Ms', hMs, -⟩ := exceptBind_ok h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨M, hM⟩
    · exact classMajors_mem hMs x hx

/-- A class whose head is no member, checked as a major, is a stored inductive. -/
theorem targetMajorOf_outside_ind {fe : FEnv md} {p : BlockShape md}
    {ctorsAs : List (List (ConstantVal md × Nat))} {pfvs fvs : List (Expr md)} {I : Key md}
    {us : List Level} {ds : List (Expr md)} {M : TargetMajor md}
    (h : targetMajorOf (m := CheckM md) fe p ctorsAs pfvs fvs
      (Expr.mkAppN (.const I us) ds) = .ok M)
    (hI : p.memberNames.contains I = false) :
    ∃ cv caps, fe.find? I = some (.indInfo cv caps) := by
  obtain ⟨⟨R⟩, -⟩ := targetMajorOf_run h
  cases R with
  | member I' t ms ctorsA hfn ht hms hctors hpar nfs =>
    rw [Expr.getAppFn_mkAppN] at hfn
    obtain ⟨rfl, -⟩ := Expr.const.inj hfn
    have hnone : p.memberNames.findIdx? (· == I) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro x hx
      cases hxI : (x == I)
      · rfl
      · have : x = I := by simpa using hxI
        subst this
        simp [hx] at hI
    rw [hnone] at ht
    exact nomatch ht
  | outside I' us' nPc nIdx ctors sI hfn ht hnq hct hdsLen hdsSc hment hinst hsort nfs =>
    rw [Expr.getAppFn_mkAppN] at hfn
    obtain ⟨rfl, -⟩ := Expr.const.inj hfn
    exact targetCtorsOf_indInfo hct

theorem classNPcOf_replay {fe fe' : FEnv md} (hF : FindSim fe.find? fe'.find?)
    {p : BlockShape md} {I : Key md}
    (h : p.memberNames.contains I = false → ∃ cv caps, fe.find? I = some (.indInfo cv caps)) :
    classNPcOf p fe' I = classNPcOf p fe I := by
  unfold classNPcOf
  by_cases hc : p.memberNames.contains I = true
  · rw [if_pos hc, if_pos hc]
  · obtain ⟨cv, caps, hf⟩ := h (by simpa using hc)
    rw [if_neg hc, if_neg hc, hF.indInfo hf, hf]

theorem classMajors_replay {fe fe' : FEnv md} (hA : OpsEq ops ops' fe.env fe'.env)
    (hF : FindSim fe.find? fe'.find?) {p : BlockShape md}
    {ctorsAs : List (List (ConstantVal md × Nat))} {pfvs : List (Expr md)} :
    ∀ {keys : List (ClassKey md)} {Ms : List (TargetMajor md)},
      classMajors ops fe p ctorsAs pfvs keys = .ok Ms →
      classMajors ops' fe' p ctorsAs pfvs keys = .ok Ms
  | [], _, h => h
  | key :: keys, Ms, h => by
    unfold classMajors at h ⊢
    obtain ⟨M, hM, h⟩ := exceptBind_ok h
    rw [targetMajorOf_replay hF hM, except_ok_bind]
    obtain ⟨u, hu, h⟩ := exceptBind_ok h
    rw [targetMajorPins_replay hA, hu, except_ok_bind]
    obtain ⟨Ms', hMs, h⟩ := exceptBind_ok h
    rw [classMajors_replay hA hF hMs, except_ok_bind]
    exact h

/-- **The classes replayed**, over indices: the class keys are annotated at `env`, the
classes checked at the index `fe` (its operations' environment and its lookups). -/
theorem checkBlockClasses_replayF {fe fe' : FEnv md} {env env' : Env md}
    (hA : OpsEq ops ops' env env') (hAF : OpsEq ops ops' fe.env fe'.env)
    (hF : FindSim fe.find? fe'.find?) {p : BlockShape md} {params : List (Expr md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {rd : ClassRead md}
    {Ms : List (TargetMajor md)}
    (h : checkBlockClasses ops fe env p params ctorsAs = .ok (rd, Ms)) :
    checkBlockClasses ops' fe' env' p params ctorsAs = .ok (rd, Ms) := by
  unfold checkBlockClasses at h ⊢
  obtain ⟨rd', hrd, h⟩ := exceptBind_ok h
  obtain ⟨keys, hkeys, h⟩ := exceptBind_ok h
  obtain ⟨Ms', hMs, h⟩ := exceptBind_ok h
  have hrd0 := unwrapOr_ok hrd
  have hagree : ∀ k ∈ rd'.classes, classNPcOf p fe k.ind = classNPcOf p fe' k.ind := by
    intro k hk
    obtain ⟨key, hkey, hkk⟩ := mapM_ok_mem hkeys k hk
    obtain ⟨M, hM⟩ := classMajors_mem hMs key hkey
    rw [← classKeyOf_ind hkk]
    exact (classNPcOf_replay hF (fun hc => targetMajorOf_outside_ind hM hc)).symm
  rw [classRead_congr hrd0 hagree]
  simp only [unwrapOr, pure_bind]
  rw [show classKeyOf ops' env' p.nP params = classKeyOf ops env p.nP params from
    funext (classKeyOf_replay hA p.nP params), hkeys, except_ok_bind,
    classMajors_replay hAF hF hMs, except_ok_bind]
  exact h

/-- **The classes replayed** (`DeclBlockRunJ`'s conjunct 3, second half, at the formers'
environment `env₁`): operations agreeing at `env₁`, `env₁'` and lookups simulating. -/
theorem checkBlockClasses_replay {E E' : Env md} (hA : OpsEq ops ops' E E')
    (hF : FindSim E.find? E'.find?) {p : BlockShape md} {params : List (Expr md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {rd : ClassRead md}
    {Ms : List (TargetMajor md)}
    (h : checkBlockClasses ops (mkFEnv E) E p params ctorsAs = .ok (rd, Ms)) :
    checkBlockClasses ops' (mkFEnv E') E' p params ctorsAs = .ok (rd, Ms) :=
  checkBlockClasses_replayF hA hA (by rw [mkFEnv_find?_fun, mkFEnv_find?_fun]; exact hF) h

end Classes

end Ix.Kernel.Semantics

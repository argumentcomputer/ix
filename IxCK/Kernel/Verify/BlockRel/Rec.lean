module

public import IxCK.Kernel.Verify.BlockRel.Kit

public section

/-!
# Relational lemmas: the recursor stages (`BlockRel/Rec`)

Stage lemmas (`<f>_rel`, convention of `BlockRel/Kit.lean`) for every monadic
definition of `Inductives/{RecCheck,GenRec,NestedAux,StreamRecs}.lean`
(`ClassRead` and `BlockRec` define no monadic function) and for
`checkConstantValF`.

`genRecCheck` hands `so.opsAt fe` to its class stages (at `fe.env`) and
`so.opsRuleR feR` to its rule stage (at `feR.env`); each of those stages has
its own lemma at its own environment, `genRecCheck_rel_at` assumes the two
operation relations separately, and `genRecCheck_rel` is the corollary for a
`ShadowRel`.
-/

namespace Ix.Kernel

variable {M₁ M₂ : Type → Type} [Monad M₁] [Monad M₂]
  [MonadExcept (CheckError md) M₁] [MonadExcept (CheckError md) M₂]
variable {X : MonadRelX (md := md) M₁ M₂}
variable {o₁ : (CheckerOps md) M₁} {o₂ : (CheckerOps md) M₂}

/-! ## `checkConstantValF` -/

theorem checkConstantValF_rel {fe : FEnv md} (h : OpsRelAt X fe.env o₁ o₂)
    (cv : ConstantVal md) :
    X.R (checkConstantValF o₁ fe cv) (checkConstantValF o₂ fe cv) := by
  unfold checkConstantValF
  repeat' rel_step_b

/-! ## `RecCheck` -/

theorem targetLevelsEquiv_rel :
    ∀ us vs : List Level,
      X.R (targetLevelsEquiv (m := M₁) us vs) (targetLevelsEquiv (m := M₂) us vs)
  | [], [] => by unfold targetLevelsEquiv; repeat' rel_step_b
  | u :: us, v :: vs => by
    unfold targetLevelsEquiv
    repeat' (first
      | rel_step_b | apply targetLevelsEquiv_rel us vs)
  | [], _ :: _ => by unfold targetLevelsEquiv; repeat' rel_step_b
  | _ :: _, [] => by unfold targetLevelsEquiv; repeat' rel_step_b

theorem targetParamsDefEq_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (p : BlockShape md)
    (formerTys : List (Expr md)) (dep : Nat) :
    ∀ xs ys : List (Expr md),
      X.R (targetParamsDefEq o₁ env p formerTys dep xs ys)
        (targetParamsDefEq o₂ env p formerTys dep xs ys)
  | [], [] => by unfold targetParamsDefEq; repeat' rel_step_b
  | x :: xs, y :: ys => by
    unfold targetParamsDefEq
    repeat' (first
      | rel_step_b | apply targetParamsDefEq_rel h p formerTys dep xs ys)
  | [], _ :: _ => by unfold targetParamsDefEq; repeat' rel_step_b
  | _ :: _, [] => by unfold targetParamsDefEq; repeat' rel_step_b

theorem targetClassMatch_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (p : BlockShape md)
    (formerTys pfvs : List (Expr md)) (lvls₁ : List Level) (ds₁ : List (Expr md))
    (lvls₂ : List Level) (ds₂ : List (Expr md)) :
    X.R (targetClassMatch o₁ env p formerTys pfvs lvls₁ ds₁ lvls₂ ds₂)
      (targetClassMatch o₂ env p formerTys pfvs lvls₁ ds₁ lvls₂ ds₂) := by
  unfold targetClassMatch
  repeat' (first
    | rel_step_b | apply targetLevelsEquiv_rel | apply targetParamsDefEq_rel h)

theorem targetMajorNfs_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (p : BlockShape md)
    (formerTys pfvs : List (Expr md)) (lvls : List Level) (ds : List (Expr md))
    (ctors : List (ConstantVal md × Nat)) :
    ∀ es : List (NestCtorNf md),
      X.R (targetMajorNfs o₁ env p formerTys pfvs lvls ds ctors es)
        (targetMajorNfs o₂ env p formerTys pfvs lvls ds ctors es)
  | [] => by unfold targetMajorNfs; repeat' rel_step_b
  | e :: es => by
    unfold targetMajorNfs
    repeat' (first
      | rel_step_b | apply targetClassMatch_rel h
      | apply targetMajorNfs_rel h p formerTys pfvs lvls ds ctors es)

theorem targetOutsideInst_rel (fe : FEnv md) (I : Key md) (us : List Level)
    (ds : List (Expr md)) :
    X.R (targetOutsideInst (m := M₁) fe I us ds) (targetOutsideInst (m := M₂) fe I us ds) := by
  unfold targetOutsideInst
  repeat' rel_step_b

theorem targetMajorOf_rel (fe : FEnv md) (p : BlockShape md)
    (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs fvs : List (Expr md)) (mty : Expr md) :
    X.R (targetMajorOf (m := M₁) fe p ctorsAs pfvs fvs mty)
      (targetMajorOf (m := M₂) fe p ctorsAs pfvs fvs mty) := by
  unfold targetMajorOf
  repeat' (first
    | rel_step_b | apply targetOutsideInst_rel)

theorem targetPinTys_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (d : Nat) :
    ∀ xs : List (Expr md), X.R (targetPinTys o₁ env d xs) (targetPinTys o₂ env d xs)
  | [] => by unfold targetPinTys; repeat' rel_step_b
  | x :: xs => by
    unfold targetPinTys
    repeat' (first
      | rel_step_b | apply targetPinTys_rel h d xs)

theorem targetMajorPins_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (rP : Nat)
    (M : TargetMajor md) :
    X.R (targetMajorPins o₁ env rP M) (targetMajorPins o₂ env rP M) := by
  unfold targetMajorPins
  repeat' (first
    | rel_step_b | apply targetPinTys_rel h)

theorem targetRecPins_rel (p : BlockShape md) (block : List (ConstantInfo md)) :
    X.R (targetRecPins (m := M₁) p block) (targetRecPins (m := M₂) p block) := by
  unfold targetRecPins
  repeat' rel_step_b

theorem targetK53_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (p : BlockShape md)
    (formerTys : List (Expr md)) (Mc : TargetMajor md) (tele : List (Expr md × BinderMeta))
    (majDom f : Expr md) :
    X.R (targetK53 o₁ env p formerTys Mc tele majDom f)
      (targetK53 o₂ env p formerTys Mc tele majDom f) := by
  unfold targetK53
  repeat' (first
    | rel_step_b | apply targetClassMatch_rel h)

/-! ## `NestedAux` -/

theorem computeAuxClasses_rel (find? : Key md → Option (ConstantInfo md))
    (blockNames : List (Key md)) (nP : Nat) (params : List (Expr md))
    (rawCtors : List (ConstantVal md × Nat)) (maxEntries : Nat) :
    X.R (computeAuxClasses (m := M₁) find? blockNames nP params rawCtors maxEntries)
      (computeAuxClasses (m := M₂) find? blockNames nP params rawCtors maxEntries) := by
  unfold computeAuxClasses
  repeat' rel_step_b

theorem checkAuxClassesMatch_rel (derived got : List (AuxClassEntry md)) :
    X.R (checkAuxClassesMatch (m := M₁) derived got)
      (checkAuxClassesMatch (m := M₂) derived got) := by
  unfold checkAuxClassesMatch
  repeat' rel_step_b

/-! ## `GenRec` -/

theorem classMinorSlot_rel (rd : ClassRead md) (c : Nat) (C : Key md) :
    X.R (classMinorSlot (m := M₁) rd c C) (classMinorSlot (m := M₂) rd c C) := by
  unfold classMinorSlot
  repeat' rel_step_b

theorem classFieldsOf_rel (p : BlockShape md) (params : List (Expr md))
    (auxList : List (AuxClassEntry md)) (C : Key md) (ihs : List (Nat × Nat)) :
    ∀ (i : Nat) (fvs : List (Expr md)),
      X.R (classFieldsOf (m := M₁) p params auxList C ihs i fvs)
        (classFieldsOf (m := M₂) p params auxList C ihs i fvs)
  | _, [] => by unfold classFieldsOf; repeat' rel_step_b
  | i, fv :: fvs => by
    unfold classFieldsOf
    repeat' (first
      | rel_step_b | apply classFieldsOf_rel p params auxList C ihs (i + 1) fvs)

theorem classFieldsAgree_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (p : BlockShape md)
    (formerTys : List (Expr md)) (Ms : List (TargetMajor md)) (fvs : List (Expr md))
    (C : Key md) (E : List (NestCtorNf md)) :
    ∀ (i : Nat) (ks : List ClassField),
      X.R (classFieldsAgree o₁ env p formerTys Ms fvs C E i ks)
        (classFieldsAgree o₂ env p formerTys Ms fvs C E i ks)
  | _, [] => by unfold classFieldsAgree; repeat' rel_step_b
  | i, .ordinary :: ks => by
    unfold classFieldsAgree
    exact classFieldsAgree_rel h p formerTys Ms fvs C E (i + 1) ks
  | i, .recursive t _ :: ks => by
    unfold classFieldsAgree
    repeat' (first
      | rel_step_b
      | apply classFieldsAgree_rel h p formerTys Ms fvs C E (i + 1) ks
      | apply targetK53_rel h
      | refine MonadRelX.forIn' _ (fun _ _ => ?_) _ _)

theorem classCtorOf_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (p : BlockShape md)
    (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (c : Nat) (cA : ConstantVal md × Nat) :
    X.R (classCtorOf o₁ env p params auxList formerTys rd Ms c cA)
      (classCtorOf o₂ env p params auxList formerTys rd Ms c cA) := by
  unfold classCtorOf
  repeat' (first
    | rel_step_b | apply classMinorSlot_rel | apply classFieldsOf_rel
    | apply classFieldsAgree_rel h)

theorem classCtorsOf_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (p : BlockShape md)
    (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md)) (c : Nat) :
    ∀ cs : List (ConstantVal md × Nat),
      X.R (classCtorsOf o₁ env p params auxList formerTys rd Ms c cs)
        (classCtorsOf o₂ env p params auxList formerTys rd Ms c cs)
  | [] => by unfold classCtorsOf; repeat' rel_step_b
  | cA :: cs => by
    unfold classCtorsOf
    repeat' (first
      | rel_step_b | apply classCtorOf_rel h
      | apply classCtorsOf_rel h p params auxList formerTys rd Ms c cs)

theorem classesCtors_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (p : BlockShape md)
    (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md)) :
    ∀ (c : Nat) (Ns : List (TargetMajor md)),
      X.R (classesCtors o₁ env p params auxList formerTys rd Ms c Ns)
        (classesCtors o₂ env p params auxList formerTys rd Ms c Ns)
  | _, [] => by unfold classesCtors; repeat' rel_step_b
  | c, M :: rest => by
    unfold classesCtors
    repeat' (first
      | rel_step_b | apply classCtorsOf_rel h
      | apply classesCtors_rel h p params auxList formerTys rd Ms (c + 1) rest)

theorem classMajors_rel {fe : FEnv md} (h : OpsRelAt X fe.env o₁ o₂) (p : BlockShape md)
    (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs : List (Expr md)) :
    ∀ keys : List (ClassKey md),
      X.R (classMajors o₁ fe p ctorsAs pfvs keys) (classMajors o₂ fe p ctorsAs pfvs keys)
  | [] => by unfold classMajors; repeat' rel_step_b
  | key :: keys => by
    unfold classMajors
    repeat' (first
      | rel_step_b | apply targetMajorOf_rel | apply targetMajorPins_rel h
      | apply classMajors_rel h p ctorsAs pfvs keys)

theorem classesNfs_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (p : BlockShape md)
    (formerTys : List (Expr md)) (tbl : List (NestCtorNf md)) :
    ∀ Ms : List (TargetMajor md),
      X.R (classesNfs o₁ env p formerTys tbl Ms) (classesNfs o₂ env p formerTys tbl Ms)
  | [] => by unfold classesNfs; repeat' rel_step_b
  | M :: Ms => by
    unfold classesNfs
    repeat' (first
      | rel_step_b | apply targetMajorNfs_rel h
      | apply classesNfs_rel h p formerTys tbl Ms)

theorem classFormerTy_rel (fe : FEnv md) (cvTas : List (ConstantVal md)) (M : TargetMajor md) :
    X.R (classFormerTy (m := M₁) fe cvTas M) (classFormerTy (m := M₂) fe cvTas M) := by
  unfold classFormerTy
  repeat' rel_step_b

theorem classConstOk_rel {fe : FEnv md} (h : OpsRelAt X fe.env o₁ o₂) (cv : ConstantVal md) :
    X.R (classConstOk o₁ fe cv) (classConstOk o₂ fe cv) := by
  unfold classConstOk
  repeat' rel_step_b

theorem classRecTyOk_rel {fe : FEnv md} (h : OpsRelAt X fe.env o₁ o₂) (g : ClassGen md)
    (k : Nat) (rc : RecShape md) (cvRi : ConstantVal md) (c : Nat) :
    X.R (classRecTyOk o₁ fe g k rc cvRi c) (classRecTyOk o₂ fe g k rc cvRi c) := by
  unfold classRecTyOk
  repeat' (first
    | rel_step_b | apply checkConstantValF_rel h)

theorem classRecTysOk_rel {fe : FEnv md} (h : OpsRelAt X fe.env o₁ o₂) (g : ClassGen md)
    (k : Nat) :
    ∀ (rcs : List (RecShape md)) (cvs : List (ConstantVal md)) (cs : List Nat),
      X.R (classRecTysOk o₁ fe g k rcs cvs cs) (classRecTysOk o₂ fe g k rcs cvs cs)
  | rc :: rcs, cvRi :: cvs, c :: cs => by
    unfold classRecTysOk
    repeat' (first
      | rel_step_b | apply classRecTyOk_rel h
      | apply classRecTysOk_rel h g k rcs cvs cs)
  | [], [], [] => by unfold classRecTysOk; repeat' rel_step_b
  | [], [], _ :: _ => by unfold classRecTysOk; repeat' rel_step_b
  | [], _ :: _, _ => by unfold classRecTysOk; repeat' rel_step_b
  | _ :: _, [], _ => by unfold classRecTysOk; repeat' rel_step_b
  | _ :: _, _ :: _, [] => by unfold classRecTysOk; repeat' rel_step_b

theorem classRuleOk_rel {feR : FEnv md} (h : OpsRelAt X feR.env o₁ o₂) (w : StructWalkers md)
    (feT : FEnv md) (cvR : ConstantVal md) (pw : PropWhen) (n : Nat) (gen : Expr md) :
    X.R (classRuleOk o₁ w feT feR cvR pw n gen) (classRuleOk o₂ w feT feR cvR pw n gen) := by
  unfold classRuleOk
  repeat' rel_step_b

theorem classRulesOk_rel {feR : FEnv md} (h : OpsRelAt X feR.env o₁ o₂) (w : StructWalkers md)
    (feT : FEnv md) (g : ClassGen md) (recOf : Nat → Option (Key md)) (cvR : ConstantVal md)
    (pw : PropWhen) (c : Nat) :
    ∀ xs : List (ClassCtor md),
      X.R (classRulesOk o₁ w feT feR g recOf cvR pw c xs)
        (classRulesOk o₂ w feT feR g recOf cvR pw c xs)
  | [] => by unfold classRulesOk; repeat' rel_step_b
  | x :: xs => by
    unfold classRulesOk
    repeat' (first
      | rel_step_b | apply classRuleOk_rel h
      | apply classRulesOk_rel h w feT g recOf cvR pw c xs)

theorem classRecsRulesOk_rel {feR : FEnv md} (h : OpsRelAt X feR.env o₁ o₂)
    (w : StructWalkers md) (feT : FEnv md) (g : ClassGen md) (recOf : Nat → Option (Key md))
    (pw : PropWhen) :
    ∀ (cvs : List (ConstantVal md)) (cs : List Nat),
      X.R (classRecsRulesOk o₁ w feT feR g recOf pw cvs cs)
        (classRecsRulesOk o₂ w feT feR g recOf pw cvs cs)
  | cvG :: cvs, c :: cs => by
    unfold classRecsRulesOk
    repeat' (first
      | rel_step_b | apply classRulesOk_rel h
      | apply classRecsRulesOk_rel h w feT g recOf pw cvs cs)
  | [], _ => by unfold classRecsRulesOk; repeat' rel_step_b
  | _ :: _, [] => by unfold classRecsRulesOk; repeat' rel_step_b

theorem classStreamRecs_rel {fe : FEnv md} (h : OpsRelAt X fe.env o₁ o₂) :
    ∀ rcs : List (RecShape md),
      X.R (classStreamRecs o₁ fe rcs) (classStreamRecs o₂ fe rcs)
  | [] => by unfold classStreamRecs; repeat' rel_step_b
  | rc :: rcs => by
    unfold classStreamRecs
    repeat' (first
      | rel_step_b | apply checkConstantValF_rel h | apply classStreamRecs_rel h rcs)

theorem classKeyOf_rel {env : Env md} (h : OpsRelAt X env o₁ o₂) (nP : Nat)
    (params : List (Expr md)) (k : ClassKey md) :
    X.R (classKeyOf o₁ env nP params k) (classKeyOf o₂ env nP params k) := by
  unfold classKeyOf
  repeat' (first
    | rel_step_b | exact MonadRelX.mapM' _ (fun a => h.annotate nP a) _)

/-- `checkBlockClasses` hands `ops` to `classKeyOf` at `env₁` and to `classMajors`
at `fe₁.env` (the two coincide at every call site). -/
theorem checkBlockClasses_rel {fe₁ : FEnv md} {env₁ : Env md} (h₁ : OpsRelAt X env₁ o₁ o₂)
    (hF : OpsRelAt X fe₁.env o₁ o₂) (p : BlockShape md) (params : List (Expr md))
    (ctorsAs : List (List (ConstantVal md × Nat))) :
    X.R (checkBlockClasses o₁ fe₁ env₁ p params ctorsAs)
      (checkBlockClasses o₂ fe₁ env₁ p params ctorsAs) := by
  unfold checkBlockClasses
  repeat' (first
    | rel_step_b | apply classMajors_rel hF | apply computeAuxClasses_rel
    | apply checkAuxClassesMatch_rel
    | exact MonadRelX.mapM' _ (fun a => classKeyOf_rel h₁ _ _ a) _)

/-- `genRecCheck` with its two operation records related separately: the class
stages at `fe.env` (`so.opsAt fe`), the rule stage at the bare recursor
environment `classFeR p Ms' cvGs rd.recCls fe` it builds (`so.opsRuleR`). -/
theorem genRecCheck_rel_at {so₁ : ShadowOps md M₁} {so₂ : ShadowOps md M₂} {fe : FEnv md}
    {rd : ClassRead md} {p : BlockShape md}
    (hA : OpsRelAt X fe.env (so₁.opsAt fe) (so₂.opsAt fe))
    (hR : ∀ (Ms' : List (TargetMajor md)) (cvGs : List (ConstantVal md)),
      OpsRelAt X (classFeR p Ms' cvGs rd.recCls fe).env
        (so₁.opsRuleR (classFeR p Ms' cvGs rd.recCls fe))
        (so₂.opsRuleR (classFeR p Ms' cvGs rd.recCls fe)))
    (hF : X.R so₁.flush so₂.flush) (hW : so₁.walkers = so₂.walkers)
    (nestedBit singleCtorSubsingleton : Bool) (params : List (Expr md))
    (tbl : List (NestCtorNf md)) (Ms : List (TargetMajor md))
    (auxList : List (AuxClassEntry md)) (cvTas : List (ConstantVal md))
    (block : List (ConstantInfo md)) :
    X.R (genRecCheck so₁ fe p nestedBit singleCtorSubsingleton params tbl rd Ms auxList cvTas
        block)
      (genRecCheck so₂ fe p nestedBit singleCtorSubsingleton params tbl rd Ms auxList cvTas
        block) := by
  unfold genRecCheck
  rw [hW]
  repeat' (first
    | rel_step_b | exact hF | apply targetRecPins_rel
    | apply classStreamRecs_rel hA | apply classesNfs_rel hA | apply classesCtors_rel hA
    | apply classRecTysOk_rel hA | apply classRecsRulesOk_rel (hR _ _)
    | exact MonadRelX.mapM' _ (fun a => classFormerTy_rel _ _ a) _)

theorem genRecCheck_rel {so₁ : ShadowOps md M₁} {so₂ : ShadowOps md M₂}
    (hS : ShadowRel X so₁ so₂) (fe : FEnv md) (p : BlockShape md)
    (nestedBit singleCtorSubsingleton : Bool) (params : List (Expr md))
    (tbl : List (NestCtorNf md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (auxList : List (AuxClassEntry md)) (cvTas : List (ConstantVal md))
    (block : List (ConstantInfo md)) :
    X.R (genRecCheck so₁ fe p nestedBit singleCtorSubsingleton params tbl rd Ms auxList cvTas
        block)
      (genRecCheck so₂ fe p nestedBit singleCtorSubsingleton params tbl rd Ms auxList cvTas
        block) :=
  genRecCheck_rel_at (hS.opsAt fe) (fun _ _ => hS.opsRuleR _) hS.flush hS.walkers
    nestedBit singleCtorSubsingleton params tbl Ms auxList cvTas block

/-! ## `StreamRecs` -/

theorem streamRulesShape_rel (recName : Key md) :
    ∀ (rs : List (RecRule md)) (cs : List (ConstantVal md × Nat)),
      X.R (streamRulesShape (m := M₁) recName rs cs) (streamRulesShape (m := M₂) recName rs cs)
  | [], [] => by unfold streamRulesShape; repeat' rel_step_b
  | r :: rs, c :: cs => by
    unfold streamRulesShape
    repeat' (first
      | rel_step_b | apply streamRulesShape_rel recName rs cs)
  | [], _ :: _ => by unfold streamRulesShape; repeat' rel_step_b
  | _ :: _, [] => by unfold streamRulesShape; repeat' rel_step_b

theorem streamRuleBinds_rel (recName : Key md) (rP : Nat) (r : RecRule md) :
    X.R (streamRuleBinds (m := M₁) recName rP r) (streamRuleBinds (m := M₂) recName rP r) := by
  unfold streamRuleBinds
  repeat' rel_step_b

theorem streamRuleAgree_rel {feR : FEnv md} (h : OpsRelAt X feR.env o₁ o₂)
    (recName ctorName : Key md) (lps : List LevelParam) (s g : Expr md) :
    X.R (streamRuleAgree o₁ feR recName ctorName lps s g)
      (streamRuleAgree o₂ feR recName ctorName lps s g) := by
  unfold streamRuleAgree
  repeat' rel_step_b

theorem streamRulesCheck_rel {feR : FEnv md} (h : OpsRelAt X feR.env o₁ o₂) (recName : Key md)
    (lps : List LevelParam) (rP : Nat) :
    ∀ (rs : List (RecRule md)) (gs : List (Expr md)),
      X.R (streamRulesCheck o₁ feR recName lps rP rs gs)
        (streamRulesCheck o₂ feR recName lps rP rs gs)
  | r :: rs, g :: gs => by
    unfold streamRulesCheck
    repeat' (first
      | rel_step_b | apply streamRuleBinds_rel | apply streamRuleAgree_rel h
      | apply streamRulesCheck_rel h recName lps rP rs gs)
  | [], [] => by unfold streamRulesCheck; repeat' rel_step_b
  | [], _ :: _ => by unfold streamRulesCheck; repeat' rel_step_b
  | _ :: _, [] => by unfold streamRulesCheck; repeat' rel_step_b

theorem streamRecKCheck_rel (p : BlockShape md) (auxCount : Nat) (rc : RecShape md)
    (M : TargetMajor md) :
    X.R (streamRecKCheck (m := M₁) p auxCount rc M)
      (streamRecKCheck (m := M₂) p auxCount rc M) := by
  unfold streamRecKCheck
  repeat' (first
    | rel_step_b | refine MonadRelX.forIn' _ (fun _ _ => ?_) _ _)

theorem streamRecCheck_rel {feR : FEnv md} (h : OpsRelAt X feR.env o₁ o₂) (p : BlockShape md)
    (auxCount : Nat) (rc : RecShape md)
    (g : ConstantVal md × TargetMajor md × List (Expr md)) :
    X.R (streamRecCheck o₁ feR p auxCount rc g) (streamRecCheck o₂ feR p auxCount rc g) := by
  unfold streamRecCheck
  repeat' (first
    | rel_step_b | apply streamRulesShape_rel | apply streamRecKCheck_rel
    | apply streamRulesCheck_rel h)

theorem streamRecsCheck_rel {feR : FEnv md} (h : OpsRelAt X feR.env o₁ o₂) (p : BlockShape md)
    (auxCount : Nat) :
    ∀ (rcs : List (RecShape md)) (gs : List (ConstantVal md × TargetMajor md × List (Expr md))),
      X.R (streamRecsCheck o₁ feR p auxCount rcs gs) (streamRecsCheck o₂ feR p auxCount rcs gs)
  | rc :: rcs, g :: gs => by
    unfold streamRecsCheck
    repeat' (first
      | rel_step_b | apply streamRecCheck_rel h
      | apply streamRecsCheck_rel h p auxCount rcs gs)
  | [], [] => by unfold streamRecsCheck; repeat' rel_step_b
  | [], _ :: _ => by unfold streamRecsCheck; repeat' rel_step_b
  | _ :: _, [] => by unfold streamRecsCheck; repeat' rel_step_b

end Ix.Kernel

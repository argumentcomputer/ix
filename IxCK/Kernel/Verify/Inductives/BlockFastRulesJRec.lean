module

public import IxCK.Kernel.Verify.Inductives.BlockFastRulesJPos
public import IxCK.Kernel.Verify.CheckerF

set_option linter.unusedSimpArgs false

public section

/-!
# The classes and the generated recursor stage, transported to agreeing operations

The classes (`checkBlockClasses`) call the operations at the formers' environment, and the
generated recursor stage (`genRecCheck`, at `ShadowOps.ofOps`) at the constructors'
environment and at the rule-less recursors' environment (`classFeR`), which the stage itself
builds. The latter is closed whenever the former is: every generated recursor type passed
`classConstOk`'s free-variable test. So at operations that agree at every closed store, the
stage's run in `CheckM md`, its errors dropped, is its run in `SilentM md`.
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics

variable {md : Mode}

/-- A bind in the executed monad whose continuation, at every value the head returns, drops its
errors to the silent continuation. -/
theorem toSilent_bind_of_ok {α β : Type} {x : CheckM md α} {f : α → CheckM md β}
    {g : α → SilentM md β} (h : ∀ a, x = .ok a → toSilent (f a) = g a) :
    toSilent (x >>= f) = toSilent x >>= g := by
  cases x with
  | error e => rfl
  | ok a => exact h a rfl

/-! ## Stages without operations -/

theorem toSilent_targetOutsideInst (fe : FEnv md) (I : Key md) (us : List Level)
    (ds : List (Expr md)) :
    toSilent (targetOutsideInst (m := CheckM md) fe I us ds) =
      targetOutsideInst (m := SilentM md) fe I us ds := by
  unfold targetOutsideInst
  dsimp only
  repeat' split
  all_goals rfl

theorem toSilent_targetMajorOf (fe : FEnv md) (p : BlockShape md)
    (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs fvs : List (Expr md)) (mty : Expr md) :
    toSilent (targetMajorOf (m := CheckM md) fe p ctorsAs pfvs fvs mty) =
      targetMajorOf (m := SilentM md) fe p ctorsAs pfvs fvs mty := by
  unfold targetMajorOf
  dsimp only
  split
  · split
    · simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite, toSilent_unwrapOr]
    · repeat' split
      all_goals simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite,
        toSilent_unwrapOr, toSilent_liftFueled, toSilent_targetOutsideInst]
  · rfl

theorem toSilent_targetRecPins (p : BlockShape md) (block : List (ConstantInfo md)) :
    toSilent (targetRecPins (m := CheckM md) p block) = targetRecPins (m := SilentM md) p block := by
  unfold targetRecPins
  by_cases h1 : blockRecLpsOk p = true <;>
    simp only [h1, ↓reduceIte, Bool.false_eq_true] <;> try rfl
  by_cases h2 : blockRecNamesUnreserved p = true <;>
    simp only [h2, ↓reduceIte, Bool.false_eq_true] <;> try rfl
  by_cases h3 : blockRecNameSetOk { p with recs := p.recs.filter fun rc => rc.tgt < p.k } = true <;>
    simp only [h3, ↓reduceIte, Bool.false_eq_true] <;> try rfl
  by_cases h4 : ((p.recs.filter fun rc => rc.tgt < p.k).map (·.tgt) == List.range p.k) = true <;>
    simp only [h4, ↓reduceIte, Bool.false_eq_true] <;> try rfl
  by_cases h5 : blockRecLeanKeysOk p = true <;>
    simp only [h5, ↓reduceIte, Bool.false_eq_true] <;> try rfl
  by_cases h6 : (p.recs.map (·.cvR.name)).Nodup <;>
    simp only [h6, ↓reduceIte] <;> try rfl
  cases blockSplit block with
  | none => rfl
  | some q =>
    obtain ⟨cvTs, cs, rs⟩ := q
    by_cases h7 : (cvTs.length == p.k && rs.length == p.recs.length &&
        p.allCtors.map (·.1.name) == cs.map (·.1.name)) = true <;>
      simp only [h7, ↓reduceIte, Bool.false_eq_true] <;> rfl

theorem toSilent_classMinorSlot (rd : ClassRead md) (c : Nat) (C : Key md) :
    toSilent (classMinorSlot (m := CheckM md) rd c C) = classMinorSlot (m := SilentM md) rd c C := by
  unfold classMinorSlot
  dsimp only
  split <;> rfl

theorem toSilent_classFieldsOf (p : BlockShape md) (ctor : Key md) (ihs : List (Nat × Nat)) :
    ∀ (i : Nat) (fs : List (Expr md)),
      toSilent (classFieldsOf (m := CheckM md) p ctor ihs i fs) =
        classFieldsOf (m := SilentM md) p ctor ihs i fs
  | _, [] => rfl
  | i, f :: fs => by
    unfold classFieldsOf
    dsimp only
    split <;> simp only [toSilent_bind, toSilent_pure, toSilent_throw,
      toSilent_classFieldsOf p ctor ihs (i + 1) fs]

theorem toSilent_classFormerTy (fe : FEnv md) (cvTas : List (ConstantVal md))
    (M : TargetMajor md) :
    toSilent (classFormerTy (m := CheckM md) fe cvTas M) = classFormerTy (m := SilentM md) fe cvTas M := by
  unfold classFormerTy
  split
  · rfl
  · split <;> rfl

theorem toSilent_checkTgtRulesFire (find? : Key md → Option (ConstantInfo md))
    (resolves : Expr md → Bool) (p : BlockShape md) :
    ∀ (i : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md))),
      toSilent (checkTgtRulesFire (m := CheckM md) find? resolves p i out) =
        checkTgtRulesFire (m := SilentM md) find? resolves p i out
  | _, [] => rfl
  | i, (cv, M, rhss) :: rest => by
    unfold checkTgtRulesFire
    simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite,
      toSilent_checkTgtRulesFire find? resolves p (i + 1) rest]

theorem toSilent_checkStoredRec (find? : Key md → Option (ConstantInfo md)) (p : BlockShape md)
    (rd : ClassRead md) (lets : Bool) (i : Nat)
    (stored : ConstantVal md × Nat × Nat × List (RecRule md))
    (gen : ConstantVal md × TargetMajor md × List (Expr md)) :
    toSilent (checkStoredRec (m := CheckM md) find? p rd lets i stored gen) =
      checkStoredRec (m := SilentM md) find? p rd lets i stored gen := by
  rcases stored with ⟨cvS, _, _, rulesS⟩
  rcases gen with ⟨cvG, M, rhssG⟩
  unfold checkStoredRec
  dsimp only
  cases (cvS.name == cvG.name && cvS.levelParams == cvG.levelParams) with
  | false => rfl
  | true =>
    cases (rulesS.length == rhssG.length && rulesS.length == M.ctors.length &&
        (rulesS.zip M.ctors).all fun x => x.fst.ctor == x.snd.fst.name && x.fst.nfields == x.snd.snd) with
    | false => rfl
    | true =>
      cases kShapeOk find? (p.rulePrefixAt i) M with
      | false => rfl
      | true =>
      cases storedRecShape p rd i M with
      | none => rfl
      | some sh =>
        dsimp only
        generalize Semantics.leanRecEq find? cvG.levelParams { sh with lets } cvG.type rhssG
          cvS.type (rulesS.map (·.rhs)) = res
        rcases res with (_ | _ | _) | ⟨ty, rhss⟩
        · rfl
        · rfl
        · rfl
        · dsimp only
          cases M.member.isNone <;>
          cases (auxMajorRead p i M.nPc cvG.levelParams ty ==
              auxMajorRead p i M.nPc cvG.levelParams cvG.type) <;>
          cases lets <;>
          cases (M.member.isSome && checkStoredLets find? p rd M.ctors cvS.type
              (rulesS.map (·.rhs))) <;> rfl

theorem toSilent_checkStoredRecsFrom (find? : Key md → Option (ConstantInfo md))
    (p : BlockShape md) (rd : ClassRead md) (lets : Bool) :
    ∀ (i : Nat) (ss : List (ConstantVal md × Nat × Nat × List (RecRule md)))
      (gs : List (ConstantVal md × TargetMajor md × List (Expr md))),
      toSilent (checkStoredRecsFrom (m := CheckM md) find? p rd lets i ss gs) =
        checkStoredRecsFrom (m := SilentM md) find? p rd lets i ss gs
  | _, [], [] => rfl
  | _, [], _ :: _ => rfl
  | _, _ :: _, [] => rfl
  | i, s :: ss, g :: gs => by
    unfold checkStoredRecsFrom
    simp only [toSilent_bind, toSilent_pure, toSilent_checkStoredRec,
      toSilent_checkStoredRecsFrom find? p rd lets (i + 1) ss gs]

theorem toSilent_checkStoredRecs (find? : Key md → Option (ConstantInfo md)) (p : BlockShape md)
    (rd : ClassRead md) (block : List (ConstantInfo md))
    (out : List (ConstantVal md × TargetMajor md × List (Expr md))) :
    toSilent (checkStoredRecs (m := CheckM md) find? p rd block out) =
      checkStoredRecs (m := SilentM md) find? p rd block out := by
  unfold checkStoredRecs
  split
  · exact toSilent_checkStoredRecsFrom find? p rd _ 0 _ out
  · rfl

theorem toSilent_checkBlockTables (p : BlockShape md) :
    ∀ (l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level))
      (env : Env md),
      toSilent (checkBlockTables (m := CheckM md) p l env) =
        checkBlockTables (m := SilentM md) p l env
  | [], _ => rfl
  | (ms, ctorsA, sortss, s) :: rest, env => by
    unfold checkBlockTables
    split
    · simp only [toSilent_bind, toSilent_ite, toSilent_pure, toSilent_checkStructProjTable,
        toSilent_checkBlockTables p rest]
    · simp only [toSilent_bind, toSilent_pure, toSilent_checkBlockTables p rest]

/-! ## The classes -/

section Classes

variable {G : CheckerOps md (CheckM md)} {ops : CheckerOps md (SilentM md)} {env : Env md}

theorem toSilent_targetParamsDefEqAt (hA : OpsAgreeAt G ops env) (d : Nat)
    (absM : Expr md → Expr md) (pfvs : List (Expr md)) :
    ∀ as bs : List (Expr md),
      toSilent (targetParamsDefEq G env d absM pfvs as bs) =
        targetParamsDefEq ops env d absM pfvs as bs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    unfold targetParamsDefEq
    simp only [toSilent_bind, toSilent_pure, toSilent_ite, hA.inferType, hA.isDefEq,
      toSilent_targetParamsDefEqAt hA d absM pfvs as bs]

theorem toSilent_targetClassMatchAt (hA : OpsAgreeAt G ops env) (p : BlockShape md)
    (formerTys pfvs : List (Expr md)) (us : List Level) (ds : List (Expr md))
    (lvls : List Level) (eds : List (Expr md)) :
    toSilent (targetClassMatch G env p formerTys pfvs us ds lvls eds) =
      targetClassMatch ops env p formerTys pfvs us ds lvls eds := by
  unfold targetClassMatch
  simp only [toSilent_bind, toSilent_pure, toSilent_ite, toSilent_targetParamsDefEqAt hA]

theorem toSilent_targetMajorNfsAt (hA : OpsAgreeAt G ops env) (p : BlockShape md)
    (formerTys pfvs : List (Expr md)) (us : List Level) (ds : List (Expr md))
    (ctors : List (ConstantVal md × Nat)) :
    ∀ l : List (NestCtorNf md),
      toSilent (targetMajorNfs G env p formerTys pfvs us ds ctors l) =
        targetMajorNfs ops env p formerTys pfvs us ds ctors l
  | [] => rfl
  | e :: es => by
    unfold targetMajorNfs
    simp only [toSilent_bind, toSilent_pure, toSilent_ite, toSilent_targetClassMatchAt hA,
      toSilent_targetMajorNfsAt hA p formerTys pfvs us ds ctors es]

theorem toSilent_targetK53At (hA : OpsAgreeAt G ops env) (p : BlockShape md)
    (formerTys : List (Expr md)) (Mc : TargetMajor md) (tele : List (Expr md × BinderMeta))
    (majDom f : Expr md) :
    toSilent (targetK53 G env p formerTys Mc tele majDom f) =
      targetK53 ops env p formerTys Mc tele majDom f := by
  unfold targetK53
  split
  · rfl
  · split
    · rfl
    · split
      · split
        · exact toSilent_targetClassMatchAt hA _ _ _ _ _ _ _
        · rfl
      · rfl

theorem toSilent_classNodesAgreeAt (hA : OpsAgreeAt G ops env) (p : BlockShape md)
    (formerTys : List (Expr md)) (Mc : TargetMajor md) (tele : List (Expr md × BinderMeta))
    (leaf : Expr md) (fvs : List (Expr md)) (i : Nat) (ctor : Key md) :
    ∀ l : List (NestCtorNf md),
      toSilent (classNodesAgree G env p formerTys Mc tele leaf fvs i ctor l) =
        classNodesAgree ops env p formerTys Mc tele leaf fvs i ctor l
  | [] => rfl
  | e :: es => by
    unfold classNodesAgree
    split
    · simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite,
        toSilent_targetK53At hA, toSilent_classNodesAgreeAt hA p formerTys Mc tele leaf fvs i ctor es]
    · rfl

theorem toSilent_classFieldsAgreeAt (hA : OpsAgreeAt G ops env) (p : BlockShape md)
    (formerTys : List (Expr md)) (Ms : List (TargetMajor md)) (fvs : List (Expr md))
    (ctor : Key md) (E : List (NestCtorNf md)) :
    ∀ (i : Nat) (ks : List ClassField),
      toSilent (classFieldsAgree G env p formerTys Ms fvs ctor E i ks) =
        classFieldsAgree ops env p formerTys Ms fvs ctor E i ks
  | _, [] => rfl
  | i, .ordinary :: ks => by
    unfold classFieldsAgree
    exact toSilent_classFieldsAgreeAt hA p formerTys Ms fvs ctor E (i + 1) ks
  | i, .recursive t tele :: ks => by
    unfold classFieldsAgree
    simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite, toSilent_unwrapOr,
      toSilent_classNodesAgreeAt hA,
      toSilent_classFieldsAgreeAt hA p formerTys Ms fvs ctor E (i + 1) ks]

theorem toSilent_classCtorOfAt (hA : OpsAgreeAt G ops env) (p : BlockShape md)
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md)) (c : Nat)
    (cA : ConstantVal md × Nat) :
    toSilent (classCtorOf G env p formerTys rd Ms c cA) =
      classCtorOf ops env p formerTys rd Ms c cA := by
  unfold classCtorOf
  simp only [toSilent_bind, toSilent_pure, toSilent_unwrapOr, toSilent_classMinorSlot,
    toSilent_classFieldsOf, toSilent_classFieldsAgreeAt hA]

theorem toSilent_classCtorsOfAt (hA : OpsAgreeAt G ops env) (p : BlockShape md)
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md)) (c : Nat) :
    ∀ cs : List (ConstantVal md × Nat),
      toSilent (classCtorsOf G env p formerTys rd Ms c cs) =
        classCtorsOf ops env p formerTys rd Ms c cs
  | [] => rfl
  | cA :: cs => by
    unfold classCtorsOf
    simp only [toSilent_bind, toSilent_pure, toSilent_classCtorOfAt hA,
      toSilent_classCtorsOfAt hA p formerTys rd Ms c cs]

theorem toSilent_classesCtorsAt (hA : OpsAgreeAt G ops env) (p : BlockShape md)
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md)) :
    ∀ (c : Nat) (l : List (TargetMajor md)),
      toSilent (classesCtors G env p formerTys rd Ms c l) =
        classesCtors ops env p formerTys rd Ms c l
  | _, [] => rfl
  | c, M :: rest => by
    unfold classesCtors
    simp only [toSilent_bind, toSilent_pure, toSilent_classCtorsOfAt hA,
      toSilent_classesCtorsAt hA p formerTys rd Ms (c + 1) rest]

theorem toSilent_classesNfsAt (hA : OpsAgreeAt G ops env) (p : BlockShape md)
    (formerTys : List (Expr md)) (tbl : List (NestCtorNf md)) :
    ∀ l : List (TargetMajor md),
      toSilent (classesNfs G env p formerTys tbl l) = classesNfs ops env p formerTys tbl l
  | [] => rfl
  | M :: Ms => by
    unfold classesNfs
    simp only [toSilent_bind, toSilent_pure, toSilent_targetMajorNfsAt hA,
      toSilent_classesNfsAt hA p formerTys tbl Ms]

theorem toSilent_targetPinTysAt (hA : OpsAgreeAt G ops env) (d : Nat) :
    ∀ l : List (Expr md), toSilent (targetPinTys G env d l) = targetPinTys ops env d l
  | [] => rfl
  | x :: xs => by
    unfold targetPinTys
    simp only [toSilent_bind, hA.inferType, toSilent_targetPinTysAt hA d xs]

theorem toSilent_targetMajorPinsAt (hA : OpsAgreeAt G ops env) (rP : Nat) (M : TargetMajor md) :
    toSilent (targetMajorPins G env rP M) = targetMajorPins ops env rP M := by
  unfold targetMajorPins
  split
  · simp only [toSilent_bind, toSilent_pure, hA.inferType, toSilent_targetPinTysAt hA]
  · rfl

theorem toSilent_classMajorsAt {fe : FEnv md} (hA : OpsAgreeAt G ops fe.env) (p : BlockShape md)
    (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs : List (Expr md)) :
    ∀ keys : List (ClassKey md),
      toSilent (classMajors G fe p ctorsAs pfvs keys) = classMajors ops fe p ctorsAs pfvs keys
  | [] => rfl
  | key :: keys => by
    unfold classMajors
    simp only [toSilent_bind, toSilent_pure, toSilent_targetMajorOf,
      toSilent_targetMajorPinsAt hA, toSilent_classMajorsAt hA p ctorsAs pfvs keys]

theorem toSilent_classKeyOfAt (hA : OpsAgreeAt G ops env) (nP : Nat) (params : List (Expr md))
    (k : ClassKey md) :
    toSilent (classKeyOf G env nP params k) = classKeyOf ops env nP params k := by
  unfold classKeyOf
  simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite, toSilent_mapM,
    hA.annotate]

theorem toSilent_checkBlockClassesAt {fe₁ : FEnv md} (hA : OpsAgreeAt G ops env)
    (hA' : OpsAgreeAt G ops fe₁.env) (p : BlockShape md) (params : List (Expr md))
    (ctorsAs : List (List (ConstantVal md × Nat))) :
    toSilent (checkBlockClasses G fe₁ env p params ctorsAs) =
      checkBlockClasses ops fe₁ env p params ctorsAs := by
  unfold checkBlockClasses
  simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite, toSilent_unwrapOr,
    toSilent_mapM, toSilent_classKeyOfAt hA, toSilent_classMajorsAt hA']

end Classes

/-! ## The generated recursor stage -/

section Rec

variable {G : CheckerOps md (CheckM md)} {ops : CheckerOps md (SilentM md)}

theorem toSilent_checkConstantValFAt {fe : FEnv md} (hA : OpsAgreeAt G ops fe.env)
    (cv : ConstantVal md) :
    toSilent (checkConstantValF G fe cv) = checkConstantValF ops fe cv := by
  unfold checkConstantValF
  simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite, hA.annotate,
    hA.inferType, hA.ensureSort]

theorem toSilent_classStreamRecsAt {fe : FEnv md} (hA : OpsAgreeAt G ops fe.env) :
    ∀ l : List (RecShape md), toSilent (classStreamRecs G fe l) = classStreamRecs ops fe l
  | [] => rfl
  | rc :: rcs => by
    unfold classStreamRecs
    simp only [toSilent_bind, toSilent_pure, toSilent_checkConstantValFAt hA,
      toSilent_classStreamRecsAt hA rcs]

theorem toSilent_classConstOkAt {fe : FEnv md} (hA : OpsAgreeAt G ops fe.env)
    (cv : ConstantVal md) :
    toSilent (classConstOk G fe cv) = classConstOk ops fe cv := by
  unfold classConstOk
  simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite, hA.inferType,
    hA.ensureSort]

theorem toSilent_classRecTyOkAt {fe : FEnv md} (hA : OpsAgreeAt G ops fe.env) (g : ClassGen md)
    (k : Nat) (rc : RecShape md) (cvRi : ConstantVal md) (c : Nat) :
    toSilent (classRecTyOk G fe g k rc cvRi c) = classRecTyOk ops fe g k rc cvRi c := by
  unfold classRecTyOk
  simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite, toSilent_unwrapOr,
    toSilent_classConstOkAt hA, hA.isDefEq]

theorem toSilent_classRecTysOkAt {fe : FEnv md} (hA : OpsAgreeAt G ops fe.env) (g : ClassGen md)
    (k : Nat) :
    ∀ (rcs : List (RecShape md)) (cvs : List (ConstantVal md)) (cs : List Nat),
      toSilent (classRecTysOk G fe g k rcs cvs cs) = classRecTysOk ops fe g k rcs cvs cs
  | rc :: rcs, cvRi :: cvs, c :: cs => by
    unfold classRecTysOk
    simp only [toSilent_bind, toSilent_pure, toSilent_classRecTyOkAt hA,
      toSilent_classRecTysOkAt hA g k rcs cvs cs]
  | [], [], [] => rfl
  | [], [], _ :: _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl

theorem toSilent_classRuleDatumOkAt {E : Env md} (hA : OpsAgreeAt G ops E) (pw : PropWhen)
    (rP : Nat) (rest ty : Expr md) :
    toSilent (classRuleDatumOk G E pw rP rest ty) = classRuleDatumOk ops E pw rP rest ty := by
  unfold classRuleDatumOk
  split
  · exact toSilent_pure _
  · cases rest.lamPw <;>
      simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite, hA.inferType,
        hA.ensureSort]

theorem toSilent_classRuleOkAt {feR : FEnv md} (hA : OpsAgreeAt G ops feR.env)
    (w : StructWalkers md) (feT : FEnv md) (cvR : ConstantVal md) (pw : PropWhen) (rP n : Nat)
    (gen : Expr md) :
    toSilent (classRuleOk G w feT feR cvR pw rP n gen) =
      classRuleOk ops w feT feR cvR pw rP n gen := by
  unfold classRuleOk
  simp only [toSilent_bind, toSilent_pure, toSilent_throw, toSilent_ite, toSilent_unwrapOr,
    hA.inferType, toSilent_classRuleDatumOkAt hA]

theorem toSilent_classRulesOkAt {feR : FEnv md} (hA : OpsAgreeAt G ops feR.env)
    (w : StructWalkers md) (feT : FEnv md) (g : ClassGen md) (recOf : Nat → Option (Key md))
    (cvR : ConstantVal md) (pw : PropWhen) (c : Nat) :
    ∀ xs : List (ClassCtor md),
      toSilent (classRulesOk G w feT feR g recOf cvR pw c xs) =
        classRulesOk ops w feT feR g recOf cvR pw c xs
  | [] => rfl
  | x :: xs => by
    unfold classRulesOk
    simp only [toSilent_bind, toSilent_pure, toSilent_unwrapOr, toSilent_classRuleOkAt hA,
      toSilent_classRulesOkAt hA w feT g recOf cvR pw c xs]

theorem toSilent_classRecsRulesOkAt {feR : FEnv md} (hA : OpsAgreeAt G ops feR.env)
    (w : StructWalkers md) (feT : FEnv md) (g : ClassGen md) (recOf : Nat → Option (Key md))
    (pw : PropWhen) :
    ∀ (cvs : List (ConstantVal md)) (cs : List Nat),
      toSilent (classRecsRulesOk G w feT feR g recOf pw cvs cs) =
        classRecsRulesOk ops w feT feR g recOf pw cvs cs
  | cvG :: cvs, c :: cs => by
    unfold classRecsRulesOk
    simp only [toSilent_bind, toSilent_pure, toSilent_classRulesOkAt hA,
      toSilent_classRecsRulesOkAt hA w feT g recOf pw cvs cs]
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

end Rec

end Ix.Kernel

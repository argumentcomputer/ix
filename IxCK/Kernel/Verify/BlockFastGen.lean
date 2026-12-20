module

public import IxCK.Kernel.Verify.BlockFastRules
public import IxCK.Kernel.Checker.BlockFastGen
public import IxCK.Kernel.Verify.CheckerF

public section

/-!
# The generated recursor stage's first-order copy equals the stage

`checkBlockRecFO_eq`: `checkBlockRecFO (mkTrieOfEnv env₂) natOps …`
(`IxCK/Kernel/Checker/BlockFastGen.lean`) is `checkBlockRec (blockFastOps natOps) env₂ …`, built
from the equalities of its parts.
-/

namespace Ix.Kernel.BlockFast

open Ix.Kernel

variable {md : Mode}

/-- Splits the first-order side's `match`es and `if`s one at a time, reducing the stage's binds
at each branch. -/
local macro "ssplit" : tactic =>
  `(tactic| repeat' (first
    | rfl
    | (split <;> try simp_all only [silentM_bind_eq, silentM_pure_eq, silentM_throw_eq,
        silentM_throw_bind, silentM_pure_bind, Bool.not_eq_true', Bool.false_eq_true, ↓reduceIte,
        ite_not_bool, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_true, Bool.not_false,
        Decidable.not_not, not_false_eq_true, not_true_eq_false, bne])))

/-! ## The recursor pins -/

theorem ownRecsFO_eq (k : Nat) :
    ∀ rcs : List (RecShape md), ownRecsFO k rcs = rcs.filter fun rc => rc.tgt < k
  | [] => rfl
  | rc :: rcs => by
    rw [ownRecsFO, List.filter_cons, ownRecsFO_eq k rcs]
    by_cases h : rc.tgt < k <;> simp [h]

theorem recTgtsRangeFO_eq :
    ∀ (rcs : List (RecShape md)) (i n : Nat),
      recTgtsRangeFO rcs i n = (rcs.map (·.tgt) == List.range' i n)
  | [], _, 0 => rfl
  | [], _, _ + 1 => rfl
  | _ :: _, _, 0 => rfl
  | rc :: rcs, i, n + 1 => by
    rw [recTgtsRangeFO, List.map_cons, List.range'_succ, List.cons_beq_cons,
      recTgtsRangeFO_eq rcs (i + 1) n]

theorem recNamesFO_eq : ∀ rcs : List (RecShape md), recNamesFO rcs = rcs.map (·.cvR.name)
  | [] => rfl
  | rc :: rcs => by rw [recNamesFO, recNamesFO_eq rcs, List.map_cons]

theorem ctorEntryNamesFO_eq :
    ∀ cs : List (ConstantVal md × Nat × Nat), ctorEntryNamesFO cs = cs.map (·.1.name)
  | [] => rfl
  | c :: cs => by rw [ctorEntryNamesFO, ctorEntryNamesFO_eq cs, List.map_cons]

theorem ctorNamesFO_allCtors (p : BlockShape md) :
    ctorNamesFO p.members = p.allCtors.map (·.1.name) := ctorNamesFO_eq _

theorem targetRecPinsFO_eq (p : BlockShape md) (block : List (ConstantInfo md)) :
    targetRecPinsFO p block = targetRecPins (m := SilentM md) p block := by
  unfold targetRecPinsFO targetRecPins
  dsimp only
  rw [ownRecsFO_eq, recTgtsRangeFO_eq, recNamesFO_eq, keyListNodupFO_eq, blockSplitFO_eq,
    ← List.range_eq_range']
  simp only [ctorEntryNamesFO_eq, keyListEqFO_eq, ctorNamesFO_allCtors, natBeq_eq_beq]
  cases blockRecLpsOk p <;> try rfl
  cases blockRecNamesUnreserved p <;> try rfl
  cases blockRecNameSetOk { p with recs := p.recs.filter fun rc => decide (rc.tgt < p.k) } <;>
    try rfl
  cases (List.map (·.tgt) (p.recs.filter fun rc => decide (rc.tgt < p.k)) == List.range p.k) <;>
    try rfl
  cases blockRecLeanKeysOk p <;> try rfl
  by_cases hN : (p.recs.map (·.cvR.name)).Nodup
  · simp only [hN, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases blockSplit block with _ | ⟨cvTs, cs, rs⟩
    · rfl
    · dsimp only
      cases (cvTs.length == p.k && rs.length == p.recs.length &&
          p.allCtors.map (·.1.name) == cs.map (·.1.name)) <;> rfl
  · simp only [hN, decide_false, Bool.not_false, ↓reduceIte]
    rfl

/-! ## Matching a class against a recorded instantiation -/

theorem targetAbsFO_eq (names : List (Key md)) (lvls : List Level) (holes : List (Expr md)) :
    ∀ e : Expr md, targetAbsFO names lvls holes e = targetAbs names lvls holes e := by
  intro e
  induction e with
  | const n us =>
    simp only [targetAbsFO, targetAbs, keyIndexOfFO_eq]
    cases us == lvls with
    | false => rfl
    | true =>
      cases names.findIdx? (· == n) <;> rfl
  | app a b iha ihb => simp only [targetAbsFO, targetAbs, iha, ihb]
  | lam ty body m iht ihb => simp only [targetAbsFO, targetAbs, iht, ihb]
  | forallE ty body m iht ihb => simp only [targetAbsFO, targetAbs, iht, ihb]
  | letE ty v body l iht ihv ihb => simp only [targetAbsFO, targetAbs, iht, ihv, ihb]
  | proj s i e ih => simp only [targetAbsFO, targetAbs, ih]
  | bvar _ | fvar _ _ | sort _ | lit _ => rfl

theorem targetHolesFO_eq (formerTys : List (Expr md)) (base : Nat) :
    ∀ t n, targetHolesFO formerTys base t n =
      (List.range' t n).map fun t => (.fvar (base + t) (formerTys.getD t default) : Expr md)
  | _, 0 => rfl
  | t, n + 1 => by
    rw [targetHolesFO, List.range'_succ, List.map_cons, targetHolesFO_eq formerTys base (t + 1) n]

section WithNatOps
variable (natOps : Bool)

theorem targetParamsDefEqFO_eq (env : Env md) (d : Nat) (names : List (Key md))
    (lvls : List Level) (holes : List (Expr md)) (pfvs : List (Expr md)) :
    ∀ as bs : List (Expr md),
      targetParamsDefEqFO (mkTrieOfEnv env) natOps d names lvls holes pfvs as bs =
        targetParamsDefEq (fastOpsSilentNat natOps fastCheckFuel false) env d
          (targetAbs names lvls holes) pfvs as bs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    rw [targetParamsDefEqFO, targetParamsDefEq]
    simp only [bvarBoundFO_eq, Expr.bvarB_eq, Expr.fvarB_eq, targetAbsFO_eq,
      canonParamsFO_eq, exprEqFO_eq, fo_inferType natOps,
      fo_isDefEq natOps, targetParamsDefEqFO_eq env d names lvls holes pfvs as bs]
    ssplit

theorem targetClassMatchFO_eq (env : Env md) (p : BlockShape md) (formerTys pfvs : List (Expr md))
    (us : List Level) (ds : List (Expr md)) (lvls : List Level) (eds : List (Expr md)) :
    targetClassMatchFO (mkTrieOfEnv env) natOps p formerTys pfvs us ds lvls eds =
      targetClassMatch (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys pfvs us ds
        lvls eds := by
  unfold targetClassMatchFO targetClassMatch targetHoles
  simp only [memberNamesFO_eq, blockLpsFO_eq, levelParamsToLevels_eq, targetHolesFO_eq,
    ← List.range_eq_range', targetParamsDefEqFO_eq natOps]
  ssplit

theorem ctorsHasFO_eq (C : Key md) :
    ∀ cs : List (ConstantVal md × Nat), ctorsHasFO C cs = cs.any (·.1.name == C)
  | [] => rfl
  | c :: cs => by rw [ctorsHasFO, ctorsHasFO_eq C cs, List.any_cons]

theorem targetMajorNfsFO_eq (env : Env md) (p : BlockShape md) (formerTys pfvs : List (Expr md))
    (us : List Level) (ds : List (Expr md)) (ctors : List (ConstantVal md × Nat)) :
    ∀ es : List (NestCtorNf md),
      targetMajorNfsFO (mkTrieOfEnv env) natOps p formerTys pfvs us ds ctors es =
        targetMajorNfs (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys pfvs us ds
          ctors es
  | [] => rfl
  | e :: es => by
    rw [targetMajorNfsFO, targetMajorNfs, targetMajorNfsFO_eq env p formerTys pfvs us ds ctors es]
    simp only [ctorsHasFO_eq, targetClassMatchFO_eq natOps]
    ssplit

theorem classesNfsFO_eq (env : Env md) (p : BlockShape md) (formerTys : List (Expr md))
    (tbl : List (NestCtorNf md)) :
    ∀ Ms : List (TargetMajor md),
      classesNfsFO (mkTrieOfEnv env) natOps p formerTys tbl Ms =
        classesNfs (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys tbl Ms
  | [] => rfl
  | M :: Ms => by
    rw [classesNfsFO, classesNfs, targetMajorNfsFO_eq natOps, classesNfsFO_eq env p formerTys tbl Ms]
    ssplit

end WithNatOps

/-! ## Node agreement -/

theorem eraseFVarTysFO_eq : ∀ e : Expr md, eraseFVarTysFO e = e.eraseFVarTys := by
  intro e
  unfold Expr.eraseFVarTys
  induction e with
  | fvar i ty => rfl
  | app a b iha ihb => simp only [eraseFVarTysFO, Expr.replaceFVars, iha, ihb]
  | lam ty body m iht ihb => simp only [eraseFVarTysFO, Expr.replaceFVars, iht, ihb]
  | forallE ty body m iht ihb => simp only [eraseFVarTysFO, Expr.replaceFVars, iht, ihb]
  | letE ty v body l iht ihv ihb => simp only [eraseFVarTysFO, Expr.replaceFVars, iht, ihv, ihb]
  | proj s i e ih => simp only [eraseFVarTysFO, Expr.replaceFVars, ih]
  | bvar _ | sort _ | const _ _ | lit _ => rfl

theorem eraseListFO_eq : ∀ es : List (Expr md), eraseListFO es = es.map Expr.eraseFVarTys
  | [] => rfl
  | e :: es => by rw [eraseListFO, eraseFVarTysFO_eq, eraseListFO_eq es, List.map_cons]

theorem teleErasedEqFO_eq :
    ∀ as bs : List (Expr md × BinderMeta),
      teleErasedEqFO as bs =
        (as.map (fun b => (b.1.eraseFVarTys, b.2)) == bs.map (fun b => (b.1.eraseFVarTys, b.2)))
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    rw [teleErasedEqFO, List.map_cons, List.map_cons, List.cons_beq_cons, teleErasedEqFO_eq as bs,
      eraseFVarTysFO_eq, eraseFVarTysFO_eq, exprEqFO_eq, binderMetaEqFO_eq]
    rfl

section WithNatOps2
variable (natOps : Bool)

theorem targetK53FO_eq (env : Env md) (p : BlockShape md) (formerTys : List (Expr md))
    (Mc : TargetMajor md) (tele : List (Expr md × BinderMeta)) (majDom f : Expr md) :
    targetK53FO (mkTrieOfEnv env) natOps p formerTys Mc tele majDom f =
      targetK53 (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys Mc tele majDom f := by
  unfold targetK53FO targetK53
  simp only [stripPisFO_eq, teleErasedEqFO_eq, natBeq_eq_beq, exprListEqFO_eq, eraseListFO_eq,
    nestOccFO_eq, memberNamesFO_eq, targetClassMatchFO_eq natOps, bne]
  ssplit

theorem classNodesAgreeFO_eq (env : Env md) (p : BlockShape md) (formerTys : List (Expr md))
    (Mc : TargetMajor md) (tele : List (Expr md × BinderMeta)) (leaf : Expr md)
    (fvs : List (Expr md)) (i : Nat) (ctor : Key md) :
    ∀ es : List (NestCtorNf md),
      classNodesAgreeFO (mkTrieOfEnv env) natOps p formerTys Mc tele leaf fvs i es =
        classNodesAgree (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys Mc tele leaf
          fvs i ctor es
  | [] => rfl
  | e :: es => by
    rw [classNodesAgreeFO, classNodesAgree]
    simp only [targetPiDomsWithFO_eq, targetK53FO_eq natOps,
      classNodesAgreeFO_eq env p formerTys Mc tele leaf fvs i ctor es]
    ssplit

theorem classFieldsAgreeFO_eq (env : Env md) (p : BlockShape md) (formerTys : List (Expr md))
    (Ms : List (TargetMajor md)) (fvs : List (Expr md)) (ctor : Key md) (E : List (NestCtorNf md)) :
    ∀ (i : Nat) (ks : List ClassField),
      classFieldsAgreeFO (mkTrieOfEnv env) natOps p formerTys Ms fvs E i ks =
        classFieldsAgree (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys Ms fvs ctor
          E i ks
  | _, [] => rfl
  | i, .ordinary :: ks => by
    rw [classFieldsAgreeFO, classFieldsAgree, classFieldsAgreeFO_eq env p formerTys Ms fvs ctor E]
  | i, .recursive t tele :: ks => by
    rw [classFieldsAgreeFO, classFieldsAgree]
    simp only [stripPisFO_eq, silentM_unwrapOr_eq, classNodesAgreeFO_eq natOps env p formerTys _ _ _
      fvs i ctor, classFieldsAgreeFO_eq env p formerTys Ms fvs ctor E (i + 1) ks]
    ssplit

theorem classCtorOfFO_eq (env : Env md) (p : BlockShape md) (formerTys : List (Expr md))
    (rd : ClassRead md) (Ms : List (TargetMajor md)) (c : Nat) (cA : ConstantVal md × Nat) :
    classCtorOfFO (mkTrieOfEnv env) natOps p formerTys rd Ms c cA =
      classCtorOf (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys rd Ms c cA := by
  unfold classCtorOfFO classCtorOf
  simp only [nfsOfCtorFO_eq, silentM_unwrapOr_eq, classMinorSlotFO_eq, openPisAtFvarsFO_eq,
    memberNamesFO_eq, classFieldsOfFO_eq p cA.1.name, classFieldsAgreeFO_eq natOps env p formerTys
      Ms _ cA.1.name, instPisWithFO_eq, targetCtorAtFO_eq]
  ssplit

theorem classCtorsOfFO_eq (env : Env md) (p : BlockShape md) (formerTys : List (Expr md))
    (rd : ClassRead md) (Ms : List (TargetMajor md)) (c : Nat) :
    ∀ cs : List (ConstantVal md × Nat),
      classCtorsOfFO (mkTrieOfEnv env) natOps p formerTys rd Ms c cs =
        classCtorsOf (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys rd Ms c cs
  | [] => rfl
  | cA :: cs => by
    rw [classCtorsOfFO, classCtorsOf, classCtorOfFO_eq natOps,
      classCtorsOfFO_eq env p formerTys rd Ms c cs]
    ssplit

theorem classesCtorsFO_eq (env : Env md) (p : BlockShape md) (formerTys : List (Expr md))
    (rd : ClassRead md) (Ms : List (TargetMajor md)) :
    ∀ (c : Nat) (rest : List (TargetMajor md)),
      classesCtorsFO (mkTrieOfEnv env) natOps p formerTys rd Ms c rest =
        classesCtors (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys rd Ms c rest
  | _, [] => rfl
  | c, M :: rest => by
    rw [classesCtorsFO, classesCtors, classCtorsOfFO_eq natOps,
      classesCtorsFO_eq env p formerTys rd Ms (c + 1) rest]
    ssplit

/-! ## The recursor types -/

theorem classStreamRecsFO_eq (env : Env md) :
    ∀ rcs : List (RecShape md),
      classStreamRecsFO (mkTrieOfEnv env) natOps rcs =
        classStreamRecs (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env) rcs
  | [] => rfl
  | rc :: rcs => by
    rw [classStreamRecsFO, classStreamRecs, checkConstantValF_eq, ← checkConstantValFast_eq natOps,
      classStreamRecsFO_eq env rcs]
    ssplit

theorem classConstOkFO_eq (env : Env md) (cv : ConstantVal md) :
    classConstOkFO (mkTrieOfEnv env) natOps cv =
      classConstOk (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env) cv := by
  have hag := mkTrieOfEnv_agree env
  unfold classConstOkFO classConstOk
  simp only [hag, mkFEnv_find?, mkFEnv_env, keyListContainsFO_eq, keyIsProjFnShapeFO_eq,
    natListNodupFO_eq, looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq,
    constsResolveIdx_eq hag, fo_inferType natOps, fo_ensureSort natOps, constsResolveF_eq]
  cases (env.find? cv.name).isSome <;> try rfl
  cases reservedBasisNames.contains cv.name <;> try rfl
  cases cv.name.isProjFnShape <;> try rfl
  cases LevelParam.nodup cv.levelParams <;> try rfl
  cases Expr.looseBVarsBounded 0 cv.type <;> try rfl
  cases cv.type.hasFvar <;> try rfl
  cases Expr.allLevelParamsDefined cv.levelParams cv.type <;> try rfl
  cases Expr.constsResolve env cv.type <;> try rfl
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_bind_eq]
  ssplit

theorem classRecTyOkFO_eq (env : Env md) (g : ClassGen md) (k : Nat) (rc : RecShape md)
    (cvRi : ConstantVal md) (c : Nat) :
    classRecTyOkFO (mkTrieOfEnv env) natOps g k rc cvRi c =
      classRecTyOk (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env) g k rc cvRi c := by
  unfold classRecTyOkFO classRecTyOk
  simp only [classGenRecTyFO_eq, silentM_unwrapOr_eq, classConstOkFO_eq natOps, mkFEnv_env,
    fo_isDefEq natOps]
  ssplit

theorem classRecTysOkFO_eq (env : Env md) (g : ClassGen md) (k : Nat) :
    ∀ (rcs : List (RecShape md)) (cvs : List (ConstantVal md)) (cs : List Nat),
      classRecTysOkFO (mkTrieOfEnv env) natOps g k rcs cvs cs =
        classRecTysOk (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env) g k rcs cvs cs
  | rc :: rcs, cvRi :: cvs, c :: cs => by
    rw [classRecTysOkFO, classRecTysOk, classRecTyOkFO_eq natOps,
      classRecTysOkFO_eq env g k rcs cvs cs]
    ssplit
  | [], [], [] => rfl
  | [], [], _ :: _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl

/-! ## The stage -/

theorem genRecCheckFO_eq (env₂ : Env md) (p : BlockShape md) (nestedBit : Bool)
    (params : List (Expr md)) (tbl : List (NestCtorNf md)) (rd : ClassRead md)
    (Ms : List (TargetMajor md)) (cvTas : List (ConstantVal md)) (block : List (ConstantInfo md)) :
    genRecCheckFO (mkTrieOfEnv env₂) natOps p nestedBit params tbl rd Ms cvTas block =
      genRecCheck (ShadowOps.ofOps (fastOpsSilentNat natOps fastCheckFuel false)) (mkFEnv env₂) p
        nestedBit params tbl rd Ms cvTas block := by
  unfold genRecCheckFO genRecCheck ShadowOps.ofOps
  simp only [targetRecPinsFO_eq, classStreamRecsFO_eq natOps, anyOutsideFO_eq, cvTypesFO_eq,
    mkFEnv_env, classesNfsFO_eq natOps, classesCtorsFO_eq natOps, minorCountFO_eq, lengthsSumFO_eq,
    classFormerTysFO_eq (mkTrieOfEnv_agree env₂), silentM_unwrapOr_eq, classRecTysOkFO_eq natOps,
    prefixBindersFO_eq, classRecsRulesOkFO_eq natOps env₂]
  ssplit

theorem checkBlockRecFO_eq (env₂ : Env md) (p : BlockParts md) (nested : Bool)
    (params : List (Expr md)) (tbl : List (NestCtorNf md)) (rd : ClassRead md)
    (Ms : List (TargetMajor md)) (block : List (ConstantInfo md)) (cvTas : List (ConstantVal md)) :
    checkBlockRecFO (mkTrieOfEnv env₂) natOps p nested params tbl rd Ms block cvTas =
      checkBlockRec (fastOpsSilentNat natOps fastCheckFuel false) env₂ p nested params tbl rd Ms
        block cvTas := by
  unfold checkBlockRecFO checkBlockRec
  rw [genRecCheckFO_eq natOps, silentM_bind_eq]
  cases genRecCheck (ShadowOps.ofOps (fastOpsSilentNat natOps fastCheckFuel false)) (mkFEnv env₂)
      p.toBlockShape nested params tbl rd Ms cvTas block with
  | error u => cases u; rfl
  | ok out =>
    dsimp only
    rw [checkTgtRulesFireFO_eq (mkTrieOfEnv_agree env₂), silentM_bind_eq]
    cases checkTgtRulesFire (m := SilentM md) env₂.find? (·.constsResolve env₂) p.toBlockShape 0
        out with
    | error u => cases u; rfl
    | ok _ => rfl

end WithNatOps2

end Ix.Kernel.BlockFast

module

public import IxCK.Kernel.Verify.ProjSlots
public import IxCK.Kernel.Inductives.BlockInstall
public import IxCK.Kernel.Rules.Rel
import IxCK.Kernel.Verify.Inductives.BlockWF
import IxCK.Kernel.Verify.ExceptBind
import IxCK.Kernel.Verify.Extend.Inversions
import IxCK.Kernel.Verify.Shift

public section

/-!
# Stage (b)'s record

`RecTyEntry`: one recursor's type as checked against its MAJOR member —
the checked constant, the member's former and its parameter domains, the
major at the index binders, the conclusion's sort.  The stage record
`RecStage` hands it out per recursor in its member set `memR` (empty at
the generated stage, `recStage_of_gen`).
-/

namespace Ix.Kernel

variable {md : Mode}


local syntax "close_throw" term : tactic
local macro_rules
  | `(tactic| close_throw $h:term) =>
    `(tactic| first
        | exact nomatch $h
        | exact absurd $h (by
            simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
            exact fun hh => nomatch hh)
        | exact absurd $h
            (by simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]))

/-! ## Stage (b): one recursor's TYPE -/

/-- **Stage (b) at ONE recursor**.  `ri` is the recursor's position in the block, `rc` its
record, and `(cvRi, nIdx, u)` the entry the stage returns for it: the
CHECKED constant, the member's index count and the conclusion's
sort. -/
structure RecTyEntry (ops : CheckerOps md (CheckM md)) (env : (Env md)) (p : (BlockShape md))
    (nested : Bool) (cvTas : List (ConstantVal md)) (ri : Nat) (rc : (RecShape md))
    (cvRi : (ConstantVal md)) (nIdx : Nat) (u : Level) : Type where
  /-- the member the recursor's major names -/
  ms : (MemberShape md)
  /-- that member's checked type former -/
  cvTa : (ConstantVal md)
  /-- the recursor type's `mI + 1` openers and its conclusion -/
  fvs : List (Expr md)
  concl : (Expr md)
  /-- the former's `nP` parameter openers and the rest of its type -/
  tfvs : List (Expr md)
  trest : (Expr md)
  /-- the MAJOR's opener -/
  maj : (Expr md)
  /-- the conclusion's inferred type -/
  sty : (Expr md)
  hms : p.members[p.recTgtAt ri]? = some ms
  hcvTa : cvTas[p.recTgtAt ri]? = some cvTa
  hcv : checkConstantVal ops env rc.cvR = .ok cvRi
  hnIdx : nIdx = ms.nIdx
  /-- the prefix starts with the block's parameters (nothing is counted
  after them: a motive is a parameter like any other) -/
  hroom : p.nP ≤ p.rulePrefixAt ri
  hmI : p.majorIdxAt ri = p.rulePrefixAt ri + ms.nIdx
  hopen : openPisAtFvars (p.majorIdxAt ri + 1) cvRi.type 0 = some (fvs, concl)
  hopenT : openPisAtFvars p.nP cvTa.type 0 = some (tfvs, trest)
  htfvs : tfvs.length = p.nP
  /-- the parameter domains, binder by binder, against the former's -/
  hparams : ∀ l, l < p.nP →
    ops.isDefEq env p.nP ((tfvs.map Expr.fvarTypeD).getD l default)
      (((fvs.take p.nP).map Expr.fvarTypeD).getD l default) = .ok true
  hmaj : fvs[p.majorIdxAt ri]? = some maj
  hmajFn : (Expr.fvarTypeD maj).getAppFn = Expr.const ms.cvT.name (p.lps.map .param)
  hmajLen : (Expr.fvarTypeD maj).getAppArgs.length = p.nP + ms.nIdx
  hmajParams : (Expr.fvarTypeD maj).getAppArgs.take p.nP = fvs.take p.nP
  hmajIdx : (Expr.fvarTypeD maj).getAppArgs.drop p.nP
    = (fvs.drop (p.rulePrefixAt ri)).take ms.nIdx
  hsty : ops.inferType env (p.majorIdxAt ri + 1) concl = .ok sty
  hu : ops.ensureSort env (p.majorIdxAt ri + 1) sty = .ok u
  /-- the elimination restriction's per-recursor half -/
  hsmall : blockLargeElimAllowed p nested = true ∨
    ops.isDefEq env (p.majorIdxAt ri + 1) sty (.sort .zero) = .ok true

namespace RecTyEntry

variable {ops : CheckerOps md (CheckM md)} {env : (Env md)} {p : (BlockShape md)} {nested : Bool} {cvTas : List (ConstantVal md)}
  {ri : Nat} {rc : (RecShape md)} {cvRi : (ConstantVal md)} {nIdx : Nat} {u : Level}

end RecTyEntry

/-- **A checked constant's facts** — what every consumer of a recursor
type's check reads, whichever check stored it: `checkConstantVal` (the
stream's type, annotated: `checkConstantVal_checked`) or `classConstOk`
(the GENERATED type, stored as generated: the generated stage's
`classConstOk_inv`).  `cv0` is the constant checked, `cv` the stored
one: the name guards, the stored type closed, its levels declared, its
constants resolved, its inference sorted, and no `.proj` node at an
empty table slot. -/
structure ConstChecked (ops : CheckerOps md (CheckM md)) (env : (Env md)) (cv0 cv : (ConstantVal md)) :
    Prop where
  name : cv.name = cv0.name
  lps : cv.levelParams = cv0.levelParams
  fresh : env.find? cv0.name = none
  unreserved : reservedBasisNames.contains cv0.name = false
  notProjShape : cv0.name.isProjFnShape = false
  nodup : LevelParam.nodup cv0.levelParams = true
  bounded : cv.type.looseBVarsBounded 0 = true
  noFvar : cv.type.hasFvar = false
  lpsDef : cv.type.allLevelParamsDefined cv.levelParams = true
  resolves : cv.type.constsResolve env = true
  sorted : ∃ stype u, ops.inferType env 0 cv.type = .ok stype ∧
    ops.ensureSort env 0 stype = .ok u
  noProj : ∀ (T : Key md) (i : Nat), env.findProj? T i = none → Expr.NoProjAt T i cv.type

/-- **Stage (b) at ONE recursor, at ANY major**: the part
of `RecTyEntry` that does not name the major's inductive — the checked
constant, the prefix and the major's position, the recursor type's
openers, the conclusion's sort and the elimination half.  A nested
block's auxiliary recursor (an OUTSIDE major, a container) has it with
`nIdx` the container's index count. -/
structure RecTyGen (ops : CheckerOps md (CheckM md)) (env : (Env md)) (p : (BlockShape md))
    (nested : Bool) (ri : Nat) (rc : (RecShape md)) (cvRi : (ConstantVal md)) (nIdx : Nat) (u : Level) :
    Type where
  fvs : List (Expr md)
  concl : (Expr md)
  maj : (Expr md)
  sty : (Expr md)
  /-- the constant checked: the record's own, or (a generated recursor)
  one under the record's name and level parameters -/
  cv0 : (ConstantVal md)
  hcv0 : cv0.name = rc.cvR.name ∧ cv0.levelParams = rc.cvR.levelParams
  hcv : ConstChecked ops env cv0 cvRi
  hroom : p.nP ≤ p.rulePrefixAt ri
  hmI' : p.majorIdxAt ri = p.rulePrefixAt ri + nIdx
  hopen : openPisAtFvars (p.majorIdxAt ri + 1) cvRi.type 0 = some (fvs, concl)
  hmaj : fvs[p.majorIdxAt ri]? = some maj
  /-- the conclusion's type, derived: the generated run infers only the whole
  type, at depth `0`, so the opened conclusion's typing is the derivation's -/
  hsty : Rules.Infer env .full (p.majorIdxAt ri + 1) concl sty
  hu : Rules.Red env (p.majorIdxAt ri + 1) sty (.sort u)
  /-- the conclusion is a variable applied to a spine, the variable's type a
  telescope of the spine's length ending in `Sort u`: whatever infers the
  conclusion, the type is that sort -/
  hconcl : ∃ (k : Nat) (T : Expr md) (as : List (Expr md)) (bs : List ((Expr md) × BinderMeta)),
    concl = Expr.mkAppN (.fvar k T) as ∧ T.stripPis as.length = some (bs, .sort u)
  hsmall : blockLargeElimAllowed p nested = true ∨
    Rules.DefEq env (p.majorIdxAt ri + 1) sty (.sort .zero)

namespace RecTyGen

variable {ops : CheckerOps md (CheckM md)} {env : (Env md)} {p : (BlockShape md)} {nested : Bool}
  {ri : Nat} {rc : (RecShape md)} {cvRi : (ConstantVal md)} {nIdx : Nat} {u : Level}

theorem nP_le (E : RecTyGen ops env p nested ri rc cvRi nIdx u) :
    p.nP ≤ p.rulePrefixAt ri := E.hroom

theorem mI_eq (E : RecTyGen ops env p nested ri rc cvRi nIdx u) :
    p.majorIdxAt ri = p.rulePrefixAt ri + nIdx := E.hmI'

theorem name_eq (E : RecTyGen ops env p nested ri rc cvRi nIdx u) :
    cvRi.name = rc.cvR.name := E.hcv.name.trans E.hcv0.1

theorem lps_eq (E : RecTyGen ops env p nested ri rc cvRi nIdx u) :
    cvRi.levelParams = rc.cvR.levelParams := E.hcv.lps.trans E.hcv0.2

end RecTyGen

end Ix.Kernel

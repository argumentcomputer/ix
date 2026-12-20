module

public import IxCK.Kernel.Checker.BlockFastRules
public import IxCK.Kernel.Checker.Indexed

@[expose] public section

/-!
# First-order uniform installer: the generated recursor stage

A concrete `SilentM md` copy of `checkBlockRec` and `genRecCheck`
(`IxCK/Kernel/Inductives/BlockTail.lean`, `IxCK/Kernel/Inductives/GenRec.lean`) at the
constructors' environment: the recursor pins, the stream's recursor types checked, the
elimination guard, every class's table entries and constructors with node agreement, the
generated recursor types checked and compared, then the rules (`classRecsRulesOkFO`,
`IxCK/Kernel/Checker/BlockFastRules.lean`) and the rule guard.  Every core call before the rules
takes the constructors' environment's trie; the rules' core calls take that trie with the rule-less
recursors overlaid.
The equalities are in `IxCK/Kernel/Verify/BlockFastGen.lean`.
-/

namespace Ix.Kernel

variable {md : Mode}

/-! ## Key lists -/

/-- First-order `xs.Nodup` on keys. -/
def keyListNodupFO : List (Key md) → Bool
  | [] => true
  | k :: ks => !keyListContainsFO ks k && keyListNodupFO ks

/-- First-order `cs.map (·.1.name)`. -/
def ctorNamesOfFO : List (ConstantVal md × Nat) → List (Key md)
  | [] => []
  | c :: rest => c.1.name :: ctorNamesOfFO rest

/-- First-order `p.allCtors.map (·.1.name)`. -/
def ctorNamesFO : List (MemberShape md) → List (Key md)
  | [] => []
  | ms :: rest => ctorNamesOfFO ms.ctors ++ ctorNamesFO rest

/-! ## The recursor pins -/

/-- First-order `recs.filter (·.tgt < k)`. -/
def ownRecsFO (k : Nat) : List (RecShape md) → List (RecShape md)
  | [] => []
  | rc :: rcs => if rc.tgt < k then rc :: ownRecsFO k rcs else ownRecsFO k rcs

/-- First-order `recs.map (·.tgt) == List.range' i n`. -/
def recTgtsRangeFO : List (RecShape md) → Nat → Nat → Bool
  | [], _, 0 => true
  | rc :: rcs, i, n + 1 => rc.tgt == i && recTgtsRangeFO rcs (i + 1) n
  | [], _, _ + 1 => false
  | _ :: _, _, 0 => false

/-- First-order `recs.map (·.cvR.name)`. -/
def recNamesFO : List (RecShape md) → List (Key md)
  | [] => []
  | rc :: rcs => rc.cvR.name :: recNamesFO rcs

/-- First-order `cs.map (·.1.name)`. -/
def ctorEntryNamesFO : List (ConstantVal md × Nat × Nat) → List (Key md)
  | [] => []
  | c :: cs => c.1.name :: ctorEntryNamesFO cs

/-- First-order `targetRecPins p block`. -/
def targetRecPinsFO (p : BlockShape md) (block : List (ConstantInfo md)) : SilentM md Unit :=
  if !blockRecLpsOk p then .error ()
  else if !blockRecNamesUnreserved p then .error ()
  else
    let own := ownRecsFO p.k p.recs
    if !blockRecNameSetOk { p with recs := own } then .error ()
    else if !recTgtsRangeFO own 0 p.k then .error ()
    else if !blockRecLeanKeysOk p then .error ()
    else if !keyListNodupFO (recNamesFO p.recs) then .error ()
    else
      match blockSplitFO block with
      | some (cvTs, cs, rs) =>
        if !(Nat.beq cvTs.length p.k && Nat.beq rs.length p.recs.length &&
            keyListEqFO (ctorNamesFO p.members) (ctorEntryNamesFO cs)) then .error ()
        else .ok ()
      | none => .error ()

/-! ## Matching a class against a recorded instantiation -/

/-- First-order `targetAbs names lvls holes`, the member index read by `keyIndexOfFO`. -/
def targetAbsFO (names : List (Key md)) (lvls : List Level) (holes : List (Expr md)) :
    Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i ty
  | .sort u => .sort u
  | .lit l => .lit l
  | .const n us =>
    if us == lvls then
      match keyIndexOfFO n names 0 with
      | some t => holes.getD t (.const n us)
      | none => .const n us
    else .const n us
  | .app a b => .app (targetAbsFO names lvls holes a) (targetAbsFO names lvls holes b)
  | .lam ty body bm => .lam (targetAbsFO names lvls holes ty) (targetAbsFO names lvls holes body) bm
  | .forallE ty body bm =>
    .forallE (targetAbsFO names lvls holes ty) (targetAbsFO names lvls holes body) bm
  | .letE ty v body nd =>
    .letE (targetAbsFO names lvls holes ty) (targetAbsFO names lvls holes v)
      (targetAbsFO names lvls holes body) nd
  | .proj s i e => .proj s i (targetAbsFO names lvls holes e)

/-- First-order `(List.range' t n).map fun t => .fvar (base + t) (formerTys.getD t default)`. -/
def targetHolesFO (formerTys : List (Expr md)) (base : Nat) : Nat → Nat → List (Expr md)
  | _, 0 => []
  | t, n + 1 => .fvar (base + t) (formerTys.getD t default) :: targetHolesFO formerTys base (t + 1) n

/-- First-order `targetParamsDefEq` at the lookup of `trie`, the member abstraction
`targetAbsFO names lvls holes`. -/
def targetParamsDefEqFO (trie : FinalTrie md) (natOps : Bool) (d : Nat) (names : List (Key md))
    (lvls : List Level) (holes : List (Expr md)) (pfvs : List (Expr md)) :
    List (Expr md) → List (Expr md) → SilentM md Bool
  | [], [] => .ok true
  | a :: as, b :: bs =>
    if bvarBoundFO a == 0 && bvarBoundFO b == 0 &&
        a.fvarRange ≤ pfvs.length && b.fvarRange ≤ pfvs.length then
      let a' := targetAbsFO names lvls holes (canonParamsFO pfvs a)
      let b' := targetAbsFO names lvls holes (canonParamsFO pfvs b)
      if exprEqFO a' b' then targetParamsDefEqFO trie natOps d names lvls holes pfvs as bs
      else
        match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) d a' with
        | .error _ => .error ()
        | .ok _ =>
          match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) d b' with
          | .error _ => .error ()
          | .ok _ =>
            match isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) d a' b' with
            | .error _ => .error ()
            | .ok true => targetParamsDefEqFO trie natOps d names lvls holes pfvs as bs
            | .ok false => .ok false
    else .ok false
  | [], _ :: _ => .ok false
  | _ :: _, [] => .ok false

/-- First-order `targetClassMatch` at the lookup of `trie`. -/
def targetClassMatchFO (trie : FinalTrie md) (natOps : Bool) (p : BlockShape md)
    (formerTys pfvs : List (Expr md)) (us : List Level) (ds : List (Expr md)) (lvls : List Level)
    (eds : List (Expr md)) : SilentM md Bool :=
  if !(Level.isEquivList us lvls == some true) then .ok false
  else
    targetParamsDefEqFO trie natOps (pfvs.length + formerTys.length) (memberNamesFO p.members)
      (levelParamsToLevels (blockLpsFO p.members))
      (targetHolesFO formerTys pfvs.length 0 formerTys.length) pfvs ds eds

/-- First-order `ctors.any (·.1.name == C)`. -/
def ctorsHasFO (C : Key md) : List (ConstantVal md × Nat) → Bool
  | [] => false
  | c :: cs => c.1.name == C || ctorsHasFO C cs

/-- First-order `targetMajorNfs` at the lookup of `trie`. -/
def targetMajorNfsFO (trie : FinalTrie md) (natOps : Bool) (p : BlockShape md)
    (formerTys pfvs : List (Expr md)) (us : List Level) (ds : List (Expr md))
    (ctors : List (ConstantVal md × Nat)) : List (NestCtorNf md) → SilentM md (List (NestCtorNf md))
  | [] => .ok []
  | e :: es =>
    match targetMajorNfsFO trie natOps p formerTys pfvs us ds ctors es with
    | .error _ => .error ()
    | .ok rest =>
      if ctorsHasFO e.ctor ctors then
        match targetClassMatchFO trie natOps p formerTys pfvs us ds e.lvls e.ds with
        | .error _ => .error ()
        | .ok true => .ok (e :: rest)
        | .ok false => .ok rest
      else .ok rest

/-- First-order `classesNfs` at the lookup of `trie`. -/
def classesNfsFO (trie : FinalTrie md) (natOps : Bool) (p : BlockShape md)
    (formerTys : List (Expr md)) (tbl : List (NestCtorNf md)) :
    List (TargetMajor md) → SilentM md (List (TargetMajor md))
  | [] => .ok []
  | M :: Ms =>
    match targetMajorNfsFO trie natOps p formerTys M.pfvs M.lvls M.ds M.ctors tbl with
    | .error _ => .error ()
    | .ok es =>
      match classesNfsFO trie natOps p formerTys tbl Ms with
      | .error _ => .error ()
      | .ok rest => .ok ({ M with nfs := es } :: rest)

/-! ## Node agreement -/

/-- First-order `e.replaceFVars fun i => some (.fvar i (.sort .zero))`. -/
def eraseFVarTysFO : Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar i _ => .fvar i (.sort .zero)
  | .sort u => .sort u
  | .const n us => .const n us
  | .app a b => .app (eraseFVarTysFO a) (eraseFVarTysFO b)
  | .lam ty body m => .lam (eraseFVarTysFO ty) (eraseFVarTysFO body) m
  | .forallE ty body m => .forallE (eraseFVarTysFO ty) (eraseFVarTysFO body) m
  | .letE ty v body l => .letE (eraseFVarTysFO ty) (eraseFVarTysFO v) (eraseFVarTysFO body) l
  | .lit l => .lit l
  | .proj s i e => .proj s i (eraseFVarTysFO e)

/-- First-order `es.map Expr.eraseFVarTys`. -/
def eraseListFO : List (Expr md) → List (Expr md)
  | [] => []
  | e :: es => eraseFVarTysFO e :: eraseListFO es

/-- First-order `as.map (fun b => (b.1.eraseFVarTys, b.2)) == bs.map (fun b => (b.1.eraseFVarTys, b.2))`. -/
def teleErasedEqFO : List (Expr md × BinderMeta) → List (Expr md × BinderMeta) → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    exprEqFO (eraseFVarTysFO a.1) (eraseFVarTysFO b.1) && binderMetaEqFO a.2 b.2 && teleErasedEqFO as bs
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- First-order `targetK53` at the lookup of `trie`. -/
def targetK53FO (trie : FinalTrie md) (natOps : Bool) (p : BlockShape md)
    (formerTys : List (Expr md)) (Mc : TargetMajor md) (tele : List (Expr md × BinderMeta))
    (majDom f : Expr md) : SilentM md Bool :=
  match stripPisFO tele.length f with
  | none => .ok false
  | some q =>
    if !teleErasedEqFO q.1 tele then .ok false
    else
      match q.2.getAppFn, majDom.getAppFn with
      | .const I' us', .const I _ =>
        if I' == I && Nat.beq q.2.getAppArgs.length majDom.getAppArgs.length &&
            exprListEqFO (eraseListFO (q.2.getAppArgs.drop Mc.nPc))
              (eraseListFO (majDom.getAppArgs.drop Mc.nPc)) &&
            nestOccFO (memberNamesFO p.members) 0 0
              (Expr.mkAppN (.const I' us') (q.2.getAppArgs.take Mc.nPc)) then
          targetClassMatchFO trie natOps p formerTys Mc.pfvs Mc.lvls Mc.ds us'
            (q.2.getAppArgs.take Mc.nPc)
        else .ok false
      | _, _ => .ok false

/-- First-order `classNodesAgree` at the lookup of `trie`. -/
def classNodesAgreeFO (trie : FinalTrie md) (natOps : Bool) (p : BlockShape md)
    (formerTys : List (Expr md)) (Mc : TargetMajor md) (tele : List (Expr md × BinderMeta))
    (leaf : Expr md) (fvs : List (Expr md)) (i : Nat) : List (NestCtorNf md) → SilentM md Unit
  | [] => .ok ()
  | e :: es =>
    match ((targetPiDomsWithFO fvs e.ty).getD [])[i]? with
    | none => .error ()
    | some f =>
      match targetK53FO trie natOps p formerTys Mc tele leaf f with
      | .error _ => .error ()
      | .ok false => .error ()
      | .ok true => classNodesAgreeFO trie natOps p formerTys Mc tele leaf fvs i es

/-- First-order `classFieldsAgree` at the lookup of `trie`. -/
def classFieldsAgreeFO (trie : FinalTrie md) (natOps : Bool) (p : BlockShape md)
    (formerTys : List (Expr md)) (Ms : List (TargetMajor md)) (fvs : List (Expr md))
    (E : List (NestCtorNf md)) : Nat → List ClassField → SilentM md Unit
  | _, [] => .ok ()
  | i, .ordinary :: ks => classFieldsAgreeFO trie natOps p formerTys Ms fvs E (i + 1) ks
  | i, .recursive t tele :: ks =>
    match stripPisFO tele (fvs.getD i default).fvarTypeD with
    | none => .error ()
    | some q =>
      if !classLeafAt (Ms.getD t default) q.2 then .error ()
      else
        match classNodesAgreeFO trie natOps p formerTys (Ms.getD t default) q.1 q.2 fvs i E with
        | .error _ => .error ()
        | .ok _ => classFieldsAgreeFO trie natOps p formerTys Ms fvs E (i + 1) ks

/-- First-order `classCtorOf` at the lookup of `trie`. -/
def classCtorOfFO (trie : FinalTrie md) (natOps : Bool) (p : BlockShape md)
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md)) (c : Nat)
    (cA : ConstantVal md × Nat) : SilentM md (ClassCtor md) :=
  let E := nfsOfCtorFO cA.1.name (Ms.getD c default).nfs
  match E.head? with
  | none => .error ()
  | some e0 =>
    match classMinorSlotFO rd c cA.1.name with
    | .error _ => .error ()
    | .ok sl =>
      match openPisAtFvarsFO cA.2 e0.ty (p.nP + p.k) with
      | none => .error ()
      | some q =>
        match classFieldsOfFO (memberNamesFO p.members) sl.2 0 q.1 with
        | .error _ => .error ()
        | .ok kinds =>
          match classFieldsAgreeFO trie natOps p formerTys Ms q.1 E 0 kinds with
          | .error _ => .error ()
          | .ok _ =>
            let M := Ms.getD c default
            match instPisWithFO M.ds (targetCtorAtFO M cA.1) with
            | none => .error ()
            | some tyD => .ok ⟨cA.1, cA.2, kinds, tyD, e0.ty⟩

/-- First-order `classCtorsOf` at the lookup of `trie`. -/
def classCtorsOfFO (trie : FinalTrie md) (natOps : Bool) (p : BlockShape md)
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md)) (c : Nat) :
    List (ConstantVal md × Nat) → SilentM md (List (ClassCtor md))
  | [] => .ok []
  | cA :: cs =>
    match classCtorOfFO trie natOps p formerTys rd Ms c cA with
    | .error _ => .error ()
    | .ok x =>
      match classCtorsOfFO trie natOps p formerTys rd Ms c cs with
      | .error _ => .error ()
      | .ok xs => .ok (x :: xs)

/-- First-order `classesCtors` at the lookup of `trie`. -/
def classesCtorsFO (trie : FinalTrie md) (natOps : Bool) (p : BlockShape md)
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md)) :
    Nat → List (TargetMajor md) → SilentM md (List (List (ClassCtor md)))
  | _, [] => .ok []
  | c, M :: rest =>
    match classCtorsOfFO trie natOps p formerTys rd Ms c M.ctors with
    | .error _ => .error ()
    | .ok xs =>
      match classesCtorsFO trie natOps p formerTys rd Ms (c + 1) rest with
      | .error _ => .error ()
      | .ok xss => .ok (xs :: xss)

/-! ## The recursor types -/

/-- First-order `classStreamRecs` at the lookup of `trie`. -/
def classStreamRecsFO (trie : FinalTrie md) (natOps : Bool) :
    List (RecShape md) → SilentM md (List (ConstantVal md))
  | [] => .ok []
  | rc :: rcs =>
    match checkConstantValFast trie rc.cvR natOps with
    | .error _ => .error ()
    | .ok cv =>
      match classStreamRecsFO trie natOps rcs with
      | .error _ => .error ()
      | .ok cvs => .ok (cv :: cvs)

/-- First-order `classConstOk` at the lookup of `trie`. -/
def classConstOkFO (trie : FinalTrie md) (natOps : Bool) (cv : ConstantVal md) :
    SilentM md (ConstantVal md) :=
  if (indexedFind? trie 0 cv.name).isSome then .error ()
  else if keyListContainsFO reservedBasisNames cv.name then .error ()
  else if keyIsProjFnShapeFO cv.name then .error ()
  else if !natListNodupFO cv.levelParams then .error ()
  else if !looseBVarsBoundedFO 0 cv.type then .error ()
  else if hasFvarFO cv.type then .error ()
  else if !exprAllLevelParamsDefinedFO cv.levelParams cv.type then .error ()
  else if !constsResolveIdx trie 0 cv.type then .error ()
  else
    match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 cv.type with
    | .error _ => .error ()
    | .ok stype =>
      match ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 stype with
      | .error _ => .error ()
      | .ok _ => .ok cv

/-- First-order `classRecTyOk` at the lookup of `trie`. -/
def classRecTyOkFO (trie : FinalTrie md) (natOps : Bool) (g : ClassGen md) (k : Nat)
    (rc : RecShape md) (cvRi : ConstantVal md) (c : Nat) : SilentM md (ConstantVal md) :=
  let ci := g.cls.getD c default
  if !(rc.tgt == ci.member.getD k) then .error ()
  else if !(rc.rP == g.nP + g.slots.length && rc.mI == rc.rP + ci.nIdx) then .error ()
  else
    match classGenRecTyFO g c with
    | none => .error ()
    | some gty =>
      match classConstOkFO trie natOps { rc.cvR with type := gty } with
      | .error _ => .error ()
      | .ok cvG =>
        match isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 cvRi.type cvG.type with
        | .error _ => .error ()
        | .ok false => .error ()
        | .ok true => .ok cvG

/-- First-order `classRecTysOk` at the lookup of `trie`. -/
def classRecTysOkFO (trie : FinalTrie md) (natOps : Bool) (g : ClassGen md) (k : Nat) :
    List (RecShape md) → List (ConstantVal md) → List Nat → SilentM md (List (ConstantVal md))
  | rc :: rcs, cvRi :: cvs, c :: cs =>
    match classRecTyOkFO trie natOps g k rc cvRi c with
    | .error _ => .error ()
    | .ok x =>
      match classRecTysOkFO trie natOps g k rcs cvs cs with
      | .error _ => .error ()
      | .ok xs => .ok (x :: xs)
  | [], [], [] => .ok []
  | _, _, _ => .error ()

/-! ## The stage -/

/-- First-order `genRecCheck (ShadowOps.ofOps (blockFastOps natOps)) (mkFEnv env₂)` with
`trie = mkTrieOfEnv env₂`; the rules run at `trie` and at `trie` with the rule-less recursors
overlaid. -/
def genRecCheckFO (trie : FinalTrie md) (natOps : Bool) (p : BlockShape md)
    (nestedBit : Bool) (params : List (Expr md)) (tbl : List (NestCtorNf md)) (rd : ClassRead md)
    (Ms : List (TargetMajor md)) (cvTas : List (ConstantVal md)) (block : List (ConstantInfo md)) :
    SilentM md (List (ConstantVal md × TargetMajor md × List (Expr md))) :=
  match targetRecPinsFO p block with
  | .error _ => .error ()
  | .ok _ =>
  match classStreamRecsFO trie natOps p.recs with
  | .error _ => .error ()
  | .ok cvRis =>
  if !(0 < p.k) then .error ()
  else if p.large && !blockLargeElimAllowed p (nestedBit || anyOutsideFO Ms) then .error ()
  else
  let formerTys := cvTypesFO cvTas
  match classesNfsFO trie natOps p formerTys tbl Ms with
  | .error _ => .error ()
  | .ok Ms =>
  match classesCtorsFO trie natOps p formerTys rd Ms 0 Ms with
  | .error _ => .error ()
  | .ok ctors =>
  if !(minorCountFO rd.slots == lengthsSumFO ctors) then .error ()
  else
  match classFormerTysFO trie cvTas Ms with
  | .error _ => .error ()
  | .ok formerTysC =>
  let elim := structElimLevel p.elim p.large
  let g0 : ClassGen md := ⟨p.nP, params, Ms, formerTysC, rd.slots, ctors, elim, []⟩
  match prefixBindersFO g0 with
  | none => .error ()
  | some pre =>
  let g := { g0 with pre := pre }
  match classRecTysOkFO trie natOps g p.k p.recs cvRis rd.recCls with
  | .error _ => .error ()
  | .ok cvGs =>
  let trieR := consBareRecsTrieFO p 0 (bareRecsFO Ms cvGs rd.recCls) trie
  match classRecsRulesOkFO natOps trie trieR g rd.recCls cvGs (Level.zeronessOf elim) cvGs
      rd.recCls with
  | .error _ => .error ()
  | .ok out => .ok out

/-- First-order `checkBlockRec (blockFastOps natOps) env₂` with `trie = mkTrieOfEnv env₂`. -/
def checkBlockRecFO (trie : FinalTrie md) (natOps : Bool) (p : BlockParts md)
    (nested : Bool) (params : List (Expr md)) (tbl : List (NestCtorNf md)) (rd : ClassRead md)
    (Ms : List (TargetMajor md)) (block : List (ConstantInfo md)) (cvTas : List (ConstantVal md)) :
    SilentM md (List (ConstantVal md × TargetMajor md × List (Expr md))) :=
  match genRecCheckFO trie natOps p.toBlockShape nested params tbl rd Ms cvTas block with
  | .error _ => .error ()
  | .ok out =>
    match checkTgtRulesFireFO trie p.toBlockShape 0 out with
    | .error _ => .error ()
    | .ok _ => .ok out

end Ix.Kernel

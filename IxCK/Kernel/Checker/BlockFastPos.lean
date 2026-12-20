module

public import IxCK.Kernel.Checker.BlockFastClasses

@[expose] public section

/-!
# First-order uniform installer: positivity through containers

A concrete `SilentM md` copy of the block's positivity check (`checkBlockPositivity`,
`IxCK/Kernel/Inductives/BlockInstall.lean`) and of the seeds' walk (`nestSeeds`,
`IxCK/Kernel/Inductives/Positivity.lean`).  The walk's context `NestCtx` carries the lookup as a
function; here it is `NestCtxF`, the same data with the formers' environment's trie in place of
the function, and every lookup is `indexedFind? cf.trie 0`.  Every core call runs at
`mkFinalEnvAt0With natOps cf.trie`, so one trie serves the whole walk.

`nestPos` hands itself, one fuel lower, to the container case as a function; here the walk and
the container case are one mutual recursion on the fuel (`nestPosFO` … `nestFieldsFO`).  The
root frame walks each constructor at its own fuel (`whnfWalkFuel`), outside that recursion
(`nestCtorsRootFO`); a constructor's steps before and after its fields are shared
(`nestCtorPreFO`, `nestCtorPostFO`).  The equalities are in
`IxCK/Kernel/Verify/BlockFastPos.lean`.
-/

namespace Ix.Kernel

variable {md : Mode}

/-! ## Telescopes -/

/-- The Π-telescope over `body` from the binder at variable `i + j` on: that binder's domain with
the variables `i, …, i+j-1` closed, and the body with all the telescope's variables closed, each
in one `abstractRangeFO` pass. -/
def closePisFromFO (i : Nat) : Nat → List (Expr md × BinderMeta) → Expr md → Expr md
  | j, [], body => abstractRangeFO body i j 0
  | j, (dom, bm) :: bs, body =>
    .forallE (abstractRangeFO dom i j 0) (closePisFromFO i (j + 1) bs body) bm

/-- First-order `closeTelescope`. -/
def closeTelescopeFO (bs : List (Expr md × BinderMeta)) (i : Nat) (body : Expr md) : Expr md :=
  closePisFromFO i 0 bs body

/-- The walk's context with the formers' environment's trie in place of its lookup. -/
structure NestCtxF (md : Mode) where
  names : List (Key md)
  lps : List LevelParam
  nP : Nat
  nIdxs : List Nat
  params : List (Expr md)
  sort : Level
  trie : FinalTrie md

/-- `NestCtx.hiAt`. -/
def NestCtxF.hiAt (cf : NestCtxF md) (nf : Nat) : Nat := cf.nP + cf.names.length + nf

/-! ## Pure helpers -/

/-- First-order `xs.all fun x => !x.nestOcc names lo hi`. -/
def allNotNestOccFO (names : List (Key md)) (lo hi : Nat) : List (Expr md) → Bool
  | [] => true
  | x :: xs => !x.nestOcc names lo hi && allNotNestOccFO names lo hi xs

/-- First-order `bs.any fun b => b.1.nestOcc names lo hi`. -/
def bindersAnyNestOccFO (names : List (Key md)) (lo hi : Nat) :
    List (Expr md × BinderMeta) → Bool
  | [] => false
  | b :: bs => b.1.nestOcc names lo hi || bindersAnyNestOccFO names lo hi bs

/-- First-order `xs.all fun x => x.fvarB ≤ bound`. -/
def fvarAllLeFO (bound : Nat) : List (Expr md) → Bool
  | [] => true
  | x :: xs => Nat.ble x.fvarRange bound && fvarAllLeFO bound xs

/-- First-order equality on container instantiations. -/
def nestKeyEqFO (a b : NestKey md) : Bool :=
  keyEqFO a.cname b.cname && levelListEqFO a.lvls b.lvls && exprListEqFO a.ds b.ds

/-- First-order `ks.contains k` on container instantiations. -/
def nestKeyListContainsFO : List (NestKey md) → NestKey md → Bool
  | [], _ => false
  | x :: xs, k => nestKeyEqFO x k || nestKeyListContainsFO xs k

/-- First-order `nestHoleAt`. -/
def nestHoleAtFO (cf : NestCtxF md) (prog : List (NestHole md)) (i : Nat) :
    Option (NestHole md) :=
  if Nat.ble cf.nP i then
    match cf.names[i - cf.nP]? with
    | some n => some ⟨⟨n, levelParamsToLevels cf.lps, cf.params⟩, cf.nP⟩
    | none => prog.reverse[i - cf.nP - cf.names.length]?
  else none

/-- First-order `nestArity`. -/
def nestArityFO (cf : NestCtxF md) (C : Key md) : Nat :=
  match indexedFind? cf.trie 0 C with
  | some ci =>
    match ci with
    | .indInfo cv _ => cv.type.piBinders.1.length
    | .axiomInfo _ => 0 | .defnInfo _ _ _ => 0 | .thmInfo _ _ => 0 | .ctorInfo _ _ _ => 0
    | .recInfo _ _ _ _ => 0 | .projInfo _ => 0
  | none => 0

/-- First-order `nestBlockOf`. -/
def nestBlockOfFO (cf : NestCtxF md) (C : Key md) : List (Key md) :=
  match indexedFind? cf.trie 0 C with
  | some ci =>
    match ci with
    | .indInfo _ caps => caps.all
    | .axiomInfo _ => [] | .defnInfo _ _ _ => [] | .thmInfo _ _ => [] | .ctorInfo _ _ _ => []
    | .recInfo _ _ _ _ => [] | .projInfo _ => []
  | none => []

/-- First-order `List.eraseDupsBy.loop (· == ·)` on keys. -/
def keyEraseDupsLoopFO : List (Key md) → List (Key md) → List (Key md)
  | [], bs => bs.reverse
  | a :: as, bs =>
    if keyListContainsFO bs a then keyEraseDupsLoopFO as bs
    else keyEraseDupsLoopFO as (a :: bs)

/-- First-order `ks.filter (· != C)`. -/
def keyFilterNeFO (C : Key md) : List (Key md) → List (Key md)
  | [] => []
  | k :: ks => if keyEqFO k C then keyFilterNeFO C ks else k :: keyFilterNeFO C ks

/-- First-order `nestFrameMates`. -/
def nestFrameMatesFO (cf : NestCtxF md) (C : Key md) : List (Key md) :=
  keyFilterNeFO C (keyEraseDupsLoopFO (nestBlockOfFO cf C) [])

/-- First-order `(List.range' s n).map fun i => .fvar i (.sort .zero)`. -/
def nestPhsFO : Nat → Nat → List (Expr md)
  | _, 0 => []
  | s, n + 1 => .fvar s (.sort .zero) :: nestPhsFO (s + 1) n

/-- First-order `nestCanonSub names us n c v`. -/
def nestCanonSubFO (names : List (Key md)) (us : List Level) (n : Nat) (c : Key md)
    (v : List Level) : Option (Expr md) :=
  if levelListEqFO v us then
    match keyIndexOfFO c names 0 with
    | some m => some (.fvar (n + m) (.sort .zero))
    | none => none
  else none

/-- The application spine must end in exactly the requested number of
placeholder variables, in order from index zero. -/
def placeholderAppFO : Expr md → Nat → Option (Key md × List Level)
  | .const c us, n => if Nat.beq n 0 then some (c, us) else none
  | .app f a, n =>
    match n with
    | 0 => none
    | k + 1 =>
      match a with
      | .fvar j _ => if Nat.beq j k then placeholderAppFO f k else none
      | _ => none
  | _, _ => none

/-- First-order `e.appHole? (nestCanonSub names us n) 0 n`. -/
def nestCanonHoleFO (names : List (Key md)) (us : List Level) (n : Nat) (e : Expr md) :
    Option (Expr md) :=
  match placeholderAppFO e n with
  | some p => nestCanonSubFO names us n p.1 p.2
  | none => none

/-- First-order `e.replaceApps (nestCanonSub names us n) 0 n`. -/
def replaceAppsCanonFO (names : List (Key md)) (us : List Level) (n : Nat) :
    Expr md → Expr md
  | .app a x =>
    match nestCanonHoleFO names us n (.app a x) with
    | some h => h
    | none => .app (replaceAppsCanonFO names us n a) (replaceAppsCanonFO names us n x)
  | .const c vs =>
    match nestCanonHoleFO names us n (.const c vs) with
    | some h => h
    | none => .const c vs
  | .lam t body m => .lam (replaceAppsCanonFO names us n t) (replaceAppsCanonFO names us n body) m
  | .forallE t body m =>
    .forallE (replaceAppsCanonFO names us n t) (replaceAppsCanonFO names us n body) m
  | .letE t v body l =>
    .letE (replaceAppsCanonFO names us n t) (replaceAppsCanonFO names us n v)
      (replaceAppsCanonFO names us n body) l
  | .proj s i x => .proj s i (replaceAppsCanonFO names us n x)
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i ty
  | .sort u => .sort u
  | .lit l => .lit l

/-- First-order `nestKeyMap ds holes i`. -/
def nestKeyMapFO (ds holes : List (Expr md)) (i : Nat) : Option (Expr md) :=
  if Nat.blt i ds.length then ds[i]? else holes[i - ds.length]?

/-- First-order `e.replaceFVars (nestKeyMap ds holes)`. -/
def replaceFVarsKeyMapFO (ds holes : List (Expr md)) : Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar i ty =>
    match nestKeyMapFO ds holes i with
    | some v => v
    | none => .fvar i ty
  | .sort u => .sort u
  | .const n us => .const n us
  | .app a b => .app (replaceFVarsKeyMapFO ds holes a) (replaceFVarsKeyMapFO ds holes b)
  | .lam ty body m =>
    .lam (replaceFVarsKeyMapFO ds holes ty) (replaceFVarsKeyMapFO ds holes body) m
  | .forallE ty body m =>
    .forallE (replaceFVarsKeyMapFO ds holes ty) (replaceFVarsKeyMapFO ds holes body) m
  | .letE ty v body l =>
    .letE (replaceFVarsKeyMapFO ds holes ty) (replaceFVarsKeyMapFO ds holes v)
      (replaceFVarsKeyMapFO ds holes body) l
  | .lit l => .lit l
  | .proj s i e => .proj s i (replaceFVarsKeyMapFO ds holes e)

/-- `replaceFVarsKeyMapFO ds holes (replaceAppsCanonFO names us n e)` in one pass: a canonical
hole's image read through the key map where the hole is found. -/
def replaceAppsKeyMapFO (names : List (Key md)) (us : List Level) (n : Nat)
    (ds holes : List (Expr md)) : Expr md → Expr md
  | .app a x =>
    match nestCanonHoleFO names us n (.app a x) with
    | some h => replaceFVarsKeyMapFO ds holes h
    | none => .app (replaceAppsKeyMapFO names us n ds holes a) (replaceAppsKeyMapFO names us n ds holes x)
  | .const c vs =>
    match nestCanonHoleFO names us n (.const c vs) with
    | some h => replaceFVarsKeyMapFO ds holes h
    | none => .const c vs
  | .lam t body m =>
    .lam (replaceAppsKeyMapFO names us n ds holes t) (replaceAppsKeyMapFO names us n ds holes body) m
  | .forallE t body m =>
    .forallE (replaceAppsKeyMapFO names us n ds holes t)
      (replaceAppsKeyMapFO names us n ds holes body) m
  | .letE t v body l =>
    .letE (replaceAppsKeyMapFO names us n ds holes t) (replaceAppsKeyMapFO names us n ds holes v)
      (replaceAppsKeyMapFO names us n ds holes body) l
  | .proj s i x => .proj s i (replaceAppsKeyMapFO names us n ds holes x)
  | .bvar i => .bvar i
  | .fvar i ty =>
    match nestKeyMapFO ds holes i with
    | some v => v
    | none => .fvar i ty
  | .sort u => .sort u
  | .lit l => .lit l

/-- First-order `nestCanonCrest`. -/
def nestCanonCrestFO (names : List (Key md)) (us : List Level) (n : Nat) (cty : Expr md) :
    Option (Expr md) :=
  match instPisWithFO (nestPhsFO 0 n) cty with
  | some t => some (replaceAppsCanonFO names us n t)
  | none => none

/-- First-order `nestCrest`. -/
def nestCrestFO (names : List (Key md)) (us : List Level) (ds holes : List (Expr md))
    (cty : Expr md) : Option (Expr md) :=
  match instPisWithFO (nestPhsFO 0 ds.length) cty with
  | some t => some (replaceAppsKeyMapFO names us ds.length ds holes t)
  | none => none

/-- The newest image wins. Below the generated keys the original parameters
are supplied by the enclosing context. -/
def lookupHoleFO (cf : NestCtxF md) (images : List (Nat × Expr md)) (i : Nat) : Option (Expr md) :=
  match images with
  | [] =>
    if Nat.ble cf.nP i && Nat.blt i (cf.hiAt 0) then
      some (Expr.mkAppN (.const (cf.names.getD (i - cf.nP) default) (levelParamsToLevels cf.lps))
        cf.params)
    else none
  | h :: rest =>
    if Nat.beq i h.1 then some h.2 else lookupHoleFO cf rest i

/-- First-order `e.replaceFVars (nestHoleImg ctx images)`. -/
def substHoleFO (cf : NestCtxF md) (images : List (Nat × Expr md)) (e : Expr md) : Expr md :=
  match e with
  | .bvar i => .bvar i
  | .fvar i ty =>
    match lookupHoleFO cf images i with
    | some v => v
    | none => .fvar i ty
  | .sort u => .sort u
  | .const n us => .const n us
  | .app a b => .app (substHoleFO cf images a) (substHoleFO cf images b)
  | .lam ty body m => .lam (substHoleFO cf images ty) (substHoleFO cf images body) m
  | .forallE ty body m =>
    .forallE (substHoleFO cf images ty) (substHoleFO cf images body) m
  | .letE ty v body l =>
    .letE (substHoleFO cf images ty) (substHoleFO cf images v)
      (substHoleFO cf images body) l
  | .lit l => .lit l
  | .proj s i x => .proj s i (substHoleFO cf images x)

/-- First-order `es.map (·.replaceFVars (nestHoleImg ctx images))`. -/
def substHoleListFO (cf : NestCtxF md) (images : List (Nat × Expr md)) (es : List (Expr md)) :
    List (Expr md) :=
  match es with
  | [] => []
  | e :: rest => substHoleFO cf images e :: substHoleListFO cf images rest

/-- Each nested constructor only refers to earlier holes. Computing those
images first makes lookup, expression traversal and list traversal independently
structural and shares each image across all occurrences of its variable. -/
def holeImagesFO (cf : NestCtxF md) : List (NestHole md) → List (Nat × Expr md)
  | [] => []
  | h :: rest =>
    let images := holeImagesFO cf rest
    let image := Expr.mkAppN (.const h.key.cname h.key.lvls) (substHoleListFO cf images h.key.ds)
    (cf.hiAt rest.length, image) :: images

/-- First-order `nestCtorNf`. -/
def nestCtorNfFO (cf : NestCtxF md) (prog : List (NestHole md)) (hi : Nat) (us : List Level)
    (ds : List (Expr md)) (cv : ConstantVal md) (nds : List (Expr md × BinderMeta))
    (cur : Expr md) : NestCtorNf md :=
  let images := holeImagesFO cf prog
  ⟨cv.name, us, substHoleListFO cf images ds,
    substHoleFO cf images (closeTelescopeFO nds hi cur)⟩

/-- `NestFieldKind` is not `.ordinary`. -/
def kindNotOrdinaryFO : NestFieldKind → Bool
  | .ordinary => false
  | .recursive _ => true
  | .reflexive _ => true
  | .inProgress => true
  | .nested _ => true

/-- First-order `(List.range' s n).any fun i => ks.getD i .ordinary != .ordinary &&
structUsedLater cty 0 i`. -/
def fieldOrderBadFO (ks : List NestFieldKind) (cty : Expr md) : Nat → Nat → Bool
  | _, 0 => false
  | s, n + 1 =>
    (kindNotOrdinaryFO (ks.getD s .ordinary) && structUsedLaterFO cty 0 s) ||
      fieldOrderBadFO ks cty (s + 1) n

/-- First-order `grp.map fun p => ⟨p.1, us, ds⟩`. -/
def groupKeysFO (us : List Level) (ds : List (Expr md)) :
    List (Key md × Expr md) → List (NestKey md)
  | [] => []
  | p :: ps => ⟨p.1, us, ds⟩ :: groupKeysFO us ds ps

/-- First-order `grp.mapIdx fun _ (c, _) => { key := ⟨c, us, ds⟩, base := hi }`. -/
def frameHolesFO (us : List Level) (ds : List (Expr md)) (hi : Nat) :
    List (Key md × Expr md) → List (NestHole md)
  | [] => []
  | p :: ps => { key := ⟨p.1, us, ds⟩, base := hi } :: frameHolesFO us ds hi ps

/-- First-order `grp.mapIdx fun i (_, ty) => .fvar (hi + i) ty`, from index `i`. -/
def frameHoleVarsFO (hi : Nat) : Nat → List (Key md × Expr md) → List (Expr md)
  | _, [] => []
  | i, p :: ps => .fvar (hi + i) p.2 :: frameHoleVarsFO hi (i + 1) ps

/-- First-order `nestAcceptGroup`. -/
def nestAcceptGroupFO (us : List Level) (ds : List (Expr md)) :
    List (Key md × Expr md) → Array (NestKey md) → Array (NestKey md)
  | [], keys => keys
  | p :: rest, keys =>
    nestAcceptGroupFO us ds rest
      (if nestKeyListContainsFO keys.toList ⟨p.1, us, ds⟩ then keys else keys.push ⟨p.1, us, ds⟩)

/-- First-order `nestWalkStack`. -/
def nestWalkStackFO (cf : NestCtxF md) (prog : List (NestHole md)) (ds : List (Expr md)) :
    List (NestHole md) :=
  if fvarAllLeFO (cf.hiAt 0) ds then [] else prog

/-! ## The instantiation's type former and the group -/

/-- First-order `nestInstType`. -/
def nestInstTypeFO (cf : NestCtxF md) (hi : Nat) (key : NestKey md) : SilentM md (Nat × Expr md) :=
  match indexedFind? cf.trie 0 key.cname with
  | none => .error ()
  | some ci =>
    match ci with
    | .indInfo cvC _ =>
      if !Nat.beq key.lvls.length cvC.levelParams.length then .error ()
      else
        match stripPisFO key.ds.length cvC.type with
        | none => .error ()
        | some _ =>
          match instPisWithFO key.ds (exprInstLevelParamsFO cvC.levelParams key.lvls cvC.type) with
          | none => .error ()
          | some ty =>
            match ty.piBinders.2 with
            | .sort s =>
              if bindersAnyNestOccFO cf.names cf.nP hi ty.piBinders.1 then .error ()
              else
                match Level.isEquiv s cf.sort with
                | none => .error ()
                | some b => if b then .ok (ty.piBinders.1.length, ty) else .error ()
            | .bvar _ => .error () | .fvar _ _ => .error () | .const _ _ => .error ()
            | .app _ _ => .error () | .lam _ _ _ => .error () | .forallE _ _ _ => .error ()
            | .letE _ _ _ _ => .error () | .lit _ => .error () | .proj _ _ _ => .error ()
    | .axiomInfo _ => .error () | .defnInfo _ _ _ => .error () | .thmInfo _ _ => .error ()
    | .ctorInfo _ _ _ => .error () | .recInfo _ _ _ _ => .error () | .projInfo _ => .error ()

/-- First-order `nestGroupCtors`. -/
def nestGroupCtorsFO (cf : NestCtxF md) (nPc : Nat) :
    List (Key md) → SilentM md (List ((ConstantVal md) × Nat))
  | [] => .ok []
  | c :: cs =>
    match nestContainerIdx cf.trie c with
    | none => .error ()
    | some q =>
      if !nestCtorsResolvedIdx cf.trie c then .error ()
      else
        let ok := match q.2 with
          | [] => true
          | _ :: _ => Nat.beq q.1 nPc
        if !ok then .error ()
        else
          match nestGroupCtorsFO cf nPc cs with
          | .error _ => .error ()
          | .ok rest => .ok (q.2 ++ rest)

/-- First-order `nestGrowGroup`. -/
def nestGrowGroupFO (cf : NestCtxF md) (hi : Nat) (us : List Level) (ds : List (Expr md)) :
    List (Key md) → List ((Key md) × (Expr md)) → SilentM md (List ((Key md) × (Expr md)))
  | [], grp => .ok grp
  | c :: cs, grp =>
    match nestInstTypeFO cf hi ⟨c, us, ds⟩ with
    | .error _ => .error ()
    | .ok (_, cty) => nestGrowGroupFO cf hi us ds cs (grp ++ [(c, cty)])

/-! ## A constructor's steps around its fields -/

/-- A constructor's steps before its fields: its level parameters distinct, its crest at the
key, typed. -/
def nestCtorPreFO (cf : NestCtxF md) (natOps : Bool) (hi : Nat) (us : List Level)
    (ds : List (Expr md)) (names : List (Key md)) (holes : List (Expr md))
    (cv : ConstantVal md) : SilentM md (Expr md) :=
  if !LevelParam.nodup cv.levelParams then .error ()
  else
    match nestCrestFO names us ds holes (exprInstLevelParamsFO cv.levelParams us cv.type) with
    | none => .error ()
    | some crest =>
      match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps cf.trie) hi crest with
      | .error _ => .error ()
      | .ok ty =>
        match ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps cf.trie) hi ty with
        | .error _ => .error ()
        | .ok _ => .ok crest

/-- A constructor's steps after its fields: the field-order check, the result, the normal form
recorded. -/
def nestCtorPostFO (cf : NestCtxF md) (prog : List (NestHole md)) (hi : Nat) (us : List Level)
    (ds : List (Expr md)) (cv : ConstantVal md) (nF : Nat) (ks : List NestFieldKind)
    (nds : List (Expr md × BinderMeta)) (cur : Expr md) (st : NestState md) :
    SilentM md ((List NestFieldKind × Expr md) × NestState md) :=
  if fieldOrderBadFO ks (closeTelescopeFO nds hi cur) 0 nF then .error ()
  else if !(nestResHead cur && allNotNestOccFO cf.names cf.nP hi cur.getAppArgsFast) then
    .error ()
  else
    .ok ((ks, closeTelescopeFO nds hi cur),
      { st with ctorNfs := st.ctorNfs.push (nestCtorNfFO cf prog hi us ds cv nds cur) })

/-! ## The walk -/

mutual

/-- First-order `nestPos`. -/
def nestPosFO (cf : NestCtxF md) (natOps : Bool) (fuel : Nat) (prog : List (NestHole md))
    (dep kb : Nat) (e : Expr md) (st : NestState md) :
    SilentM md (NestFieldKind × Expr md × NestState md) :=
  match fuel with
  | 0 => .error ()
  | fuel' + 1 =>
    match whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps cf.trie) dep e with
    | .error _ => .error ()
    | .ok w =>
      if !w.nestOcc cf.names cf.nP (cf.hiAt prog.length) then
        .ok (.ordinary, (if e.nestOcc cf.names cf.nP (cf.hiAt prog.length) then w else e), st)
      else
        match w with
        | .forallE a b bm =>
          if a.nestOcc cf.names cf.nP (cf.hiAt prog.length) then .error ()
          else
            match nestPosFO cf natOps fuel' prog (dep + 1) (kb + 1)
                (instantiate1FO b (.fvar dep a) 0) st with
            | .error _ => .error ()
            | .ok (k, nb, st) => .ok (k, .forallE a (abstract1FO nb dep 0) bm, st)
        | .bvar _ => nestPosHeadFO cf natOps fuel' prog kb w st
        | .fvar _ _ => nestPosHeadFO cf natOps fuel' prog kb w st
        | .sort _ => nestPosHeadFO cf natOps fuel' prog kb w st
        | .const _ _ => nestPosHeadFO cf natOps fuel' prog kb w st
        | .app _ _ => nestPosHeadFO cf natOps fuel' prog kb w st
        | .lam _ _ _ => nestPosHeadFO cf natOps fuel' prog kb w st
        | .letE _ _ _ _ => nestPosHeadFO cf natOps fuel' prog kb w st
        | .lit _ => nestPosHeadFO cf natOps fuel' prog kb w st
        | .proj _ _ _ => nestPosHeadFO cf natOps fuel' prog kb w st
termination_by (fuel, 0, 0)

/-- `nestPos` at a reduct that mentions the block and is no `Π`: a hole applied to hole-free
indices, or a container instance. -/
def nestPosHeadFO (cf : NestCtxF md) (natOps : Bool) (fuel : Nat) (prog : List (NestHole md))
    (kb : Nat) (w : Expr md) (st : NestState md) :
    SilentM md (NestFieldKind × Expr md × NestState md) :=
  match w.getAppFn with
  | .fvar i _ =>
    match nestHoleAtFO cf prog i with
    | some h =>
      if allNotNestOccFO cf.names cf.nP (cf.hiAt prog.length) w.getAppArgsFast &&
          Nat.beq (w.getAppArgsFast.length + h.key.ds.length) (nestArityFO cf h.key.cname) then
        .ok ((if Nat.blt i (cf.hiAt 0) then
            (if Nat.beq kb 0 then .recursive (i - cf.nP) else .reflexive (i - cf.nP))
          else .inProgress), w, st)
      else .error ()
    | none => .error ()
  | .const n us =>
    if keyListContainsFO cf.names n then .error ()
    else
      match nestContFO cf natOps fuel prog kb n us w.getAppArgsFast st with
      | .error _ => .error ()
      | .ok (k, st) => .ok (k, w, st)
  | .bvar _ => .error () | .sort _ => .error () | .app _ _ => .error ()
  | .lam _ _ _ => .error () | .forallE _ _ _ => .error () | .letE _ _ _ _ => .error ()
  | .lit _ => .error () | .proj _ _ _ => .error ()
termination_by (fuel, 7, 0)

/-- First-order `nestCont`. -/
def nestContFO (cf : NestCtxF md) (natOps : Bool) (fuel : Nat) (prog : List (NestHole md))
    (kb : Nat) (n : Key md) (us : List Level) (args : List (Expr md)) (st : NestState md) :
    SilentM md (NestFieldKind × NestState md) :=
  match nestContainerIdx cf.trie n with
  | none => .error ()
  | some q =>
    if !nestCtorsResolvedIdx cf.trie n then .error ()
    else if Nat.blt args.length q.1 ||
        !allNotNestOccFO cf.names cf.nP (cf.hiAt prog.length) (args.drop q.1) then .error ()
    else if keyEqFO n quotName then .error ()
    else if !paramsClosedFO (cf.hiAt prog.length) (args.take q.1) then .error ()
    else
      match nestInstTypeFO cf (cf.hiAt prog.length) ⟨n, us, args.take q.1⟩ with
      | .error _ => .error ()
      | .ok ni =>
        if !Nat.beq args.length (q.1 + ni.1) then .error ()
        else nestContKeyFO cf natOps fuel prog kb n us (args.take q.1) q.1 ni.2 st
termination_by (fuel, 6, 0)

/-- First-order `nestContKey`. -/
def nestContKeyFO (cf : NestCtxF md) (natOps : Bool) (fuel : Nat) (prog : List (NestHole md))
    (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md)) (nPc : Nat) (cty : Expr md)
    (st : NestState md) : SilentM md (NestFieldKind × NestState md) :=
  if nestKeyListContainsFO st.active ⟨n, us, ds⟩ then .error ()
  else if fvarAllLeFO (cf.hiAt 0) ds && nestKeyListContainsFO st.keys.toList ⟨n, us, ds⟩ then
    .ok (.nested (!Nat.beq kb 0), st)
  else nestContNewFO cf natOps fuel prog kb n us ds nPc cty st
termination_by (fuel, 5, 0)

/-- First-order `nestContNew`. -/
def nestContNewFO (cf : NestCtxF md) (natOps : Bool) (fuel : Nat) (prog : List (NestHole md))
    (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md)) (nPc : Nat) (cty : Expr md)
    (st : NestState md) : SilentM md (NestFieldKind × NestState md) :=
  match nestGrowGroupFO cf (cf.hiAt (nestWalkStackFO cf prog ds).length) us ds
      (nestFrameMatesFO cf n) [(n, cty)] with
  | .error _ => .error ()
  | .ok grp =>
    match nestFrameFO cf natOps fuel (nestWalkStackFO cf prog ds)
        (cf.hiAt (nestWalkStackFO cf prog ds).length) us ds nPc grp
        { st with active := groupKeysFO us ds grp ++ st.active } with
    | .error _ => .error ()
    | .ok st' =>
      .ok (.nested (!Nat.beq kb 0),
        { st' with active := st.active,
                   keys := if fvarAllLeFO (cf.hiAt 0) ds then
                     nestAcceptGroupFO us ds grp st'.keys else st'.keys })
termination_by (fuel, 4, 0)

/-- First-order `nestFrame`. -/
def nestFrameFO (cf : NestCtxF md) (natOps : Bool) (fuel : Nat) (prog : List (NestHole md))
    (hi : Nat) (us : List Level) (ds : List (Expr md)) (nPc : Nat)
    (grp : List ((Key md) × (Expr md))) (st : NestState md) : SilentM md (NestState md) :=
  match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps cf.trie) hi
      (Expr.mkAppN (.const (grp.headD default).1 us) ds) with
  | .error _ => .error ()
  | .ok _ =>
    match nestGroupCtorsFO cf nPc (listMapFst grp) with
    | .error _ => .error ()
    | .ok ctors =>
      match nestCtorsFO cf natOps fuel ((frameHolesFO us ds hi grp).reverse ++ prog)
          (hi + grp.length) us ds (listMapFst grp) (frameHoleVarsFO hi 0 grp) ctors st with
      | .error _ => .error ()
      | .ok (_, st) => .ok st
termination_by (fuel, 3, 0)

/-- First-order `nestCtors` at a container frame (every field walked at `fuel`). -/
def nestCtorsFO (cf : NestCtxF md) (natOps : Bool) (fuel : Nat) (prog : List (NestHole md))
    (hi : Nat) (us : List Level) (ds : List (Expr md)) (names : List (Key md))
    (holes : List (Expr md)) (cs : List ((ConstantVal md) × Nat)) (st : NestState md) :
    SilentM md (List (List NestFieldKind × Expr md) × NestState md) :=
  match cs with
  | [] => .ok ([], st)
  | (cv, nF) :: cs' =>
    match nestCtorPreFO cf natOps hi us ds names holes cv with
    | .error _ => .error ()
    | .ok crest =>
      match nestFieldsFO cf natOps fuel prog hi nF 0 crest st with
      | .error _ => .error ()
      | .ok (ks, nds, cur, st) =>
        match nestCtorPostFO cf prog hi us ds cv nF ks nds cur st with
        | .error _ => .error ()
        | .ok (o, st) =>
          match nestCtorsFO cf natOps fuel prog hi us ds names holes cs' st with
          | .error _ => .error ()
          | .ok (os, st) => .ok (o :: os, st)
termination_by (fuel, 2, cs.length)

/-- First-order `nestFields` with the walk at `fuel`. -/
def nestFieldsFO (cf : NestCtxF md) (natOps : Bool) (fuel : Nat) (prog : List (NestHole md))
    (base : Nat) (nF j : Nat) (cur : Expr md) (st : NestState md) :
    SilentM md (List NestFieldKind × List (Expr md × BinderMeta) × Expr md × NestState md) :=
  match nF with
  | 0 => .ok ([], [], cur, st)
  | nF' + 1 =>
    match cur with
    | .forallE a b bm =>
      match nestPosFO cf natOps fuel prog (base + j) 0 a st with
      | .error _ => .error ()
      | .ok (k, nd, st) =>
        match nestFieldsFO cf natOps fuel prog base nF' (j + 1)
            (instantiate1FO b (.fvar (base + j) a) 0) st with
        | .error _ => .error ()
        | .ok (ks, nds, res, st) => .ok (k :: ks, (nd, bm) :: nds, res, st)
    | .bvar _ => .error () | .fvar _ _ => .error () | .sort _ => .error ()
    | .const _ _ => .error () | .app _ _ => .error () | .lam _ _ _ => .error ()
    | .letE _ _ _ _ => .error () | .lit _ => .error () | .proj _ _ _ => .error ()
termination_by (fuel, 1, nF)

end

/-! ## The root frame -/

/-- A term's depth (`Expr.depth`, the longest root-to-leaf path; `fvar` annotations not
descended). -/
def depthFO : Expr md → Nat
  | .bvar _ => 1
  | .fvar _ _ => 1
  | .sort _ => 1
  | .const _ _ => 1
  | .lit _ => 1
  | .app f a => max (depthFO f) (depthFO a) + 1
  | .lam ty body _ => max (depthFO ty) (depthFO body) + 1
  | .forallE ty body _ => max (depthFO ty) (depthFO body) + 1
  | .letE ty v body _ => max (max (depthFO ty) (depthFO v)) (depthFO body) + 1
  | .proj _ _ x => depthFO x + 1

/-- First-order `nestCtors` at the root frame: every constructor walked at the fuel of its
crest (`whnfWalkFuel`). -/
def nestCtorsRootFO (cf : NestCtxF md) (natOps : Bool) (hi : Nat) (us : List Level)
    (ds : List (Expr md)) (names : List (Key md)) (holes : List (Expr md)) :
    List ((ConstantVal md) × Nat) → NestState md →
      SilentM md (List (List NestFieldKind × Expr md) × NestState md)
  | [], st => .ok ([], st)
  | (cv, nF) :: cs, st =>
    match nestCtorPreFO cf natOps hi us ds names holes cv with
    | .error _ => .error ()
    | .ok crest =>
      match nestFieldsFO cf natOps (depthFO crest + fuelSlack) [] hi nF 0 crest st with
      | .error _ => .error ()
      | .ok (ks, nds, cur, st) =>
        match nestCtorPostFO cf [] hi us ds cv nF ks nds cur st with
        | .error _ => .error ()
        | .ok (o, st) =>
          match nestCtorsRootFO cf natOps hi us ds names holes cs st with
          | .error _ => .error ()
          | .ok (os, st) => .ok (o :: os, st)

/-- First-order `nestRoot`. -/
def nestRootFO (cf : NestCtxF md) (natOps : Bool) (holes : List (Expr md)) :
    List (List ((ConstantVal md) × Nat)) → NestState md →
      SilentM md (List (List (List NestFieldKind × Expr md)) × NestState md)
  | [], st => .ok ([], st)
  | cs :: css, st =>
    match nestCtorsRootFO cf natOps (cf.hiAt 0) (levelParamsToLevels cf.lps) cf.params cf.names
        holes cs st with
    | .error _ => .error ()
    | .ok (o, st) =>
      match nestRootFO cf natOps holes css st with
      | .error _ => .error ()
      | .ok (os, st) => .ok (o :: os, st)

/-- First-order `nestRootCanon`. -/
def nestRootCanonFO (cf : NestCtxF md) (cv : ConstantVal md) : Option (Expr md) :=
  nestCanonCrestFO cf.names (levelParamsToLevels cf.lps) cf.nP
    (exprInstLevelParamsFO cv.levelParams (levelParamsToLevels cf.lps) cv.type)

/-- First-order `nestUniformOk`. -/
def nestUniformOkFO (cf : NestCtxF md) (cv : ConstantVal md) : Bool :=
  !cv.type.piDomsOcc cf.names cf.nP (cf.hiAt 0) cf.nP &&
    match nestRootCanonFO cf cv with
    | some crest => !crest.nestOcc cf.names 0 0
    | none => false

/-- Some constructor of `cs` fails `nestUniformOk`. -/
def nestUniformBadCtorsFO (cf : NestCtxF md) : List ((ConstantVal md) × Nat) → Bool
  | [] => false
  | c :: cs => !nestUniformOkFO cf c.1 || nestUniformBadCtorsFO cf cs

/-- Some constructor of some member fails `nestUniformOk` (`nestUniform` throws). -/
def nestUniformBadFO (cf : NestCtxF md) : List (List ((ConstantVal md) × Nat)) → Bool
  | [] => false
  | cs :: css => nestUniformBadCtorsFO cf cs || nestUniformBadFO cf css

/-- First-order `PropWhen`-free part of `Expr.allLevelParamsDefined`: every level of `us`. -/
def levelsAllDefinedFO (lps : List LevelParam) : List Level → Bool
  | [] => true
  | u :: us => u.allParamsDefined lps && levelsAllDefinedFO lps us

/-- First-order `Expr.allLevelParamsDefined`. -/
def exprAllLpsDefinedFO (lps : List LevelParam) : Expr md → Bool
  | .bvar _ => true
  | .fvar _ t => exprAllLpsDefinedFO lps t
  | .sort u => u.allParamsDefined lps
  | .const _ us => levelsAllDefinedFO lps us
  | .app f a => exprAllLpsDefinedFO lps f && exprAllLpsDefinedFO lps a
  | .lam t b m =>
    exprAllLpsDefinedFO lps t && exprAllLpsDefinedFO lps b && m.pw.paramsDefined lps
  | .forallE t b m =>
    exprAllLpsDefinedFO lps t && exprAllLpsDefinedFO lps b && m.pw.paramsDefined lps
  | .letE t v b _ =>
    exprAllLpsDefinedFO lps t && exprAllLpsDefinedFO lps v && exprAllLpsDefinedFO lps b
  | .lit _ => true
  | .proj _ _ e => exprAllLpsDefinedFO lps e

/-- First-order `checkAbsCtorSorts`. -/
def checkAbsCtorSortsFO (cf : NestCtxF md) (natOps : Bool) :
    List ((ConstantVal md) × Nat) → List (List NestFieldKind × Expr md) → SilentM md Unit
  | c :: cs, o :: os =>
    if !exprAllLpsDefinedFO cf.lps o.2 then .error ()
    else
      match openPisAtFvarsFO c.2 o.2 (cf.hiAt 0) with
      | none => .error ()
      | some xq =>
        match checkStructFieldSortsIFast cf.trie (levelIsEquivZeroFO cf.sort) false cf.sort
            (cf.hiAt 0) xq.1 [] natOps c.2 with
        | .error _ => .error ()
        | .ok _ => checkAbsCtorSortsFO cf natOps cs os
  | [], [] => .ok ()
  | [], _ :: _ => .error ()
  | _ :: _, [] => .error ()

/-- First-order `checkAbsCtorSortsAll`. -/
def checkAbsCtorSortsAllFO (cf : NestCtxF md) (natOps : Bool) :
    List (List ((ConstantVal md) × Nat)) → List (List (List NestFieldKind × Expr md)) →
      SilentM md Unit
  | cs :: css, os :: oss =>
    match checkAbsCtorSortsFO cf natOps cs os with
    | .error _ => .error ()
    | .ok _ => checkAbsCtorSortsAllFO cf natOps css oss
  | [], [] => .ok ()
  | [], _ :: _ => .error ()
  | _ :: _, [] => .error ()

/-! ## The context and the block's positivity -/

/-- First-order `(List.range' s n).mapM` of a member's hole at the canonical parameters. -/
def nestHolesFO (cf : NestCtxF md) : Nat → Nat → Option (List (Expr md))
  | _, 0 => some []
  | mm, n + 1 =>
    match indexedFind? cf.trie 0 (cf.names.getD mm default) with
    | none => none
    | some ci =>
      match ci with
      | .indInfo cv _ =>
        match instPisWithFO cf.params cv.type with
        | none => none
        | some t =>
          match nestHolesFO cf (mm + 1) n with
          | none => none
          | some hs => some (.fvar (cf.nP + mm) t :: hs)
      | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
      | .ctorInfo _ _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none

/-- First-order `ms.map (·.nIdx)`. -/
def memberNIdxsFO : List (MemberShape md) → List Nat
  | [] => []
  | ms :: rest => ms.nIdx :: memberNIdxsFO rest

/-- First-order `blockNestCtx` over `trie`. -/
def blockNestCtxFO (trie : FinalTrie md) (p : BlockShape md) (cvTas : List (ConstantVal md)) :
    SilentM md (NestCtxF md × List (Expr md)) :=
  match cvTas with
  | [] => .error ()
  | cvTa0 :: _ =>
    match openPisAtFvarsFO p.nP cvTa0.type 0 with
    | none => .error ()
    | some pq =>
      let cf : NestCtxF md := ⟨memberNamesFO p.members, blockLpsFO p.members, p.nP,
        memberNIdxsFO p.members, pq.1, p.resSort, trie⟩
      match nestHolesFO cf 0 cf.names.length with
      | none => .error ()
      | some holes => .ok (cf, holes)

/-- First-order `outs.map (·.map (·.1))`. -/
def outsKindsFO : List (List (List NestFieldKind × Expr md)) → List (List (List NestFieldKind))
  | [] => []
  | o :: os => listMapFst o :: outsKindsFO os

/-- First-order `outs.map (·.map (·.2))`. -/
def outsNfsFO : List (List (List NestFieldKind × Expr md)) → List (List (Expr md))
  | [] => []
  | o :: os => listMapSnd o :: outsNfsFO os

/-- First-order `checkBlockPositivity` over the formers' environment's trie. -/
def checkBlockPositivityFO (trie : FinalTrie md) (natOps : Bool) (p : BlockParts md)
    (cvTas : List (ConstantVal md)) (ctorsAs : List (List ((ConstantVal md) × Nat))) :
    SilentM md (List (List (List NestFieldKind)) × List (List (Expr md)) × NestState md) :=
  match blockNestCtxFO trie p.toBlockShape cvTas with
  | .error _ => .error ()
  | .ok (cf, holes) =>
    if nestUniformBadFO cf ctorsAs then .error ()
    else
      match nestRootFO cf natOps holes ctorsAs {} with
      | .error _ => .error ()
      | .ok (outs, st) =>
        match checkAbsCtorSortsAllFO cf natOps ctorsAs outs with
        | .error _ => .error ()
        | .ok _ => .ok (outsKindsFO outs, outsNfsFO outs, st)

/-! ## The seeds -/

/-- First-order `ds.foldl (fun a d => max a (whnfWalkFuel d)) a`. -/
def seedFuelFO : List (Expr md) → Nat → Nat
  | [], a => a
  | d :: ds, a => seedFuelFO ds (max a (depthFO d + fuelSlack))

/-- First-order `ds.map` of a class parameter moved to the walk's representation. -/
def seedDsFO (cf : NestCtxF md) (holes : List (Expr md)) : List (Expr md) → List (Expr md)
  | [] => []
  | x :: xs =>
    replaceAppsKeyMapFO cf.names (levelParamsToLevels cf.lps) cf.nP cf.params holes x ::
      seedDsFO cf holes xs

/-- First-order `classSeeds`. -/
def classSeedsFO (cf : NestCtxF md) (holes : List (Expr md)) :
    List (TargetMajor md) → List ((NestKey md) × Nat)
  | [] => []
  | M :: Ms =>
    match M.member with
    | none => (⟨M.ind, M.lvls, seedDsFO cf holes M.ds⟩, M.nPc) :: classSeedsFO cf holes Ms
    | some _ => classSeedsFO cf holes Ms

/-- First-order `nestSeeds`. -/
def nestSeedsFO (cf : NestCtxF md) (natOps : Bool) :
    List ((NestKey md) × Nat) → NestState md → SilentM md (NestState md)
  | [], st => .ok st
  | (key, nPc) :: ks, st =>
    match nestInstTypeFO cf (cf.hiAt 0) key with
    | .error _ => .error ()
    | .ok (_, cty) =>
      match nestContKeyFO cf natOps (seedFuelFO key.ds fuelSlack) [] 0 key.cname key.lvls
          key.ds nPc cty st with
      | .error _ => .error ()
      | .ok (_, st) => nestSeedsFO cf natOps ks st

end Ix.Kernel

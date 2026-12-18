module

public import IxCK.Kernel.Checker.BlockFastTail

@[expose] public section

/-!
# First-order uniform installer: the classes

A concrete `SilentM md` copy of `checkBlockClasses` (`IxCK/Kernel/Inductives/GenRec.lean`):
the pre-pass `classRead`, every class key made checkable (`classKeyOf`), every class
resolved as a major (`targetMajorOf`, `targetMajorPins`, `IxCK/Kernel/Inductives/RecCheck.lean`)
and the one-class-per-member check.  The lookups `fe₁.find?` of the formers' index are
`indexedFind? trie 0` over the formers' environment's trie; the parameter-count reader the
pre-pass takes as a function is `classNPcIdx trie names nP`.  The equalities are in
`IxCK/Kernel/Verify/BlockFastClasses.lean`.
-/

namespace Ix.Kernel

variable {md : Mode}

/-! ## The pre-pass -/

/-- First-order `classNPcOf p fe`: the block's parameter count at a member, the stored
`IndCaps`' otherwise. -/
def classNPcIdx (trie : FinalTrie md) (names : List (Key md)) (nP : Nat) (I : Key md) : Nat :=
  if keyListContainsFO names I then nP
  else
    match indexedFind? trie 0 I with
    | some ci =>
      match ci with
      | .indInfo _ caps => caps.nparams
      | .axiomInfo _ => 0 | .defnInfo _ _ _ => 0 | .thmInfo _ _ => 0 | .ctorInfo _ _ _ => 0
      | .recInfo _ _ _ _ => 0 | .projInfo _ => 0
    | none => 0

/-- First-order `xs.findIdx? (· == n)` on natural numbers, from position `i`. -/
def natIndexOfFO (n : Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: xs, i => if Nat.beq x n then some i else natIndexOfFO n xs (i + 1)

/-- First-order `classOfMotiveVar`. -/
def classOfMotiveVarFO (nP : Nat) (motPos : List Nat) (p : Nat) : Option Nat :=
  if Nat.ble nP p then natIndexOfFO (p - nP) motPos 0 else none

/-- The inductive hypothesis a binder `x` of a minor premise opened at depth `d` reads as,
if any: the class of its conclusion's motive and the field its last argument names. -/
def classMinorIhFO (nP : Nat) (motPos : List Nat) (d : Nat) (x : Expr md) :
    Option (Nat × Nat) :=
  match x.fvarTypeD.piResult.getAppFn with
  | .fvar p' _ =>
    match classOfMotiveVarFO nP motPos p' with
    | some t =>
      match x.fvarTypeD.piResult.getAppArgs.getLast? with
      | some a =>
        match a.getAppFn with
        | .fvar f _ => if Nat.ble d f then some (f - d, t) else none
        | .bvar _ => none | .sort _ => none | .const _ _ => none | .app _ _ => none
        | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none | .lit _ => none
        | .proj _ _ _ => none
      | none => none
    | none => none
  | .bvar _ => none | .sort _ => none | .const _ _ => none | .app _ _ => none
  | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none | .lit _ => none
  | .proj _ _ _ => none

/-- First-order `(List.range' s n).filterMap fun q => classMinorIh (fvs.getD q default)`. -/
def classMinorIhsFO (nP : Nat) (motPos : List Nat) (d : Nat) (fvs : List (Expr md)) :
    Nat → Nat → List (Nat × Nat)
  | _, 0 => []
  | s, n + 1 =>
    match classMinorIhFO nP motPos d (fvs.getD s default) with
    | some r => r :: classMinorIhsFO nP motPos d fvs (s + 1) n
    | none => classMinorIhsFO nP motPos d fvs (s + 1) n

/-- First-order `classReadMinor`. -/
def classReadMinorFO (nP : Nat) (motPos : List Nat) (d : Nat) (dom : Expr md) :
    Option (ClassSlot md) :=
  match openPisAtFvarsFO dom.piBinders.1.length dom d with
  | none => none
  | some q =>
    match q.2.getAppFn with
    | .fvar p _ =>
      match classOfMotiveVarFO nP motPos p with
      | none => none
      | some c =>
        match q.2.getAppArgs.getLast? with
        | none => none
        | some last =>
          match last.getAppFn with
          | .const C _ => some (.minor c C (classMinorIhsFO nP motPos d q.1 0 q.1.length))
          | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
          | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
          | .lit _ => none | .proj _ _ _ => none
    | .bvar _ => none | .sort _ => none | .const _ _ => none | .app _ _ => none
    | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none | .lit _ => none
    | .proj _ _ _ => none

/-- A motive binder's domain `dom` (its telescope ends in a sort) read as a class. -/
def classReadMotiveFO (trie : FinalTrie md) (names : List (Key md)) (nP : Nat) (dom : Expr md) :
    Option (ClassSlot md) :=
  match dom.piBinders.1.getLast? with
  | none => none
  | some b =>
    match b.1.getAppFn with
    | .const I us => some (.motive ⟨I, us, b.1.getAppArgs.take (classNPcIdx trie names nP I)⟩)
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
    | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none | .lit _ => none
    | .proj _ _ _ => none

/-- First-order `classReadSlots` at the parameter-count reader `classNPcIdx trie names nP`. -/
def classReadSlotsFO (trie : FinalTrie md) (names : List (Key md)) (nP np : Nat) :
    Nat → List Nat → Nat → Expr md → Option (List (ClassSlot md))
  | 0, _, _, _ => some []
  | n + 1, motPos, d, e =>
    match e with
    | .forallE dom body _ =>
      let slot? := match dom.piResult with
        | .sort _ => classReadMotiveFO trie names nP dom
        | .bvar _ | .fvar _ _ | .const _ _ | .app _ _ | .lam _ _ _ | .forallE _ _ _
        | .letE _ _ _ _ | .lit _ | .proj _ _ _ => classReadMinorFO np motPos d dom
      match slot? with
      | none => none
      | some slot =>
        let motPos' := match slot with
          | .motive _ => motPos ++ [d - np]
          | .minor _ _ _ => motPos
        match classReadSlotsFO trie names nP np n motPos' (d + 1)
            (instantiate1FO body (.fvar d dom) 0) with
        | none => none
        | some rest => some (slot :: rest)
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none | .lit _ => none
    | .proj _ _ _ => none

/-- Is the prefix slot `s` a motive? -/
def classIsMotiveAtFO (slots : List (ClassSlot md)) (s : Nat) : Bool :=
  match slots[s]? with
  | some (.motive _) => true
  | some (.minor _ _ _) => false
  | none => false

/-- First-order `(List.range' s n).filter (classIsMotiveAtFO slots)`. -/
def classMotivePosFO (slots : List (ClassSlot md)) : Nat → Nat → List Nat
  | _, 0 => []
  | s, n + 1 =>
    if classIsMotiveAtFO slots s then s :: classMotivePosFO slots (s + 1) n
    else classMotivePosFO slots (s + 1) n

/-- The class a recursor's conclusion `motive_c ı⃗ t` eliminates, per the pre-pass. -/
def classRecClsOfFO (nP : Nat) (motPos : List Nat) (rc : RecShape md) : Option Nat :=
  match openPisAtFvarsFO (rc.mI + 1) rc.cvR.type 0 with
  | none => none
  | some q =>
    match q.2.getAppFn with
    | .fvar p _ => classOfMotiveVarFO nP motPos p
    | .bvar _ => none | .sort _ => none | .const _ _ => none | .app _ _ => none
    | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none | .lit _ => none
    | .proj _ _ _ => none

/-- First-order `recs.mapM (classRecClsOfFO nP motPos)`. -/
def classRecClsFO (nP : Nat) (motPos : List Nat) : List (RecShape md) → Option (List Nat)
  | [] => some []
  | rc :: rest =>
    match classRecClsOfFO nP motPos rc with
    | none => none
    | some c =>
      match classRecClsFO nP motPos rest with
      | none => none
      | some cs => some (c :: cs)

/-- The pre-pass's reading from its slots and its per-recursor classes. -/
def classReadMkFO (slots : List (ClassSlot md)) : Option (List Nat) → Option (ClassRead md)
  | none => none
  | some recCls => some ⟨slots, recCls⟩

/-- First-order `classRead p.nP (classNPcOf p fe) p.recs`, `fe` indexed by `trie`. -/
def classReadFO (trie : FinalTrie md) (names : List (Key md)) (nP : Nat)
    (recs : List (RecShape md)) : Option (ClassRead md) :=
  match recs with
  | [] => none
  | rc0 :: _ =>
    match openPisAtFvarsFO nP rc0.cvR.type 0 with
    | none => none
    | some q =>
      match classReadSlotsFO trie names nP nP (rc0.rP - nP) [] nP q.2 with
      | none => none
      | some slots =>
        classReadMkFO slots (classRecClsFO nP (classMotivePosFO slots 0 slots.length) recs)

/-! ## The class keys -/

/-- First-order `ClassRead.classes`. -/
def classKeysOfSlotsFO : List (ClassSlot md) → List (ClassKey md)
  | [] => []
  | s :: rest =>
    match s with
    | .motive k => k :: classKeysOfSlotsFO rest
    | .minor _ _ _ => classKeysOfSlotsFO rest

/-- First-order `targetCanonParams pfvs` (`replaceFVars fun i => pfvs[i]?`). -/
def canonParamsFO (pfvs : List (Expr md)) : Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar i ty =>
    match pfvs[i]? with
    | some v => v
    | none => .fvar i ty
  | .sort u => .sort u
  | .const n us => .const n us
  | .app a b => .app (canonParamsFO pfvs a) (canonParamsFO pfvs b)
  | .lam ty body m => .lam (canonParamsFO pfvs ty) (canonParamsFO pfvs body) m
  | .forallE ty body m => .forallE (canonParamsFO pfvs ty) (canonParamsFO pfvs body) m
  | .letE ty v body l =>
    .letE (canonParamsFO pfvs ty) (canonParamsFO pfvs v) (canonParamsFO pfvs body) l
  | .lit l => .lit l
  | .proj s i e => .proj s i (canonParamsFO pfvs e)

/-- First-order `ds.map (targetCanonParams pfvs)`. -/
def canonParamsListFO (pfvs : List (Expr md)) : List (Expr md) → List (Expr md)
  | [] => []
  | e :: es => canonParamsFO pfvs e :: canonParamsListFO pfvs es

/-- First-order `ds.all fun x => x.bvarB == 0 && x.fvarB ≤ nP`. -/
def paramsClosedFO (nP : Nat) : List (Expr md) → Bool
  | [] => true
  | x :: xs => Nat.beq (bvarBoundFO x) 0 && Nat.ble x.fvarRange nP && paramsClosedFO nP xs

/-- First-order `ds.mapM (ops.annotate env d)` at the first-order operations over `trie`. -/
def annotateListFO (trie : FinalTrie md) (d : Nat) (natOps : Bool) :
    List (Expr md) → SilentM md (List (Expr md))
  | [] => .ok []
  | e :: es =>
    match annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) false d e with
    | .error _ => .error ()
    | .ok e' =>
      match annotateListFO trie d natOps es with
      | .error _ => .error ()
      | .ok es' => .ok (e' :: es')

/-- First-order `classKeyOf`. -/
def classKeyOfFO (trie : FinalTrie md) (nP : Nat) (params : List (Expr md)) (natOps : Bool)
    (k : ClassKey md) : SilentM md (ClassKey md) :=
  let ds := canonParamsListFO params k.ds
  if !paramsClosedFO nP ds then .error ()
  else
    match annotateListFO trie nP natOps ds with
    | .error _ => .error ()
    | .ok ds' => .ok { ind := k.ind, lvls := k.lvls, ds := ds' }

/-- First-order `keys.mapM (classKeyOf ops env nP params)`. -/
def classKeysFO (trie : FinalTrie md) (nP : Nat) (params : List (Expr md)) (natOps : Bool) :
    List (ClassKey md) → SilentM md (List (ClassKey md))
  | [] => .ok []
  | k :: ks =>
    match classKeyOfFO trie nP params natOps k with
    | .error _ => .error ()
    | .ok k' =>
      match classKeysFO trie nP params natOps ks with
      | .error _ => .error ()
      | .ok ks' => .ok (k' :: ks')

/-! ## A class resolved as a major -/

/-- First-order `names.findIdx? (· == I)`, from position `i`. -/
def keyIndexOfFO (I : Key md) : List (Key md) → Nat → Option Nat
  | [], _ => none
  | n :: ns, i => if keyEqFO n I then some i else keyIndexOfFO I ns (i + 1)

/-- First-order `nestCtorEntry C` at a stored constant. -/
def nestCtorEntryFO (C : Key md) (ci : ConstantInfo md) : Option (ConstantVal md × Nat × Nat) :=
  match ci with
  | .ctorInfo cv nPc nF =>
    match stripPisFO (nPc + nF) cv.type with
    | some q =>
      match q.2.getAppFn with
      | .const n _ => if keyEqFO n C then some (cv, nPc, nF) else none
      | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
      | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none | .lit _ => none
      | .proj _ _ _ => none
    | none => none
  | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
  | .indInfo _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none

/-- First-order `ns.filterMap fun n => (find? n).bind (nestCtorEntry C)` over `trie`. -/
def nestCtorEntriesIdx (trie : FinalTrie md) (C : Key md) :
    List (Key md) → List (ConstantVal md × Nat × Nat)
  | [] => []
  | n :: ns =>
    match indexedFind? trie 0 n with
    | some ci =>
      match nestCtorEntryFO C ci with
      | some e => e :: nestCtorEntriesIdx trie C ns
      | none => nestCtorEntriesIdx trie C ns
    | none => nestCtorEntriesIdx trie C ns

/-- First-order `cs.map fun c => (c.1, c.2.2)`. -/
def ctorEntriesFieldsFO : List (ConstantVal md × Nat × Nat) → List (ConstantVal md × Nat)
  | [] => []
  | c :: cs => (c.1, c.2.2) :: ctorEntriesFieldsFO cs

/-- First-order `nestContainer` at the lookup of `trie`. -/
def nestContainerIdx (trie : FinalTrie md) (C : Key md) :
    Option (Nat × List (ConstantVal md × Nat)) :=
  match indexedFind? trie 0 C with
  | some ci =>
    match ci with
    | .indInfo _ caps =>
      match nestCtorEntriesIdx trie C caps.ctors with
      | [] => some (caps.nparams, [])
      | c :: cs => some (c.2.1, ctorEntriesFieldsFO (c :: cs))
    | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
    | .ctorInfo _ _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none
  | none => none

/-- First-order `nestCtorsResolved` at the lookup of `trie`. -/
def nestCtorsResolvedLoopFO (trie : FinalTrie md) (I : Key md) : List (Key md) → Bool
  | [] => true
  | n :: ns =>
    (match indexedFind? trie 0 n with
      | some ci =>
        match nestCtorEntryFO I ci with
        | some _ => true
        | none => false
      | none => false) && nestCtorsResolvedLoopFO trie I ns

/-- First-order `nestCtorsResolved (indexedFind? trie 0)`. -/
def nestCtorsResolvedIdx (trie : FinalTrie md) (I : Key md) : Bool :=
  match indexedFind? trie 0 I with
  | some ci =>
    match ci with
    | .indInfo _ caps => nestCtorsResolvedLoopFO trie I caps.ctors
    | .axiomInfo _ => true | .defnInfo _ _ _ => true | .thmInfo _ _ => true
    | .ctorInfo _ _ _ => true | .recInfo _ _ _ _ => true | .projInfo _ => true
  | none => true

/-- First-order `Expr.nestOcc`. -/
def nestOccFO (names : List (Key md)) (lo hi : Nat) : Expr md → Bool
  | .bvar _ => false
  | .sort _ => false
  | .lit _ => false
  | .fvar i _ => Nat.ble lo i && Nat.blt i hi
  | .const n _ => keyListContainsFO names n
  | .app f a => nestOccFO names lo hi f || nestOccFO names lo hi a
  | .lam ty body _ => nestOccFO names lo hi ty || nestOccFO names lo hi body
  | .forallE ty body _ => nestOccFO names lo hi ty || nestOccFO names lo hi body
  | .letE ty val body _ =>
    nestOccFO names lo hi ty || nestOccFO names lo hi val || nestOccFO names lo hi body
  | .proj _ _ sub => nestOccFO names lo hi sub

/-- First-order `ds.any (·.nestOcc names lo hi)`. -/
def anyNestOccFO (names : List (Key md)) (lo hi : Nat) : List (Expr md) → Bool
  | [] => false
  | e :: es => nestOccFO names lo hi e || anyNestOccFO names lo hi es

/-- `instPisWith` one binder at a time, each argument instantiated into the rest in its own pass. -/
def instPisWithStepFO : List (Expr md) → Expr md → Option (Expr md)
  | [], e => some e
  | a :: as, e =>
    match e with
    | .forallE _ body _ => instPisWithStepFO as (instantiate1FO body a 0)
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none | .lit _ => none
    | .proj _ _ _ => none

/-- The body under one syntactic Π per argument. -/
def peelPisFO : List (Expr md) → Expr md → Option (Expr md)
  | [], e => some e
  | _ :: as, e =>
    match e with
    | .forallE _ body _ => peelPisFO as body
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none | .lit _ => none
    | .proj _ _ _ => none

/-- First-order `instPisWith`: when the arguments are closed and the term has a syntactic Π per
argument, the body instantiated with all of them in one pass; otherwise one binder at a time
(an instantiated argument may itself supply the next binders). -/
def instPisWithFO (as : List (Expr md)) (e : Expr md) : Option (Expr md) :=
  let rs := listRevFast as
  match (if allBVarClosedFO rs then peelPisFO as e else none) with
  | some b => some (instantiateListClosedFO b rs 0)
  | none => instPisWithStepFO as e

/-- First-order `targetOutsideInst` at the lookup of `trie`. -/
def targetOutsideInstFO (trie : FinalTrie md) (I : Key md) (us : List Level)
    (ds : List (Expr md)) : SilentM md (Nat × Level) :=
  match indexedFind? trie 0 I with
  | some ci =>
    match ci with
    | .indInfo cvI _ =>
      match instPisWithFO ds (exprInstLevelParamsFO cvI.levelParams us cvI.type) with
      | none => .error ()
      | some ty =>
        match ty.piBinders.2 with
        | .sort s => .ok (ty.piBinders.1.length, s)
        | .bvar _ => .error () | .fvar _ _ => .error () | .const _ _ => .error ()
        | .app _ _ => .error () | .lam _ _ _ => .error () | .forallE _ _ _ => .error ()
        | .letE _ _ _ _ => .error () | .lit _ => .error () | .proj _ _ _ => .error ()
    | .axiomInfo _ => .error () | .defnInfo _ _ _ => .error () | .thmInfo _ _ => .error ()
    | .ctorInfo _ _ _ => .error () | .recInfo _ _ _ _ => .error () | .projInfo _ => .error ()
  | none => .error ()

/-- First-order `targetMajorOf` at the lookup of `trie`. -/
def targetMajorOfFO (trie : FinalTrie md) (p : BlockShape md)
    (ctorsAs : List (List ((ConstantVal md) × Nat))) (pfvs fvs : List (Expr md))
    (mty : Expr md) : SilentM md (TargetMajor md) :=
  let args := mty.getAppArgsFast
  match mty.getAppFn with
  | .const I us =>
    match keyIndexOfFO I (memberNamesFO p.members) 0 with
    | some t =>
      match p.members[t]? with
      | none => .error ()
      | some ms =>
        match ctorsAs[t]? with
        | none => .error ()
        | some ctorsA =>
          if !(levelListEqFO us (levelParamsToLevels (blockLpsFO p.members)) &&
              exprListEqFO (args.take p.nP) (fvs.take p.nP)) then .error ()
          else
            .ok { ind := I, lvls := us, ds := fvs.take p.nP, nPc := p.nP, nIdx := ms.nIdx,
                  ctors := ctorsA, member := some t, pfvs := pfvs }
    | none =>
      if keyEqFO I quotName then .error ()
      else
        match nestContainerIdx trie I with
        | none => .error ()
        | some (nPc, ctors) =>
          let ds := args.take nPc
          if !nestCtorsResolvedIdx trie I then .error ()
          else if !(Nat.beq ds.length nPc && paramsClosedFO p.nP ds) then .error ()
          else if !anyNestOccFO (memberNamesFO p.members) 0 0 ds then .error ()
          else
            match targetOutsideInstFO trie I us ds with
            | .error _ => .error ()
            | .ok (nIdx, sI) =>
              match Level.isEquiv sI p.resSort with
              | none => .error ()
              | some b =>
                if !b then .error ()
                else
                  .ok { ind := I, lvls := us, ds := ds, nPc := nPc, nIdx := nIdx,
                        ctors := ctors, member := none, pfvs := pfvs }
  | .bvar _ => .error () | .fvar _ _ => .error () | .sort _ => .error () | .app _ _ => .error ()
  | .lam _ _ _ => .error () | .forallE _ _ _ => .error () | .letE _ _ _ _ => .error ()
  | .lit _ => .error () | .proj _ _ _ => .error ()

/-- First-order `targetPinTys`. -/
def targetPinTysFO (trie : FinalTrie md) (d : Nat) (natOps : Bool) :
    List (Expr md) → SilentM md Unit
  | [] => .ok ()
  | x :: xs =>
    match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) d x with
    | .error _ => .error ()
    | .ok _ => targetPinTysFO trie d natOps xs

/-- First-order `targetMajorPins`. -/
def targetMajorPinsFO (trie : FinalTrie md) (rP : Nat) (M : TargetMajor md) (natOps : Bool) :
    SilentM md Unit :=
  match M.member with
  | none =>
    match targetPinTysFO trie rP natOps M.ds with
    | .error _ => .error ()
    | .ok _ =>
      match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) rP
          (Expr.mkAppN (.const M.ind M.lvls) M.ds) with
      | .error _ => .error ()
      | .ok _ => .ok ()
  | some _ => .ok ()

/-- First-order `classMajors`. -/
def classMajorsFO (trie : FinalTrie md) (p : BlockShape md)
    (ctorsAs : List (List ((ConstantVal md) × Nat))) (pfvs : List (Expr md)) (natOps : Bool) :
    List (ClassKey md) → SilentM md (List (TargetMajor md))
  | [] => .ok []
  | key :: keys =>
    match targetMajorOfFO trie p ctorsAs pfvs pfvs (Expr.mkAppN (.const key.ind key.lvls) key.ds)
    with
    | .error _ => .error ()
    | .ok M =>
      match targetMajorPinsFO trie p.nP M natOps with
      | .error _ => .error ()
      | .ok _ =>
        match classMajorsFO trie p ctorsAs pfvs natOps keys with
        | .error _ => .error ()
        | .ok Ms => .ok (M :: Ms)

/-- First-order `(Ms.filter (·.member == some t)).length`. -/
def classCountAtFO (t : Nat) : List (TargetMajor md) → Nat
  | [] => 0
  | M :: Ms =>
    match M.member with
    | some u => if Nat.beq u t then classCountAtFO t Ms + 1 else classCountAtFO t Ms
    | none => classCountAtFO t Ms

/-- First-order `(List.range' s n).all fun t => (Ms.filter (·.member == some t)).length == 1`. -/
def classOnePerMemberFO (Ms : List (TargetMajor md)) : Nat → Nat → Bool
  | _, 0 => true
  | s, n + 1 => Nat.beq (classCountAtFO s Ms) 1 && classOnePerMemberFO Ms (s + 1) n

/-- First-order `checkBlockClasses` over the formers' environment's trie. -/
def checkBlockClassesFO (trie : FinalTrie md) (p : BlockShape md) (params : List (Expr md))
    (ctorsAs : List (List ((ConstantVal md) × Nat))) (natOps : Bool) :
    SilentM md (ClassRead md × List (TargetMajor md)) :=
  match classReadFO trie (memberNamesFO p.members) p.nP p.recs with
  | none => .error ()
  | some rd =>
    match classKeysFO trie p.nP params natOps (classKeysOfSlotsFO rd.slots) with
    | .error _ => .error ()
    | .ok keys =>
      match classMajorsFO trie p ctorsAs params natOps keys with
      | .error _ => .error ()
      | .ok Ms =>
        if !classOnePerMemberFO Ms 0 p.members.length then .error ()
        else .ok (rd, Ms)

end Ix.Kernel

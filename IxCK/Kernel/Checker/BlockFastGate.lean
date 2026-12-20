module

public import IxCK.Kernel.Checker.BlockFastTail

@[expose] public section

/-!
# First-order uniform installer: the pass gate

`gatePassFO` is `gatePass recs? (fastOpsSilentNat natOps fastCheckFuel false)` (the pass gate of
`IxCK/Kernel/Inductives/BlockGateLean.lean`) over `SilentM md`, with every check at its position.

* The environment's inductive types (`gateContainerView`) are read through the formers'
  environment's trie (`gateContainerViewFO`); the G3, G4 and G7 functions of
  `IxCK/Kernel/Inductives/Gate/Nested.lean` that take that view as a function argument have
  copies here taking the trie.
* The auxiliary types' index counts (`gateWhnfPis`) reduce at the formers' environment's trie.
* G4's reductions (`gateCtorIHs`) run at the formers' environment extended by the auxiliary
  keys as axioms, whose trie is the formers' trie with those axioms overlaid, built once.
* The Gate functions that take no function argument are called as they are.
-/

namespace Ix.Kernel

open Ix.Kernel.Inductives.Gate

variable {md : Mode}

/-! ## The environment's inductive types -/

/-- The constructor types of an installed former, by key. -/
def gateCtorTypesFO (trie : FinalTrie md) : List (Key md) → Option (List (Expr md))
  | [] => some []
  | c :: cs =>
    match indexedFind? trie 0 c with
    | some (.ctorInfo cvC _ _) =>
      match gateCtorTypesFO trie cs with
      | some ts => some (cvC.type :: ts)
      | none => none
    | _ => none

/-- The members of an installed block, by key. -/
def gateMembersFO (trie : FinalTrie md) : List (Key md) → Option (List (ContainerMember md))
  | [] => some []
  | J :: Js =>
    match indexedFind? trie 0 J with
    | some (.indInfo cvJ capsJ) =>
      match gateCtorTypesFO trie capsJ.ctors with
      | some cts =>
        match gateMembersFO trie Js with
        | some ms => some ({ key := J, type := cvJ.type, ctorTypes := cts } :: ms)
        | none => none
      | none => none
    | _ => none

/-- First-order `gateContainerView`, at the lookup of `trie`. -/
def gateContainerViewFO (trie : FinalTrie md) (names : List (Key md)) (I : Key md) :
    Option (ContainerView md) :=
  if memKey names I then none
  else
    match indexedFind? trie 0 I with
    | some (.indInfo cv caps) =>
      if caps.all.isEmpty then none
      else
        match gateMembersFO trie caps.all with
        | some members => some { nParams := caps.nparams, nLvls := cv.levelParams.length, members }
        | none => none
    | _ => none

/-! ## G3 -/

/-- `nestedApp?` at the view `gateContainerViewFO trie names`. -/
def nestedAppFO (names : List (Key md)) (trie : FinalTrie md) (e : Expr md) :
    Option (Key md × List Level × List (Expr md) × ContainerView md) :=
  match appHead e with
  | .const I us =>
    if memKey names I then none
    else
      match gateContainerViewFO trie names I with
      | none => none
      | some view =>
        let args := appArgs e
        if view.nParams > args.length then none
        else if anyOcc names (args.take view.nParams) then some (I, us, args, view)
        else none
  | _ => none

/-- `scan` at the view `gateContainerViewFO trie names`. -/
def scanFO (names : List (Key md)) (trie : FinalTrie md) :
    Nat → Expr md → List (AuxType md) → Walk md
  | d, e@(.app f a), aux =>
    match nestedAppFO names trie e with
    | some (I, us, args, view) => onNested I us args view d aux
    | none =>
      match scanFO names trie d f aux with
      | .ok aux => scanFO names trie d a aux
      | s => s
  | d, .lam t b _, aux | d, .forallE t b _, aux =>
    match scanFO names trie d t aux with
    | .ok aux => scanFO names trie (d + 1) b aux
    | s => s
  | d, .letE t v b _, aux =>
    match scanFO names trie d t aux with
    | .ok aux =>
      match scanFO names trie d v aux with
      | .ok aux => scanFO names trie (d + 1) b aux
      | s => s
    | s => s
  | d, .proj _ _ x, aux => scanFO names trie d x aux
  | _, .bvar _, aux | _, .fvar _ _, aux | _, .sort _, aux | _, .const _ _, aux
  | _, .lit _, aux => .ok aux

/-- `scanAll` at the view `gateContainerViewFO trie names`. -/
def scanAllFO (names : List (Key md)) (trie : FinalTrie md) :
    List (Expr md) → List (AuxType md) → Walk md
  | [], aux => .ok aux
  | b :: bs, aux =>
    match scanFO names trie 0 b aux with
    | .ok aux => scanAllFO names trie bs aux
    | s => s

/-- `auxLoop` at the view `gateContainerViewFO trie names`. -/
def auxLoopFO (names : List (Key md)) (trie : FinalTrie md) (cap : Nat) :
    Nat → Nat → List (AuxType md) → AuxOutcome md
  | 0, _, _ => .stop (.decline "auxiliary walk out of fuel")
  | fuel + 1, i, aux =>
    if aux.length > cap then .overflow aux
    else
      match aux[i]? with
      | none => .list aux
      | some a =>
        match scanAllFO names trie a.ctorBodies aux with
        | .ok aux => auxLoopFO names trie cap fuel (i + 1) aux
        | .stop v => .stop v

/-- `auxList` at the view `gateContainerViewFO trie names`. -/
def auxListFO (names : List (Key md)) (nP : Nat) (memberCtors : List (Expr md))
    (trie : FinalTrie md) (cap : Nat) : AuxOutcome md :=
  match peelAll nP memberCtors with
  | none => .stop (.reject "invalid inductive datatype declaration, incorrect number of parameters")
  | some bodies =>
    match scanAllFO names trie bodies [] with
    | .stop v => .stop v
    | .ok aux => auxLoopFO names trie cap (cap + 2) 0 aux

/-- `inputClassesGo` at the view `gateContainerViewFO trie names`. -/
def inputClassesGoFO (names : List (Key md)) (trie : FinalTrie md)
    (nP k : Nat) : Nat → Nat → Expr md → Option (List (Inductives.Gate.ClassKey md))
  | 0, _, _ => some []
  | n + 1, j, .forallE motiveTy rest _ =>
    match motiveMajor motiveTy with
    | none => none
    | some (major, off) =>
      let depth := nP + j + off
      let nArgs? : Option Nat :=
        if j < k then some nP
        else
          match appHead major with
          | .const h _ =>
            match gateContainerViewFO trie names h with
            | some view => some view.nParams
            | none => none
          | _ => none
      match nArgs? with
      | none => none
      | some nArgs =>
        match classOfMajor nP depth nArgs major with
        | none => none
        | some c =>
          if j < k then
            if names[j]? == some c.head then inputClassesGoFO names trie nP k n (j + 1) rest
            else none
          else
            match inputClassesGoFO names trie nP k n (j + 1) rest with
            | none => none
            | some cs => some (c :: cs)
  | _ + 1, _, _ => none

/-- `inputClasses` at the view `gateContainerViewFO trie names`. -/
def inputClassesFO (names : List (Key md)) (trie : FinalTrie md)
    (nP nM : Nat) (recType : Expr md) : Option (List (Inductives.Gate.ClassKey md)) :=
  match stripPiN nP recType with
  | none => none
  | some afterParams => inputClassesGoFO names trie nP names.length nM 0 afterParams

/-- `auxClasses` (G3) at the view `gateContainerViewFO trie names`. -/
def auxClassesFO (names : List (Key md)) (nP : Nat) (memberCtors : List (Expr md))
    (trie : FinalTrie md) (nM : Nat) (recType : Expr md) :
    Except Verdict (List (AuxType md)) :=
  let k := names.length
  if nM < k then .error (.reject "fewer motives than members")
  else
    match inputClassesFO names trie nP nM recType with
    | none => .error (.reject "the recursor's motives do not have the shape of Lean's")
    | some input =>
      match auxListFO names nP memberCtors trie (nM - k) with
      | .stop v => .error v
      | .overflow _ => .error (mismatch input)
      | .list aux =>
        match sameClasses aux input with
        | some true => .ok aux
        | some false => .error (mismatch input)
        | none => .error (.decline "level comparison undecided while comparing auxiliary classes")

/-! ## G4's rewriting -/

/-- First-order `ds.map (Expr.lowerBVars d 0)`. -/
def lowerAllFO (d : Nat) : List (Expr md) → List (Expr md)
  | [] => []
  | e :: es => e.lowerBVars d 0 :: lowerAllFO d es

/-- `rewriteNested` at the view `gateContainerViewFO trie names`. -/
def rewriteNestedFO (names : List (Key md)) (trie : FinalTrie md)
    (nLvls nP : Nat) (aux : List (AuxType md)) (auxKeys : List (Key md)) :
    Nat → Expr md → Except Verdict (Expr md)
  | d, e@(.app f a) =>
    match nestedAppFO names trie e with
    | some (I, us, args, view) =>
      let ds := args.take view.nParams
      if anyLooseBelow d ds then
        .error (.reject "invalid nested inductive datatype, nested inductive datatypes \
          parameters cannot contain local variables")
      else
        match findKey I us (lowerAllFO d ds) aux 0 with
        | some (some j) =>
          match auxKeys[j]? with
          | some k =>
            .ok (mkAppList (.const k (paramLevels nLvls)) (paramBVars nP d ++ args.drop view.nParams))
          | none => .error (.decline "no key for an auxiliary type")
        | some none => .error (.decline "a nested occurrence is not in the auxiliary list")
        | none => .error (.decline "two nested occurrences agree only up to level equivalence; \
            the stored levels do not determine whether Lean identifies them")
    | none =>
      match rewriteNestedFO names trie nLvls nP aux auxKeys d f with
      | .ok f' =>
        match rewriteNestedFO names trie nLvls nP aux auxKeys d a with
        | .ok a' => .ok (.app f' a')
        | .error v => .error v
      | .error v => .error v
  | d, .lam t b m =>
    match rewriteNestedFO names trie nLvls nP aux auxKeys d t with
    | .ok t' =>
      match rewriteNestedFO names trie nLvls nP aux auxKeys (d + 1) b with
      | .ok b' => .ok (.lam t' b' m)
      | .error v => .error v
    | .error v => .error v
  | d, .forallE t b m =>
    match rewriteNestedFO names trie nLvls nP aux auxKeys d t with
    | .ok t' =>
      match rewriteNestedFO names trie nLvls nP aux auxKeys (d + 1) b with
      | .ok b' => .ok (.forallE t' b' m)
      | .error v => .error v
    | .error v => .error v
  | d, .letE t v b l =>
    match rewriteNestedFO names trie nLvls nP aux auxKeys d t with
    | .ok t' =>
      match rewriteNestedFO names trie nLvls nP aux auxKeys d v with
      | .ok v' =>
        match rewriteNestedFO names trie nLvls nP aux auxKeys (d + 1) b with
        | .ok b' => .ok (.letE t' v' b' l)
        | .error w => .error w
      | .error w => .error w
    | .error w => .error w
  | d, .proj s i x =>
    match rewriteNestedFO names trie nLvls nP aux auxKeys d x with
    | .ok x' => .ok (.proj s i x')
    | .error v => .error v
  | _, e@(.bvar _) | _, e@(.fvar _ _) | _, e@(.sort _) | _, e@(.const _ _) | _, e@(.lit _) => .ok e

/-- `auxRewrite` at the view `gateContainerViewFO trie names`. -/
def auxRewriteFO (names : List (Key md)) (trie : FinalTrie md)
    (nLvls nP : Nat) (aux : List (AuxType md)) (auxKeys : List (Key md)) (ctorType : Expr md) :
    Except Verdict (Expr md) :=
  match stripPiN nP ctorType with
  | none => .error (.reject "invalid inductive datatype declaration, incorrect number of parameters")
  | some body =>
    match rewriteNestedFO names trie nLvls nP aux auxKeys 0 body with
    | .ok body' => .ok (rewrapParams ctorType body' nP)
    | .error v => .error v

/-! ## G7 -/

/-- `recsAtClasses` at the view `gateContainerViewFO trie names`. -/
def recsAtClassesFO (names : List (Key md)) (nP prefixLen : Nat) (aux : List (AuxType md))
    (trie : FinalTrie md) : Nat → List (Expr md) → Option Bool
  | _, [] => some true
  | j, r :: rs =>
    let k := names.length
    if j < k then
      match recMajorClass nP prefixLen nP r with
      | some c => if names[j]? == some c.head then recsAtClassesFO names nP prefixLen aux trie (j + 1) rs
        else some false
      | none => some false
    else
      match aux[j - k]? with
      | none => some false
      | some a =>
        match gateContainerViewFO trie names a.head with
        | none => some false
        | some view =>
          match recMajorClass nP prefixLen view.nParams r with
          | none => some false
          | some c =>
            optAnd (keyEq a.head a.lvls a.ds c.head c.lvls c.ds)
              (recsAtClassesFO names nP prefixLen aux trie (j + 1) rs)

/-- `oneRecPerClass` (G7) at the view `gateContainerViewFO trie names`. -/
def oneRecPerClassFO (names : List (Key md)) (nP prefixLen : Nat) (aux : List (AuxType md))
    (trie : FinalTrie md) (recTypes : List (Expr md)) : Verdict :=
  if recTypes.length != names.length + aux.length then
    .reject "the block does not carry exactly one recursor per member and auxiliary type"
  else
    match recsAtClassesFO names nP prefixLen aux trie 0 recTypes with
    | some true => .ok
    | some false => .reject "a recursor does not eliminate the class at its position"
    | none => .decline "level comparison undecided while matching recursors to classes"

/-! ## The `let` placement -/

/-- First-order `ms.any fun ms => gateHasLet ms.cvT.type`. -/
def membersHaveLetFO : List (MemberShape md) → Bool
  | [] => false
  | ms :: rest => gateHasLet ms.cvT.type || membersHaveLetFO rest

/-- First-order `es.any gateHasLet`. -/
def exprsHaveLetFO : List (Expr md) → Bool
  | [] => false
  | e :: rest => gateHasLet e || exprsHaveLetFO rest

/-- First-order `aux.any fun a => gateHasLet a.type || a.ctorBodies.any gateHasLet`. -/
def auxHasLetFO : List (AuxType md) → Bool
  | [] => false
  | a :: rest => (gateHasLet a.type || exprsHaveLetFO a.ctorBodies) || auxHasLetFO rest

/-- First-order `ms.all fun ms => !gateHasLet ms.cvT.type`. -/
def membersLetFreeFO : List (MemberShape md) → Bool
  | [] => true
  | ms :: rest => !gateHasLet ms.cvT.type && membersLetFreeFO rest

/-- First-order `bs.all fun (d, _) => !occConst names d`. -/
def domsMemberFreeFO (names : List (Key md)) : List (Expr md × BinderMeta) → Bool
  | [] => true
  | (d, _) :: rest => !occConst names d && domsMemberFreeFO names rest

/-- `gateLetsPlaced`'s test on one constructor list. -/
def ctorsLetsPlacedFO (names : List (Key md)) (nP : Nat) : List (ConstantVal md × Nat) → Bool
  | [] => true
  | (cv, nF) :: rest =>
    (if gateHasLet cv.type then
      match cv.type.stripPis (nP + nF) with
      | some (bs, res) => !gateHasLet res && domsMemberFreeFO names (bs.drop nP)
      | none => false
    else true) && ctorsLetsPlacedFO names nP rest

/-- `gateLetsPlaced`'s test on every member's constructors. -/
def membersCtorsLetsPlacedFO (names : List (Key md)) (nP : Nat) : List (MemberShape md) → Bool
  | [] => true
  | ms :: rest => ctorsLetsPlacedFO names nP ms.ctors && membersCtorsLetsPlacedFO names nP rest

/-- First-order `gateLetsPlaced`. -/
def gateLetsPlacedFO (names : List (Key md)) (p : BlockParts md) : Bool :=
  (match p.members with
   | ms0 :: rest =>
     (match ms0.cvT.type.stripPis p.nP with
      | some (_, body) => !gateHasLet body
      | none => false) &&
     membersLetFreeFO rest
   | [] => false) &&
  membersCtorsLetsPlacedFO names p.nP p.members

/-- First-order `gateLetsDecline`. -/
def gateLetsDeclineFO (names : List (Key md)) (p : BlockParts md) (memberCtors : List (Expr md))
    (aux : List (AuxType md)) : Bool :=
  if membersHaveLetFO p.members || exprsHaveLetFO memberCtors then
    !(aux.isEmpty && gateLetsPlacedFO names p)
  else auxHasLetFO aux

/-! ## G1's records -/

/-- `gateRecordsTied`'s level counts of the inductive records. -/
def indsTiedFO : List IndRecord → List (MemberShape md) → Bool
  | i :: is, ms :: mss => i.lvls == ms.cvT.levelParams.length && indsTiedFO is mss
  | _, _ => true

/-- `gateRecordsTied`'s constructor types of one member. -/
def ctorTysTiedFO : List (CtorRecord md) → List (ConstantVal md × Nat) → Bool
  | cr :: crs, c :: cs => exprEqFO cr.type c.1.type && ctorTysTiedFO crs cs
  | _, _ => true

/-- `gateRecordsTied`'s constructor records, per member. -/
def ctorsTiedFO : List (List (CtorRecord md)) → List (MemberShape md) → Bool
  | [], _ => true
  | crs :: crss, members =>
    match members with
    | [] => true
    | ms :: mss =>
      (crs.length == ms.ctors.length && ctorTysTiedFO crs ms.ctors) && ctorsTiedFO crss mss

/-- `gateRecordsTied`'s constructor records against the split constructors. -/
def ctorsFlatTiedFO : List (CtorRecord md) → List (ConstantVal md × Nat × Nat) → Bool
  | cr :: crs, (cv, nPc, nF) :: cs =>
    (cr.lvls == cv.levelParams.length && cr.params == nPc && cr.fields == nF) &&
      ctorsFlatTiedFO crs cs
  | _, _ => true

/-- First-order `rules.map (·.nfields)`. -/
def ruleNFieldsFO : List (RecRule md) → List Nat
  | [] => []
  | r :: rest => r.nfields :: ruleNFieldsFO rest

/-- `gateRecordsTied`'s recursor records against the split recursors. -/
def recsTiedFO : List RecRecord → List (ConstantVal md × Nat × Nat × List (RecRule md)) → Bool
  | rr :: rrs, (cv, mI, rP, rules) :: rs =>
    (rr.lvls == cv.levelParams.length &&
      rr.params + rr.motives + rr.minors == rP &&
      rP + rr.indices == mI &&
      rr.ruleFields == ruleNFieldsFO rules) && recsTiedFO rrs rs
  | _, _ => true

/-- First-order `gateRecordsTied`. -/
def gateRecordsTiedFO (r : BlockRecords md) (members : List (MemberShape md))
    (cs : List (ConstantVal md × Nat × Nat))
    (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))) : Bool :=
  r.inds.length == members.length &&
  indsTiedFO r.inds members &&
  r.ctors.length == members.length &&
  ctorsTiedFO r.ctors members &&
  r.ctors.flatten.length == cs.length &&
  ctorsFlatTiedFO r.ctors.flatten cs &&
  r.recs.length == rs.length &&
  recsTiedFO r.recs rs

/-! ## Reads off the block -/

/-- First-order `recs.map (·.cvR.type)`. -/
def recTypesFO : List (RecShape md) → List (Expr md)
  | [] => []
  | r :: rest => r.cvR.type :: recTypesFO rest

/-- First-order `(aux.map (·.ctorBodies.length)).sum`. -/
def auxCtorCountFO : List (AuxType md) → Nat
  | [] => 0
  | a :: rest => a.ctorBodies.length + auxCtorCountFO rest

/-- First-order `es.map piCount`. -/
def piCountsFO : List (Expr md) → List Nat
  | [] => []
  | e :: rest => piCount e :: piCountsFO rest

/-- First-order `aux.map (·.ctorFields)`. -/
def auxCtorFieldsFO : List (AuxType md) → List (List Nat)
  | [] => []
  | a :: rest => piCountsFO a.ctorBodies :: auxCtorFieldsFO rest

/-- First-order `ms.map (·.nIdx)`. -/
def memberIdxFO : List (MemberShape md) → List Nat
  | [] => []
  | ms :: rest => ms.nIdx :: memberIdxFO rest

/-- First-order `(sortsss.head?.bind (·.head?)).getD []`. -/
def headSortsFO : List (List (List Level)) → List Level
  | [] => []
  | sorts :: _ =>
    match sorts with
    | [] => []
    | s :: _ => s

/-- First-order `(List.range' i n).map (gateAuxKey n0)`. -/
def auxKeysFO (n0 : Key md) (i : Nat) : Nat → List (Key md)
  | 0 => []
  | n + 1 => gateAuxKey n0 i :: auxKeysFO n0 (i + 1) n

/-- First-order `keys.all fun key => (find? key).isNone`, at the lookup of `trie`. -/
def auxKeysFreshFO (trie : FinalTrie md) : List (Key md) → Bool
  | [] => true
  | key :: rest => (indexedFind? trie 0 key).isNone && auxKeysFreshFO trie rest

/-- First-order `(aux.zip auxKeys).map fun (a, key) => .axiomInfo ⟨key, lps, rewrapParams t0 a.type nP⟩`. -/
def auxAxiomsFO (lps : List LevelParam) (t0 : Expr md) (nP : Nat) :
    List (AuxType md) → List (Key md) → List (ConstantInfo md)
  | a :: as, key :: keys => .axiomInfo ⟨key, lps, rewrapParams t0 a.type nP⟩ :: auxAxiomsFO lps t0 nP as keys
  | _, _ => []

/-- First-order `(rd.classes).length`: the motive slots, counted. -/
def classCountFO : List (ClassSlot md) → Nat
  | [] => 0
  | .motive _ :: rest => classCountFO rest + 1
  | .minor _ _ _ :: rest => classCountFO rest

/-- First-order `slots.filterMap` of the minor premises of class `c`, their hypotheses. -/
def minorIHsFO (c : Nat) : List (ClassSlot md) → List (List (Nat × Nat))
  | [] => []
  | .minor cls _ ihs :: rest => if cls == c then ihs :: minorIHsFO c rest else minorIHsFO c rest
  | .motive _ :: rest => minorIHsFO c rest

/-- First-order `(List.range' i n).map (gateMinorIHs rd)`. -/
def minorIHssFO (slots : List (ClassSlot md)) (i : Nat) : Nat → List (List (List (Nat × Nat)))
  | 0 => []
  | n + 1 => minorIHsFO i slots :: minorIHssFO slots (i + 1) n

/-! ## The core calls -/

/-- First-order `gateWhnfPis`, reducing at `mkFinalEnvAt0With natOps trie`. -/
def gateWhnfPisFO (natOps : Bool) (trie : FinalTrie md) : Nat → Nat → Expr md → SilentM md Nat
  | 0, _, _ => .error ()
  | fuel + 1, d, e =>
    match whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) d e with
    | .error _ => .error ()
    | .ok t =>
      match t with
      | .forallE dom body _ =>
        match gateWhnfPisFO natOps trie fuel (d + 1) (body.instantiate1 (.fvar d dom)) with
        | .error _ => .error ()
        | .ok n => .ok (n + 1)
      | _ => .ok 0

/-- First-order `aux.mapM fun a => gateWhnfPis ops env gateFuel nP (a.type.instantiateList psr)`. -/
def auxIdxFO (natOps : Bool) (trie : FinalTrie md) (nP : Nat) (psr : List (Expr md)) :
    List (AuxType md) → SilentM md (List Nat)
  | [] => .ok []
  | a :: rest =>
    match gateWhnfPisFO natOps trie gateFuel nP (a.type.instantiateList psr) with
    | .error _ => .error ()
    | .ok n =>
      match auxIdxFO natOps trie nP psr rest with
      | .error _ => .error ()
      | .ok ns => .ok (n :: ns)

/-- First-order `gatePositive`, reducing at `mkFinalEnvAt0With natOps trie`. -/
def gatePositiveFO (natOps : Bool) (trie : FinalTrie md) (classes : List (Key md))
    (nLvls nP : Nat) (classIdx : List Nat) : Nat → Nat → Expr md → SilentM md (Option Nat)
  | 0, _, _ => .error ()
  | fuel + 1, d, e =>
    match whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) d e with
    | .error _ => .error ()
    | .ok t =>
      if !occConst classes t then .ok none
      else
        match t with
        | .forallE dom body _ =>
          if occConst classes dom then .error ()
          else
            gatePositiveFO natOps trie classes nLvls nP classIdx fuel (d + 1)
              (body.instantiate1 (.fvar d dom))
        | _ =>
          match validIndApp classes nLvls nP classIdx d (t.abstractRange 0 d) with
          | some (some c) => .ok (some c)
          | _ => .error ()

/-- `gateCtorIHs`'s fold over the fields from field `i`, with the hypotheses `acc` so far. -/
def gateFieldIHsFO (natOps : Bool) (trie : FinalTrie md) (classes : List (Key md))
    (nLvls nP : Nat) (classIdx : List Nat) (i : Nat) (acc : List (Nat × Nat)) :
    List (Expr md) → SilentM md (List (Nat × Nat))
  | [] => .ok acc
  | fv :: rest =>
    let dom := fv.fvarTypeD
    if occConst classes dom then
      match gatePositiveFO natOps trie classes nLvls nP classIdx gateFuel (nP + i) dom with
      | .error _ => .error ()
      | .ok (some c) => gateFieldIHsFO natOps trie classes nLvls nP classIdx (i + 1) (acc ++ [(i, c)]) rest
      | .ok none => gateFieldIHsFO natOps trie classes nLvls nP classIdx (i + 1) acc rest
    else gateFieldIHsFO natOps trie classes nLvls nP classIdx (i + 1) acc rest

/-- First-order `gateCtorIHs`, reducing at `mkFinalEnvAt0With natOps trie`. -/
def gateCtorIHsFO (natOps : Bool) (trie : FinalTrie md) (classes : List (Key md))
    (nLvls nP : Nat) (classIdx : List Nat) (ty : Expr md) : SilentM md (List (Nat × Nat)) :=
  match openPisAtFvars (piCount ty) ty 0 with
  | none => .error ()
  | some (fvs, _) => gateFieldIHsFO natOps trie classes nLvls nP classIdx 0 [] (fvs.drop nP)

/-- First-order `tys.mapM (gateCtorIHs ops env classes nLvls nP classIdx)`. -/
def gateCtorsIHsFO (natOps : Bool) (trie : FinalTrie md) (classes : List (Key md))
    (nLvls nP : Nat) (classIdx : List Nat) : List (Expr md) → SilentM md (List (List (Nat × Nat)))
  | [] => .ok []
  | ty :: rest =>
    match gateCtorIHsFO natOps trie classes nLvls nP classIdx ty with
    | .error _ => .error ()
    | .ok ihs =>
      match gateCtorsIHsFO natOps trie classes nLvls nP classIdx rest with
      | .error _ => .error ()
      | .ok ihss => .ok (ihs :: ihss)

/-- First-order `tyss.mapM fun tys => tys.mapM (gateCtorIHs ops env classes nLvls nP classIdx)`. -/
def gateClassesIHsFO (natOps : Bool) (trie : FinalTrie md) (classes : List (Key md))
    (nLvls nP : Nat) (classIdx : List Nat) :
    List (List (Expr md)) → SilentM md (List (List (List (Nat × Nat))))
  | [] => .ok []
  | tys :: rest =>
    match gateCtorsIHsFO natOps trie classes nLvls nP classIdx tys with
    | .error _ => .error ()
    | .ok ihss =>
      match gateClassesIHsFO natOps trie classes nLvls nP classIdx rest with
      | .error _ => .error ()
      | .ok ihsss => .ok (ihss :: ihsss)

/-! ## G4's rewritten constructors -/

/-- The auxiliary-rewritten types of one member's constructors. -/
def ctorsRwFO (names : List (Key md)) (trie : FinalTrie md) (nLvls nP : Nat)
    (aux : List (AuxType md)) (auxKeys : List (Key md)) :
    List (ConstantVal md × Nat) → SilentM md (List (Expr md))
  | [] => .ok []
  | c :: rest =>
    match auxRewriteFO names trie nLvls nP aux auxKeys c.1.type with
    | .error _ => .error ()
    | .ok t =>
      match ctorsRwFO names trie nLvls nP aux auxKeys rest with
      | .error _ => .error ()
      | .ok ts => .ok (t :: ts)

/-- The auxiliary-rewritten types of the members' constructors, per member. -/
def membersRwFO (names : List (Key md)) (trie : FinalTrie md) (nLvls nP : Nat)
    (aux : List (AuxType md)) (auxKeys : List (Key md)) :
    List (MemberShape md) → SilentM md (List (List (Expr md)))
  | [] => .ok []
  | ms :: rest =>
    match ctorsRwFO names trie nLvls nP aux auxKeys ms.ctors with
    | .error _ => .error ()
    | .ok ts =>
      match membersRwFO names trie nLvls nP aux auxKeys rest with
      | .error _ => .error ()
      | .ok tss => .ok (ts :: tss)

/-- The auxiliary-rewritten types of one auxiliary type's constructors, the parameters `t0`'s. -/
def bodiesRwFO (names : List (Key md)) (trie : FinalTrie md) (nLvls nP : Nat)
    (aux : List (AuxType md)) (auxKeys : List (Key md)) (t0 : Expr md) :
    List (Expr md) → SilentM md (List (Expr md))
  | [] => .ok []
  | b :: rest =>
    match rewriteNestedFO names trie nLvls nP aux auxKeys 0 b with
    | .error _ => .error ()
    | .ok body =>
      match bodiesRwFO names trie nLvls nP aux auxKeys t0 rest with
      | .error _ => .error ()
      | .ok ts => .ok (rewrapParams t0 body nP :: ts)

/-- The auxiliary-rewritten types of the auxiliary types' constructors, per auxiliary type. -/
def auxsRwFO (names : List (Key md)) (trie : FinalTrie md) (nLvls nP : Nat)
    (aux : List (AuxType md)) (auxKeys : List (Key md)) (t0 : Expr md) :
    List (AuxType md) → SilentM md (List (List (Expr md)))
  | [] => .ok []
  | a :: rest =>
    match bodiesRwFO names trie nLvls nP aux auxKeys t0 a.ctorBodies with
    | .error _ => .error ()
    | .ok ts =>
      match auxsRwFO names trie nLvls nP aux auxKeys t0 rest with
      | .error _ => .error ()
      | .ok tss => .ok (ts :: tss)

/-! ## The pass gate -/

/-- First-order `gatePass recs? (fastOpsSilentNat natOps fastCheckFuel false) block q`, `trie₁`
the trie of `q.env₁`, `p`, `rd`, `sortsss`, `nfs` the fields of `q`. -/
def gatePassFO (recs? : Option (BlockRecords md)) (natOps : Bool) (trie₁ : FinalTrie md)
    (block : List (ConstantInfo md)) (p : BlockParts md) (rd : ClassRead md)
    (sortsss : List (List (List Level))) (nfs : List (List (Expr md))) : SilentM md Unit :=
  let names := memberNamesFO p.members
  let nP := p.nP
  let lps := blockLpsFO p.members
  let nLvls := lps.length
  let k := names.length
  match p.members with
  | [] => .error ()
  | ms0 :: _ =>
  match blockSplitFO block with
  | none => .error ()
  | some (_, cs, rs) =>
  match p.recs with
  | [] => .error ()
  | rc0 :: _ =>
  let memberCtors := ctorTypesFO p.members
  -- G3
  match auxClassesFO names nP memberCtors trie₁ (classCountFO rd.slots) rc0.cvR.type with
  | .error _ => .error ()
  | .ok aux =>
  let nClasses := k + aux.length
  let nMinors := numCtorsOf p.members + auxCtorCountFO aux
  if gateLetsDeclineFO names p memberCtors aux then .error ()
  else
  -- G7
  match oneRecPerClassFO names nP (nP + nClasses + nMinors) aux trie₁ (recTypesFO p.recs) with
  | .reject _ => .error ()
  | .decline _ => .error ()
  | .ok =>
  -- G5 and K
  let ctor0 := headTypeFO ms0.ctors
  match elimLevel p.large p.resSort nClasses ms0.ctors.length nP ctor0 (headSortsFO sortsss) with
  | .reject _ => .error ()
  | .decline _ => .error ()
  | .ok =>
  let kT := kTarget p.resSort nClasses ms0.ctors.length nP ctor0
  match openPisAtFvars nP ms0.cvT.type 0 with
  | none => .error ()
  | some (ps, _) =>
  let memberIdx := memberIdxFO p.members
  match auxIdxFO natOps trie₁ nP ps.reverse aux with
  | .error _ => .error ()
  | .ok auxIdx =>
  -- G1
  match recs? with
  | none => .error ()
  | some recs =>
  if !gateRecordsTiedFO recs p.members cs rs then .error ()
  else
  let facts : BlockFacts :=
    { nP, nLvls, memberIdx, auxIdx, auxCtorFields := auxCtorFieldsFO aux,
      large := p.large, k := kT }
  match recordPins facts recs.inds recs.ctors recs.recs with
  | .reject _ => .error ()
  | .decline _ => .error ()
  | .ok =>
  -- G4
  let auxKeys := auxKeysFO ms0.cvT.name 0 aux.length
  if !auxKeysFreshFO trie₁ auxKeys then .error ()
  else
  let trieA := trie₁.overlayList (auxAxiomsFO lps ms0.cvT.type nP aux auxKeys)
  match membersRwFO names trie₁ nLvls nP aux auxKeys p.members with
  | .error _ => .error ()
  | .ok memberRw =>
  match auxsRwFO names trie₁ nLvls nP aux auxKeys ms0.cvT.type aux with
  | .error _ => .error ()
  | .ok auxRw =>
  match gateClassesIHsFO natOps trieA (names ++ auxKeys) nLvls nP (memberIdx ++ auxIdx)
      (memberRw ++ auxRw) with
  | .error _ => .error ()
  | .ok ihss =>
  if !(ihss == minorIHssFO rd.slots 0 nClasses) then .error ()
  else
  -- member-freeness
  match memberFree names nfs.flatten with
  | .reject _ => .error ()
  | .decline _ => .error ()
  | .ok => .ok ()

end Ix.Kernel

module

public import IxCK.Kernel.Checker.BlockFastInds

@[expose] public section

/-!
# First-order uniform installer: the stored recursors, the rule cons, the tables, the gate's
# installed-former check

Concrete `SilentM md` copies of `checkStoredRecs`, `checkTgtRulesFire`, `consBlockRecsT`,
`checkBlockTables` (`IxCK/Kernel/Inductives/BlockTail.lean`) and `gateInstalled`
(`IxCK/Kernel/Inductives/BlockGateLean.lean`).  An environment lookup `env.find?` is
`indexedFind? (mkTrieOfEnv env) 0` and a resolution test `(·.constsResolve env)` is
`constsResolveIdx (mkTrieOfEnv env) 0`.  The equalities are in
`IxCK/Kernel/Verify/BlockFastTail.lean`.
-/

namespace Ix.Kernel

open Ix.Kernel.Inductives.Gate

variable {md : Mode}

/-! ## The block's records -/

/-- First-order `blockSplitRecs`. -/
def blockSplitRecsFO : List (ConstantInfo md) →
    Option (List ((ConstantVal md) × Nat × Nat × List (RecRule md)))
  | [] => some []
  | ci :: rest =>
    match ci with
    | .recInfo cvR mI rP rules =>
      match blockSplitRecsFO rest with
      | some rs => some ((cvR, mI, rP, rules) :: rs)
      | none => none
    | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
    | .indInfo _ _ => none | .ctorInfo _ _ _ => none | .projInfo _ => none

/-- First-order `blockSplitCtors`. -/
def blockSplitCtorsFO : List (ConstantInfo md) →
    Option (List ((ConstantVal md) × Nat × Nat) ×
      List ((ConstantVal md) × Nat × Nat × List (RecRule md)))
  | [] =>
    match blockSplitRecsFO (md := md) [] with
    | some rs => some ([], rs)
    | none => none
  | ci :: rest =>
    match ci with
    | .ctorInfo cvC nP nF =>
      match blockSplitCtorsFO rest with
      | some q => some ((cvC, nP, nF) :: q.1, q.2)
      | none => none
    | .axiomInfo _ | .defnInfo _ _ _ | .thmInfo _ _ | .indInfo _ _ | .recInfo _ _ _ _
    | .projInfo _ =>
      match blockSplitRecsFO (ci :: rest) with
      | some rs => some ([], rs)
      | none => none

/-- First-order `blockSplit`. -/
def blockSplitFO : List (ConstantInfo md) →
    Option (List (ConstantVal md) × List ((ConstantVal md) × Nat × Nat) ×
      List ((ConstantVal md) × Nat × Nat × List (RecRule md)))
  | [] =>
    match blockSplitCtorsFO (md := md) [] with
    | some q => some ([], q.1, q.2)
    | none => none
  | ci :: rest =>
    match ci with
    | .indInfo cvT _ =>
      match blockSplitFO rest with
      | some q => some (cvT :: q.1, q.2)
      | none => none
    | .axiomInfo _ | .defnInfo _ _ _ | .thmInfo _ _ | .ctorInfo _ _ _ | .recInfo _ _ _ _
    | .projInfo _ =>
      match blockSplitCtorsFO (ci :: rest) with
      | some q => some ([], q.1, q.2)
      | none => none

/-- First-order `p.lps`. -/
def blockLpsFO : List (MemberShape md) → List LevelParam
  | [] => []
  | ms :: _ => ms.cvT.levelParams

/-! ## The stored recursors -/

/-- First-order `rulesS.length == rhssG.length` (lengths of two lists). -/
def ruleRhsLenEqFO : List (RecRule md) → List (Expr md) → Bool
  | [], [] => true
  | _ :: rs, _ :: es => ruleRhsLenEqFO rs es
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- First-order `rulesS.length == cs.length`. -/
def ruleCtorLenEqFO : List (RecRule md) → List (ConstantVal md × Nat) → Bool
  | [], [] => true
  | _ :: rs, _ :: cs => ruleCtorLenEqFO rs cs
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- First-order `(rulesS.zip cs).all (fun (r, c) => r.ctor == c.1.name && r.nfields == c.2)`. -/
def ruleFieldsMatchFO : List (RecRule md) → List (ConstantVal md × Nat) → Bool
  | r :: rs, c :: cs => (keyEqFO r.ctor c.1.name && Nat.beq r.nfields c.2) && ruleFieldsMatchFO rs cs
  | [], _ => true
  | _ :: _, [] => true

/-- First-order `rules.map (·.rhs)`. -/
def ruleRhssFO : List (RecRule md) → List (Expr md)
  | [] => []
  | r :: rs => r.rhs :: ruleRhssFO rs

/-- First-order `M.ctors.all fun c => !recRuleKOf find? c.1.name || rP == nPc + 2` at the
lookup of `trie`. -/
def kShapeCtorsFO (trie : FinalTrie md) (rP nPc : Nat) : List (ConstantVal md × Nat) → Bool
  | [] => true
  | c :: cs => (!recRuleKOf (indexedFind? trie 0) c.1.name || Nat.beq rP (nPc + 2)) &&
      kShapeCtorsFO trie rP nPc cs

/-- First-order `kShapeOk` at the lookup of `trie`. -/
def kShapeOkFO (trie : FinalTrie md) (rP : Nat) (M : TargetMajor md) : Bool :=
  M.member.isNone || kShapeCtorsFO trie rP M.nPc M.ctors

/-- The shape comparison checks the pins without resolving their
constants. The installation checks resolution in the indexed environment. -/
def nestedPinsShapeFO (rP : Nat) (lps : List LevelParam) : List (Expr md) → Bool
  | [] => true
  | p :: rest =>
    !hasFvarFO p && looseBVarsBoundedFO rP p && exprAllLevelParamsDefinedFO lps p &&
      nestedPinsShapeFO rP lps rest

def nestedPinsFO (trie : Option (FinalTrie md)) (rP : Nat) (lps : List LevelParam)
    (pins : List (Expr md)) : Bool :=
  match trie with
  | none => nestedPinsShapeFO rP lps pins
  | some t => allNestedPinsOkIdx t rP lps pins

/-- The resolution mode is fixed by the caller. Both modes require
the same lowering round trip and exact trailing index variables. -/
def nestedRuleSynFO (trie : Option (FinalTrie md)) (lps : List LevelParam)
    (ty : Expr md) (mI rP cnP : Nat) : Option (List Level × List (Expr md)) :=
  if rP ≤ mI then
    match stripPisFO mI ty with
    | none => none
    | some p =>
      match p.2 with
      | .forallE dom _ _ =>
        match dom.getAppFn with
        | .const _ lvls =>
          let args := dom.getAppArgsFast
          let k := mI - rP
          let pins := mapLowerBVars k 0 (args.take cnP)
          if Nat.beq args.length (cnP + k) &&
              exprListEqFO (args.take cnP) (mapLiftLooseBVars k 0 pins) &&
              exprListEqFO (args.drop cnP) (mkBVarDesc k) &&
              nestedPinsFO trie rP lps pins &&
              levelListAllParamsDefinedFO lps lvls then
            some (lvls, pins)
          else none
        | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
        | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
        | .lit _ => none | .proj _ _ _ => none
      | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
      | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
      | .lit _ => none | .proj _ _ _ => none
  else none

def auxMajorReadFO (p : BlockShape md) (i nPc : Nat) (lps : List LevelParam) (ty : Expr md) :
    Option (List Level × List (Expr md)) :=
  nestedRuleSynFO none lps ty (p.majorIdxAt i) (p.rulePrefixAt i) nPc

def auxMajorEqFO (a b : Option (List Level × List (Expr md))) : Bool :=
  match a with
  | none => b.isNone
  | some x =>
    match b with
    | none => false
    | some y => levelListEqFO x.1 y.1 && exprListEqFO x.2 y.2

/-- First-order `checkStoredRec` at the lookup of `trie`. -/
def checkStoredRecFO (trie : FinalTrie md) (p : BlockShape md) (rd : ClassRead md) (lets : Bool)
    (i : Nat)
    (stored : ConstantVal md × Nat × Nat × List (RecRule md))
    (gen : ConstantVal md × TargetMajor md × List (Expr md)) :
    SilentM md (ConstantVal md × TargetMajor md × List (Expr md)) :=
  match stored with
  | (cvS, _, _, rulesS) =>
    match gen with
    | (cvG, M, rhssG) =>
      if !(keyEqFO cvS.name cvG.name && natListEqFO cvS.levelParams cvG.levelParams) then
        .error ()
      else if !(ruleRhsLenEqFO rulesS rhssG && ruleCtorLenEqFO rulesS M.ctors &&
          ruleFieldsMatchFO rulesS M.ctors) then .error ()
      else if !kShapeOkFO trie (p.rulePrefixAt i) M then .error ()
      else
        let dRhss := ruleRhssFO rulesS
        match storedRecShape p rd i M with
        | none => .error ()
        | some sh =>
          match Semantics.leanRecEq (indexedFind? trie 0) cvG.levelParams { sh with lets }
              cvG.type rhssG cvS.type dRhss with
          | .ok r =>
            if M.member.isNone && !auxMajorEqFO (auxMajorReadFO p i M.nPc cvG.levelParams r.1)
                (auxMajorReadFO p i M.nPc cvG.levelParams cvG.type) then .error ()
            else if lets then
              if M.member.isSome && checkStoredLets (indexedFind? trie 0) p rd M.ctors cvS.type
                  dRhss then .ok ({ cvG with type := r.1 }, M, r.2)
              else .error ()
            else .ok ({ cvG with type := r.1 }, M, r.2)
          | .error _ => .error ()

/-- First-order `checkStoredRecsFrom`. -/
def checkStoredRecsFromFO (trie : FinalTrie md) (p : BlockShape md) (rd : ClassRead md)
    (lets : Bool) :
    Nat → List (ConstantVal md × Nat × Nat × List (RecRule md)) →
      List ((ConstantVal md) × (TargetMajor md) × List (Expr md)) →
      SilentM md (List ((ConstantVal md) × (TargetMajor md) × List (Expr md)))
  | _, [], [] => .ok []
  | i, s :: ss, g :: gs =>
    match checkStoredRecFO trie p rd lets i s g with
    | .error _ => .error ()
    | .ok x =>
      match checkStoredRecsFromFO trie p rd lets (i + 1) ss gs with
      | .error _ => .error ()
      | .ok xs => .ok (x :: xs)
  | _, [], _ :: _ => .error ()
  | _, _ :: _, [] => .error ()

/-- First-order `checkStoredRecs`. -/
def checkStoredRecsFO (trie : FinalTrie md) (p : BlockShape md) (rd : ClassRead md)
    (block : List (ConstantInfo md))
    (out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))) :
    SilentM md (List ((ConstantVal md) × (TargetMajor md) × List (Expr md))) :=
  match blockSplitFO block with
  | none => .error ()
  | some q => checkStoredRecsFromFO trie p rd (blockHasLet p) 0 q.2.2 out

/-! ## The generated rules -/

def auxRuleFireIdx (trie : FinalTrie md) (cv : ConstantVal md) (mI rP nPc : Nat) : RecRuleFire md :=
  match nestedRuleSynFO (some trie) cv.levelParams cv.type mI rP nPc with
  | some p => .nested p.1 p.2
  | none => .inert

def markAuxRulesFO (fire : RecRuleFire md) : List (RecRule md) → List (RecRule md)
  | [] => []
  | rl :: rest => { rl with fire, k := false } :: markAuxRulesFO fire rest

/-- At an outside major all rules use the same certified instantiation,
and none can use the K shortcut. -/
def tgtStoredRulesIdx (trie : FinalTrie md) (cv : ConstantVal md)
    (mI rP : Nat) (M : TargetMajor md) (rhss : List (Expr md)) : List (RecRule md) :=
  let rules := sumRulesIdx trie cv.name M.nPc mI rP cv.type M.ctors rhss
  match M.member with
  | none => markAuxRulesFO (auxRuleFireIdx trie cv mI rP M.nPc) rules
  | some _ => rules

/-- First-order `rules.all (·.fire != .inert)`. -/
def rulesFireFO : List (RecRule md) → Bool
  | [] => true
  | r :: rs => !recRuleFireIsInertFO r.fire && rulesFireFO rs

/-- First-order `checkTgtRulesFire` at the lookup and resolution test of `trie`. -/
def checkTgtRulesFireFO (trie : FinalTrie md) (p : BlockShape md) :
    Nat → List ((ConstantVal md) × (TargetMajor md) × List (Expr md)) → SilentM md Unit
  | _, [] => .ok ()
  | i, (cv, M, rhss) :: rest =>
    if !rulesFireFO (tgtStoredRulesIdx trie cv
        (p.majorIdxAt i) (p.rulePrefixAt i) M rhss) then .error ()
    else checkTgtRulesFireFO trie p (i + 1) rest

/-- First-order `consBlockRecsT` at the lookup and resolution test of `trie`. -/
def consBlockRecsTFO (trie : FinalTrie md) (p : BlockShape md) :
    Nat → List ((ConstantVal md) × (TargetMajor md) × List (Expr md)) → Env md → Env md
  | _, [], env => env
  | m, (cv, M, rhss) :: rest, env =>
    consBlockRecsTFO trie p (m + 1) rest
      ⟨.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
        (tgtStoredRulesIdx trie cv (p.majorIdxAt m)
          (p.rulePrefixAt m) M rhss) :: env.consts⟩

/-! ## The projection tables -/

/-- First-order `checkBlockTables`, `lps` the block's level parameters. -/
def checkBlockTablesFO (lps : List LevelParam) (nP : Nat) :
    List ((MemberShape md) × List ((ConstantVal md) × Nat) × List (List Level) × Level) →
      Env md → SilentM md (Env md)
  | [], env => .ok env
  | (ms, ctorsA, sortss, s) :: rest, env =>
    let r : SilentM md (Env md) :=
      match ctorsA with
      | [] => .ok env
      | cA :: restC =>
        match restC with
        | _ :: _ => .ok env
        | [] =>
          match sortss with
          | [] => .ok env
          | sorts :: restS =>
            match restS with
            | _ :: _ => .ok env
            | [] =>
              if Nat.beq ms.nIdx 0 then
                checkStructProjTableFast ms.cvT.name cA.1.name lps nP cA.2 s
                  (structProjGuardsFO cA.1.type nP cA.2 sorts) 1 cA.1 env
              else .ok env
    match r with
    | .error _ => .error ()
    | .ok env' => checkBlockTablesFO lps nP rest env'

/-! ## The installed formers -/

/-- First-order `cs.map (·.1.type)`. -/
def ctorTypesOfFO : List (ConstantVal md × Nat) → List (Expr md)
  | [] => []
  | c :: rest => c.1.type :: ctorTypesOfFO rest

/-- First-order `p.allCtors.map (·.1.type)`. -/
def ctorTypesFO : List (MemberShape md) → List (Expr md)
  | [] => []
  | ms :: rest => ctorTypesOfFO ms.ctors ++ ctorTypesFO rest

/-- First-order `p.memberNames`. -/
def memberNamesFO : List (MemberShape md) → List (Key md)
  | [] => []
  | ms :: rest => ms.cvT.name :: memberNamesFO rest

/-- First-order `(cs.head?.map (·.2)).getD 0`. -/
def headFieldsFO : List (ConstantVal md × Nat) → Nat
  | [] => 0
  | c :: _ => c.2

/-- First-order `(cs.head?.map (·.1.type)).getD (.sort .zero)`. -/
def headTypeFO : List (ConstantVal md × Nat) → Expr md
  | [] => .sort .zero
  | c :: _ => c.1.type

/-- The installed-former check of one member list, at the lookup of `trie`. -/
def gateInstalledMembersFO (trie : FinalTrie md) (isRec kT : Bool) :
    List (MemberShape md) → SilentM md Unit
  | [] => .ok ()
  | ms :: rest =>
    match indexedFind? trie 0 ms.cvT.name with
    | none => .error ()
    | some ci =>
      match ci with
      | .indInfo _ caps =>
        let nF := headFieldsFO ms.ctors
        if caps.eta && !nonRecStructure isRec ms.ctors.length ms.nIdx then .error ()
        else if caps.unitlike && !unitLike isRec ms.ctors.length ms.nIdx nF then .error ()
        else if caps.ruleK && !kT then .error ()
        else gateInstalledMembersFO trie isRec kT rest
      | .axiomInfo _ => .error () | .defnInfo _ _ _ => .error () | .thmInfo _ _ => .error ()
      | .ctorInfo _ _ _ => .error () | .recInfo _ _ _ _ => .error () | .projInfo _ => .error ()

/-- First-order `gateInstalled` on the installed environment's trie. -/
def gateInstalledFO (p : BlockShape md) (trie' : FinalTrie md) : SilentM md Unit :=
  let isRec := rawIsRec (memberNamesFO p.members) (ctorTypesFO p.members)
  match p.members with
  | [] => .error ()
  | ms0 :: _ =>
    let ctor0 := headTypeFO ms0.ctors
    let kT := kTarget p.resSort p.recs.length ms0.ctors.length p.nP ctor0
    gateInstalledMembersFO trie' isRec kT p.members

end Ix.Kernel

/-
  Ix.Frontend.Elab.Command: Top-Level Command & SCC Elaborator for the Ix Frontend.

  Orchestrates:
  - Optional core prelude seeding (`Bool`, `Nat`, `Unit`, `PUnit`, `Eq`, `Prod`, `Option`, `List`, `String`)
    for types not redefined in the module itself.
  - Elaboration of scheduled Strongly Connected Components (`ScheduledSCC`) in Tarjan
    topological order (callees before callers):
    1. Inductive / Structure / Class SCCs (`elabInductiveSCC`), followed immediately by
       in-elaborator constructor & block canonicalization (`Ix.Frontend.CanonBlock`) and
       surgery-free auxiliary generation (`Ix.Frontend.AuxDecls`).
    2. Value declaration SCCs (`def`, `abbrev`, `theorem`, `opaque`, `axiom`, `instance`),
       with automatic structural-recursion lowering to `<Ind>.recOn` for `ι`-reducible
       definitions and post-elaboration minimal SCC splitting & canonicalization.
-/
module

public import Ix.Frontend.Elab.Term
public import Ix.Frontend.Elab.AttrGen

@[expose] public section

namespace Ix.Frontend.Elab

open Ix.Frontend
open Ix.Frontend.Parser
open Ix.Frontend.Canon
open Ix.Frontend.AuxDecls

/-! ## Core Prelude Seeding (for Standalone `.ix` Modules) -/

/-- Default address resolver for in-elaborator canonicalization:
    uses `importMap.lookupName?` if pinned, otherwise the constant/name's content hash. -/
def defaultAddrOf (env : IxElabEnv) (nm : Ix.Name) : Address :=
  match env.importMap.lookupName? nm with
  | some addr => addr
  | none      => Name.computeHash nm

def addDefnsToEnv : IxElabEnv → List Ix.DefinitionVal → IxElabEnv
  | env, [] => env
  | env, p :: rest => addDefnsToEnv (env.addConst (.defnInfo p)) rest

def addAxiomsIfMissing (modIdx : ModuleIndex) : IxElabEnv → List (Ix.Name × Ix.Expr) → IxElabEnv
  | env, [] => env
  | env, (pName, pType) :: rest =>
    let env' :=
      if !env.contains pName && !modIdx.declByName.contains pName then
        env.addConst (.axiomInfo { cnst := { name := pName, levelParams := #[], type := pType }, isUnsafe := false })
      else env
    addAxiomsIfMissing modIdx env' rest

def addDecInstAxiomsIfMissing (modIdx : ModuleIndex) (decName : Ix.Name) :
    IxElabEnv → List (Ix.Name × Ix.Expr) → IxElabEnv
  | env, [] => env
  | env, (instNm, instTy) :: rest =>
    let env' :=
      if !env.contains instNm && !modIdx.declByName.contains instNm then
        let env := env.addConst (.axiomInfo { cnst := { name := instNm, levelParams := #[], type := instTy }, isUnsafe := false })
        env.addInstance { instName := instNm, className := decName }
      else env
    addDecInstAxiomsIfMissing modIdx decName env' rest

/-- Part 1a of core prelude: `Bool`, `Nat`. -/
def seedCoreBoolNat (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let type0 := Expr.mkSort (Level.mkSucc Level.mkZero)
  let boolName := Name.simple (str% "Bool")
  let env :=
    if !env.contains boolName && !modIdx.declByName.contains boolName then
      let falseName := Name.mkStr2 (str% "Bool") (str% "false")
      let trueName  := Name.mkStr2 (str% "Bool") (str% "true")
      let boolConst := Expr.mkConst boolName #[]
      let iv : Ix.InductiveVal := {
        cnst := { name := boolName, levelParams := #[], type := type0 }
        numParams := 0, numIndices := 0, all := #[boolName]
        ctors := #[falseName, trueName], numNested := 0
        isRec := false, isUnsafe := false, isReflexive := false
      }
      let cFalse : Ix.ConstructorVal := {
        cnst := { name := falseName, levelParams := #[], type := boolConst }
        induct := boolName, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false
      }
      let cTrue : Ix.ConstructorVal := {
        cnst := { name := trueName, levelParams := #[], type := boolConst }
        induct := boolName, cidx := 1, numParams := 0, numFields := 0, isUnsafe := false
      }
      registerCanonicalInductiveBlock env #[(iv, #[cFalse, cTrue])]
    else env
  let natName := Name.simple (str% "Nat")
  if !env.contains natName && !modIdx.declByName.contains natName then
    let zeroName := Name.mkStr2 (str% "Nat") (str% "zero")
    let succName := Name.mkStr2 (str% "Nat") (str% "succ")
    let natConst := Expr.mkConst natName #[]
    let iv : Ix.InductiveVal := {
      cnst := { name := natName, levelParams := #[], type := type0 }
      numParams := 0, numIndices := 0, all := #[natName]
      ctors := #[zeroName, succName], numNested := 0
      isRec := true, isUnsafe := false, isReflexive := false
    }
    let cZero : Ix.ConstructorVal := {
      cnst := { name := zeroName, levelParams := #[], type := natConst }
      induct := natName, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false
    }
    let cSucc : Ix.ConstructorVal := {
      cnst := { name := succName, levelParams := #[], type := Expr.mkForallE (Name.simple (str% "n")) natConst natConst .default }
      induct := natName, cidx := 1, numParams := 0, numFields := 1, isUnsafe := false
    }
    registerCanonicalInductiveBlock env #[(iv, #[cZero, cSucc])]
  else env

/-- Part 1b of core prelude: `PUnit`, `Unit`. -/
def seedCorePUnitUnit (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let uName := Name.simple (str% "u")
  let uLvl := Level.mkParam uName
  let type0 := Expr.mkSort (Level.mkSucc Level.mkZero)
  let sortU := Expr.mkSort uLvl
  let punitName := Name.simple (str% "PUnit")
  let env :=
    if !env.contains punitName && !modIdx.declByName.contains punitName then
      let unitCtorName := Name.mkStr2 (str% "PUnit") (str% "unit")
      let punitConst := Expr.mkConst punitName #[uLvl]
      let iv : Ix.InductiveVal := {
        cnst := { name := punitName, levelParams := #[uName], type := sortU }
        numParams := 0, numIndices := 0, all := #[punitName]
        ctors := #[unitCtorName], numNested := 0
        isRec := false, isUnsafe := false, isReflexive := false
      }
      let cUnit : Ix.ConstructorVal := {
        cnst := { name := unitCtorName, levelParams := #[uName], type := punitConst }
        induct := punitName, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false
      }
      registerCanonicalInductiveBlock env #[(iv, #[cUnit])]
    else env
  let unitName := Name.simple (str% "Unit")
  if !env.contains unitName && !modIdx.declByName.contains unitName then
    let uCtor := Name.mkStr2 (str% "Unit") (str% "unit")
    let unitConst := Expr.mkConst unitName #[]
    let iv : Ix.InductiveVal := {
      cnst := { name := unitName, levelParams := #[], type := type0 }
      numParams := 0, numIndices := 0, all := #[unitName]
      ctors := #[uCtor], numNested := 0
      isRec := false, isUnsafe := false, isReflexive := false
    }
    let cU : Ix.ConstructorVal := {
      cnst := { name := uCtor, levelParams := #[], type := unitConst }
      induct := unitName, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false
    }
    registerCanonicalInductiveBlock env #[(iv, #[cU])]
  else env

/-- Part 1c of core prelude: `Eq`. -/
def seedCoreEq (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let uName := Name.simple (str% "u")
  let uLvl := Level.mkParam uName
  let sortU := Expr.mkSort uLvl
  let eqName := Name.simple (str% "Eq")
  if !env.contains eqName && !modIdx.declByName.contains eqName then
    let reflName := Name.mkStr2 (str% "Eq") (str% "refl")
    let eqType :=
      Expr.mkForallE (Name.simple (str% "α")) sortU
        (Expr.mkForallE (Name.simple (str% "a")) (Expr.mkBVar 0)
          (Expr.mkForallE (Name.simple (str% "b")) (Expr.mkBVar 1) Expr.mkProp .default) .default)
        .implicit
    let reflRet :=
      Expr.mkAppN (Expr.mkConst eqName #[uLvl]) #[Expr.mkBVar 1, Expr.mkBVar 0, Expr.mkBVar 0]
    let reflType :=
      Expr.mkForallE (Name.simple (str% "α")) sortU
        (Expr.mkForallE (Name.simple (str% "a")) (Expr.mkBVar 0) reflRet .default)
        .implicit
    let iv : Ix.InductiveVal := {
      cnst := { name := eqName, levelParams := #[uName], type := eqType }
      numParams := 2, numIndices := 1, all := #[eqName]
      ctors := #[reflName], numNested := 0
      isRec := false, isUnsafe := false, isReflexive := false
    }
    let cRefl : Ix.ConstructorVal := {
      cnst := { name := reflName, levelParams := #[uName], type := reflType }
      induct := eqName, cidx := 0, numParams := 2, numFields := 0, isUnsafe := false
    }
    registerCanonicalInductiveBlock env #[(iv, #[cRefl])]
  else env

/-- Part 1 of core prelude: `Bool`, `Nat`, `PUnit`, `Unit`, `Eq`. -/
def seedCoreBasic (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  seedCoreEq (seedCorePUnitUnit (seedCoreBoolNat env modIdx) modIdx) modIdx

/-- Part 2a of core prelude: `True`, `False`, `Not`, `Ne` (100% first-order, zero `Id.run do`). -/
def seedCoreTrueFalseNotNe (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let uName := Name.simple (str% "u")
  let uLvl := Level.mkParam uName
  let sortU := Expr.mkSort uLvl
  let eqName := Name.simple (str% "Eq")
  let prop := Expr.mkProp
  let truePropName := Name.simple (str% "True")
  let env :=
    if !env.contains truePropName && !modIdx.declByName.contains truePropName then
      let introName := Name.mkStr2 (str% "True") (str% "intro")
      let iv : Ix.InductiveVal := {
        cnst := { name := truePropName, levelParams := #[], type := prop }
        numParams := 0, numIndices := 0, all := #[truePropName]
        ctors := #[introName], numNested := 0
        isRec := false, isUnsafe := false, isReflexive := false
      }
      let cIntro : Ix.ConstructorVal := {
        cnst := { name := introName, levelParams := #[], type := Expr.mkConst truePropName #[] }
        induct := truePropName, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false
      }
      registerCanonicalInductiveBlock env #[(iv, #[cIntro])]
    else env
  let falsePropName := Name.simple (str% "False")
  let env :=
    if !env.contains falsePropName && !modIdx.declByName.contains falsePropName then
      let iv : Ix.InductiveVal := {
        cnst := { name := falsePropName, levelParams := #[], type := prop }
        numParams := 0, numIndices := 0, all := #[falsePropName]
        ctors := #[], numNested := 0
        isRec := false, isUnsafe := false, isReflexive := false
      }
      registerCanonicalInductiveBlock env #[(iv, #[])]
    else env
  let notName := Name.simple (str% "Not")
  let env :=
    if !env.contains notName && !modIdx.declByName.contains notName then
      env.addConst (.defnInfo {
        cnst := {
          name := notName, levelParams := #[]
          type := Expr.mkForallE (Name.simple (str% "a")) prop prop .default
        }
        value := Expr.mkLam (Name.simple (str% "a")) prop
          (Expr.mkForallE Name.mkAnon (Expr.mkBVar 0) (Expr.mkConst falsePropName #[]) .default) .default
        hints := .abbrev, safety := .safe, all := #[notName]
      })
    else env
  let neName := Name.simple (str% "Ne")
  if !env.contains neName && !modIdx.declByName.contains neName then
    let neType :=
      Expr.mkForallE (Name.simple (str% "α")) sortU
        (Expr.mkForallE (Name.simple (str% "a")) (Expr.mkBVar 0)
          (Expr.mkForallE (Name.simple (str% "b")) (Expr.mkBVar 1) prop .default) .default)
        .implicit
    let neVal :=
      Expr.mkLam (Name.simple (str% "α")) sortU
        (Expr.mkLam (Name.simple (str% "a")) (Expr.mkBVar 0)
          (Expr.mkLam (Name.simple (str% "b")) (Expr.mkBVar 1)
            (Expr.mkApp (Expr.mkConst notName #[])
              (Expr.mkAppN (Expr.mkConst eqName #[uLvl]) #[Expr.mkBVar 2, Expr.mkBVar 1, Expr.mkBVar 0]))
            .default) .default) .implicit
    env.addConst (.defnInfo {
      cnst := { name := neName, levelParams := #[uName], type := neType }
      value := neVal, hints := .abbrev, safety := .safe, all := #[neName]
    })
  else env

/-- Part 2b of core prelude: `And`, `Or` (100% first-order, zero `Id.run do`). -/
def seedCoreAndOr (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let prop := Expr.mkProp
  let andName := Name.simple (str% "And")
  let env :=
    if !env.contains andName && !modIdx.declByName.contains andName then
      let andIntro := Name.mkStr2 (str% "And") (str% "intro")
      let andLeft  := Name.mkStr2 (str% "And") (str% "left")
      let andRight := Name.mkStr2 (str% "And") (str% "right")
      let andType  := Expr.mkForallE (Name.simple (str% "a")) prop (Expr.mkForallE (Name.simple (str% "b")) prop prop .default) .default
      let andApp   := Expr.mkAppN (Expr.mkConst andName #[]) #[Expr.mkBVar 3, Expr.mkBVar 2]
      let andIntroTy :=
        Expr.mkForallE (Name.simple (str% "a")) prop
          (Expr.mkForallE (Name.simple (str% "b")) prop
            (Expr.mkForallE (Name.simple (str% "left")) (Expr.mkBVar 1)
              (Expr.mkForallE (Name.simple (str% "right")) (Expr.mkBVar 1) andApp .default) .default)
            .implicit) .implicit
      let iv : Ix.InductiveVal := {
        cnst := { name := andName, levelParams := #[], type := andType }
        numParams := 2, numIndices := 0, all := #[andName]
        ctors := #[andIntro], numNested := 0
        isRec := false, isUnsafe := false, isReflexive := false
      }
      let cIntro : Ix.ConstructorVal := {
        cnst := { name := andIntro, levelParams := #[], type := andIntroTy }
        induct := andName, cidx := 0, numParams := 2, numFields := 2, isUnsafe := false
      }
      let env := registerCanonicalInductiveBlock env #[(iv, #[cIntro])]
      let env := addDefnsToEnv env (generateStructProjections iv cIntro #[andLeft, andRight] true).toList
      env.addStructInfo {
        structName := andName, ctorName := andIntro, numParams := 2
        fields := #[
          { fieldName := Name.simple (str% "left"),  projFnName := andLeft,  fieldIdx := 0 },
          { fieldName := Name.simple (str% "right"), projFnName := andRight, fieldIdx := 1 }
        ]
      }
    else env
  let orName := Name.simple (str% "Or")
  if !env.contains orName && !modIdx.declByName.contains orName then
    let orInl := Name.mkStr2 (str% "Or") (str% "inl")
    let orInr := Name.mkStr2 (str% "Or") (str% "inr")
    let orType := Expr.mkForallE (Name.simple (str% "a")) prop (Expr.mkForallE (Name.simple (str% "b")) prop prop .default) .default
    let orApp  := Expr.mkAppN (Expr.mkConst orName #[]) #[Expr.mkBVar 2, Expr.mkBVar 1]
    let inlTy :=
      Expr.mkForallE (Name.simple (str% "a")) prop
        (Expr.mkForallE (Name.simple (str% "b")) prop
          (Expr.mkForallE (Name.simple (str% "h")) (Expr.mkBVar 1) orApp .default) .implicit) .implicit
    let inrTy :=
      Expr.mkForallE (Name.simple (str% "a")) prop
        (Expr.mkForallE (Name.simple (str% "b")) prop
          (Expr.mkForallE (Name.simple (str% "h")) (Expr.mkBVar 0) orApp .default) .implicit) .implicit
    let iv : Ix.InductiveVal := {
      cnst := { name := orName, levelParams := #[], type := orType }
      numParams := 2, numIndices := 0, all := #[orName]
      ctors := #[orInl, orInr], numNested := 0
      isRec := false, isUnsafe := false, isReflexive := false
    }
    let cInl : Ix.ConstructorVal := {
      cnst := { name := orInl, levelParams := #[], type := inlTy }
      induct := orName, cidx := 0, numParams := 2, numFields := 1, isUnsafe := false
    }
    let cInr : Ix.ConstructorVal := {
      cnst := { name := orInr, levelParams := #[], type := inrTy }
      induct := orName, cidx := 1, numParams := 2, numFields := 1, isUnsafe := false
    }
    registerCanonicalInductiveBlock env #[(iv, #[cInl, cInr])]
  else env

/-- Part 2c of core prelude: `Iff`, `Exists` (100% first-order, zero `Id.run do`). -/
def seedCoreIffExists (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let uName := Name.simple (str% "u")
  let uLvl := Level.mkParam uName
  let sortU := Expr.mkSort uLvl
  let prop := Expr.mkProp
  let iffName := Name.simple (str% "Iff")
  let env :=
    if !env.contains iffName && !modIdx.declByName.contains iffName then
      let iffIntro := Name.mkStr2 (str% "Iff") (str% "intro")
      let iffMp    := Name.mkStr2 (str% "Iff") (str% "mp")
      let iffMpr   := Name.mkStr2 (str% "Iff") (str% "mpr")
      let iffType  := Expr.mkForallE (Name.simple (str% "a")) prop (Expr.mkForallE (Name.simple (str% "b")) prop prop .default) .default
      let iffApp   := Expr.mkAppN (Expr.mkConst iffName #[]) #[Expr.mkBVar 3, Expr.mkBVar 2]
      let mpDom    := Expr.mkForallE Name.mkAnon (Expr.mkBVar 1) (Expr.mkBVar 1) .default
      let mprDom   := Expr.mkForallE Name.mkAnon (Expr.mkBVar 1) (Expr.mkBVar 3) .default
      let iffIntroTy :=
        Expr.mkForallE (Name.simple (str% "a")) prop
          (Expr.mkForallE (Name.simple (str% "b")) prop
            (Expr.mkForallE (Name.simple (str% "mp")) mpDom
              (Expr.mkForallE (Name.simple (str% "mpr")) mprDom iffApp .default) .default)
            .implicit) .implicit
      let iv : Ix.InductiveVal := {
        cnst := { name := iffName, levelParams := #[], type := iffType }
        numParams := 2, numIndices := 0, all := #[iffName]
        ctors := #[iffIntro], numNested := 0
        isRec := false, isUnsafe := false, isReflexive := false
      }
      let cIntro : Ix.ConstructorVal := {
        cnst := { name := iffIntro, levelParams := #[], type := iffIntroTy }
        induct := iffName, cidx := 0, numParams := 2, numFields := 2, isUnsafe := false
      }
      let env := registerCanonicalInductiveBlock env #[(iv, #[cIntro])]
      let env := addDefnsToEnv env (generateStructProjections iv cIntro #[iffMp, iffMpr] true).toList
      env.addStructInfo {
        structName := iffName, ctorName := iffIntro, numParams := 2
        fields := #[
          { fieldName := Name.simple (str% "mp"),  projFnName := iffMp,  fieldIdx := 0 },
          { fieldName := Name.simple (str% "mpr"), projFnName := iffMpr, fieldIdx := 1 }
        ]
      }
    else env
  let existsName := Name.simple (str% "Exists")
  if !env.contains existsName && !modIdx.declByName.contains existsName then
    let exIntro := Name.mkStr2 (str% "Exists") (str% "intro")
    let predDom := Expr.mkForallE Name.mkAnon (Expr.mkBVar 0) prop .default
    let exType  :=
      Expr.mkForallE (Name.simple (str% "α")) sortU
        (Expr.mkForallE (Name.simple (str% "p")) predDom prop .default) .implicit
    let exApp := Expr.mkAppN (Expr.mkConst existsName #[uLvl]) #[Expr.mkBVar 3, Expr.mkBVar 2]
    let exIntroTy :=
      Expr.mkForallE (Name.simple (str% "α")) sortU
        (Expr.mkForallE (Name.simple (str% "p")) predDom
          (Expr.mkForallE (Name.simple (str% "w")) (Expr.mkBVar 1)
            (Expr.mkForallE (Name.simple (str% "h")) (Expr.mkApp (Expr.mkBVar 1) (Expr.mkBVar 0)) exApp .default) .default)
          .implicit) .implicit
    let iv : Ix.InductiveVal := {
      cnst := { name := existsName, levelParams := #[uName], type := exType }
      numParams := 2, numIndices := 0, all := #[existsName]
      ctors := #[exIntro], numNested := 0
      isRec := false, isUnsafe := false, isReflexive := false
    }
    let cIntro : Ix.ConstructorVal := {
      cnst := { name := exIntro, levelParams := #[uName], type := exIntroTy }
      induct := existsName, cidx := 0, numParams := 2, numFields := 2, isUnsafe := false
    }
    registerCanonicalInductiveBlock env #[(iv, #[cIntro])]
  else env

/-- Part 2 of core prelude: `True`, `False`, `Not`, `Ne`, `And`, `Or`, `Iff`, `Exists`. -/
def seedCoreLogic (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  seedCoreIffExists (seedCoreAndOr (seedCoreTrueFalseNotNe env modIdx) modIdx) modIdx

/-- Part 3a of core prelude: `Prod`. -/
def seedCoreProd (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let uName := Name.simple (str% "u")
  let vName := Name.simple (str% "v")
  let uLvl := Level.mkParam uName
  let vLvl := Level.mkParam vName
  let typeU := Expr.mkSort (Level.mkSucc uLvl)
  let prodName := Name.simple (str% "Prod")
  if !env.contains prodName && !modIdx.declByName.contains prodName then
    let mkName := Name.mkStr2 (str% "Prod") (str% "mk")
    let fstName := Name.mkStr2 (str% "Prod") (str% "fst")
    let sndName := Name.mkStr2 (str% "Prod") (str% "snd")
    let typeV := Expr.mkSort (Level.mkSucc vLvl)
    let typeMaxUV := Expr.mkSort (Level.mkSucc (Level.mkMax uLvl vLvl))
    let prodType :=
      Expr.mkForallE (Name.simple (str% "α")) typeU
        (Expr.mkForallE (Name.simple (str% "β")) typeV typeMaxUV .default) .default
    let prodApp := Expr.mkAppN (Expr.mkConst prodName #[uLvl, vLvl]) #[Expr.mkBVar 3, Expr.mkBVar 2]
    let mkType :=
      Expr.mkForallE (Name.simple (str% "α")) typeU
        (Expr.mkForallE (Name.simple (str% "β")) typeV
          (Expr.mkForallE (Name.simple (str% "fst")) (Expr.mkBVar 1)
            (Expr.mkForallE (Name.simple (str% "snd")) (Expr.mkBVar 1) prodApp .default) .default)
          .implicit) .implicit
    let iv : Ix.InductiveVal := {
      cnst := { name := prodName, levelParams := #[uName, vName], type := prodType }
      numParams := 2, numIndices := 0, all := #[prodName]
      ctors := #[mkName], numNested := 0
      isRec := false, isUnsafe := false, isReflexive := false
    }
    let cMk : Ix.ConstructorVal := {
      cnst := { name := mkName, levelParams := #[uName, vName], type := mkType }
      induct := prodName, cidx := 0, numParams := 2, numFields := 2, isUnsafe := false
    }
    let env := registerCanonicalInductiveBlock env #[(iv, #[cMk])]
    let projs := generateStructProjections iv cMk #[fstName, sndName] false
    let env := addDefnsToEnv env projs.toList
    env.addStructInfo {
      structName := prodName
      ctorName   := mkName
      numParams  := 2
      fields     := #[
        { fieldName := Name.simple (str% "fst"), projFnName := fstName, fieldIdx := 0 },
        { fieldName := Name.simple (str% "snd"), projFnName := sndName, fieldIdx := 1 }
      ]
    }
  else env

/-- Part 3b of core prelude: `List`. -/
def seedCoreList (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let uName := Name.simple (str% "u")
  let uLvl := Level.mkParam uName
  let typeU := Expr.mkSort (Level.mkSucc uLvl)
  let listName := Name.simple (str% "List")
  if !env.contains listName && !modIdx.declByName.contains listName then
    let nilName  := Name.mkStr2 (str% "List") (str% "nil")
    let consName := Name.mkStr2 (str% "List") (str% "cons")
    let listType := Expr.mkForallE (Name.simple (str% "α")) typeU typeU .default
    let listApp0 := Expr.mkApp (Expr.mkConst listName #[uLvl]) (Expr.mkBVar 0)
    let listApp1 := Expr.mkApp (Expr.mkConst listName #[uLvl]) (Expr.mkBVar 1)
    let listApp2 := Expr.mkApp (Expr.mkConst listName #[uLvl]) (Expr.mkBVar 2)
    let nilType  := Expr.mkForallE (Name.simple (str% "α")) typeU listApp0 .implicit
    let consType :=
      Expr.mkForallE (Name.simple (str% "α")) typeU
        (Expr.mkForallE (Name.simple (str% "head")) (Expr.mkBVar 0)
          (Expr.mkForallE (Name.simple (str% "tail")) listApp1 listApp2 .default) .default)
        .implicit
    let iv : Ix.InductiveVal := {
      cnst := { name := listName, levelParams := #[uName], type := listType }
      numParams := 1, numIndices := 0, all := #[listName]
      ctors := #[nilName, consName], numNested := 0
      isRec := true, isUnsafe := false, isReflexive := false
    }
    let cNil : Ix.ConstructorVal := {
      cnst := { name := nilName, levelParams := #[uName], type := nilType }
      induct := listName, cidx := 0, numParams := 1, numFields := 0, isUnsafe := false
    }
    let cCons : Ix.ConstructorVal := {
      cnst := { name := consName, levelParams := #[uName], type := consType }
      induct := listName, cidx := 1, numParams := 1, numFields := 2, isUnsafe := false
    }
    registerCanonicalInductiveBlock env #[(iv, #[cNil, cCons])]
  else env

/-- Part 3c of core prelude: `Char` and `String`. -/
def seedCoreString (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let type0 := Expr.mkSort (Level.mkSucc Level.mkZero)
  let listName := Name.simple (str% "List")
  let stringName := Name.simple (str% "String")
  if !env.contains stringName && !modIdx.declByName.contains stringName then
    let strMkName := Name.mkStr2 (str% "String") (str% "mk")
    let charName := Name.simple (str% "Char")
    let env :=
      if !env.contains charName && !modIdx.declByName.contains charName then
        env.addConst (.axiomInfo {
          cnst := { name := charName, levelParams := #[], type := type0 }
          isUnsafe := false
        })
      else env
    let listChar := Expr.mkApp (Expr.mkConst listName #[Level.mkZero]) (Expr.mkConst charName #[])
    let strConst := Expr.mkConst stringName #[]
    let iv : Ix.InductiveVal := {
      cnst := { name := stringName, levelParams := #[], type := type0 }
      numParams := 0, numIndices := 0, all := #[stringName]
      ctors := #[strMkName], numNested := 0
      isRec := false, isUnsafe := false, isReflexive := false
    }
    let cMk : Ix.ConstructorVal := {
      cnst := {
        name := strMkName, levelParams := #[]
        type := Expr.mkForallE (Name.simple (str% "data")) listChar strConst .default
      }
      induct := stringName, cidx := 0, numParams := 0, numFields := 1, isUnsafe := false
    }
    let env := registerCanonicalInductiveBlock env #[(iv, #[cMk])]
    let strProjs := generateStructProjections iv cMk #[Name.mkStr2 (str% "String") (str% "toList")] false
    let env := addDefnsToEnv env strProjs.toList
    let strOfListName := Name.mkStr2 (str% "String") (str% "ofList")
    if !env.contains strOfListName && !modIdx.declByName.contains strOfListName then
      env.addConst (.defnInfo {
        cnst := {
          name := strOfListName, levelParams := #[]
          type := Expr.mkForallE (Name.simple (str% "data")) listChar strConst .default
        }
        value := Expr.mkLam (Name.simple (str% "data")) listChar
          (Expr.mkApp (Expr.mkConst strMkName #[]) (Expr.mkBVar 0)) .default
        hints := .abbrev
        safety := .safe
        all := #[strOfListName]
      })
    else env
  else env

/-- Part 3d of core prelude: core `Nat`/`Char`/`String` primitive axioms. -/
def seedCorePrimAxioms (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let natConst  := Expr.mkConst (Name.simple (str% "Nat")) #[]
  let boolConst := Expr.mkConst (Name.simple (str% "Bool")) #[]
  let charConst := Expr.mkConst (Name.simple (str% "Char")) #[]
  let strConst  := Expr.mkConst (Name.simple (str% "String")) #[]
  let natToNat  := Expr.mkForallE (Name.simple (str% "x")) natConst natConst .default
  let natBinTy  := Expr.mkForallE (Name.simple (str% "x")) natConst (Expr.mkForallE (Name.simple (str% "y")) natConst natConst .default) .default
  let natCmpTy  := Expr.mkForallE (Name.simple (str% "x")) natConst (Expr.mkForallE (Name.simple (str% "y")) natConst boolConst .default) .default
  let charToNat := Expr.mkForallE (Name.simple (str% "c")) charConst natConst .default
  let natToChar := Expr.mkForallE (Name.simple (str% "n")) natConst charConst .default
  let strToNat  := Expr.mkForallE (Name.simple (str% "s")) strConst natConst .default
  let strToBool := Expr.mkForallE (Name.simple (str% "s")) strConst boolConst .default
  let strToChar := Expr.mkForallE (Name.simple (str% "s")) strConst charConst .default
  let charToStr := Expr.mkForallE (Name.simple (str% "c")) charConst strConst .default
  let strBinTy  := Expr.mkForallE (Name.simple (str% "s1")) strConst (Expr.mkForallE (Name.simple (str% "s2")) strConst strConst .default) .default
  let strPushTy := Expr.mkForallE (Name.simple (str% "s")) strConst (Expr.mkForallE (Name.simple (str% "c")) charConst strConst .default) .default
  let primAxioms : List (Ix.Name × Ix.Expr) := [
    (Name.mkStr2 (str% "Nat") (str% "add"), natBinTy),
    (Name.mkStr2 (str% "Nat") (str% "sub"), natBinTy),
    (Name.mkStr2 (str% "Nat") (str% "mul"), natBinTy),
    (Name.mkStr2 (str% "Nat") (str% "div"), natBinTy),
    (Name.mkStr2 (str% "Nat") (str% "mod"), natBinTy),
    (Name.mkStr2 (str% "Nat") (str% "pow"), natBinTy),
    (Name.mkStr2 (str% "Nat") (str% "pred"), natToNat),
    (Name.mkStr2 (str% "Nat") (str% "beq"), natCmpTy),
    (Name.mkStr2 (str% "Nat") (str% "ble"), natCmpTy),
    (Name.mkStr2 (str% "Char") (str% "ofNat"), natToChar),
    (Name.mkStr2 (str% "Char") (str% "toNat"), charToNat),
    (Name.mkStr2 (str% "Char") (str% "utf8Size"), charToNat),
    (Name.mkStr2 (str% "String") (str% "length"), strToNat),
    (Name.mkStr2 (str% "String") (str% "utf8ByteSize"), strToNat),
    (Name.mkStr2 (str% "String") (str% "isEmpty"), strToBool),
    (Name.mkStr2 (str% "String") (str% "append"), strBinTy),
    (Name.mkStr2 (str% "String") (str% "push"), strPushTy),
    (Name.mkStr2 (str% "String") (str% "singleton"), charToStr),
    (Name.mkStr2 (str% "String") (str% "back"), strToChar)
  ]
  addAxiomsIfMissing modIdx env primAxioms

/-- Part 3 of core prelude: `Prod`, `List`, `String`, core `Nat`/`Char`/`String` ops. -/
def seedCoreData (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  seedCorePrimAxioms (seedCoreString (seedCoreList (seedCoreProd env modIdx) modIdx) modIdx) modIdx

/-- Part 4a of core prelude: `Inhabited` + `default` + Nat/Bool instances. -/
def seedCoreInhabited (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let uName := Name.simple (str% "u")
  let uLvl := Level.mkParam uName
  let typeU := Expr.mkSort (Level.mkSucc uLvl)
  let boolConst := Expr.mkConst (Name.simple (str% "Bool")) #[]
  let natConst := Expr.mkConst (Name.simple (str% "Nat")) #[]
  let inhName := Name.simple (str% "Inhabited")
  if !env.contains inhName && !modIdx.declByName.contains inhName then
    let inhMk := Name.mkStr2 (str% "Inhabited") (str% "mk")
    let inhDef := Name.mkStr2 (str% "Inhabited") (str% "default")
    let inhTy := Expr.mkForallE (Name.simple (str% "α")) typeU typeU .default
    let inhApp0 := Expr.mkApp (Expr.mkConst inhName #[uLvl]) (Expr.mkBVar 0)
    let inhApp1 := Expr.mkApp (Expr.mkConst inhName #[uLvl]) (Expr.mkBVar 1)
    let inhMkTy :=
      Expr.mkForallE (Name.simple (str% "α")) typeU
        (Expr.mkForallE (Name.simple (str% "default")) (Expr.mkBVar 0) inhApp1 .default) .implicit
    let iv : Ix.InductiveVal := {
      cnst := { name := inhName, levelParams := #[uName], type := inhTy }
      numParams := 1, numIndices := 0, all := #[inhName]
      ctors := #[inhMk], numNested := 0
      isRec := false, isUnsafe := false, isReflexive := false
    }
    let cMk : Ix.ConstructorVal := {
      cnst := { name := inhMk, levelParams := #[uName], type := inhMkTy }
      induct := inhName, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false
    }
    let env := registerCanonicalInductiveBlock env #[(iv, #[cMk])]
    let env := addDefnsToEnv env (generateStructProjections iv cMk #[inhDef] true).toList
    let env := env.addStructInfo {
      structName := inhName, ctorName := inhMk, numParams := 1, isClass := true
      fields := #[{ fieldName := Name.simple (str% "default"), projFnName := inhDef, fieldIdx := 0 }]
    }
    let topDefName := Name.simple (str% "default")
    let env :=
      if !env.contains topDefName && !modIdx.declByName.contains topDefName then
        let topDefTy :=
          Expr.mkForallE (Name.simple (str% "α")) typeU
            (Expr.mkForallE (Name.simple (str% "self")) inhApp0 (Expr.mkBVar 1) .instImplicit) .implicit
        let topDefVal :=
          Expr.mkLam (Name.simple (str% "α")) typeU
            (Expr.mkLam (Name.simple (str% "self")) inhApp0
              (Expr.mkProj inhName 0 (Expr.mkBVar 0)) .instImplicit) .implicit
        env.addConst (.defnInfo {
          cnst := { name := topDefName, levelParams := #[uName], type := topDefTy }
          value := topDefVal, hints := .abbrev, safety := .safe, all := #[topDefName]
        })
      else env
    let instInhNat := Name.simple (str% "instInhabitedNat")
    let env :=
      if !env.contains instInhNat && !modIdx.declByName.contains instInhNat then
        let env := env.addConst (.defnInfo {
          cnst := { name := instInhNat, levelParams := #[], type := Expr.mkApp (Expr.mkConst inhName #[Level.mkZero]) natConst }
          value := Expr.mkAppN (Expr.mkConst inhMk #[Level.mkZero]) #[natConst, Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "zero")) #[]]
          hints := .abbrev, safety := .safe, all := #[instInhNat]
        })
        env.addInstance { instName := instInhNat, className := inhName }
      else env
    let instInhBool := Name.simple (str% "instInhabitedBool")
    if !env.contains instInhBool && !modIdx.declByName.contains instInhBool then
      let env := env.addConst (.defnInfo {
        cnst := { name := instInhBool, levelParams := #[], type := Expr.mkApp (Expr.mkConst inhName #[Level.mkZero]) boolConst }
        value := Expr.mkAppN (Expr.mkConst inhMk #[Level.mkZero]) #[boolConst, Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "false")) #[]]
        hints := .abbrev, safety := .safe, all := #[instInhBool]
      })
      env.addInstance { instName := instInhBool, className := inhName }
    else env
  else env

/-- Part 4b of core prelude: `and` + `BEq` + Nat/Bool instances. -/
def seedCoreBEq (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let uName := Name.simple (str% "u")
  let uLvl := Level.mkParam uName
  let typeU := Expr.mkSort (Level.mkSucc uLvl)
  let boolConst := Expr.mkConst (Name.simple (str% "Bool")) #[]
  let natConst := Expr.mkConst (Name.simple (str% "Nat")) #[]
  let andBoolName := Name.simple (str% "and")
  let env :=
    if !env.contains andBoolName && !modIdx.declByName.contains andBoolName then
      let andVal :=
        Expr.mkLam (Name.simple (str% "x")) boolConst
          (Expr.mkLam (Name.simple (str% "y")) boolConst
            (Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "casesOn")) #[Level.mkSucc Level.mkZero])
              #[Expr.mkLam (Name.simple (str% "_")) boolConst boolConst .default,
                Expr.mkBVar 1,
                Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "false")) #[],
                Expr.mkBVar 0]) .default) .default
      let boolBinTy := Expr.mkForallE (Name.simple (str% "x")) boolConst (Expr.mkForallE (Name.simple (str% "y")) boolConst boolConst .default) .default
      env.addConst (.defnInfo {
        cnst := { name := andBoolName, levelParams := #[], type := boolBinTy }
        value := andVal, hints := .abbrev, safety := .safe, all := #[andBoolName]
      })
    else env
  let beqClsName := Name.simple (str% "BEq")
  if !env.contains beqClsName && !modIdx.declByName.contains beqClsName then
    let beqMk := Name.mkStr2 (str% "BEq") (str% "mk")
    let beqFn := Name.mkStr2 (str% "BEq") (str% "beq")
    let beqClsTy := Expr.mkForallE (Name.simple (str% "α")) typeU typeU .default
    let beqFnDom :=
      Expr.mkForallE Name.mkAnon (Expr.mkBVar 0)
        (Expr.mkForallE Name.mkAnon (Expr.mkBVar 1) boolConst .default) .default
    let beqApp1 := Expr.mkApp (Expr.mkConst beqClsName #[uLvl]) (Expr.mkBVar 1)
    let beqMkTy :=
      Expr.mkForallE (Name.simple (str% "α")) typeU
        (Expr.mkForallE (Name.simple (str% "beq")) beqFnDom beqApp1 .default) .implicit
    let iv : Ix.InductiveVal := {
      cnst := { name := beqClsName, levelParams := #[uName], type := beqClsTy }
      numParams := 1, numIndices := 0, all := #[beqClsName]
      ctors := #[beqMk], numNested := 0
      isRec := false, isUnsafe := false, isReflexive := false
    }
    let cMk : Ix.ConstructorVal := {
      cnst := { name := beqMk, levelParams := #[uName], type := beqMkTy }
      induct := beqClsName, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false
    }
    let env := registerCanonicalInductiveBlock env #[(iv, #[cMk])]
    let env := addDefnsToEnv env (generateStructProjections iv cMk #[beqFn] true).toList
    let env := env.addStructInfo {
      structName := beqClsName, ctorName := beqMk, numParams := 1, isClass := true
      fields := #[{ fieldName := Name.simple (str% "beq"), projFnName := beqFn, fieldIdx := 0 }]
    }
    let instBEqNat := Name.simple (str% "instBEqNat")
    let env :=
      if !env.contains instBEqNat && !modIdx.declByName.contains instBEqNat then
        let env := env.addConst (.defnInfo {
          cnst := { name := instBEqNat, levelParams := #[], type := Expr.mkApp (Expr.mkConst beqClsName #[Level.mkZero]) natConst }
          value := Expr.mkAppN (Expr.mkConst beqMk #[Level.mkZero]) #[natConst, Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "beq")) #[]]
          hints := .abbrev, safety := .safe, all := #[instBEqNat]
        })
        env.addInstance { instName := instBEqNat, className := beqClsName }
      else env
    let instBEqBool := Name.simple (str% "instBEqBool")
    if !env.contains instBEqBool && !modIdx.declByName.contains instBEqBool then
      let boolBeqVal :=
        Expr.mkLam (Name.simple (str% "a")) boolConst
          (Expr.mkLam (Name.simple (str% "b")) boolConst
            (Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "casesOn")) #[Level.mkSucc Level.mkZero])
              #[Expr.mkLam (Name.simple (str% "_")) boolConst boolConst .default,
                Expr.mkBVar 1,
                Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "casesOn")) #[Level.mkSucc Level.mkZero])
                  #[Expr.mkLam (Name.simple (str% "_")) boolConst boolConst .default,
                    Expr.mkBVar 0,
                    Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "true")) #[],
                    Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "false")) #[]],
                Expr.mkBVar 0]) .default) .default
      let env := env.addConst (.defnInfo {
        cnst := { name := instBEqBool, levelParams := #[], type := Expr.mkApp (Expr.mkConst beqClsName #[Level.mkZero]) boolConst }
        value := Expr.mkAppN (Expr.mkConst beqMk #[Level.mkZero]) #[boolConst, boolBeqVal]
        hints := .abbrev, safety := .safe, all := #[instBEqBool]
      })
      env.addInstance { instName := instBEqBool, className := beqClsName }
    else env
  else env

/-- Part 4c of core prelude: `Coe` class. -/
def seedCoreCoe (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let uName := Name.simple (str% "u")
  let vName := Name.simple (str% "v")
  let uLvl := Level.mkParam uName
  let vLvl := Level.mkParam vName
  let typeU := Expr.mkSort (Level.mkSucc uLvl)
  let coeClsName := Name.simple (str% "Coe")
  if !env.contains coeClsName && !modIdx.declByName.contains coeClsName then
    let coeMk := Name.mkStr2 (str% "Coe") (str% "mk")
    let coeFn := Name.mkStr2 (str% "Coe") (str% "coe")
    let typeV := Expr.mkSort (Level.mkSucc vLvl)
    let typeMaxUV := Expr.mkSort (Level.mkSucc (Level.mkMax uLvl vLvl))
    let coeClsTy :=
      Expr.mkForallE (Name.simple (str% "α")) typeU
        (Expr.mkForallE (Name.simple (str% "β")) typeV typeMaxUV .default) .default
    let coeFnDom := Expr.mkForallE Name.mkAnon (Expr.mkBVar 1) (Expr.mkBVar 1) .default
    let coeApp := Expr.mkAppN (Expr.mkConst coeClsName #[uLvl, vLvl]) #[Expr.mkBVar 2, Expr.mkBVar 1]
    let coeMkTy :=
      Expr.mkForallE (Name.simple (str% "α")) typeU
        (Expr.mkForallE (Name.simple (str% "β")) typeV
          (Expr.mkForallE (Name.simple (str% "coe")) coeFnDom coeApp .default)
          .implicit) .implicit
    let iv : Ix.InductiveVal := {
      cnst := { name := coeClsName, levelParams := #[uName, vName], type := coeClsTy }
      numParams := 2, numIndices := 0, all := #[coeClsName]
      ctors := #[coeMk], numNested := 0
      isRec := false, isUnsafe := false, isReflexive := false
    }
    let cMk : Ix.ConstructorVal := {
      cnst := { name := coeMk, levelParams := #[uName, vName], type := coeMkTy }
      induct := coeClsName, cidx := 0, numParams := 2, numFields := 1, isUnsafe := false
    }
    let env := registerCanonicalInductiveBlock env #[(iv, #[cMk])]
    let env := addDefnsToEnv env (generateStructProjections iv cMk #[coeFn] true).toList
    env.addStructInfo {
      structName := coeClsName, ctorName := coeMk, numParams := 2, isClass := true
      fields := #[{ fieldName := Name.simple (str% "coe"), projFnName := coeFn, fieldIdx := 0 }]
    }
  else env

/-- Outlined body of `seedCoreClasses` (100% first-order, split for narrow Aiur chips). -/
def seedCoreClassesBody (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let env := seedCoreInhabited env modIdx
  let env := seedCoreBEq env modIdx
  seedCoreCoe env modIdx

/-- Part 4 of core prelude: on-demand `Inhabited`, `BEq`, `Coe` (100% first-order, structural on `Stx`). -/
def stxHasCoreClassRef : Stx → Bool
  | .ident _ _ idF =>
    let c := (Name.components (FName.toIxName idF)).headD (str% "")
    c == (str% "Inhabited") || c == (str% "default") || c == (str% "BEq") || c == (str% "DecidableEq") || c == (str% "Coe")
  | .atom _ v => Sym.beq v (s% "==") || Sym.beq v (s% "!=") || Sym.beq v (s% "&&")
  | .node _ _ as => stxHasCoreClassRef as
  | .scons h t => if stxHasCoreClassRef h then true else stxHasCoreClassRef t
  | _ => false

def seedCoreClasses (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let rec anyDeclNeeds : List ModuleDecl → Bool
    | [] => false
    | d :: rest => if stxHasCoreClassRef d.stx then true else anyDeclNeeds rest
  if anyDeclNeeds modIdx.decls.toList then seedCoreClassesBody env modIdx else env

/-- Part 5a of core prelude: on-demand `LE`, `LT` as proper 1-field `class` structures
    (with `LE.mk`/`LE.le` and `LT.mk`/`LT.lt` projections, closing Audit Bug #7 so
    `instance : LE (Set α) := ⟨Set.Subset⟩` elaborates cleanly!) plus `GE.ge`, `GT.gt`,
    `instLENat`, and `instLTNat` (100% first-order). -/
def seedCoreOrderRel (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let uName := Name.simple (str% "u")
  let uLvl := Level.mkParam uName
  let typeU := Expr.mkSort (Level.mkSucc uLvl)
  let prop := Expr.mkProp
  let natConst := Expr.mkConst (Name.simple (str% "Nat")) #[]
  let zLvl := Level.mkZero
  let relDom :=
    Expr.mkForallE Name.mkAnon (Expr.mkBVar 0)
      (Expr.mkForallE Name.mkAnon (Expr.mkBVar 1) prop .default) .default
  let leName := Name.simple (str% "LE")
  let env :=
    if !env.contains leName && !modIdx.declByName.contains leName then
      let leMk := Name.mkStr2 (str% "LE") (str% "mk")
      let leFn := Name.mkStr2 (str% "LE") (str% "le")
      let geFn := Name.mkStr2 (str% "GE") (str% "ge")
      let leClsTy := Expr.mkForallE (Name.simple (str% "α")) typeU typeU .default
      let leApp0 := Expr.mkApp (Expr.mkConst leName #[uLvl]) (Expr.mkBVar 0)
      let leApp1 := Expr.mkApp (Expr.mkConst leName #[uLvl]) (Expr.mkBVar 1)
      let leMkTy :=
        Expr.mkForallE (Name.simple (str% "α")) typeU
          (Expr.mkForallE (Name.simple (str% "le")) relDom leApp1 .default) .implicit
      let iv : Ix.InductiveVal := {
        cnst := { name := leName, levelParams := #[uName], type := leClsTy }
        numParams := 1, numIndices := 0, all := #[leName]
        ctors := #[leMk], numNested := 0
        isRec := false, isUnsafe := false, isReflexive := false
      }
      let cMk : Ix.ConstructorVal := {
        cnst := { name := leMk, levelParams := #[uName], type := leMkTy }
        induct := leName, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false
      }
      let env := registerCanonicalInductiveBlock env #[(iv, #[cMk])]
      let env := addDefnsToEnv env (generateStructProjections iv cMk #[leFn] true).toList
      let env := env.addStructInfo {
        structName := leName, ctorName := leMk, numParams := 1, isClass := true
        fields := #[{ fieldName := Name.simple (str% "le"), projFnName := leFn, fieldIdx := 0 }]
      }
      let geTy :=
        Expr.mkForallE (Name.simple (str% "α")) typeU
          (Expr.mkForallE (Name.simple (str% "self")) leApp0
            (Expr.mkForallE (Name.simple (str% "a")) (Expr.mkBVar 1)
              (Expr.mkForallE (Name.simple (str% "b")) (Expr.mkBVar 2) prop .default) .default)
            .instImplicit) .implicit
      let geVal :=
        Expr.mkLam (Name.simple (str% "α")) typeU
          (Expr.mkLam (Name.simple (str% "self")) leApp0
            (Expr.mkLam (Name.simple (str% "a")) (Expr.mkBVar 1)
              (Expr.mkLam (Name.simple (str% "b")) (Expr.mkBVar 2)
                (Expr.mkAppN (Expr.mkConst leFn #[uLvl]) #[Expr.mkBVar 3, Expr.mkBVar 2, Expr.mkBVar 0, Expr.mkBVar 1])
                .default) .default) .instImplicit) .implicit
      let env :=
        if !env.contains geFn && !modIdx.declByName.contains geFn then
          env.addConst (.defnInfo {
            cnst := { name := geFn, levelParams := #[uName], type := geTy }
            value := geVal, hints := .abbrev, safety := .safe, all := #[geFn]
          })
        else env
      let instLENat := Name.simple (str% "instLENat")
      let env :=
        if !env.contains instLENat && !modIdx.declByName.contains instLENat then
          let env := env.addConst (.axiomInfo { cnst := { name := instLENat, levelParams := #[], type := Expr.mkApp (Expr.mkConst leName #[zLvl]) natConst }, isUnsafe := false })
          env.addInstance { instName := instLENat, className := leName }
        else env
      env
    else env
  let ltName := Name.simple (str% "LT")
  if !env.contains ltName && !modIdx.declByName.contains ltName then
    let ltMk := Name.mkStr2 (str% "LT") (str% "mk")
    let ltFn := Name.mkStr2 (str% "LT") (str% "lt")
    let gtFn := Name.mkStr2 (str% "GT") (str% "gt")
    let ltClsTy := Expr.mkForallE (Name.simple (str% "α")) typeU typeU .default
    let ltApp0 := Expr.mkApp (Expr.mkConst ltName #[uLvl]) (Expr.mkBVar 0)
    let ltApp1 := Expr.mkApp (Expr.mkConst ltName #[uLvl]) (Expr.mkBVar 1)
    let ltMkTy :=
      Expr.mkForallE (Name.simple (str% "α")) typeU
        (Expr.mkForallE (Name.simple (str% "lt")) relDom ltApp1 .default) .implicit
    let iv : Ix.InductiveVal := {
      cnst := { name := ltName, levelParams := #[uName], type := ltClsTy }
      numParams := 1, numIndices := 0, all := #[ltName]
      ctors := #[ltMk], numNested := 0
      isRec := false, isUnsafe := false, isReflexive := false
    }
    let cMk : Ix.ConstructorVal := {
      cnst := { name := ltMk, levelParams := #[uName], type := ltMkTy }
      induct := ltName, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false
    }
    let env := registerCanonicalInductiveBlock env #[(iv, #[cMk])]
    let env := addDefnsToEnv env (generateStructProjections iv cMk #[ltFn] true).toList
    let env := env.addStructInfo {
      structName := ltName, ctorName := ltMk, numParams := 1, isClass := true
      fields := #[{ fieldName := Name.simple (str% "lt"), projFnName := ltFn, fieldIdx := 0 }]
    }
    let gtTy :=
      Expr.mkForallE (Name.simple (str% "α")) typeU
        (Expr.mkForallE (Name.simple (str% "self")) ltApp0
          (Expr.mkForallE (Name.simple (str% "a")) (Expr.mkBVar 1)
            (Expr.mkForallE (Name.simple (str% "b")) (Expr.mkBVar 2) prop .default) .default)
          .instImplicit) .implicit
    let gtVal :=
      Expr.mkLam (Name.simple (str% "α")) typeU
        (Expr.mkLam (Name.simple (str% "self")) ltApp0
          (Expr.mkLam (Name.simple (str% "a")) (Expr.mkBVar 1)
            (Expr.mkLam (Name.simple (str% "b")) (Expr.mkBVar 2)
              (Expr.mkAppN (Expr.mkConst ltFn #[uLvl]) #[Expr.mkBVar 3, Expr.mkBVar 2, Expr.mkBVar 0, Expr.mkBVar 1])
              .default) .default) .instImplicit) .implicit
    let env :=
      if !env.contains gtFn && !modIdx.declByName.contains gtFn then
        env.addConst (.defnInfo {
          cnst := { name := gtFn, levelParams := #[uName], type := gtTy }
          value := gtVal, hints := .abbrev, safety := .safe, all := #[gtFn]
        })
      else env
    let instLTNat := Name.simple (str% "instLTNat")
    if !env.contains instLTNat && !modIdx.declByName.contains instLTNat then
      let env := env.addConst (.axiomInfo { cnst := { name := instLTNat, levelParams := #[], type := Expr.mkApp (Expr.mkConst ltName #[zLvl]) natConst }, isUnsafe := false })
      env.addInstance { instName := instLTNat, className := ltName }
    else env
  else env

/-- Part 5b-1: `Decidable`, `dite`, and `ite` definitions. -/
def seedCoreDecidableBase (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let uName := Name.simple (str% "u")
  let uLvl := Level.mkParam uName
  let type0 := Expr.mkSort (Level.mkSucc Level.mkZero)
  let sortU := Expr.mkSort uLvl
  let prop := Expr.mkProp
  let notName := Name.simple (str% "Not")
  let decName := Name.simple (str% "Decidable")
  let isTrueName  := Name.mkStr2 (str% "Decidable") (str% "isTrue")
  let isFalseName := Name.mkStr2 (str% "Decidable") (str% "isFalse")
  let env :=
    if !env.contains decName && !modIdx.declByName.contains decName then
      let decTy := Expr.mkForallE (Name.simple (str% "p")) prop type0 .default
      let decApp1 := Expr.mkApp (Expr.mkConst decName #[]) (Expr.mkBVar 1)
      let isTrueTy :=
        Expr.mkForallE (Name.simple (str% "p")) prop
          (Expr.mkForallE (Name.simple (str% "h")) (Expr.mkBVar 0) decApp1 .default) .implicit
      let isFalseTy :=
        Expr.mkForallE (Name.simple (str% "p")) prop
          (Expr.mkForallE (Name.simple (str% "h")) (Expr.mkApp (Expr.mkConst notName #[]) (Expr.mkBVar 0)) decApp1 .default) .implicit
      let ivDec : Ix.InductiveVal := {
        cnst := { name := decName, levelParams := #[], type := decTy }
        numParams := 1, numIndices := 0, all := #[decName]
        ctors := #[isTrueName, isFalseName], numNested := 0
        isRec := false, isUnsafe := false, isReflexive := false
      }
      let cTrue : Ix.ConstructorVal := {
        cnst := { name := isTrueName, levelParams := #[], type := isTrueTy }
        induct := decName, cidx := 0, numParams := 1, numFields := 1, isUnsafe := false
      }
      let cFalse : Ix.ConstructorVal := {
        cnst := { name := isFalseName, levelParams := #[], type := isFalseTy }
        induct := decName, cidx := 1, numParams := 1, numFields := 1, isUnsafe := false
      }
      let env := registerCanonicalInductiveBlock env #[(ivDec, #[cTrue, cFalse])]
      { env with classSet := env.classSet.insert decName }
    else env
  let diteName := Name.simple (str% "dite")
  let env :=
    if !env.contains diteName && !modIdx.declByName.contains diteName then
      let decC := Expr.mkApp (Expr.mkConst decName #[]) (Expr.mkBVar 0)
      let tDom := Expr.mkForallE Name.mkAnon (Expr.mkBVar 1) (Expr.mkBVar 3) .default
      let eDom := Expr.mkForallE Name.mkAnon (Expr.mkApp (Expr.mkConst notName #[]) (Expr.mkBVar 2)) (Expr.mkBVar 4) .default
      let diteTy :=
        Expr.mkForallE (Name.simple (str% "α")) sortU
          (Expr.mkForallE (Name.simple (str% "c")) prop
            (Expr.mkForallE (Name.simple (str% "h")) decC
              (Expr.mkForallE (Name.simple (str% "t")) tDom
                (Expr.mkForallE (Name.simple (str% "e")) eDom (Expr.mkBVar 4) .default) .default)
              .instImplicit) .default) .implicit
      let decOnC := Expr.mkApp (Expr.mkConst decName #[]) (Expr.mkBVar 3)
      let motive := Expr.mkLam (Name.simple (str% "_")) decOnC (Expr.mkBVar 5) .default
      let casesCall := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "Decidable") (str% "casesOn")) #[uLvl])
        #[Expr.mkBVar 3, motive, Expr.mkBVar 2, Expr.mkBVar 1, Expr.mkBVar 0]
      let diteVal :=
        Expr.mkLam (Name.simple (str% "α")) sortU
          (Expr.mkLam (Name.simple (str% "c")) prop
            (Expr.mkLam (Name.simple (str% "h")) decC
              (Expr.mkLam (Name.simple (str% "t")) tDom
                (Expr.mkLam (Name.simple (str% "e")) eDom casesCall .default) .default)
              .instImplicit) .default) .implicit
      env.addConst (.defnInfo {
        cnst := { name := diteName, levelParams := #[uName], type := diteTy }
        value := diteVal, hints := .abbrev, safety := .safe, all := #[diteName]
      })
    else env
  let iteName := Name.simple (str% "ite")
  if !env.contains iteName && !modIdx.declByName.contains iteName then
    let decC := Expr.mkApp (Expr.mkConst decName #[]) (Expr.mkBVar 0)
    let iteTy :=
      Expr.mkForallE (Name.simple (str% "α")) sortU
        (Expr.mkForallE (Name.simple (str% "c")) prop
          (Expr.mkForallE (Name.simple (str% "h")) decC
            (Expr.mkForallE (Name.simple (str% "t")) (Expr.mkBVar 2)
              (Expr.mkForallE (Name.simple (str% "e")) (Expr.mkBVar 3) (Expr.mkBVar 4) .default) .default)
            .instImplicit) .default) .implicit
    let tLam := Expr.mkLam (Name.simple (str% "_")) (Expr.mkBVar 3) (Expr.mkBVar 2) .default
    let eLam := Expr.mkLam (Name.simple (str% "_")) (Expr.mkApp (Expr.mkConst notName #[]) (Expr.mkBVar 3)) (Expr.mkBVar 1) .default
    let diteCall := Expr.mkAppN (Expr.mkConst diteName #[uLvl])
      #[Expr.mkBVar 4, Expr.mkBVar 3, Expr.mkBVar 2, tLam, eLam]
    let iteVal :=
      Expr.mkLam (Name.simple (str% "α")) sortU
        (Expr.mkLam (Name.simple (str% "c")) prop
          (Expr.mkLam (Name.simple (str% "h")) decC
            (Expr.mkLam (Name.simple (str% "t")) (Expr.mkBVar 2)
              (Expr.mkLam (Name.simple (str% "e")) (Expr.mkBVar 3) diteCall .default) .default)
            .instImplicit) .default) .implicit
    env.addConst (.defnInfo {
      cnst := { name := iteName, levelParams := #[uName], type := iteTy }
      value := iteVal, hints := .abbrev, safety := .safe, all := #[iteName]
    })
  else env

/-- Part 5b-2: `Decidable` instances and `Classical.propDecidable`. -/
def seedCoreDecidableInsts (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let prop := Expr.mkProp
  let natConst := Expr.mkConst (Name.simple (str% "Nat")) #[]
  let eqName := Name.simple (str% "Eq")
  let notName := Name.simple (str% "Not")
  let truePropName := Name.simple (str% "True")
  let falsePropName := Name.simple (str% "False")
  let decName := Name.simple (str% "Decidable")
  let isTrueName  := Name.mkStr2 (str% "Decidable") (str% "isTrue")
  let isFalseName := Name.mkStr2 (str% "Decidable") (str% "isFalse")
  let instDecTrue := Name.simple (str% "instDecidableTrue")
  let env :=
    if !env.contains instDecTrue && !modIdx.declByName.contains instDecTrue then
      let trueC := Expr.mkConst truePropName #[]
      let env := env.addConst (.defnInfo {
        cnst := { name := instDecTrue, levelParams := #[], type := Expr.mkApp (Expr.mkConst decName #[]) trueC }
        value := Expr.mkAppN (Expr.mkConst isTrueName #[]) #[trueC, Expr.mkConst (Name.mkStr2 (str% "True") (str% "intro")) #[]]
        hints := .abbrev, safety := .safe, all := #[instDecTrue]
      })
      env.addInstance { instName := instDecTrue, className := decName }
    else env
  let instDecFalse := Name.simple (str% "instDecidableFalse")
  let env :=
    if !env.contains instDecFalse && !modIdx.declByName.contains instDecFalse then
      let falseC := Expr.mkConst falsePropName #[]
      let env := env.addConst (.defnInfo {
        cnst := { name := instDecFalse, levelParams := #[], type := Expr.mkApp (Expr.mkConst decName #[]) falseC }
        value := Expr.mkAppN (Expr.mkConst isFalseName #[]) #[falseC, Expr.mkLam (Name.simple (str% "h")) falseC (Expr.mkBVar 0) .default]
        hints := .abbrev, safety := .safe, all := #[instDecFalse]
      })
      env.addInstance { instName := instDecFalse, className := decName }
    else env
  let zLvl := Level.mkZero
  let oneLvl := Level.mkSucc zLvl
  let mkNatRelDecTy (relConst : Ix.Expr) : Ix.Expr :=
    Expr.mkForallE (Name.simple (str% "a")) natConst
      (Expr.mkForallE (Name.simple (str% "b")) natConst
        (Expr.mkApp (Expr.mkConst decName #[])
          (Expr.mkAppN relConst #[Expr.mkBVar 1, Expr.mkBVar 0])) .default) .default
  let eqNatRel := Expr.mkApp (Expr.mkConst eqName #[oneLvl]) natConst
  let leNatRel := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "LE") (str% "le")) #[zLvl]) #[natConst, Expr.mkConst (Name.simple (str% "instLENat")) #[]]
  let geNatRel := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "GE") (str% "ge")) #[zLvl]) #[natConst, Expr.mkConst (Name.simple (str% "instLENat")) #[]]
  let ltNatRel := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "LT") (str% "lt")) #[zLvl]) #[natConst, Expr.mkConst (Name.simple (str% "instLTNat")) #[]]
  let gtNatRel := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "GT") (str% "gt")) #[zLvl]) #[natConst, Expr.mkConst (Name.simple (str% "instLTNat")) #[]]
  let decNotTy :=
    Expr.mkForallE (Name.simple (str% "p")) prop
      (Expr.mkForallE (Name.simple (str% "inst")) (Expr.mkApp (Expr.mkConst decName #[]) (Expr.mkBVar 0))
        (Expr.mkApp (Expr.mkConst decName #[]) (Expr.mkApp (Expr.mkConst notName #[]) (Expr.mkBVar 1)))
        .instImplicit) .implicit
  let decInstAxioms : List (Ix.Name × Ix.Expr) := [
    (Name.simple (str% "instDecidableNot"),   decNotTy),
    (Name.simple (str% "instDecidableEqNat"), mkNatRelDecTy eqNatRel),
    (Name.simple (str% "instDecidableLENat"), mkNatRelDecTy leNatRel),
    (Name.simple (str% "instDecidableGENat"), mkNatRelDecTy geNatRel),
    (Name.simple (str% "instDecidableLTNat"), mkNatRelDecTy ltNatRel),
    (Name.simple (str% "instDecidableGTNat"), mkNatRelDecTy gtNatRel)
  ]
  let env := addDecInstAxiomsIfMissing modIdx decName env decInstAxioms
  let classDecName := Name.mkStr2 (str% "Classical") (str% "propDecidable")
  if !env.contains classDecName && !modIdx.declByName.contains classDecName then
    let classDecTy := Expr.mkForallE (Name.simple (str% "p")) prop (Expr.mkApp (Expr.mkConst decName #[]) (Expr.mkBVar 0)) .default
    env.addConst (.axiomInfo { cnst := { name := classDecName, levelParams := #[], type := classDecTy }, isUnsafe := false })
  else env

/-- Part 5b of core prelude: on-demand `Decidable`, `dite`, `ite`, and instances (split for narrow chips). -/
def seedCoreDecidable (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  seedCoreDecidableInsts (seedCoreDecidableBase env modIdx) modIdx

/-- Part 5c of core prelude: on-demand `Subtype` and `Sigma` (100% first-order). -/
def seedCoreSubSigma (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let uName := Name.simple (str% "u")
  let vName := Name.simple (str% "v")
  let uLvl := Level.mkParam uName
  let vLvl := Level.mkParam vName
  let typeU := Expr.mkSort (Level.mkSucc uLvl)
  let sortU := Expr.mkSort uLvl
  let prop := Expr.mkProp
  let subName := Name.simple (str% "Subtype")
  let env :=
    if !env.contains subName && !modIdx.declByName.contains subName then
      let subMk   := Name.mkStr2 (str% "Subtype") (str% "mk")
      let subVal  := Name.mkStr2 (str% "Subtype") (str% "val")
      let subProp := Name.mkStr2 (str% "Subtype") (str% "property")
      let sortMax1U := Expr.mkSort (Level.mkMax (Level.mkSucc Level.mkZero) uLvl)
      let predDom := Expr.mkForallE Name.mkAnon (Expr.mkBVar 0) prop .default
      let subType :=
        Expr.mkForallE (Name.simple (str% "α")) sortU
          (Expr.mkForallE (Name.simple (str% "p")) predDom sortMax1U .default) .implicit
      let subApp := Expr.mkAppN (Expr.mkConst subName #[uLvl]) #[Expr.mkBVar 3, Expr.mkBVar 2]
      let subMkTy :=
        Expr.mkForallE (Name.simple (str% "α")) sortU
          (Expr.mkForallE (Name.simple (str% "p")) predDom
            (Expr.mkForallE (Name.simple (str% "val")) (Expr.mkBVar 1)
              (Expr.mkForallE (Name.simple (str% "property")) (Expr.mkApp (Expr.mkBVar 1) (Expr.mkBVar 0)) subApp .default)
              .default) .implicit) .implicit
      let ivSub : Ix.InductiveVal := {
        cnst := { name := subName, levelParams := #[uName], type := subType }
        numParams := 2, numIndices := 0, all := #[subName]
        ctors := #[subMk], numNested := 0
        isRec := false, isUnsafe := false, isReflexive := false
      }
      let cSubMk : Ix.ConstructorVal := {
        cnst := { name := subMk, levelParams := #[uName], type := subMkTy }
        induct := subName, cidx := 0, numParams := 2, numFields := 2, isUnsafe := false
      }
      let env := registerCanonicalInductiveBlock env #[(ivSub, #[cSubMk])]
      let env := addDefnsToEnv env (generateStructProjections ivSub cSubMk #[subVal, subProp] false).toList
      env.addStructInfo {
        structName := subName, ctorName := subMk, numParams := 2
        fields := #[
          { fieldName := Name.simple (str% "val"),      projFnName := subVal,  fieldIdx := 0 },
          { fieldName := Name.simple (str% "property"), projFnName := subProp, fieldIdx := 1 }
        ]
      }
    else env
  let sigName := Name.simple (str% "Sigma")
  if !env.contains sigName && !modIdx.declByName.contains sigName then
    let sigMk  := Name.mkStr2 (str% "Sigma") (str% "mk")
    let sigFst := Name.mkStr2 (str% "Sigma") (str% "fst")
    let sigSnd := Name.mkStr2 (str% "Sigma") (str% "snd")
    let typeV := Expr.mkSort (Level.mkSucc vLvl)
    let typeMaxUV := Expr.mkSort (Level.mkSucc (Level.mkMax uLvl vLvl))
    let famDom := Expr.mkForallE Name.mkAnon (Expr.mkBVar 0) typeV .default
    let sigType :=
      Expr.mkForallE (Name.simple (str% "α")) typeU
        (Expr.mkForallE (Name.simple (str% "β")) famDom typeMaxUV .default) .implicit
    let sigApp := Expr.mkAppN (Expr.mkConst sigName #[uLvl, vLvl]) #[Expr.mkBVar 3, Expr.mkBVar 2]
    let sigMkTy :=
      Expr.mkForallE (Name.simple (str% "α")) typeU
        (Expr.mkForallE (Name.simple (str% "β")) famDom
          (Expr.mkForallE (Name.simple (str% "fst")) (Expr.mkBVar 1)
            (Expr.mkForallE (Name.simple (str% "snd")) (Expr.mkApp (Expr.mkBVar 1) (Expr.mkBVar 0)) sigApp .default)
            .default) .implicit) .implicit
    let ivSig : Ix.InductiveVal := {
      cnst := { name := sigName, levelParams := #[uName, vName], type := sigType }
      numParams := 2, numIndices := 0, all := #[sigName]
      ctors := #[sigMk], numNested := 0
      isRec := false, isUnsafe := false, isReflexive := false
    }
    let cSigMk : Ix.ConstructorVal := {
      cnst := { name := sigMk, levelParams := #[uName, vName], type := sigMkTy }
      induct := sigName, cidx := 0, numParams := 2, numFields := 2, isUnsafe := false
    }
    let env := registerCanonicalInductiveBlock env #[(ivSig, #[cSigMk])]
    let env := addDefnsToEnv env (generateStructProjections ivSig cSigMk #[sigFst, sigSnd] false).toList
    env.addStructInfo {
      structName := sigName, ctorName := sigMk, numParams := 2
      fields := #[
        { fieldName := Name.simple (str% "fst"), projFnName := sigFst, fieldIdx := 0 },
        { fieldName := Name.simple (str% "snd"), projFnName := sigSnd, fieldIdx := 1 }
      ]
    }
  else env

/-- Scan syntax to decide which wave-2 prelude parts (`Order`, `Decidable`, `Subtype`/`Sigma`) are needed (100% first-order, structural on `Stx`). -/
def stxNeedsWave2Prelude : Stx → Bool × Bool × Bool
  | .ident _ _ idF =>
    let c := (Name.components (FName.toIxName idF)).headD (str% "")
    let ord := c == (str% "LE") || c == (str% "LT") || c == (str% "GE") || c == (str% "GT")
    let dec := c == (str% "Decidable") || c == (str% "DecidableEq") || c == (str% "dite") || c == (str% "ite")
    let sub := c == (str% "Subtype") || c == (str% "Sigma")
    (ord, dec, sub)
  | .atom _ v =>
    let ord := Sym.beq v (s% "<") || Sym.beq v (s% "≤") || Sym.beq v (s% "<=") ||
               Sym.beq v (s% ">") || Sym.beq v (s% "≥") || Sym.beq v (s% ">=")
    let dec := Sym.beq v (s% "if")
    (ord, dec, false)
  | .node _ k as =>
    let isIf := k == SyntaxKindF.ifTerm
    let (o, d, s) := stxNeedsWave2Prelude as
    (isIf || o, isIf || d, s)
  | .scons child rest =>
    let (o1, d1, s1) := stxNeedsWave2Prelude child
    let (o2, d2, s2) := stxNeedsWave2Prelude rest
    (o1 || o2, d1 || d2, s1 || s2)
  | _ => (false, false, false)

/-- Part 5 of core prelude: on-demand Order (`LE`, `LT`, `GE`, `GT`), `Decidable`/`dite`/`ite`, `Subtype`, `Sigma` (100% first-order). -/
def seedCoreOrder (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let rec goDecls : List ModuleDecl → Bool → Bool → Bool → Bool × Bool × Bool
    | [], o1, d1, s1 => (o1, d1, s1)
    | decl :: rest, o1, d1, s1 =>
      let (o2, d2, s2) := stxNeedsWave2Prelude decl.stx
      goDecls rest (o1 || o2) (d1 || d2) (s1 || s2)
  let (needsOrder, needsDecidable, needsSubSigma) := goDecls modIdx.decls.toList false false false
  let env1 := if needsOrder || needsDecidable then seedCoreOrderRel env modIdx else env
  let env2 := if needsDecidable then seedCoreDecidable env1 modIdx else env1
  if needsSubSigma then seedCoreSubSigma env2 modIdx else env2

/-- Register a minimal core prelude (`Bool`, `Nat`, `Unit`, `PUnit`, `Eq`, `Prod`, `List`, etc.)
    for any core type not explicitly declared in `modIdx`. -/
def seedCorePreludeIfMissing (env : IxElabEnv) (modIdx : ModuleIndex) : IxElabEnv :=
  let env := seedCoreBasic env modIdx
  let env := seedCoreLogic env modIdx
  let env := seedCoreData env modIdx
  let env := seedCoreClasses env modIdx
  seedCoreOrder env modIdx

/-- Register the core Lean 4 `Init` arithmetic/order typeclass instance entries in `env.instances`. -/
def registerLeanInitArithInstances (env : IxElabEnv) : IxElabEnv :=
  let entries : List (Ix.Name × Ix.Name) := [
    (Name.simple (str% "OfNat"),  Name.simple (str% "instOfNatNat")),
    (Name.simple (str% "LE"),     Name.simple (str% "instLENat")),
    (Name.simple (str% "LT"),     Name.simple (str% "instLTNat")),
    (Name.simple (str% "Add"),    Name.simple (str% "instAddNat")),
    (Name.simple (str% "HAdd"),   Name.simple (str% "instHAdd")),
    (Name.simple (str% "NatPow"), Name.simple (str% "instNatPowNat")),
    (Name.simple (str% "Pow"),    Name.simple (str% "instPowNat")),
    (Name.simple (str% "HPow"),   Name.simple (str% "instHPow"))
  ]
  let rec go (e : IxElabEnv) : List (Ix.Name × Ix.Name) → IxElabEnv
    | [] => e
    | (clsName, instName) :: rest =>
      e.bindEnv fun e' =>
        let eNext :=
          if e'.instances.any (fun entry => entry.className == clsName && entry.instName == instName) then
            e'
          else
            e'.addInstance { className := clsName, instName := instName }
        go eNext rest
  go env entries

/-- Seed Lean 4's `Init` arithmetic, order, numeral (`OfNat`), and inequality (`Ne`) typeclasses
    and `Nat` instances (`LE.le`, `LT.lt`, `GE.ge`, `GT.gt`, `HAdd.hAdd`, `HPow.hPow`, `OfNat.ofNat`)
    into `env` so statements like Fermat's Last Theorem elaborate to the exact Lean 4 `Ix.Expr`. -/
def seedLeanInitArith (env : IxElabEnv) : IxElabEnv := Id.run do
  let mut env := env
  let uName := Name.simple (str% "u")
  let vName := Name.simple (str% "v")
  let wName := Name.simple (str% "w")
  let uLvl  := Level.mkParam uName
  let vLvl  := Level.mkParam vName
  let wLvl  := Level.mkParam wName
  let zLvl  := Level.mkZero
  let type0 := Expr.mkSort (Level.mkSucc zLvl)
  let sortU := Expr.mkSort uLvl
  let typeU := Expr.mkSort (Level.mkSucc uLvl)
  let typeV := Expr.mkSort (Level.mkSucc vLvl)
  let typeW := Expr.mkSort (Level.mkSucc wLvl)
  let prop  := Expr.mkProp
  let natName := Name.simple (str% "Nat")
  let natConst := Expr.mkConst natName #[]

  let addAxiomIfMissing (e : IxElabEnv) (nm : Ix.Name) (lvls : Array Ix.Name) (ty : Ix.Expr) : IxElabEnv :=
    e.bindEnv fun e' =>
      if e'.contains nm then e'
      else e'.addConst (.axiomInfo { cnst := { name := nm, levelParams := lvls, type := ty }, isUnsafe := false })

  -- 0. `Nat : Type` and `Eq.{u} : {α : Sort u} → α → α → Prop`
  env := addAxiomIfMissing env natName #[] type0
  let eqName := Name.simple (str% "Eq")
  let eqType :=
    Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "a")) (Expr.mkBVar 0)
        (Expr.mkForallE (Name.simple (str% "b")) (Expr.mkBVar 1) prop .default) .default)
      .implicit
  env := addAxiomIfMissing env eqName #[uName] eqType

  -- 1. `Not : Prop → Prop` and `Ne.{u} : {α : Sort u} → α → α → Prop`
  let notName := Name.simple (str% "Not")
  env := addAxiomIfMissing env notName #[] (Expr.mkForallE (Name.simple (str% "a")) prop prop .default)
  let neName := Name.simple (str% "Ne")
  let neType :=
    Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "a")) (Expr.mkBVar 0)
        (Expr.mkForallE (Name.simple (str% "b")) (Expr.mkBVar 1) prop .default) .default)
      .implicit
  env := addAxiomIfMissing env neName #[uName] neType

  -- 2. `OfNat.{u} (α : Type u) (_ : Nat) : Type u`, `OfNat.ofNat`, `instOfNatNat`
  let ofNatName := Name.simple (str% "OfNat")
  let ofNatTy :=
    Expr.mkForallE (Name.simple (str% "α")) typeU
      (Expr.mkForallE Name.mkAnon natConst typeU .default) .default
  env := addAxiomIfMissing env ofNatName #[uName] ofNatTy

  let ofNatFnName := Name.mkStr2 (str% "OfNat") (str% "ofNat")
  let ofNatApp := Expr.mkAppN (Expr.mkConst ofNatName #[uLvl]) #[Expr.mkBVar 1, Expr.mkBVar 0]
  let ofNatFnTy :=
    Expr.mkForallE (Name.simple (str% "α")) typeU
      (Expr.mkForallE (Name.simple (str% "x")) natConst
        (Expr.mkForallE (Name.simple (str% "self")) ofNatApp (Expr.mkBVar 2) .instImplicit) .default)
      .implicit
  env := addAxiomIfMissing env ofNatFnName #[uName] ofNatFnTy

  let instOfNatNatName := Name.simple (str% "instOfNatNat")
  let instOfNatNatTy :=
    Expr.mkForallE (Name.simple (str% "n")) natConst
      (Expr.mkAppN (Expr.mkConst ofNatName #[zLvl]) #[natConst, Expr.mkBVar 0]) .default
  env := addAxiomIfMissing env instOfNatNatName #[] instOfNatNatTy

  -- 3 & 4. `LE.{u}` and `LT.{u}` as proper `class` structures (with `LE.mk`/`LE.le`, `LT.mk`/`LT.lt`, `GE.ge`, `GT.gt`, `instLENat`, `instLTNat`)
  env := seedCoreOrderRel env {}

  -- 5. `Add.{u}`, `HAdd.{u, v, w}`, `HAdd.hAdd.{u, v, w}`, `instHAdd.{u}`, `instAddNat`
  let addName := Name.simple (str% "Add")
  env := addAxiomIfMissing env addName #[uName] (Expr.mkForallE (Name.simple (str% "α")) typeU typeU .default)
  let hAddName := Name.simple (str% "HAdd")
  let typeMaxUVW := Expr.mkSort (Level.mkSucc (Level.mkMax (Level.mkMax uLvl vLvl) wLvl))
  let hAddTy :=
    Expr.mkForallE (Name.simple (str% "α")) typeU
      (Expr.mkForallE (Name.simple (str% "β")) typeV
        (Expr.mkForallE (Name.simple (str% "γ")) typeW typeMaxUVW .default) .default) .default
  env := addAxiomIfMissing env hAddName #[uName, vName, wName] hAddTy

  let hAddApp := Expr.mkAppN (Expr.mkConst hAddName #[uLvl, vLvl, wLvl]) #[Expr.mkBVar 2, Expr.mkBVar 1, Expr.mkBVar 0]
  let hAddFnTy :=
    Expr.mkForallE (Name.simple (str% "α")) typeU
      (Expr.mkForallE (Name.simple (str% "β")) typeV
        (Expr.mkForallE (Name.simple (str% "γ")) typeW
          (Expr.mkForallE (Name.simple (str% "self")) hAddApp
            (Expr.mkForallE (Name.simple (str% "a")) (Expr.mkBVar 3)
              (Expr.mkForallE (Name.simple (str% "b")) (Expr.mkBVar 3) (Expr.mkBVar 3) .default) .default)
            .instImplicit) .implicit) .implicit) .implicit
  env := addAxiomIfMissing env (Name.mkStr2 (str% "HAdd") (str% "hAdd")) #[uName, vName, wName] hAddFnTy

  let instHAddTy :=
    Expr.mkForallE (Name.simple (str% "α")) typeU
      (Expr.mkForallE (Name.simple (str% "self")) (Expr.mkApp (Expr.mkConst addName #[uLvl]) (Expr.mkBVar 0))
        (Expr.mkAppN (Expr.mkConst hAddName #[uLvl, uLvl, uLvl]) #[Expr.mkBVar 1, Expr.mkBVar 1, Expr.mkBVar 1])
        .instImplicit) .implicit
  env := addAxiomIfMissing env (Name.simple (str% "instHAdd")) #[uName] instHAddTy
  env := addAxiomIfMissing env (Name.simple (str% "instAddNat")) #[]
    (Expr.mkApp (Expr.mkConst addName #[zLvl]) natConst)

  -- 6. `NatPow.{u}`, `Pow.{u, v}`, `HPow.{u, v, w}`, `HPow.hPow.{u, v, w}`, `instHPow.{u, v}`, `instPowNat.{u}`, `instNatPowNat`
  let natPowName := Name.simple (str% "NatPow")
  env := addAxiomIfMissing env natPowName #[uName] (Expr.mkForallE (Name.simple (str% "α")) typeU typeU .default)
  let powName := Name.simple (str% "Pow")
  let typeMaxUV := Expr.mkSort (Level.mkSucc (Level.mkMax uLvl vLvl))
  env := addAxiomIfMissing env powName #[uName, vName]
    (Expr.mkForallE (Name.simple (str% "α")) typeU (Expr.mkForallE (Name.simple (str% "β")) typeV typeMaxUV .default) .default)
  let hPowName := Name.simple (str% "HPow")
  let hPowTy :=
    Expr.mkForallE (Name.simple (str% "α")) typeU
      (Expr.mkForallE (Name.simple (str% "β")) typeV
        (Expr.mkForallE (Name.simple (str% "γ")) typeW typeMaxUVW .default) .default) .default
  env := addAxiomIfMissing env hPowName #[uName, vName, wName] hPowTy

  let hPowApp := Expr.mkAppN (Expr.mkConst hPowName #[uLvl, vLvl, wLvl]) #[Expr.mkBVar 2, Expr.mkBVar 1, Expr.mkBVar 0]
  let hPowFnTy :=
    Expr.mkForallE (Name.simple (str% "α")) typeU
      (Expr.mkForallE (Name.simple (str% "β")) typeV
        (Expr.mkForallE (Name.simple (str% "γ")) typeW
          (Expr.mkForallE (Name.simple (str% "self")) hPowApp
            (Expr.mkForallE (Name.simple (str% "a")) (Expr.mkBVar 3)
              (Expr.mkForallE (Name.simple (str% "b")) (Expr.mkBVar 3) (Expr.mkBVar 3) .default) .default)
            .instImplicit) .implicit) .implicit) .implicit
  env := addAxiomIfMissing env (Name.mkStr2 (str% "HPow") (str% "hPow")) #[uName, vName, wName] hPowFnTy

  let instHPowTy :=
    Expr.mkForallE (Name.simple (str% "α")) typeU
      (Expr.mkForallE (Name.simple (str% "β")) typeV
        (Expr.mkForallE (Name.simple (str% "self"))
          (Expr.mkAppN (Expr.mkConst powName #[uLvl, vLvl]) #[Expr.mkBVar 1, Expr.mkBVar 0])
          (Expr.mkAppN (Expr.mkConst hPowName #[uLvl, vLvl, uLvl]) #[Expr.mkBVar 2, Expr.mkBVar 1, Expr.mkBVar 2])
          .instImplicit) .implicit) .implicit
  env := addAxiomIfMissing env (Name.simple (str% "instHPow")) #[uName, vName] instHPowTy

  let instPowNatTy :=
    Expr.mkForallE (Name.simple (str% "α")) typeU
      (Expr.mkForallE (Name.simple (str% "self"))
        (Expr.mkApp (Expr.mkConst natPowName #[uLvl]) (Expr.mkBVar 0))
        (Expr.mkAppN (Expr.mkConst powName #[uLvl, zLvl]) #[Expr.mkBVar 1, natConst])
        .instImplicit) .implicit
  env := addAxiomIfMissing env (Name.simple (str% "instPowNat")) #[uName] instPowNatTy
  env := addAxiomIfMissing env (Name.simple (str% "instNatPowNat")) #[]
    (Expr.mkApp (Expr.mkConst natPowName #[zLvl]) natConst)

  return registerLeanInitArithInstances env

/-! ## Auto-Bound Implicit Parameters & Attributes -/

def extractDeclAttributesLoop : List Stx → List Ix.Name → Array Ix.Name
  | [], rev => Array.mk rev.reverse
  | child :: rest, rev =>
    match child with
    | .ident _ _ idF =>
      let id := FName.toIxName idF
      if Name.isAnonymous id then extractDeclAttributesLoop rest rev
      else extractDeclAttributesLoop rest (id :: rev)
    | _ => extractDeclAttributesLoop rest rev

/-- Extract `@[attr₁, attr₂, ...]` attribute names from a declaration's `modifiers` node. -/
def extractDeclAttributes (modsNode : Stx) : Array Ix.Name :=
  extractDeclAttributesLoop (Syntax.getArgs modsNode).toList []

/-- True if `id` is a single-component Greek (`α..ω`) or single lowercase ASCII (`a..z`) identifier
    eligible for Lean 4 auto-implicit parameter binding (`{α : _}`). -/
def isAutoImplicitCandidate : Ix.Name → Bool
  | .str (.anonymous _) s _ =>
    match Sym.ofString s with
    | .cons b0 .nil => Nat.ble 97 b0 && Nat.ble b0 122 -- 'a'..'z'
    | .cons b0 (.cons b1 .nil) =>
      -- UTF-8 for Greek α (U+03B1 = 0xCE 0xB1) .. ω (U+03C9 = 0xCF 0x89)
      (Nat.beq b0 0xCE && Nat.ble 0xB1 b1 && Nat.ble b1 0xBF) ||
      (Nat.beq b0 0xCF && Nat.ble 0x80 b1 && Nat.ble b1 0x89)
    | _ => false
  | _ => false

def insertNameListSet (s : NameSet) : List Ix.Name → NameSet
  | [] => s
  | n :: rest => insertNameListSet (s.insert n) rest

inductive AutoImpWork where
  | stx (bound : NameSet) (s : Stx)
  | binders (bound : NameSet) (bs : List Stx) (body : Stx)
  | letBinders (outerBound : NameSet) (isRec : Bool) (letId : Ix.Name)
      (bound : NameSet) (bs : List Stx) (optTy val body : Stx)

def prependStxWork (bound : NameSet) : List Stx → List AutoImpWork → List AutoImpWork
  | [], tail => tail
  | child :: rest, tail => AutoImpWork.stx bound child :: prependStxWork bound rest tail

/-- Find the first unbound candidate identifier inside `s` in left-to-right source order
    (used by `scanAutoImplicitWork` to avoid auto-binding the binder variable of `_bigOp.*`
    and `setOf` expressions like `∏ i, f i`, `⨅ i, f i`, `{i | P i}`, `∃! x, p x`!). -/
def findFirstBigOpBoundVar (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (env : IxElabEnv) (bound : NameSet) : Nat → Stx → Option Ix.Name
  | 0, _ => none
  | _ + 1, .ident _ _ idF =>
    let id := FName.toIxName idF
    let isKnown (nm : Ix.Name) : Bool :=
      let res := resolveIdentInScopeMap scope modIdx env.consts nm
      env.contains res || modIdx.declByName.contains res ||
      env.isCtor res || modIdx.isModuleCtor res ||
      (mathlibUnicodeIdentAlias? env nm).isSome
    if isAutoImplicitCandidate id && !bound.contains id then
      if isKnown id then none else some id
    else if isKnown id then none
    else match Name.components id with
      | root :: _ :: _ =>
        let rNm := Name.simple root
        if isAutoImplicitCandidate rNm && !bound.contains rNm && !isKnown rNm then some rNm else none
      | _ => none
  | f + 1, .node _ _ args =>
    let rec goArgs : List Stx → Option Ix.Name
      | [] => none
      | c :: cs =>
        match findFirstBigOpBoundVar scope modIdx env bound f c with
        | some hit => some hit
        | none => goArgs cs
    goArgs args.toList
  | _, _ => none

/-- Structurally recursive worklist syntax scanner for auto-implicit candidates
    (100% first-order, single `Nat.rec`, zero `let rec`/`WellFounded.fix`/`opaqueId`). -/
def scanAutoImplicitWork (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (env : IxElabEnv) : Nat → List AutoImpWork → List Ix.Name → List Ix.Name
  | 0, _, acc => acc
  | _, [], acc => acc
  | f + 1, item :: rest, acc =>
    match item with
    | .binders bound bs body =>
      match bs with
      | [] => scanAutoImplicitWork scope modIdx env f (.stx bound body :: rest) acc
      | b :: moreBs =>
        let g := decodeBinderNode b
        let bound' := insertNameListSet bound g.names.toList
        let next := AutoImpWork.binders bound' moreBs body :: rest
        match g.typeStx? with
        | some ts => scanAutoImplicitWork scope modIdx env f (.stx bound ts :: next) acc
        | none => scanAutoImplicitWork scope modIdx env f next acc
    | .letBinders outerBound isRec letId bound bs optTy val body =>
      match bs with
      | [] =>
        let boundVal := if isRec && !Name.isAnonymous letId then bound.insert letId else bound
        let boundBody := if Name.isAnonymous letId then outerBound else outerBound.insert letId
        scanAutoImplicitWork scope modIdx env f
          (.stx bound optTy :: .stx boundVal val :: .stx boundBody body :: rest) acc
      | b :: moreBs =>
        let g := decodeBinderNode b
        let bound' := insertNameListSet bound g.names.toList
        let next := AutoImpWork.letBinders outerBound isRec letId bound' moreBs optTy val body :: rest
        match g.typeStx? with
        | some ts => scanAutoImplicitWork scope modIdx env f (.stx bound ts :: next) acc
        | none => scanAutoImplicitWork scope modIdx env f next acc
    | .stx bound stx =>
      match stx with
      | .ident _ _ idF =>
        let id := FName.toIxName idF
        let acc' :=
          if isAutoImplicitCandidate id && !bound.contains id && !acc.contains id then
            let res := resolveIdentInScopeMap scope modIdx env.consts id
            let isKnown := env.contains res || modIdx.declByName.contains res ||
                           env.isCtor res || modIdx.isModuleCtor res ||
                           (mathlibUnicodeIdentAlias? env id).isSome
            if isKnown then acc else acc ++ [id]
          else acc
        scanAutoImplicitWork scope modIdx env f rest acc'
      | .node _ kF args =>
        let k := FName.toIxName kF
        if k == SyntaxKind.appTerm && args.size == 2 &&
           (match args.getD 0 .missing with
            | .ident _ _ hdF =>
              match FName.toIxName hdF with
              | .str (.str (.anonymous _) pfx _) _ _ => pfx == (str% "_bigOp")
              | .str (.anonymous _) nmS _ => nmS == (str% "setOf")
              | _ => false
            | _ => false) then
          let bodyS := args.getD 1 .missing
          let bound' := match findFirstBigOpBoundVar scope modIdx env bound 64 bodyS with
            | some bv => bound.insert bv
            | none => bound
          scanAutoImplicitWork scope modIdx env f (.stx bound' bodyS :: rest) acc
        else if k == SyntaxKind.typeTerm || k == SyntaxKind.sortTerm ||
           k == SyntaxKind.explicitTerm || k == SyntaxKind.projTerm then
          if k == SyntaxKind.projTerm then
            scanAutoImplicitWork scope modIdx env f (.stx bound (args.getD 0 .missing) :: rest) acc
          else scanAutoImplicitWork scope modIdx env f rest acc
        else if k == SyntaxKind.forallTerm then
          let isKw := match args[0]? with
            | some (.atom _ kw) => Sym.beq kw (s% "forall") || Sym.beq kw (s% "∀")
            | _ => false
          let bNode := if isKw then args.getD 1 .missing else args.getD 0 .missing
          let body  := if isKw then args.getD 4 .missing else args.getD 3 .missing
          scanAutoImplicitWork scope modIdx env f
            (.binders bound (Syntax.getArgs bNode).toList body :: rest) acc
        else if k == SyntaxKind.funTerm then
          let bNode := args.getD 1 .missing
          let body  := args.getD 3 .missing
          scanAutoImplicitWork scope modIdx env f
            (.binders bound (Syntax.getArgs bNode).toList body :: rest) acc
        else if k == SyntaxKind.letTerm || k == SyntaxKind.letBorrowTerm || k == SyntaxKind.letRecTerm then
          let isLong := k != SyntaxKind.letTerm
          let idStx  := if isLong then args.getD 3 .missing else args.getD 2 .missing
          let bNode  := if isLong then args.getD 4 .missing else args.getD 3 .missing
          let optTy  := if isLong then args.getD 5 .missing else args.getD 4 .missing
          let val    := if isLong then args.getD 7 .missing else args.getD 6 .missing
          let body   := if isLong then args.getD 9 .missing else args.getD 8 .missing
          let letId  := Syntax.getId idStx
          scanAutoImplicitWork scope modIdx env f
            (.letBinders bound (k == SyntaxKind.letRecTerm) letId bound (Syntax.getArgs bNode).toList optTy val body :: rest) acc
        else
          scanAutoImplicitWork scope modIdx env f (prependStxWork bound args.toList rest) acc
      | _ => scanAutoImplicitWork scope modIdx env f rest acc

def scanAutoImplicitStx (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (env : IxElabEnv) (fuel : Nat) (bound : NameSet) (stx : Stx) (acc : List Ix.Name) : List Ix.Name :=
  scanAutoImplicitWork scope modIdx env (Nat.add (Stx.totalNodes stx) (Nat.mul fuel 8)) [.stx bound stx] acc

/-- Scan `paramGroups` and `optTypeNode` for unbound auto-implicit candidates, returning
    implicit `{id : _}` `ParsedBinderGroup`s in left-to-right appearance order.
    100% first-order (no closures / `List.map` / `List.foldl`) for `IxCCAiur`. -/
def collectAutoImplicitGroups (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (env : IxElabEnv) (varGroups : List ParsedBinderGroup)
    (paramGroups : List ParsedBinderGroup) (optTypeNode : Stx) : List ParsedBinderGroup :=
  let rec collectVarBound (s : NameSet) : List ParsedBinderGroup → NameSet
    | [] => s
    | g :: rest => collectVarBound (insertNameListSet s g.names.toList) rest
  let initBound := collectVarBound NameSet.empty varGroups
  let rec scanParams (bSet : NameSet) (a : List Ix.Name) : List ParsedBinderGroup → NameSet × List Ix.Name
    | [] => (bSet, a)
    | g :: rest =>
      let a' := match g.typeStx? with
        | some ts => scanAutoImplicitStx scope modIdx env 64 bSet ts a
        | none => a
      scanParams (insertNameListSet bSet g.names.toList) a' rest
  let (boundAfterParams, autoNames1) := scanParams initBound [] paramGroups
  let autoNames := scanAutoImplicitStx scope modIdx env 64 boundAfterParams optTypeNode autoNames1
  let defaultTypeStx := Syntax.mkNode SyntaxKind.typeTerm #[Syntax.mkSimpleAtom (str% "Type"), Syntax.mkNullNode #[]]
  let rec mkGroups : List Ix.Name → List ParsedBinderGroup
    | [] => []
    | nm :: rest =>
      { names := #[nm], typeStx? := some defaultTypeStx, binderInfo := .implicit, contract := default } :: mkGroups rest
  mkGroups autoNames

/-- Pollack Defense 1: return the list of unbound auto-implicit identifiers in a declaration
    signature so strict elaboration fails closed instead of silently synthesizing `{x : _}`. -/
def findBannedAutoImplicits (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (env : IxElabEnv) (varGroups : List ParsedBinderGroup)
    (paramGroups : List ParsedBinderGroup) (optTypeNode : Stx) : List Ix.Name :=
  let rec collectVarBound (s : NameSet) : List ParsedBinderGroup → NameSet
    | [] => s
    | g :: rest => collectVarBound (insertNameListSet s g.names.toList) rest
  let initBound := collectVarBound NameSet.empty varGroups
  let rec scanParams (bSet : NameSet) (a : List Ix.Name) : List ParsedBinderGroup → NameSet × List Ix.Name
    | [] => (bSet, a)
    | g :: rest =>
      let a' := match g.typeStx? with
        | some ts => scanAutoImplicitStx scope modIdx env 64 bSet ts a
        | none => a
      scanParams (insertNameListSet bSet g.names.toList) a' rest
  let (boundAfterParams, autoNames1) := scanParams initBound [] paramGroups
  scanAutoImplicitStx scope modIdx env 64 boundAfterParams optTypeNode autoNames1

/-- Pollack Defense 1 (`P1-2.2`): scan ANY top-level declaration (`def`, `theorem`, `abbrev`,
    `opaque`, `axiom`, `instance`, `inductive`, `structure`, `class`) — including constructor
    signatures of `inductive` and `extends` / field types of `structure`/`class` — for
    unbound auto-implicit identifiers. -/
def findBannedAutoImplicitsInDecl (decl : ModuleDecl) (modIdx : ModuleIndex)
    (env : IxElabEnv) : List Ix.Name :=
  let cmd := decl.stx
  let k := Syntax.getKind cmd
  let rec decodeList : List Stx → List ParsedBinderGroup
    | [] => []
    | b :: rest => decodeBinderNode b :: decodeList rest
  let rec collectVarBound (s : NameSet) : List ParsedBinderGroup → NameSet
    | [] => s
    | g :: rest => collectVarBound (insertNameListSet s g.names.toList) rest
  let rec scanParams (bSet : NameSet) (a : List Ix.Name) : List ParsedBinderGroup → NameSet × List Ix.Name
    | [] => (bSet, a)
    | g :: rest =>
      let a' := match g.typeStx? with
        | some ts => scanAutoImplicitStx decl.scope modIdx env 64 bSet ts a
        | none => a
      scanParams (insertNameListSet bSet g.names.toList) a' rest
  let rec scanCtors (paramBound : NameSet) (acc : List Ix.Name) : List Stx → List Ix.Name
    | [] => acc
    | ctorStx :: rest =>
      let cGroups := decodeList (Syntax.getArgs (Syntax.getArg ctorStx 2)).toList
      let cOptTy := Syntax.getArg ctorStx 4
      let (bAfterCtor, acc1) := scanParams paramBound acc cGroups
      let acc2 := scanAutoImplicitStx decl.scope modIdx env 64 bAfterCtor cOptTy acc1
      scanCtors paramBound acc2 rest
  let rec collectIdNames : List Stx → List Ix.Name
    | [] => []
    | idStx :: rest => Syntax.getId idStx :: collectIdNames rest
  let rec scanFields (curBound : NameSet) (acc : List Ix.Name) : List Stx → List Ix.Name
    | [] => acc
    | item :: rest =>
      if Syntax.isOfKind item SyntaxKind.ctorDecl then
        let cGroups := decodeList (Syntax.getArgs (Syntax.getArg item 2)).toList
        let cOptTy := Syntax.getArg item 4
        let (bAfterCtor, acc1) := scanParams curBound acc cGroups
        let acc2 := scanAutoImplicitStx decl.scope modIdx env 64 bAfterCtor cOptTy acc1
        scanFields curBound acc2 rest
      else
        let firstAtom := Syntax.getAtomVal (Syntax.getArg item 0)
        let isBrack := firstAtom == (str% "(") || firstAtom == (str% "{")
        let idsNode := if isBrack then Syntax.getArg item 2 else Syntax.getArg item 1
        let tyStx := if isBrack then Syntax.getArg item 5 else Syntax.getArg item 4
        let acc1 := scanAutoImplicitStx decl.scope modIdx env 64 curBound tyStx acc
        let nextBound := insertNameListSet curBound (collectIdNames (Syntax.getArgs idsNode).toList)
        scanFields nextBound acc1 rest
  let varGroups := decodeList decl.scope.varBinders.toList
  let rawParamGroups := decodeList (Syntax.getArgs (Syntax.getArg cmd 4)).toList
  if k == SyntaxKind.defDecl || k == SyntaxKind.theoremDecl ||
     k == SyntaxKind.abbrevDecl || k == SyntaxKind.opaqueDecl ||
     k == SyntaxKind.axiomDecl || k == SyntaxKind.instanceDecl then
    let optTypeNode := Syntax.getArg cmd 6
    findBannedAutoImplicits decl.scope modIdx env varGroups rawParamGroups optTypeNode
  else if k == SyntaxKind.inductiveDecl then
    let optTypeNode := Syntax.getArg cmd 6
    let ctorsNode := Syntax.getArg cmd 7
    let initBound := collectVarBound NameSet.empty varGroups
    let (boundAfterParams, acc1) := scanParams initBound [] rawParamGroups
    let acc2 := scanAutoImplicitStx decl.scope modIdx env 64 boundAfterParams optTypeNode acc1
    scanCtors boundAfterParams acc2 (Syntax.getArgs ctorsNode).toList
  else if k == SyntaxKind.structureDecl || k == SyntaxKind.classDecl then
    let extendsNode := Syntax.getArg cmd 5
    let optTypeNode := Syntax.getArg cmd 7
    let fieldsOrCtorsNode := Syntax.getArg cmd 9
    let initBound := collectVarBound NameSet.empty varGroups
    let (boundAfterParams, acc1) := scanParams initBound [] rawParamGroups
    let acc2 := scanAutoImplicitStx decl.scope modIdx env 64 boundAfterParams extendsNode acc1
    let acc3 := scanAutoImplicitStx decl.scope modIdx env 64 boundAfterParams optTypeNode acc2
    scanFields boundAfterParams acc3 (Syntax.getArgs fieldsOrCtorsNode).toList
  else
    []

/-- Pollack Defense 1: strict variant that always forbids auto-implicit parameter insertion. -/
def collectAutoImplicitGroupsStrict : List ParsedBinderGroup := []

/-! ## Universe Levels of Finished Declarations -/

/-- The error for a universe level metavariable that is left in a finished declaration.
    (`str%` / `strAppendPure`: the in-circuit elaborator uses this too.) -/
def leftoverLevelMVarMsg (what : String) : String :=
  strAppendPure (strAppendPure (str% "could not determine a universe level in the ") what)
    (str% ": a universe level metavariable is left after elaboration and is not defaulted to 0; write the universe explicitly")

/-- A finished declaration holds no universe level metavariable. `e` is a type or value after
    `instantiateMVars`; a level metavariable still in it is either unconstrained or assigned below
    the instantiation depth. Replacing it with `0` (`defaultUnassignedExprLevelMVars`) can yield a
    well-typed declaration at a universe that the source does not state and that unification did
    not solve for, so both elaborators fail instead (`CorePure` tests `hasExprLevelMVar` inline). -/
def ensureNoLevelMVars (what : String) (e : Ix.Expr) (stx? : Option Stx := none) : IxElabM Ix.Expr :=
  if hasExprLevelMVar e then throwElabError (leftoverLevelMVarMsg what) stx? else pure e

/-- True if the type or value of any of `ds` holds a universe level metavariable. -/
def defsHaveLevelMVarLoop : List Ix.DefinitionVal → Bool
  | [] => false
  | d :: rest =>
    if hasExprLevelMVar d.cnst.type || hasExprLevelMVar d.value then true
    else defsHaveLevelMVarLoop rest

/-- Collect any identifier names in `allowed` that appear anywhere in `stx` (structural on `Stx`).
    Used to preserve `universe u v` parameters referenced in inductive/structure bodies while
    stripping genuinely unused scope universe parameters! -/
def collectStxAllowedIdents (allowed : List Ix.Name) : Stx → NameSet → NameSet
  | .ident _ _ idF, acc =>
    let nm := FName.toIxName idF
    if allowed.contains nm then acc.insert nm else acc
  | .node _ _ args, acc => collectStxAllowedIdents allowed args acc
  | .scons c rest, acc => collectStxAllowedIdents allowed rest (collectStxAllowedIdents allowed c acc)
  | _, acc => acc

def collectStxListAllowedIdents (allowed : List Ix.Name) : List Stx → NameSet → NameSet
  | [], acc => acc
  | s :: rest, acc => collectStxListAllowedIdents allowed rest (collectStxAllowedIdents allowed s acc)

/-- Pure expression substitution replacing any `.fvar fvId` present in `substs` (in order). -/
def replaceFVarsExpr (substs : List (Ix.Name × Ix.Expr)) (e : Ix.Expr) : Ix.Expr :=
  if substs.isEmpty then e
  else
    let rec lookup : List (Ix.Name × Ix.Expr) → Ix.Name → Option Ix.Expr
      | [], _ => none
      | (id, val) :: rest, target => if id == target then some val else lookup rest target
    let rec go : Ix.Expr → Ix.Expr
      | fv@(.fvar id _) => match lookup substs id with | some v => v | none => fv
      | .app f a _ => Expr.mkApp (go f) (go a)
      | .lam nm t b bi _ => Expr.mkLam nm (go t) (go b) bi
      | .forallE nm t b bi _ => Expr.mkForallE nm (go t) (go b) bi
      | .letE nm t v b nd _ => Expr.mkLetE nm (go t) (go v) (go b) nd
      | .proj nm i s _ => Expr.mkProj nm i (go s)
      | .mdata md x _ => Expr.mkMData md (go x)
      | other => other
    go e

/-- Unify each parameter FVar's domain in `ctx.lctx` against the corresponding binder domain
    of `indType` so `Type*` level MVars in constructor/structure params unify with `indType`! -/
def unifyParamFVarsWithIndTypePure (ctx : ElabContext) (st : ElabState) (fuel : Nat)
    (indType : Ix.Expr) (paramFVars : List Ix.Name) : ElabState :=
  let rec go (s : ElabState) (curIndTy : Ix.Expr) : List Ix.Name → ElabState
    | [] => s
    | fvId :: rest =>
      match stripMData curIndTy with
      | .forallE _ indDom indBody _ _ =>
        let s1 := match ctx.lctx.findFVar? fvId with
          | some decl =>
            let (_, s') := isDefEqPure ctx s fuel decl.type indDom
            s'
          | none => s
        go s1 (instantiate1 indBody (Expr.mkFVar fvId)) rest
      | _ => s
  go st indType paramFVars

/-! ## Inductive, Structure, and Class SCC Elaboration -/

/-- Elaborate the header `(numParams, numIndices, levelParams, fullType)` of an
    `inductive`, `structure`, or `class` declaration. -/
def elabInductiveHeaderWith (elabTermFn : Nat → Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (decl : ModuleDecl) (fuel : Nat := 128) :
    IxElabM (Nat × Nat × Array Ix.Name × Ix.Expr) := do
  modify fun st => { st with autoBoundUnivs := [], localLetContracts := #[] }
  let cmd := decl.stx
  let k := Syntax.getKind cmd
  let bindersNode := Syntax.getArg cmd 4
  let optTypeNode :=
    if k == SyntaxKind.inductiveDecl then Syntax.getArg cmd 6
    else Syntax.getArg cmd 7
  let rawVarGroups := decl.scope.varBinders.toList.map decodeBinderNode
  let paramGroups := (Syntax.getArgs bindersNode).toList.map decodeBinderNode
  let bodyStxs : List Stx :=
    if k == SyntaxKind.inductiveDecl then [optTypeNode, Syntax.getArg cmd 7]
    else [Syntax.getArg cmd 5, optTypeNode, Syntax.getArg cmd 9]
  let varGroups := filterUsedVarGroups rawVarGroups paramGroups bodyStxs
  let ctx0 ← read
  let st0 ← get
  let autoGroups := collectAutoImplicitGroups decl.scope ctx0.modIdx st0.env varGroups paramGroups optTypeNode
  let allGroups := varGroups ++ autoGroups ++ paramGroups
  withReader (fun ctx => { ctx with
      lctx := LocalContext.empty
      scope := decl.scope
      currDecl? := some decl.fullName
      univParams := decl.univParams }) do
    elabBinderGroups (fun s exp? => elabTermFn fuel s exp?) allGroups #[] fun paramFVars => do
      let resultTy ←
        if Syntax.isNone optTypeNode || Syntax.isMissing optTypeNode then
          pure (Expr.mkSort (Level.mkSucc Level.mkZero))
        else
          let t ← elabTermFn fuel optTypeNode none
          let _ ← ensureSort 32 t
          instantiateMVars 32 t
      let nIndices := countForalls 64 resultTy
      let fullType ← mkForallFVars paramFVars resultTy
      let fullType ← instantiateMVars 256 fullType
      let fullType ← promoteTypeStarLevelMVars (decl.univParams ++ decl.scope.levelNames) fullType (!decl.scope.levelNames.isEmpty || !decl.scope.varBinders.isEmpty)
      let fullType ← ensureNoLevelMVars (str% "type of the inductive declaration") fullType (some decl.stx)
      let st ← get
      let usedLvls := collectStxListAllowedIdents decl.scope.levelNames bodyStxs
        (collectUsedLevelParamsExpr fullType NameSet.empty)
      let usedScopeLvls := filterUsedScopeLevelNames usedLvls decl.scope.levelNames
      let lvlParams := Array.mk (decl.univParams ++ usedScopeLvls ++ st.autoBoundUnivs).eraseDups
      return (paramFVars.size, nIndices, lvlParams, fullType)

/-! ## Soundness Validation Helpers (Constructor Targets, Unresolved Recursion, Transitive Safety) -/

/-- Strip up to `fuel` leading `.forallE` binders (modulo `.mdata`) to expose the result type. -/
def stripForallBody : Nat → Ix.Expr → Ix.Expr
  | 0, e => e
  | fuel + 1, e =>
    match stripMData e with
    | .forallE _ _ body _ _ => stripForallBody fuel body
    | other => other

/-- Check that the first `numParams` arguments in a constructor's return type are the exact
    parameter De Bruijn variables `bvar (numFields + numParams - 1 - j)`. -/
def checkCtorParamArgsLoop (args : Array Ix.Expr) (numParams numFields : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, j =>
    let expectedBVar := numFields + (numParams - 1 - j)
    match stripMData (arrayGetD args j Expr.mkProp) with
    | .bvar k _ =>
      if Nat.beq k expectedBVar then checkCtorParamArgsLoop args numParams numFields rem (j + 1)
      else false
    | _ => false

/-- Validate that a constructor's closed type returns an application of `indName` applied to its
    `numParams` parameter variables (preventing e.g. `inductive Fake : Prop | proof : False`). -/
def checkCtorReturnType (indName : Ix.Name) (numParams numFields : Nat) (ctorFullType : Ix.Expr) : Bool :=
  let retBody := stripForallBody 256 ctorFullType
  let (head, args) := getAppFnArgs retBody
  match head with
  | .const nm _ _ =>
    nm == indName && args.size >= numParams &&
    checkCtorParamArgsLoop args numParams numFields numParams 0
  | _ => false

def nameInList (target : Ix.Name) : List Ix.Name → Bool
  | [] => false
  | n :: rest => if n == target then true else nameInList target rest

def collectModuleDeclNames : List ModuleDecl → List Ix.Name
  | [] => []
  | d :: rest => d.fullName :: collectModuleDeclNames rest

/-- First-order check whether `e` contains any `.const nm _` with `nm ∈ names`. -/
def exprMentionsNameInList (names : List Ix.Name) : Ix.Expr → Bool
  | .const nm _ _ => nameInList nm names
  | .app f a _ => exprMentionsNameInList names f || exprMentionsNameInList names a
  | .lam _ d b _ _ => exprMentionsNameInList names d || exprMentionsNameInList names b
  | .forallE _ d b _ _ => exprMentionsNameInList names d || exprMentionsNameInList names b
  | .letE _ t v b _ _ =>
    exprMentionsNameInList names t || exprMentionsNameInList names v || exprMentionsNameInList names b
  | .proj _ _ s _ => exprMentionsNameInList names s
  | .mdata _ b _ => exprMentionsNameInList names b
  | _ => false

def constInfoIsUnsafe : Ix.ConstantInfo → Bool
  | .axiomInfo a  => a.isUnsafe
  | .defnInfo d   => match d.safety with | .unsafe => true | _ => false
  | .opaqueInfo o => o.isUnsafe
  | .inductInfo i => i.isUnsafe
  | .ctorInfo c   => c.isUnsafe
  | .recInfo r    => r.isUnsafe
  | .thmInfo _    => false
  | .quotInfo _   => false

def constInfoIsNonSafe : Ix.ConstantInfo → Bool
  | .axiomInfo a  => a.isUnsafe
  | .defnInfo d   => match d.safety with | .safe => false | _ => true
  | .opaqueInfo o => o.isUnsafe
  | .inductInfo i => i.isUnsafe
  | .ctorInfo c   => c.isUnsafe
  | .recInfo r    => r.isUnsafe
  | .thmInfo _    => false
  | .quotInfo _   => false

/-- Check whether `e` references any constant disallowed at `(declIsUnsafe, declIsPartial)`.
    - `unsafe` decls may reference anything.
    - `partial` decls may reference `safe` or `partial`, but NOT `unsafe`.
    - `safe` decls may ONLY reference `safe` constants (neither `unsafe` nor `partial`). -/
def exprViolatesSafety (env : IxElabEnv) (declIsUnsafe declIsPartial : Bool) : Ix.Expr → Bool :=
  if declIsUnsafe then fun _ => false
  else
    let rec go : Ix.Expr → Bool
      | .const nm _ _ =>
        match env.find? nm with
        | some ci => if declIsPartial then constInfoIsUnsafe ci else constInfoIsNonSafe ci
        | none => false
      | .app f a _ => go f || go a
      | .lam _ d b _ _ => go d || go b
      | .forallE _ d b _ _ => go d || go b
      | .letE _ t v b _ _ => go t || go v || go b
      | .proj nm _ s _ =>
        (match env.find? nm with
         | some ci => if declIsPartial then constInfoIsUnsafe ci else constInfoIsNonSafe ci
         | none => false) || go s
      | .mdata _ b _ => go b
      | _ => false
    go

/-- Elaborate a single constructor `| shortId binders [: optType]` of an inductive `decl`. -/
def elabOneConstructorWith (elabTermFn : Nat → Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (decl : ModuleDecl) (lvlParams : Array Ix.Name) (indType : Ix.Expr)
    (paramGroups : List ParsedBinderGroup) (ctorStx : Stx) (cidx : Nat)
    (fuel : Nat := 128) :
    IxElabM (Ix.ConstructorVal × Array Ixon.BinderContract × Ixon.ValueContract) := do
  let shortId := Syntax.getId (Syntax.getArg ctorStx 1)
  let fullCtorName := Name.append decl.fullName shortId
  let cBindersNode := Syntax.getArg ctorStx 2
  let cVPrefNode   := Syntax.getArg ctorStx 3
  let cOptTypeNode := Syntax.getArg ctorStx 4
  let retContract  := (decodeContractPrefix cVPrefNode).toValueContract
  let cGroups      := (Syntax.getArgs cBindersNode).toList.map decodeBinderNode
  -- Param binders on constructors are always `.implicit` in Lean/Ix kernel
  let implicitParamGroups := paramGroups.map fun g => { g with binderInfo := .implicit }
  withReader (fun ctx => { ctx with
      lctx := LocalContext.empty
      scope := decl.scope
      currDecl? := some fullCtorName
      univParams := lvlParams.toList }) do
    elabBinderGroups (fun s exp? => elabTermFn fuel s exp?) implicitParamGroups #[] fun paramFVars => do
      let ctxP ← read
      modify fun stP => unifyParamFVarsWithIndTypePure ctxP stP fuel indType paramFVars.toList
      elabBinderGroups (fun s exp? => elabTermFn fuel s exp?) cGroups #[] fun fieldFVars => do
        let indUnivs := lvlParams.map Level.mkParam
        let paramExprs := paramFVars.map Expr.mkFVar
        let defaultRet := Expr.mkAppN (Expr.mkConst decl.fullName indUnivs) paramExprs
        let (targetRet, extraFields) ←
          if Syntax.isNone cOptTypeNode || Syntax.isMissing cOptTypeNode then
            pure (defaultRet, 0)
          else
            let t ← elabTermFn fuel cOptTypeNode none
            let _ ← ensureSort 32 t
            let tInst ← instantiateMVars 32 t
            pure (tInst, countForalls 64 tInst)
        let allFVars := paramFVars ++ fieldFVars
        let fullCtorTy ← mkForallFVars allFVars targetRet retContract
        let fullCtorTy ← instantiateMVars 32 fullCtorTy
        let fullCtorTy ← ensureNoLevelMVars (str% "constructor type") fullCtorTy (some ctorStx)
        if hasExprMVar fullCtorTy then
          throwElabError (str% "unsolved metavariables in constructor type") (some ctorStx)
        let numFields := fieldFVars.size + extraFields
        if !checkCtorReturnType decl.fullName paramFVars.size numFields fullCtorTy then
          throwElabError (str% "constructor return type must target the inductive type being declared") (some ctorStx)
        let (isUnsafe, _) := extractSafetyModifiers (Syntax.getArg decl.stx 0)
        let stNow ← get
        if exprViolatesSafety stNow.env isUnsafe false fullCtorTy then
          throwElabError (str% "safe constructor cannot reference unsafe or partial declaration") (some ctorStx)
        let ctxNow ← read
        let bcs : Array Ixon.BinderContract := allFVars.filterMap fun fv =>
          (ctxNow.lctx.findFVar? fv).map (·.contract)
        let cval : Ix.ConstructorVal := {
          cnst := {
            name        := fullCtorName
            levelParams := lvlParams
            type        := fullCtorTy
          }
          induct    := decl.fullName
          cidx      := cidx
          numParams := paramFVars.size
          numFields := numFields
          isUnsafe  := isUnsafe
        }
        return (cval, bcs, retContract)

/-- Elaborate a `structure` or `class` field list (including `extends Parent₁, Parent₂` with
    diamond field deduplication and local parent instance synthesis!) into a single constructor,
    `StructInfo`, and parent projection definitions. -/
def elabStructureFieldsWith (elabTermFn : Nat → Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (decl : ModuleDecl) (lvlParams : Array Ix.Name) (indType : Ix.Expr)
    (paramGroups : List ParsedBinderGroup) (ctorFullName : Ix.Name)
    (fieldsNode : Stx) (fuel : Nat := 128) :
    IxElabM (Ix.ConstructorVal × StructInfo × Array Ixon.BinderContract × Array Ix.DefinitionVal) := do
  let implicitParamGroups := paramGroups.map fun g => { g with binderInfo := .implicit }
  let extendsNode := Syntax.getArg decl.stx 5
  let parentStxs := (Syntax.getArgs extendsNode).toList
  let fieldItems := (Syntax.getArgs fieldsNode).toList
  withReader (fun ctx => { ctx with
      lctx := LocalContext.empty
      scope := decl.scope
      currDecl? := some ctorFullName
      univParams := lvlParams.toList }) do
    elabBinderGroups (fun s exp? => elabTermFn fuel s exp?) implicitParamGroups #[] fun paramFVars => do
      let ctxP ← read
      modify fun stP => unifyParamFVarsWithIndTypePure ctxP stP fuel indType paramFVars.toList
      -- Flatten `fieldDecl` items into `(shortFieldName, bi, contract, tyStx, defaultStx?)`.
      -- Note: default-value overrides with parameters (`compare a b := compareOfLessAndEq a b`)
      -- have NO `: ty` (`tyNode` missing/none) and `optDef` present; only `ids[0]` is the field
      -- name, while `ids[1..]` are lambda parameters wrapping `defStx` (fixes `class LinearOrder`!).
      let flatFields : List (Ix.Name × Lean.BinderInfo × Ixon.BinderContract × Stx × Option Stx) :=
        fieldItems.flatMap fun item =>
          let firstAtom := Syntax.getAtomVal (Syntax.getArg item 0)
          let (isBrack, bi) : Bool × Lean.BinderInfo :=
            if firstAtom == (str% "(") then (true, .default)
            else if firstAtom == (str% "{") then (true, .implicit)
            else (false, .default)
          let bPrefNode := if isBrack then Syntax.getArg item 1 else Syntax.getArg item 0
          let idsNode   := if isBrack then Syntax.getArg item 2 else Syntax.getArg item 1
          let vPrefNode := if isBrack then Syntax.getArg item 4 else Syntax.getArg item 3
          let tyNode    := if isBrack then Syntax.getArg item 5 else Syntax.getArg item 4
          let optDef    := if isBrack then Syntax.getArg item 6 else Syntax.getArg item 5
          let defStx?   := (Syntax.getOptional? optDef).map fun seq => Syntax.getArg seq 1
          let contract  := (mergeParsedContracts (decodeContractPrefix bPrefNode) (decodeContractPrefix vPrefNode)).toBinderContract
          let idList    := (Syntax.getArgs idsNode).toList
          let tyIsOmitted := Syntax.isNone tyNode || Syntax.isMissing tyNode || Syntax.isOfKind tyNode SyntaxKind.holeTerm
          if defStx?.isSome && tyIsOmitted && idList.length >= 2 then
            match idList with
            | fIdStx :: paramIdStxs =>
              let wrappedDef? := defStx?.map fun dStx =>
                let binderNodes := Array.mk <| paramIdStxs.map fun pid =>
                  Syntax.mkNode SyntaxKind.explicitBinder
                    #[Syntax.mkNode SyntaxKind.binderPrefix #[], Syntax.mkNullNode #[pid],
                      Syntax.mkNode SyntaxKind.valuePrefix #[], Syntax.mkNullNode #[]]
                Syntax.mkNode SyntaxKind.funTerm
                  #[Syntax.mkSimpleAtom (str% "fun"), Syntax.mkNullNode binderNodes,
                    Syntax.mkSimpleAtom (str% "=>"), dStx]
              [(Syntax.getId fIdStx, bi, contract, tyNode, wrappedDef?)]
            | [] => []
          else
            idList.map fun idStx =>
              (Syntax.getId idStx, bi, contract, tyNode, defStx?)

      -- Non-CPS own-field elaboration returning `(fvars, fInfos, extendedCtx)`
      -- Substitutes synthetic local `to<Parent>` FVars into each field's domain before pushing
      -- so the final constructor telescope contains ZERO dangling auxiliary FVars!
      let rec elabFieldLoop (parentSubsts : List (Ix.Name × Ix.Expr))
          (rem : List (Ix.Name × Lean.BinderInfo × Ixon.BinderContract × Stx × Option Stx))
          (fIdx : Nat) (fvars : Array Ix.Name) (fInfos : Array StructFieldInfo) :
          ElabContext → ElabState → ElabRes (Array Ix.Name × Array StructFieldInfo × ElabContext) :=
        fun ctx st =>
        match rem with
        | [] => .ok (fvars, fInfos, ctx) st
        | (fShort, bi, contract, tyStx, defStx?) :: rest =>
          match fInfos.findIdx? (fun fi => fi.fieldName == fShort) with
          | some existingIdx =>
            let fInfos' := match defStx? with
              | some dStx =>
                if h : existingIdx < fInfos.size then
                  fInfos.set existingIdx { fInfos[existingIdx] with defaultVal := some dStx }
                else fInfos
              | none => fInfos
            elabFieldLoop parentSubsts rest fIdx fvars fInfos' ctx st
          | none =>
            -- Helper: attempt elaborating field type directly; if it fails with `"unknown identifier"`
            -- because `Parser` discarded field-level binders (`protected le_total (a b : α) : a ≤ b ∨ b ≤ a`,
            -- `mul_left_cancel (a : G) : IsLeftRegular a`), scan for unbound local identifiers and bind
            -- them as untyped `_ubmvar` universal binders (`∀ a b, ...`)!
            let elabFieldTy (c0 : ElabContext) (s0 : ElabState) : ElabRes Ix.Expr :=
              match elabTermFn fuel tyStx none c0 s0 with
              | .ok fTy s1 =>
                match ensureSortPure c0 s1 32 fTy with
                | .ok _ s2 => .ok fTy s2
                | .error e => .error e
              | .error err1 =>
                if err1.msg != (str% "unknown identifier") then .error err1
                else
                  let lctxBound := c0.lctx.revDecls.foldl (fun acc d => acc.insert d.userName) NameSet.empty
                  let unboundVars0 := scanAutoImplicitStx decl.scope c0.modIdx s0.env 64 lctxBound tyStx []
                  -- Also catch roots of dotted local projections like `n` in `n.succ` / `n.factorial`!
                  let allRoots := collectStxIdentNames 64 tyStx NameSet.empty
                  let extraRoots := allRoots.toList.filterMap fun nm =>
                    let rootNm := match Name.components nm with
                      | r :: _ => Name.simple r
                      | [] => nm
                    if isAutoImplicitCandidate rootNm && !lctxBound.contains rootNm && !unboundVars0.contains rootNm &&
                       !(let res := resolveIdentInScopeMap decl.scope c0.modIdx s0.env.consts rootNm
                         s0.env.contains res || c0.modIdx.declByName.contains res ||
                         s0.env.isCtor res || c0.modIdx.isModuleCtor res) then
                      some rootNm
                    else none
                  let unboundVars := (unboundVars0 ++ extraRoots).eraseDups
                  if unboundVars.isEmpty then .error err1
                  else
                    let bindGroups : List ParsedBinderGroup := unboundVars.map fun nm =>
                      { names := #[nm], typeStx? := none, binderInfo := .default, contract := default }
                    match elabFlatBinderItemsDirect (fun s exp? => elabTermFn fuel s exp?)
                            (flattenBinderGroups bindGroups) [] c0 s0 with
                    | .error _ => .error err1
                    | .ok (extraFVs, cExt) sExt =>
                      match elabTermFn fuel tyStx none cExt sExt with
                      | .error _ => .error err1
                      | .ok innerTy sInner =>
                        let sSolved := match solveUnassignedClassMVarsInExpr 64 innerTy cExt sInner with
                          | .ok () sS => sS
                          | .error _ => sInner
                        let innerTyI := instantiateMVarsPure sSolved.mctx 64 innerTy
                        match ensureSortPure cExt sSolved 32 innerTyI with
                        | .error _ => .error err1
                        | .ok _ sSort =>
                          .ok (mkForallFVarsList cExt.lctx .shared extraFVs.toList innerTyI) sSort
            match elabFieldTy ctx st with
            | .error e => .error e
            | .ok fTy st2 =>
              let fTyInst := replaceFVarsExpr parentSubsts (instantiateMVarsPure st2.mctx 32 fTy)
              let fInfo : StructFieldInfo := {
                fieldName  := fShort
                projFnName := Name.append decl.fullName fShort
                fieldIdx   := fIdx
                binderInfo := bi
                contract   := contract
                defaultVal := defStx?
              }
              let (fvId, _, ctx', st3) := pushLocalDeclPure ctx st2 fShort fTyInst bi contract none none false
              elabFieldLoop parentSubsts rest (fIdx + 1) (fvars.push fvId) (fInfos.push fInfo) ctx' st3

      -- Non-CPS inherited parent-field elaboration returning `(fIdx, fvars, fInfos, extendedCtx)`
      let rec elabParentFields (parentSubsts : List (Ix.Name × Ix.Expr))
          (remPFields : List StructFieldInfo) (curPCtorTy : Ix.Expr)
          (fIdx : Nat) (fvars : Array Ix.Name) (fInfos : Array StructFieldInfo) :
          ElabContext → ElabState → ElabRes (Nat × Array Ix.Name × Array StructFieldInfo × ElabContext) :=
        fun ctx st =>
        match remPFields with
        | [] => .ok (fIdx, fvars, fInfos, ctx) st
        | pf :: restPF =>
          let curW := whnfPure ctx st fuel curPCtorTy
          match stripMData curW with
          | .forallE _ fDom fBody _ _ =>
            match fInfos.findIdx? (fun fi => fi.fieldName == pf.fieldName) with
            | some existingIdx =>
              let existingFvExpr := Expr.mkFVar (fvars.getD existingIdx Name.mkAnon)
              elabParentFields parentSubsts restPF (instantiate1 fBody existingFvExpr) fIdx fvars fInfos ctx st
            | none =>
              let fDomInst := replaceFVarsExpr parentSubsts (instantiateMVarsPure st.mctx 32 fDom)
              let fInfo : StructFieldInfo := {
                fieldName  := pf.fieldName
                projFnName := Name.append decl.fullName pf.fieldName
                fieldIdx   := fIdx
                binderInfo := pf.binderInfo
                contract   := pf.contract
                defaultVal := pf.defaultVal
                isSubobject := pf.isSubobject
              }
              let (fvId, fvExpr, ctx', st1) := pushLocalDeclPure ctx st pf.fieldName fDomInst pf.binderInfo pf.contract none none false
              elabParentFields parentSubsts restPF (instantiate1 fBody fvExpr) (fIdx + 1) (fvars.push fvId) (fInfos.push fInfo) ctx' st1
          | _ => .ok (fIdx, fvars, fInfos, ctx) st

      -- Non-CPS loop over `extends P₁, P₂` parents: after unpacking parent `P`'s fields,
      -- push a synthetic local parent instance `toP : P := P.mk ...` (`.instImplicit` for classes)
      -- into `lctx` so subsequent parents and class fields (e.g. `a ≤ a`, `a * b`) synthesize cleanly!
      let rec elabParentsLoop
          (remParents : List Stx)
          (fIdx : Nat) (fvars : Array Ix.Name) (fInfos : Array StructFieldInfo)
          (parentSpecs : Array (Ix.Name × Array Ix.Level × Array Ix.Expr × StructInfo))
          (parentSubsts : List (Ix.Name × Ix.Expr)) :
          ElabContext → ElabState →
          ElabRes (Nat × Array Ix.Name × Array StructFieldInfo × Array (Ix.Name × Array Ix.Level × Array Ix.Expr × StructInfo) × List (Ix.Name × Ix.Expr) × ElabContext) :=
        fun ctx st =>
        match remParents with
        | [] => .ok (fIdx, fvars, fInfos, parentSpecs, parentSubsts, ctx) st
        | pStx :: restP =>
          match elabTermFn fuel pStx none ctx st with
          | .error e => .error e
          | .ok pTy st1 =>
            match ensureSortPure ctx st1 32 pTy with
            | .error e => .error e
            | .ok _ st2 =>
              let pTyInst := instantiateMVarsPure st2.mctx 32 pTy
              let pTyW := whnfPure ctx st2 fuel pTyInst
              let (pHead, pArgs) := getAppFnArgs pTyW
              match pHead with
              | .const pStructName pUnivs _ =>
                match st2.env.structTable.get? pStructName with
                | some pInfo =>
                  match st2.env.find? pInfo.ctorName with
                  | some (.ctorInfo pCval) =>
                    let pArgsClean := pArgs.map (replaceFVarsExpr parentSubsts)
                    let pCtorInstTy := pArgsClean.foldl (fun cur pa =>
                      match stripMData cur with
                      | .forallE _ _ b _ _ => instantiate1 b pa
                      | other => other) (substExprLevelParams pCval.cnst.levelParams pUnivs pCval.cnst.type)
                    match elabParentFields parentSubsts pInfo.fields.toList pCtorInstTy fIdx fvars fInfos ctx st2 with
                    | .error e => .error e
                    | .ok (fIdx', fvars', fInfos', ctx') st3 =>
                      -- Construct `pVal := P.mk pArgs f₁ ... fₖ` and bind local `toP : P := pVal`
                      let pFieldExprs : Array Ix.Expr := pInfo.fields.map fun pf =>
                        match fInfos'.findIdx? (fun fi => fi.fieldName == pf.fieldName) with
                        | some idx => Expr.mkFVar (fvars'.getD idx Name.mkAnon)
                        | none => Expr.mkProp
                      let pVal := Expr.mkAppN (Expr.mkConst pInfo.ctorName pUnivs) (pArgsClean ++ pFieldExprs)
                      let pRetTy := Expr.mkAppN (Expr.mkConst pStructName pUnivs) pArgsClean
                      let basePName := (Name.conflictOrigName? pStructName).getD pStructName
                      let pShort := (Name.components basePName).getLastD (str% "Parent")
                      let toPName := Name.simple (Sym.toString (Sym.append (s% "to") (Sym.ofString pShort)))
                      let pBi : Lean.BinderInfo := if pInfo.isClass || st3.env.classSet.contains pStructName then .instImplicit else .default
                      let (toPFvId, _, ctx'', st4) := pushLocalDeclPure ctx' st3 toPName pRetTy pBi default (some pVal) (some .value) false
                      elabParentsLoop restP fIdx' fvars' fInfos'
                        (parentSpecs.push (pStructName, pUnivs, pArgsClean, pInfo))
                        ((toPFvId, pVal) :: parentSubsts) ctx'' st4
                  | _ =>
                    .error { pos? := (Syntax.getPos? pStx).orElse (fun _ => ctx.refPos?), msg := str% "missing constructor for parent structure" }
                | none =>
                  .error { pos? := (Syntax.getPos? pStx).orElse (fun _ => ctx.refPos?), msg := str% "parent in 'extends' is not a structure or class" }
              | _ =>
                .error { pos? := (Syntax.getPos? pStx).orElse (fun _ => ctx.refPos?), msg := str% "parent in 'extends' must be a structure or class application" }

      let (fIdx0, fvars0, fInfos0, parentSpecs, parentSubsts, ctxAfterParents) ← elabParentsLoop parentStxs 0 #[] #[] #[] []
      let (fieldFVars, fieldInfos, ctxAfterFields) ← withReader (fun _ => ctxAfterParents) (elabFieldLoop parentSubsts flatFields fIdx0 fvars0 fInfos0)
      withReader (fun _ => ctxAfterFields) do
        let indUnivs := lvlParams.map Level.mkParam
        let paramExprs := paramFVars.map Expr.mkFVar
        let retTy := Expr.mkAppN (Expr.mkConst decl.fullName indUnivs) paramExprs
        let allFVars := paramFVars ++ fieldFVars
        let ctorTy0 ← mkForallFVars allFVars retTy
        let ctorTy0 ← instantiateMVars 256 ctorTy0
        let ctorTy0 ← promoteTypeStarLevelMVars (lvlParams.toList ++ decl.scope.levelNames) ctorTy0 (!decl.scope.levelNames.isEmpty || !decl.scope.varBinders.isEmpty)
        let ctorTy0 ← ensureNoLevelMVars (str% "structure constructor type") ctorTy0 (some decl.stx)
        if hasExprMVar ctorTy0 then
          throwElabError (str% "unsolved metavariables in structure constructor type") (some decl.stx)
        let (isUnsafe, _) := extractSafetyModifiers (Syntax.getArg decl.stx 0)
        let stNow ← get
        let finalLvls := Array.mk (lvlParams.toList ++ stNow.autoBoundUnivs).eraseDups
        let finalIndUnivs := finalLvls.map Level.mkParam
        let retTyFinal := Expr.mkAppN (Expr.mkConst decl.fullName finalIndUnivs) paramExprs
        let ctorTy :=
          if finalLvls.size == lvlParams.size then ctorTy0
          else
            let rec fixRet : Ix.Expr → Ix.Expr
              | .forallE nm d b bi _ => Expr.mkForallE nm d (fixRet b) bi
              | c@(.const nm _ _) => if nm == decl.fullName then Expr.mkConst nm finalIndUnivs else c
              | .app f a _ => Expr.mkApp (fixRet f) a
              | other => other
            fixRet ctorTy0
        if exprViolatesSafety stNow.env isUnsafe false ctorTy then
          throwElabError (str% "safe structure cannot reference unsafe or partial declaration") (some decl.stx)
        let tpSafety : Lean.DefinitionSafety := if isUnsafe then .unsafe else .safe
        let ctxNow ← read
        let bcs : Array Ixon.BinderContract := allFVars.filterMap fun fv =>
          (ctxNow.lctx.findFVar? fv).map (·.contract)
        let cval : Ix.ConstructorVal := {
          cnst := {
            name        := ctorFullName
            levelParams := finalLvls
            type        := ctorTy
          }
          induct    := decl.fullName
          cidx      := 0
          numParams := paramFVars.size
          numFields := fieldFVars.size
          isUnsafe  := isUnsafe
        }
        let sInfo : StructInfo := {
          structName := decl.fullName
          ctorName   := ctorFullName
          numParams  := paramFVars.size
          fields     := fieldInfos
          parents    := parentSpecs.map (fun (pn, _, _, _) => pn)
          isClass    := decl.kind == .cls
        }
        -- Build `<Child>.to<Parent>` projection functions for each parent in `parentSpecs`
        let selfBi : Lean.BinderInfo := if decl.kind == .cls then .instImplicit else .default
        let rec buildToParentDefs :
            List (Ix.Name × Array Ix.Level × Array Ix.Expr × StructInfo) →
            List Ix.DefinitionVal → IxElabM (Array Ix.DefinitionVal)
          | [], revOut => pure (Array.mk revOut.reverse)
          | (pName, pUnivs, pArgs, pInfo) :: restPS, revOut => do
            let basePName := (Name.conflictOrigName? pName).getD pName
            let pShort := (Name.components basePName).getLastD (str% "")
            let toParentName := Name.mkStr decl.fullName (Sym.toString (Sym.append (s% "to") (Sym.ofString pShort)))
            let pRetTy := Expr.mkAppN (Expr.mkConst pName pUnivs) pArgs
            let (tpTy, tpVal) ← withLocalDecl (Name.simple (str% "self")) retTyFinal selfBi default fun selfFvId selfExpr => do
              let ctorCall := pInfo.fields.toList.foldl (fun acc pf =>
                let cIdx := (fieldInfos.find? (fun cf => cf.fieldName == pf.fieldName)).map (·.fieldIdx) |>.getD 0
                Expr.mkApp acc (Expr.mkProj decl.fullName cIdx selfExpr))
                (Expr.mkAppN (Expr.mkConst pInfo.ctorName pUnivs) pArgs)
              let fnTy ← mkForallFVars (paramFVars.push selfFvId) pRetTy
              let fnVal ← mkLambdaFVars (paramFVars.push selfFvId) ctorCall
              let fnTy ← instantiateMVars 32 fnTy
              let fnVal ← instantiateMVars 32 fnVal
              pure (← ensureNoLevelMVars (str% "type of the parent projection") fnTy (some decl.stx), ← ensureNoLevelMVars (str% "value of the parent projection") fnVal (some decl.stx))
            let tpDef : Ix.DefinitionVal := {
              cnst := { name := toParentName, levelParams := finalLvls, type := tpTy }
              value := tpVal
              hints := .abbrev
              safety := tpSafety
              all := #[toParentName]
            }
            buildToParentDefs restPS (tpDef :: revOut)
        let toParentDefs ← buildToParentDefs parentSpecs.toList []
        return (cval, sInfo, bcs, toParentDefs)

/-- Synthesize and register derived typeclass instances (`deriving Inhabited, BEq, DecidableEq`)
    for an elaborated `inductive` or `structure`. -/
def elabDerivingHandlersWith (elabTermFn : Nat → Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (decl : ModuleDecl) (ival : Ix.InductiveVal) (fuel : Nat := 128) : IxElabM Unit := do
  let cmd := decl.stx
  let k := Syntax.getKind cmd
  let derivNode :=
    if k == SyntaxKind.inductiveDecl then Syntax.getArg cmd 8
    else Syntax.getArg cmd 10
  let derivIds := (Syntax.getArgs derivNode).toList.map Syntax.getId
  if derivIds.isEmpty then return ()
  let shortDecl := (Name.components decl.fullName).getLastD (Name.toStringTotal decl.fullName)
  let indUnivs := ival.cnst.levelParams.map Level.mkParam
  let (paramFVars, paramDecls, _) := openForallTelescope ival.numParams ival.cnst.type (str% "dp") 0 #[] #[]
  let indApplied := Expr.mkAppN (Expr.mkConst decl.fullName indUnivs) paramFVars
  let paramImpDecls := paramDecls.map fun d => { d with binderInfo := .implicit }

  let rec collectParamInstDecls (clsStr : String) (pfxStr : String) (bdrPfx : String) :
      List AuxLocalDecl → Nat → List AuxLocalDecl → Array AuxLocalDecl
    | [], _, revAcc => Array.mk revAcc.reverse
    | pDecl :: rest, pIdx, revAcc =>
      let (pSortHead, _) := getAppFnArgs pDecl.domain
      match pSortHead with
      | .sort u _ =>
        let uPred := match u with | .succ p _ => p | _ => Level.mkZero
        let (iFvId, _) := mkAuxFVar pfxStr pIdx
        let iDom := Expr.mkApp (Expr.mkConst (Name.simple clsStr) #[uPred]) (paramFVars.getD pIdx indApplied)
        let d : AuxLocalDecl := { fvarId := iFvId, binderName := Name.mkNat (Name.simple bdrPfx) pIdx, domain := iDom, binderInfo := .instImplicit }
        collectParamInstDecls clsStr pfxStr bdrPfx rest (pIdx + 1) (d :: revAcc)
      | _ =>
        collectParamInstDecls clsStr pfxStr bdrPfx rest (pIdx + 1) revAcc

  let rec fillInhFields : Nat → Ix.Expr → Ix.Expr → IxElabM Ix.Expr
    | 0, curFn, _ => pure curFn
    | rem + 1, curFn, curTy => do
      let curW ← whnf fuel curTy
      match stripMData curW with
      | .forallE _ fDom fBody _ _ =>
        let defTerm ← elabTermFn fuel (Syntax.mkSimpleIdent (Name.simple (str% "default"))) (some fDom)
        fillInhFields rem (Expr.mkApp curFn defTerm) (instantiate1 fBody defTerm)
      | _ => fillInhFields rem curFn curTy

  let rec buildBeqFieldConj (aFieldFVars bFieldFVars : Array Ix.Expr)
      (aFieldDecls : Array AuxLocalDecl) (aDecl : AuxLocalDecl) (trueConst : Ix.Expr) :
      Nat → Nat → Option Ix.Expr → IxElabM Ix.Expr
    | 0, _, eqConj => instantiateMVars 32 (eqConj.getD trueConst)
    | rem + 1, fIdx, eqConj => do
      let lhsF := aFieldFVars.getD fIdx trueConst
      let rhsF := bFieldFVars.getD fIdx trueConst
      let fDom := (aFieldDecls.getD fIdx aDecl).domain
      let beqGoal := Expr.mkApp (Expr.mkConst (Name.simple (str% "BEq")) #[Level.mkZero]) fDom
      let instExpr ← match ← synthInstance? 8 beqGoal with
        | some ie => pure ie
        | none    => pure (Expr.mkConst (Name.simple (str% "instBEqNat")) #[])
      let fEq := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "BEq") (str% "beq")) #[Level.mkZero]) #[fDom, instExpr, lhsF, rhsF]
      let eqConj' := match eqConj with
        | none      => some fEq
        | some prev => some (Expr.mkAppN (Expr.mkConst (Name.simple (str% "and")) #[]) #[prev, fEq])
      buildBeqFieldConj aFieldFVars bFieldFVars aFieldDecls aDecl trueConst rem (fIdx + 1) eqConj'

  let rec runDerivIds : List Ix.Name → IxElabM Unit
    | [] => pure ()
    | clsId :: restCls => do
      -- 1. `deriving Inhabited`
      if clsId == Name.simple (str% "Inhabited") then
        let st ← get
        if let some ctorName := ival.ctors[0]? then
          if let some (.ctorInfo cval) := st.env.find? ctorName then
            let instDecls := collectParamInstDecls (str% "Inhabited") (str% "dinh") (str% "inst_") paramDecls.toList 0 []
            let allHdrDecls := paramImpDecls ++ instDecls
            let lctxHdr := allHdrDecls.foldl (fun lc d =>
              lc.addDecl { fvarId := d.fvarId, userName := d.binderName, type := d.domain, binderInfo := d.binderInfo }) LocalContext.empty
            let ctorInstTy := paramFVars.foldl (fun cur p =>
              match stripMData cur with
              | .forallE _ _ b _ _ => instantiate1 b p
              | other => other) (substExprLevelParams cval.cnst.levelParams indUnivs cval.cnst.type)
            let defaultVal ← withReader (fun ctx => { ctx with lctx := lctxHdr, scope := decl.scope, univParams := ival.cnst.levelParams.toList }) do
              let curFn ← fillInhFields cval.numFields (Expr.mkAppN (Expr.mkConst ctorName indUnivs) paramFVars) ctorInstTy
              instantiateMVars 32 curFn
            let inhZero := Level.mkZero
            let instRetTy := Expr.mkApp (Expr.mkConst (Name.simple (str% "Inhabited")) #[inhZero]) indApplied
            let instBody := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "Inhabited") (str% "mk")) #[inhZero]) #[indApplied, defaultVal]
            let instFullTy ← ensureNoLevelMVars (str% "type of the derived Inhabited instance") (closeForalls allHdrDecls instRetTy) (some decl.stx)
            let instFullVal ← ensureNoLevelMVars (str% "value of the derived Inhabited instance") (closeLambdas allHdrDecls instBody) (some decl.stx)
            let instName := Name.fromComponents ((Name.components decl.fullName).dropLast ++ [strAppendPure (str% "instInhabited") shortDecl])
            modifyEnv fun env =>
              let env := env.addConst (.defnInfo {
                cnst := { name := instName, levelParams := ival.cnst.levelParams, type := instFullTy }
                value := instFullVal, hints := .abbrev, safety := .safe, all := #[instName]
              })
              env.addInstance { instName := instName, className := Name.simple (str% "Inhabited") }
      -- 2. `deriving BEq` (and `DecidableEq`)
      else if clsId == Name.simple (str% "BEq") || clsId == Name.simple (str% "DecidableEq") then
        let st ← get
        let casesOnName := Name.mkStr decl.fullName (str% "casesOn")
        if let some (.defnInfo casesOnDef) := st.env.find? casesOnName then
          let instDecls := collectParamInstDecls (str% "BEq") (str% "dbeq") (str% "instBEq_") paramDecls.toList 0 []
          let (aFvId, aFvExpr) := mkAuxFVar (str% "dbeq_a") 0
          let (bFvId, bFvExpr) := mkAuxFVar (str% "dbeq_b") 1
          let aDecl : AuxLocalDecl := { fvarId := aFvId, binderName := Name.simple (str% "a"), domain := indApplied }
          let bDecl : AuxLocalDecl := { fvarId := bFvId, binderName := Name.simple (str% "b"), domain := indApplied }
          let allHdrDecls := paramImpDecls ++ instDecls
          let boolConst := Expr.mkConst (Name.simple (str% "Bool")) #[]
          let trueConst := Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "true")) #[]
          let falseConst := Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "false")) #[]
          let casesOnUnivs :=
            if casesOnDef.cnst.levelParams.size == indUnivs.size + 1 then
              #[Level.mkSucc Level.mkZero] ++ indUnivs
            else indUnivs
          let motive := Expr.mkLam (Name.simple (str% "_")) indApplied boolConst .default
          let rec buildInnerMinors (idxA : Nat) (cvalA : Ix.ConstructorVal)
              (aFieldFVars : Array Ix.Expr) (aFieldDecls : Array AuxLocalDecl) :
              List Ix.Name → Nat → List Ix.Expr → IxElabM (Array Ix.Expr)
            | [], _, revAcc => pure (Array.mk revAcc.reverse)
            | ctorB :: restB, idxB, revAcc => do
              match st.env.find? ctorB with
              | some (.ctorInfo cvalB) =>
                let ctorBTy := paramFVars.foldl (fun cur p =>
                  match stripMData cur with
                  | .forallE _ _ b _ _ => instantiate1 b p
                  | other => other) (substExprLevelParams cvalB.cnst.levelParams indUnivs cvalB.cnst.type)
                let (bFieldFVars, bFieldDecls, _) := openForallTelescope cvalB.numFields ctorBTy (str% "dfb") (idxB * 64) #[] #[]
                let innerM ←
                  if idxA != idxB then pure (closeLambdas bFieldDecls falseConst)
                  else if cvalA.numFields == 0 then pure (closeLambdas bFieldDecls trueConst)
                  else
                    let branchDecls := allHdrDecls ++ #[aDecl, bDecl] ++ aFieldDecls ++ bFieldDecls
                    let lctxBranch := branchDecls.foldl (fun lc d =>
                      lc.addDecl { fvarId := d.fvarId, userName := d.binderName, type := d.domain, binderInfo := d.binderInfo }) LocalContext.empty
                    let cmpExpr ← withReader (fun ctx => { ctx with lctx := lctxBranch, scope := decl.scope, univParams := ival.cnst.levelParams.toList })
                      (buildBeqFieldConj aFieldFVars bFieldFVars aFieldDecls aDecl trueConst cvalA.numFields 0 none)
                    pure (closeLambdas bFieldDecls cmpExpr)
                buildInnerMinors idxA cvalA aFieldFVars aFieldDecls restB (idxB + 1) (innerM :: revAcc)
              | _ => buildInnerMinors idxA cvalA aFieldFVars aFieldDecls restB (idxB + 1) revAcc
          let rec buildOuterMinors : List Ix.Name → Nat → List Ix.Expr → IxElabM (Array Ix.Expr)
            | [], _, revAcc => pure (Array.mk revAcc.reverse)
            | ctorA :: restA, idxA, revAcc => do
              match st.env.find? ctorA with
              | some (.ctorInfo cvalA) =>
                let ctorATy := paramFVars.foldl (fun cur p =>
                  match stripMData cur with
                  | .forallE _ _ b _ _ => instantiate1 b p
                  | other => other) (substExprLevelParams cvalA.cnst.levelParams indUnivs cvalA.cnst.type)
                let (aFieldFVars, aFieldDecls, _) := openForallTelescope cvalA.numFields ctorATy (str% "dfa") (idxA * 64) #[] #[]
                let innerMinors ← buildInnerMinors idxA cvalA aFieldFVars aFieldDecls ival.ctors.toList 0 []
                let innerCases := Expr.mkAppN (Expr.mkConst casesOnName casesOnUnivs)
                  (paramFVars ++ #[motive, bFvExpr] ++ innerMinors)
                buildOuterMinors restA (idxA + 1) (closeLambdas aFieldDecls innerCases :: revAcc)
              | _ => buildOuterMinors restA (idxA + 1) revAcc
          let outerMinors ← buildOuterMinors ival.ctors.toList 0 []
          let outerCases := Expr.mkAppN (Expr.mkConst casesOnName casesOnUnivs)
            (paramFVars ++ #[motive, aFvExpr] ++ outerMinors)
          let beqLam := closeLambdas #[aDecl, bDecl] outerCases
          let beqZero := Level.mkZero
          let instRetTy := Expr.mkApp (Expr.mkConst (Name.simple (str% "BEq")) #[beqZero]) indApplied
          let instBody := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "BEq") (str% "mk")) #[beqZero]) #[indApplied, beqLam]
          let instFullTy ← ensureNoLevelMVars (str% "type of the derived BEq instance") (closeForalls allHdrDecls instRetTy) (some decl.stx)
          let instFullVal ← ensureNoLevelMVars (str% "value of the derived BEq instance") (closeLambdas allHdrDecls instBody) (some decl.stx)
          let instName := Name.fromComponents ((Name.components decl.fullName).dropLast ++ [strAppendPure (str% "instBEq") shortDecl])
          modifyEnv fun env =>
            let env := env.addConst (.defnInfo {
              cnst := { name := instName, levelParams := ival.cnst.levelParams, type := instFullTy }
              value := instFullVal, hints := .abbrev, safety := .safe, all := #[instName]
            })
            env.addInstance { instName := instName, className := Name.simple (str% "BEq") }
      runDerivIds restCls

  runDerivIds derivIds

/-- Elaborate an inductive/structure/class SCC, canonicalize its block & constructor order,
    and generate surgery-free recursors and auxiliary definitions. -/
def elabInductiveSCCWith (elabTermFn : Nat → Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (decls : Array ModuleDecl) (fuel : Nat := 128) : IxElabM Unit := do
  -- Step 1: Elaborate headers and pre-register temporary `InductiveVal`s in `st.env`
  let allNames := decls.map (·.fullName)
  let rec elabHeadersLoop : List ModuleDecl →
      List (ModuleDecl × Nat × Nat × Array Ix.Name × Ix.Expr) →
      IxElabM (Array (ModuleDecl × Nat × Nat × Array Ix.Name × Ix.Expr))
    | [], revH => pure (Array.mk revH.reverse)
    | decl :: rest, revH => do
      let (isUnsafe, isPartial) := extractSafetyModifiers (Syntax.getArg decl.stx 0)
      if isPartial then
        throwElabError (str% "inductive/structure/class declaration cannot be 'partial'") (some decl.stx)
      let (nParams, nIndices, lvlParams, indType) ← elabInductiveHeaderWith elabTermFn decl fuel
      if hasExprMVar indType then
        throwElabError (str% "unsolved metavariables in inductive header type") (some decl.stx)
      let stHdr ← get
      if exprViolatesSafety stHdr.env isUnsafe false indType then
        throwElabError (str% "safe inductive cannot reference unsafe or partial declaration") (some decl.stx)
      let tempIndVal : Ix.InductiveVal := {
        cnst := { name := decl.fullName, levelParams := lvlParams, type := indType }
        numParams := nParams, numIndices := nIndices, all := allNames
        ctors := Array.mk decl.ctorNames, numNested := 0
        isRec := false, isUnsafe := isUnsafe, isReflexive := false
      }
      modifyEnv (·.addConst (.inductInfo tempIndVal))
      elabHeadersLoop rest ((decl, nParams, nIndices, lvlParams, indType) :: revH)
  let headers ← elabHeadersLoop decls.toList []

  -- Step 2: Elaborate constructors / structure fields for each inductive in the SCC
  let indNameSet : NameSet := allNames.foldl (fun s n => s.insert n) NameSet.empty
  let rec elabCtorsList (decl : ModuleDecl) (lvlParams : Array Ix.Name) (indType : Ix.Expr)
      (paramGroups : List ParsedBinderGroup) :
      List Stx → Nat → List Ix.ConstructorVal → IxElabM (Array Ix.ConstructorVal)
    | [], _, revCs => pure (Array.mk revCs.reverse)
    | ctorStx :: rest, cidx, revCs => do
      let (cval, bcs, retC) ← elabOneConstructorWith elabTermFn decl lvlParams indType paramGroups ctorStx cidx fuel
      modifyEnv (·.addContracts cval.cnst.name bcs retC)
      elabCtorsList decl lvlParams indType paramGroups rest (cidx + 1) (cval :: revCs)

  let rec elabBodiesLoop :
      List (ModuleDecl × Nat × Nat × Array Ix.Name × Ix.Expr) →
      List (Ix.InductiveVal × Array Ix.ConstructorVal) →
      List (Ix.InductiveVal × Ix.ConstructorVal × StructInfo × Array Ix.DefinitionVal) →
      IxElabM (Array (Ix.InductiveVal × Array Ix.ConstructorVal) ×
               Array (Ix.InductiveVal × Ix.ConstructorVal × StructInfo × Array Ix.DefinitionVal))
    | [], revRaw, revStructs => pure (Array.mk revRaw.reverse, Array.mk revStructs.reverse)
    | (decl, nParams, nIndices, lvlParams, indType) :: rest, revRaw, revStructs => do
      let cmd := decl.stx
      let k := Syntax.getKind cmd
      let (isUnsafe, _) := extractSafetyModifiers (Syntax.getArg cmd 0)
      let optTypeNode :=
        if k == SyntaxKind.inductiveDecl then Syntax.getArg cmd 6
        else Syntax.getArg cmd 7
      let rawVarGroups := decl.scope.varBinders.toList.map decodeBinderNode
      let rawParamGroups := (Syntax.getArgs (Syntax.getArg cmd 4)).toList.map decodeBinderNode
      let bodyStxs : List Stx :=
        if k == SyntaxKind.inductiveDecl then [optTypeNode, Syntax.getArg cmd 7]
        else [Syntax.getArg cmd 5, optTypeNode, Syntax.getArg cmd 9]
      let varGroups := filterUsedVarGroups rawVarGroups rawParamGroups bodyStxs
      let ctxNow ← read
      let stNow ← get
      let autoGroups := collectAutoImplicitGroups decl.scope ctxNow.modIdx stNow.env varGroups rawParamGroups optTypeNode
      let paramGroups := varGroups ++ autoGroups ++ rawParamGroups
      if k == SyntaxKind.inductiveDecl then
        let ctorsNode := Syntax.getArg cmd 7
        let ctorStxs := Syntax.getArgs ctorsNode
        let ctors ← elabCtorsList decl lvlParams indType paramGroups ctorStxs.toList 0 []
        let isRec := ctors.any fun cv =>
          let (_, fieldDecls, _) := openForallTelescope (cv.numParams + cv.numFields) cv.cnst.type (str% "rc") 0 #[] #[]
          (Stx.arraySlice fieldDecls cv.numParams fieldDecls.size).any fun fd =>
            !(collectRefsInSet indNameSet fd.domain).isEmpty
        let indVal : Ix.InductiveVal := {
          cnst := { name := decl.fullName, levelParams := lvlParams, type := indType }
          numParams := nParams, numIndices := nIndices, all := allNames
          ctors := ctors.map (·.cnst.name), numNested := 0
          isRec := isRec, isUnsafe := isUnsafe, isReflexive := false
        }
        elabBodiesLoop rest ((indVal, ctors) :: revRaw) revStructs
      else
        let fieldsOrCtorsNode := Syntax.getArg cmd 9
        let children := Syntax.getArgs fieldsOrCtorsNode
        let isCtorStyleClass : Bool := match children[0]? with
          | some c0 => Syntax.isOfKind c0 SyntaxKind.ctorDecl
          | none    => false
        if isCtorStyleClass == true then
          let ctors ← elabCtorsList decl lvlParams indType paramGroups children.toList 0 []
          let isRec := ctors.any fun cv =>
            let (_, fieldDecls, _) := openForallTelescope (cv.numParams + cv.numFields) cv.cnst.type (str% "rc") 0 #[] #[]
            (Stx.arraySlice fieldDecls cv.numParams fieldDecls.size).any fun fd =>
              !(collectRefsInSet indNameSet fd.domain).isEmpty
          let indVal : Ix.InductiveVal := {
            cnst := { name := decl.fullName, levelParams := lvlParams, type := indType }
            numParams := nParams, numIndices := nIndices, all := allNames
            ctors := ctors.map (·.cnst.name), numNested := 0
            isRec := isRec, isUnsafe := isUnsafe, isReflexive := false
          }
          if decl.kind == .cls then
            modifyEnv fun env => { env with classSet := env.classSet.insert decl.fullName }
          elabBodiesLoop rest ((indVal, ctors) :: revRaw) revStructs
        else
          let ctorFullName := decl.ctorNames.headD (Name.mkStr decl.fullName (str% "mk"))
          let (cval, sInfo, bcs, toParentDefs) ← elabStructureFieldsWith elabTermFn decl lvlParams indType paramGroups ctorFullName fieldsOrCtorsNode fuel
          modifyEnv fun env =>
            let env := env.addContracts cval.cnst.name bcs .shared
            env.addStructInfo sInfo
          let indVal : Ix.InductiveVal := {
            cnst := { name := decl.fullName, levelParams := cval.cnst.levelParams, type := indType }
            numParams := nParams, numIndices := nIndices, all := allNames
            ctors := #[cval.cnst.name], numNested := 0
            isRec := false, isUnsafe := isUnsafe, isReflexive := false
          }
          elabBodiesLoop rest ((indVal, #[cval]) :: revRaw) ((indVal, cval, sInfo, toParentDefs) :: revStructs)

  let (rawItems, structToGenerate) ← elabBodiesLoop headers.toList [] []

  -- Step 3: Canonicalize block member order & constructor order (breaking α-ties by source order!)
  let stNow ← get
  let canonItems := canonicalizeInductiveBlock stNow.env.importMap rawItems

  -- Step 4: Register canonical `InductiveVal`s, `ConstructorVal`s, and surgery-free `.rec`, `.recOn`, `.casesOn`, `._ctorIdx`
  modifyEnv fun env => registerCanonicalInductiveBlock env canonItems

  -- Step 5: Generate and register structure/class field projection functions and `.to<Parent>` coercions
  let rec registerStructsLoop :
      List (Ix.InductiveVal × Ix.ConstructorVal × StructInfo × Array Ix.DefinitionVal) → IxElabM Unit
    | [] => pure ()
    | (iv, cv, sInfo, toParentDefs) :: rest => do
      let projFieldNames := sInfo.fields.map (·.projFnName)
      let projs := generateStructProjections iv cv projFieldNames sInfo.isClass
      modifyEnv fun env =>
        let env := projs.foldl (fun acc p => acc.addConst (.defnInfo p)) env
        let env := toParentDefs.foldl (fun acc tp => acc.addConst (.defnInfo tp)) env
        if sInfo.isClass then
          (sInfo.parents.zip toParentDefs).foldl (fun acc (pName, tpDef) =>
            if acc.classSet.contains pName then
              acc.addInstance { instName := tpDef.cnst.name, className := pName }
            else acc) env
        else env
      registerStructsLoop rest
  registerStructsLoop structToGenerate.toList

  -- Step 6: Run `deriving` handlers (`Inhabited`, `BEq`, `DecidableEq`) and `@[to_additive]`/`@[to_dual]`
  let rec runDerivingLoop : List (ModuleDecl × Nat × Nat × Array Ix.Name × Ix.Expr) → IxElabM Unit
    | [] => pure ()
    | (decl, _, _, _, _) :: rest => do
      let stAfter ← get
      if let some (.inductInfo ival) := stAfter.env.find? decl.fullName then
        elabDerivingHandlersWith elabTermFn decl ival fuel
      let attrs := extractDeclAttributes (Syntax.getArg decl.stx 0)
      if attrs.contains (Name.simple (str% "to_additive")) then
        modifyEnv fun env => (AttrGen.applyToAdditive env decl.fullName).1
      if attrs.contains (Name.simple (str% "to_dual")) then
        modifyEnv fun env => (AttrGen.applyToDual env decl.fullName).1
      runDerivingLoop rest
  runDerivingLoop headers.toList

def elabInductiveSCC (decls : Array ModuleDecl) (fuel : Nat := 128) : IxElabM Unit :=
  elabInductiveSCCWith elabTerm decls fuel

/-! ## Value Declaration SCC Elaboration (`def`, `abbrev`, `theorem`, `opaque`, `axiom`, `instance`) -/

/-- Pure O(1) check whether a name component starts with `"_inst_"`. -/
def isAnonInstLastName (s : String) : Bool :=
  match Sym.ofString s with
  | .cons 95 (.cons 105 (.cons 110 (.cons 115 (.cons 116 (.cons 95 _))))) => true
  | _ => false

/-- If `decl` is an anonymous `instance` whose auto-generated `_inst_<n>` name already exists
    in `env` (e.g. incremental per-chunk elaboration where `Scope` resets `anonCount := 0`),
    pick the first unused `<ns>._inst_<k>` so consecutive anonymous instances (`Coe`, `Zero`,
    `One`, `Union`, `Inter`, `Lattice`, ...) never overwrite each other! -/
def disambiguateAnonInstDecl (env : IxElabEnv) (decl : ModuleDecl) : ModuleDecl :=
  if decl.kind != .inst then decl
  else
    match decl.fullName with
    | .str parent last _ =>
      if isAnonInstLastName last && env.contains decl.fullName then
        let rec findFresh : Nat → Nat → Ix.Name
          | 0, k => Name.mkStr parent (strAppendPure (str% "_inst_") (Sym.toString (Sym.ofNat k)))
          | fuel + 1, k =>
            let cand := Name.mkStr parent (strAppendPure (str% "_inst_") (Sym.toString (Sym.ofNat k)))
            if env.contains cand then findFresh fuel (k + 1) else cand
        let freshNm := findFresh (env.instances.length + 64) 1
        { decl with fullName := freshNm }
      else decl
    | _ => decl

/-- Elaborate a strongly connected component of value/axiom declarations. -/
def elabValueSCCWith (elabTermFn : Nat → Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (decls : Array ModuleDecl) (isRecursive : Bool := true) (fuel : Nat := 128) : IxElabM Unit := do
  let stInit ← get
  let decls := decls.map (disambiguateAnonInstDecl stInit.env)
  -- Step 1: Elaborate each declaration's signature and pre-register a temporary header
  -- so recursive and mutually recursive references resolve during body elaboration.
  -- (For a single non-recursive non-axiom declaration, skip Step 1 to avoid elaborating the signature twice!)
  let rec elabSigsLoop :
      List ModuleDecl →
      List (ModuleDecl × Array Ix.Name × Ix.Expr × Array Ixon.BinderContract × Ixon.ValueContract) →
      IxElabM (Array (ModuleDecl × Array Ix.Name × Ix.Expr × Array Ixon.BinderContract × Ixon.ValueContract))
    | [], revSigs => pure (Array.mk revSigs.reverse)
    | decl :: rest, revSigs => do
      let cmd := decl.stx
      let vPrefNode := Syntax.getArg cmd 5
      let retContract := (decodeContractPrefix vPrefNode).toValueContract
      let k := Syntax.getKind cmd
      let (isUnsafe, isPartial) := extractSafetyModifiers (Syntax.getArg cmd 0)
      if k == SyntaxKind.theoremDecl && (isUnsafe || isPartial) then
        throwElabError (str% "theorem cannot be 'unsafe' or 'partial'") (some cmd)
      if (k == SyntaxKind.axiomDecl || k == SyntaxKind.opaqueDecl) && isPartial then
        throwElabError (str% "declaration cannot be 'partial'") (some cmd)
      let dottedSelfRec : Bool :=
        if k == SyntaxKind.axiomDecl then false
        else
          let comps := Name.components decl.fullName
          if comps.length >= 2 then
            let shortNm := Name.simple (comps.getLastD (str% ""))
            let bodyNode :=
              if Syntax.getNumArgs cmd >= 9 then Syntax.getArg cmd 8
              else if Syntax.getNumArgs cmd == 8 then Syntax.getArg cmd 7
              else .missing
            (collectStxIdentNames 256 bodyNode NameSet.empty).contains shortNm
          else false
      if !isRecursive && !dottedSelfRec && decls.size == 1 && k != SyntaxKind.axiomDecl then
        let initLvls := Array.mk (decl.univParams ++ decl.scope.levelNames).eraseDups
        elabSigsLoop rest ((decl, initLvls, Expr.mkProp, #[], retContract) :: revSigs)
      else
        modify fun st => match st with | ⟨env, _, nextIdx, _, _⟩ => ⟨env, {}, nextIdx, [], #[]⟩
        let rawVarGroups := decl.scope.varBinders.toList.map decodeBinderNode
        let rawParamGroups := (Syntax.getArgs (Syntax.getArg cmd 4)).toList.map decodeBinderNode
        let optTypeNode := Syntax.getArg cmd 6
        let sigBodyStxs : List Stx :=
          if k == SyntaxKind.axiomDecl then [optTypeNode]
          else if Syntax.getNumArgs cmd >= 9 then [optTypeNode, Syntax.getArg cmd 8]
          else if Syntax.getNumArgs cmd == 8 then [optTypeNode, Syntax.getArg cmd 7]
          else [optTypeNode]
        let varGroups := filterUsedVarGroups rawVarGroups rawParamGroups sigBodyStxs
        let ctx0 ← read
        let st0 ← get
        let optTypeExpanded :=
          if st0.env.macroRules.isEmpty then optTypeNode
          else expandTopMacroPure 8 st0.env.macroRules optTypeNode
        let autoGroups := collectAutoImplicitGroups decl.scope ctx0.modIdx st0.env varGroups rawParamGroups optTypeExpanded
        let paramGroups := varGroups ++ autoGroups ++ rawParamGroups

        let (lvlParams, fullType, bcs) ← withReader (fun ctx => { ctx with
            lctx := LocalContext.empty
            scope := decl.scope
            currDecl? := some decl.fullName
            univParams := decl.univParams }) do
          elabBinderGroups (fun s exp? => elabTermFn fuel s exp?) paramGroups #[] fun paramFVars => do
            let retTy ←
              if Syntax.isNone optTypeNode || Syntax.isMissing optTypeNode then
                let u ← mkFreshLevelMVar
                mkFreshExprMVar (Expr.mkSort u)
              else
                let t ← elabTermFn fuel optTypeNode none
                let _ ← ensureSortIfNotForall 32 t
                let tI ← instantiateMVars 256 t
                if hasExprMVar tI then
                  solveUnassignedClassMVarsInExpr 64 tI
                  instantiateMVars 256 tI
                else pure tI
            let piTy ← mkForallFVars paramFVars retTy retContract
            let piTy ← instantiateMVars 256 piTy
            let piTy ← promoteTypeStarLevelMVars (decl.univParams ++ decl.scope.levelNames) piTy (!decl.scope.levelNames.isEmpty || !decl.scope.varBinders.isEmpty)
            let ctxNow ← read
            let bcs : Array Ixon.BinderContract := Array.mk <| paramFVars.toList.filterMap fun fv =>
              (ctxNow.lctx.findFVar? fv).map (·.contract)
            let stNow ← get
            let usedLvls := collectUsedLevelParamsExpr piTy NameSet.empty
            let usedScopeLvls :=
              if k == SyntaxKind.axiomDecl then filterUsedScopeLevelNames usedLvls decl.scope.levelNames
              else
                let bodyUsed := collectStxListAllowedIdents decl.scope.levelNames sigBodyStxs usedLvls
                filterUsedScopeLevelNames bodyUsed decl.scope.levelNames
            let lvls := Array.mk (decl.univParams ++ usedScopeLvls ++ stNow.autoBoundUnivs).eraseDups
            return (lvls, piTy, bcs)

        -- Pre-register temporary `.axiomInfo` header for recursive calls (or final `.axiomInfo` for `axiom`)
        -- For an `axiom` this header is the finished declaration: a leftover universe level
        -- metavariable is an error. For the other kinds it is temporary (the finished declaration
        -- replaces it and is checked where it is built); a level that the body has yet to fix
        -- stands at 0 in the temporary header only.
        let headerType ←
          if k == SyntaxKind.axiomDecl then
            ensureNoLevelMVars (str% "type of the axiom") fullType (some decl.stx)
          else pure (defaultUnassignedExprLevelMVars fullType)
        let tempAx : Ix.AxiomVal := {
          cnst := { name := decl.fullName, levelParams := lvlParams, type := headerType }
          isUnsafe := isUnsafe
        }
        modifyEnv (·.addConst (.axiomInfo tempAx))
        elabSigsLoop rest ((decl, lvlParams, fullType, bcs, retContract) :: revSigs)

  let sigInfos ← elabSigsLoop decls.toList []

  let sccNames := collectModuleDeclNames decls.toList

  -- Step 2: Elaborate bodies for all non-axiom declarations in the SCC
  let rec elabValueBodiesLoop :
      List (ModuleDecl × Array Ix.Name × Ix.Expr × Array Ixon.BinderContract × Ixon.ValueContract) →
      List Ix.Def → IxElabM (Array Ix.Def)
    | [], revDefs => pure (Array.mk revDefs.reverse)
    | (decl, initLvlParams, sigFullType, _, retContract) :: rest, revDefs => do
      let cmd := decl.stx
      let k := Syntax.getKind cmd
      let attrs := extractDeclAttributes (Syntax.getArg cmd 0)
      if attrs.contains (Name.simple (str% "simp")) then
        modifyEnv (·.addInstance { instName := decl.fullName, className := Name.mkStr2 (str% "_Ix") (str% "simpLemma") })
      if k == SyntaxKind.axiomDecl then
        if hasExprMVar sigFullType then
          throwElabError (str% "unsolved metavariables in axiom type") (some cmd)
        let (isUnsafe, _) := extractSafetyModifiers (Syntax.getArg cmd 0)
        let stAx ← get
        if exprViolatesSafety stAx.env isUnsafe false sigFullType then
          throwElabError (str% "safe axiom cannot reference unsafe or partial declaration") (some cmd)
        elabValueBodiesLoop rest revDefs
      else
        modify fun st => match st with | ⟨env, _, nextIdx, _, _⟩ => ⟨env, {}, nextIdx, [], #[]⟩
        -- Prevent a non-recursive `instance` from accidentally synthesizing a stale pre-existing
        -- imported instance with the exact same `decl.fullName` (e.g. `Complex.instZero` / `instOne`)!
        if k == SyntaxKind.instanceDecl && !isRecursive && decls.size == 1 then
          let stPre ← get
          if stPre.env.instances.any (fun ie => ie.instName == decl.fullName) then
            modifyEnv fun env =>
              { env with
                  instances := env.instances.filter (fun ie => ie.instName != decl.fullName)
                  instancesByClass := env.instancesByClass.toList.foldl (fun acc (cNm, ies) =>
                    acc.insert cNm (ies.filter (fun ie => ie.instName != decl.fullName))) NameMap.empty }
        let rawVarGroups := decl.scope.varBinders.toList.map decodeBinderNode
        let rawParamBinders := (Syntax.getArgs (Syntax.getArg cmd 4)).toList.map decodeBinderNode
        let optTypeNode := Syntax.getArg cmd 6
        let bodyStxs : List Stx :=
          if Syntax.getNumArgs cmd >= 9 then [optTypeNode, Syntax.getArg cmd 8]
          else if Syntax.getNumArgs cmd == 8 then [optTypeNode, Syntax.getArg cmd 7]
          else [optTypeNode]
        let varGroups := filterUsedVarGroups rawVarGroups rawParamBinders bodyStxs
        let ctx0 ← read
        let st0 ← get
        let optTypeExpanded :=
          if st0.env.macroRules.isEmpty then optTypeNode
          else expandTopMacroPure 8 st0.env.macroRules optTypeNode
        let autoGroups := collectAutoImplicitGroups decl.scope ctx0.modIdx st0.env varGroups rawParamBinders optTypeExpanded
        let paramGroups := varGroups ++ autoGroups ++ rawParamBinders

        let _ := initLvlParams
        let (finalLvls, finalType, finalVal, finalBcs, finalLcs) ← withReader (fun ctx => { ctx with
            lctx := LocalContext.empty
            scope := decl.scope
            currDecl? := some decl.fullName
            univParams := decl.univParams }) do
          elabBinderGroups (fun s exp? => elabTermFn fuel s exp?) paramGroups #[] fun paramFVars => do
            let expRetTy? ←
              if Syntax.isNone optTypeNode || Syntax.isMissing optTypeNode then
                pure none
              else
                let t ← elabTermFn fuel optTypeNode none
                let _ ← ensureSortIfNotForall 32 t
                let tInst ← instantiateMVars 32 t
                pure (some tInst)

            let (bodyExpr, bodyRetTy, extraFVars) ←
              if (k == SyntaxKind.instanceDecl || k == SyntaxKind.defDecl || k == SyntaxKind.abbrevDecl) &&
                 Syntax.getAtomVal (Syntax.getArg cmd 7) == (str% "where") then
                let fieldAssigns := Syntax.getArgs (Syntax.getArg cmd 8)
                let normAssigns := fieldAssigns.map fun fa =>
                  let fId := Syntax.getArg fa 0
                  let fBinders := Syntax.getArg fa 1
                  let fRhs := Syntax.getArg fa 3
                  let rhsTerm :=
                    if (Syntax.getArgs fBinders).isEmpty then fRhs
                    else Syntax.mkNode SyntaxKind.funTerm #[Syntax.mkSimpleAtom (str% "fun"), fBinders, Syntax.mkSimpleAtom (str% "=>"), fRhs]
                  Syntax.mkNode SyntaxKind.structFieldAssign #[fId, Syntax.mkSimpleAtom (str% ":="), rhsTerm]
                let structLit := Syntax.mkNode SyntaxKind.structInst
                  #[Syntax.mkSimpleAtom (str% "{"), Syntax.mkNullNode #[], Syntax.mkNullNode normAssigns, Syntax.mkSimpleAtom (str% "}")]
                let val ← elabTermFn fuel structLit expRetTy?
                let rTy ← match expRetTy? with | some t => pure t | none => inferType fuel val
                pure (val, rTy, #[])
              else if Syntax.getNumArgs cmd == 8 && k != SyntaxKind.axiomDecl then
                let altsNode := Syntax.getArg cmd 7
                let altArr := Syntax.getArgs altsNode
                let numPats : Nat := match altArr[0]? with
                  | some a0 => (Syntax.getArgs (Syntax.getArg a0 1)).size
                  | none => 1
                -- Helper: when `expRetTy?` is a `.forallE`, peel `rem` leading arguments for
                -- Lean 4 equation-compiler `| p₁, p₂ => rhs` definitions (e.g. `List.headI`, `Nat.iterate`)!
                let tryPeelRetForalls? : Option (IxElabM (Ix.Expr × Ix.Expr × Array Ix.Name)) :=
                  match expRetTy? with
                  | some rTy =>
                    let isRetForall : Bool := match stripMData rTy with | .forallE .. => true | _ => false
                    if !isRetForall then none
                    else some do
                      let rec peelPats : Nat → Nat → Ix.Expr → List (Ix.Name × Ix.Name) →
                          IxElabM (Ix.Expr × Ix.Expr × Array Ix.Name)
                        | 0, _, curCod, revDiscrs => do
                          let discrs := revDiscrs.reverse
                          match discrs with
                          | [] => throwElabError "pattern-matching definition requires a discriminant" (some cmd)
                          | (_, d0Name) :: extraDiscrs =>
                            -- Rewrite multi-pattern alts `| p0, p1, ... => rhs` into single-pattern
                            -- `| p0 => let p1 := d1; ...; rhs` (supporting constructor on p0 + var/hole on p1..)!
                            let normAlts := altArr.map fun altStx =>
                              let pats := Syntax.getArgs (Syntax.getArg altStx 1)
                              let p0 := pats.getD 0 .missing
                              let rhs0 := Syntax.getArg altStx 3
                              let wrappedRhs := (extraDiscrs.zip (pats.toList.drop 1)).foldr (fun ((_, dNm), pStx) accRhs =>
                                let pId := Syntax.getId pStx
                                if Name.isAnonymous pId || Syntax.isOfKind pStx SyntaxKind.holeTerm || Syntax.getAtomVal pStx == (str% "_") then
                                  accRhs
                                else
                                  Syntax.mkNode SyntaxKind.letTerm
                                    #[Syntax.mkSimpleAtom (str% "let"), Syntax.mkNode SyntaxKind.binderPrefix #[],
                                      Syntax.mkSimpleIdent pId, Syntax.mkNullNode #[], Syntax.mkNullNode #[],
                                      Syntax.mkSimpleAtom (str% ":="), Syntax.mkSimpleIdent dNm,
                                      Syntax.mkSimpleAtom (str% ";"), accRhs]) rhs0
                              Syntax.mkNode SyntaxKind.matchAlt
                                #[Syntax.mkSimpleAtom (str% "|"), Syntax.mkNullNode #[p0],
                                  Syntax.mkSimpleAtom (str% "=>"), wrappedRhs]
                            let matchStx := Syntax.mkNode SyntaxKind.matchTerm
                              #[Syntax.mkSimpleAtom (str% "match"), Syntax.mkNullNode #[Syntax.mkSimpleIdent d0Name],
                                Syntax.mkSimpleAtom (str% "with"), Syntax.mkNullNode normAlts]
                            let val ← elabTermFn fuel matchStx (some curCod)
                            let fvIds := Array.mk (discrs.map (·.1))
                            let lamVal ← mkLambdaFVars fvIds val
                            let piTy ← mkForallFVars fvIds curCod
                            pure (lamVal, piTy, #[])
                        | rem + 1, idx, curTy, revDiscrs => do
                          let curW ← whnf fuel curTy
                          match stripMData curW with
                          | .forallE _ dom cod bi _ =>
                            let dName := Name.mkNat (Name.simple (str% "_pat")) idx
                            withLocalDecl dName dom bi default fun fvId fvExpr =>
                              peelPats rem (idx + 1) (instantiate1 cod fvExpr) ((fvId, dName) :: revDiscrs)
                          | _ => peelPats 0 idx curTy revDiscrs
                      peelPats (max 1 numPats) 0 rTy []
                  | none => none
                match tryPeelRetForalls? with
                | some act => act
                | none =>
                  let ctxNow ← read
                  let rec stxMentions (nm : Ix.Name) (fuelM : Nat) (s : Stx) : Bool :=
                    match fuelM with
                    | 0 => false
                    | f + 1 =>
                      match s with
                      | .ident _ _ idF => FName.toIxName idF == nm
                      | .node _ _ as    => as.any (stxMentions nm f)
                      | _               => false
                  let defaultFVars := paramFVars.filter fun fvId =>
                    match ctxNow.lctx.findFVar? fvId with
                    | some d => d.binderInfo == .default
                    | none => false
                  let targetFvId? :=
                    (defaultFVars.find? fun fvId =>
                      match ctxNow.lctx.findFVar? fvId with
                      | some d => !stxMentions d.userName 64 altsNode
                      | none   => false).orElse (fun _ => defaultFVars.back?)
                  match targetFvId? with
                  | some lastFvId =>
                    let lastName := match ctxNow.lctx.findFVar? lastFvId with
                      | some d => d.userName
                      | none   => Name.simple (str% "x")
                    let discrIdent := Syntax.mkSimpleIdent lastName
                    let matchStx := Syntax.mkNode SyntaxKind.matchTerm
                      #[Syntax.mkSimpleAtom (str% "match"), Syntax.mkNullNode #[discrIdent],
                        Syntax.mkSimpleAtom (str% "with"), altsNode]
                    let val ← elabTermFn fuel matchStx expRetTy?
                    let rTy ← match expRetTy? with | some t => pure t | none => inferType fuel val
                    pure (val, rTy, #[])
                  | none =>
                    throwElabError "pattern-matching definition requires a parameter or function return type" (some cmd)
              else
                let bodyStx := Syntax.getArg cmd 8
                let val ← elabTermFn fuel bodyStx expRetTy?
                let rTy ← match expRetTy? with | some t => pure t | none => inferType fuel val
                pure (val, rTy, #[])

            let allParamFVars := paramFVars ++ extraFVars
            let fullTy0 ← mkForallFVars allParamFVars bodyRetTy retContract
            let fullVal0 ← mkLambdaFVars allParamFVars bodyExpr
            let fullTy1 ← instantiateMVars 256 fullTy0
            let fullVal1 ← instantiateMVars 256 fullVal0
            let (fullTy, fullVal) ←
              if hasExprMVar fullTy1 || hasExprMVar fullVal1 then
                if hasExprMVar fullTy1 then solveUnassignedClassMVarsInExpr 64 bodyRetTy
                if hasExprMVar fullVal1 then solveUnassignedClassMVarsInExpr 64 bodyExpr
                pure (← instantiateMVars 256 fullTy1, ← instantiateMVars 256 fullVal1)
              else pure (fullTy1, fullVal1)
            let promoteSig := !decl.scope.levelNames.isEmpty || !decl.scope.varBinders.isEmpty
            let fullTy ← promoteTypeStarLevelMVars (decl.univParams ++ decl.scope.levelNames) fullTy promoteSig
            let fullVal ← promoteTypeStarLevelMVars (decl.univParams ++ decl.scope.levelNames) fullVal promoteSig
            let fullTy ← ensureNoLevelMVars (str% "type of the declaration") fullTy (some cmd)
            let fullVal ← ensureNoLevelMVars (str% "value of the declaration") fullVal (some cmd)
            if hasExprMVar fullTy || hasExprMVar fullVal then
              throwElabError (str% "unsolved metavariables in declaration") (some cmd)
            let ctxNow ← read
            let bcs : Array Ixon.BinderContract := Array.mk <| allParamFVars.toList.filterMap fun fv =>
              (ctxNow.lctx.findFVar? fv).map (·.contract)
            let stNow ← get
            let usedLvls := collectUsedLevelParamsExpr fullVal (collectUsedLevelParamsExpr fullTy NameSet.empty)
            let usedScopeLvls := filterUsedScopeLevelNames usedLvls decl.scope.levelNames
            let lvls := Array.mk (decl.univParams ++ usedScopeLvls ++ stNow.autoBoundUnivs).eraseDups
            return (lvls, fullTy, fullVal, bcs, stNow.localLetContracts)

        -- If this is a single recursive definition (incl. dotted `def Nat.iterate ... => iterate ...`),
        -- try lowering structural `casesOn` self-recursion to `recOn`
        let stNow ← get
        let (isUnsafe, isPartial) := extractSafetyModifiers (Syntax.getArg cmd 0)
        let isDottedSelfRec : Bool :=
          let comps := Name.components decl.fullName
          comps.length >= 2 && exprMentionsNameInList [decl.fullName] finalVal
        let finalVal :=
          if (isRecursive || isDottedSelfRec) && decls.size == 1 then
            tryLowerStructuralRecToRecOn stNow.env decl.fullName finalVal
          else finalVal
        if !isUnsafe && !isPartial && exprMentionsNameInList sccNames finalVal then
          throwElabError (str% "unresolved recursion in non-partial/non-unsafe declaration") (some cmd)
        if exprViolatesSafety stNow.env isUnsafe isPartial finalType ||
           exprViolatesSafety stNow.env isUnsafe isPartial finalVal then
          throwElabError (str% "declaration references unsafe or partial constant") (some cmd)

        modifyEnv (·.addContracts decl.fullName finalBcs retContract finalLcs)

        -- If `decl.kind == .inst` or `@[instance]`, register in `st.env.instances`
        if decl.kind == .inst || attrs.contains (Name.simple (str% "instance")) then
          let (_, _, retBody) := openForallTelescope (countForalls 64 finalType) finalType (str% "inst") 0 #[] #[]
          let (headClass, _) := getAppFnArgs retBody
          if let .const className _ _ := headClass then
            modifyEnv (·.addInstance { instName := decl.fullName, className })

        let defKind : Ix.DefKind :=
          if decl.kind == .thm then .thm
          else if decl.kind == .opaqueDecl then .opaq
          else .defn
        let hints : Lean.ReducibilityHints :=
          if decl.kind == .abbrev || attrs.contains (Name.simple (str% "reducible")) || attrs.contains (Name.simple (str% "inline")) then .abbrev
          else if decl.kind == .thm || decl.kind == .opaqueDecl || attrs.contains (Name.simple (str% "irreducible")) then .opaque
          else .regular 1
        let safety : Ix.DefinitionSafety :=
          if isUnsafe then .unsaf
          else if isPartial then .part
          else .safe
        let dItem : Ix.Def := {
          name        := decl.fullName
          levelParams := finalLvls
          type        := finalType
          kind        := defKind
          value       := finalVal
          hints       := hints
          safety      := safety
          all         := #[decl.fullName]
        }
        elabValueBodiesLoop rest (dItem :: revDefs)

  let elabbedDefs ← elabValueBodiesLoop sigInfos.toList []

  -- Step 3: Split into minimal post-elaboration SCCs and canonicalize mutual definition blocks!
  if !elabbedDefs.isEmpty then
    let stNow ← get
    let canonSccs := canonicalizeElaboratedDefs stNow.env.importMap elabbedDefs
    let rec addCanonDefs : List Ix.Def → IxElabM Unit
      | [] => pure ()
      | d :: rest => do
        let ci : Ix.ConstantInfo := match d.kind with
          | .thm => .thmInfo {
              cnst := { name := d.name, levelParams := d.levelParams, type := d.type }
              value := d.value
              all := d.all
            }
          | .opaq => .opaqueInfo {
              cnst := { name := d.name, levelParams := d.levelParams, type := d.type }
              value := d.value
              isUnsafe := d.safety == .unsaf
              all := d.all
            }
          | .defn => .defnInfo {
              cnst := { name := d.name, levelParams := d.levelParams, type := d.type }
              value := d.value
              hints := d.hints
              safety := match d.safety with | .unsaf => .unsafe | .part => .partial | .safe => .safe
              all := d.all
            }
        modifyEnv (·.addConst ci)
        addCanonDefs rest
    let rec addCanonSccs : List (Array Ix.Def) → IxElabM Unit
      | [] => pure ()
      | sccDefs :: rest => do
        addCanonDefs sccDefs.toList
        addCanonSccs rest
    addCanonSccs canonSccs.toList

  -- Step 4: Run pure deterministic `AttrGen` handlers (`@[to_additive]`, `@[to_dual]`, `@[simps]`)!
  let rec runAttrGenLoop : List ModuleDecl → IxElabM Unit
    | [] => pure ()
    | decl :: rest => do
      let attrs := extractDeclAttributes (Syntax.getArg decl.stx 0)
      let hasSimp := attrs.contains (Name.simple (str% "simp"))
      if attrs.contains (Name.simple (str% "to_additive")) then
        modifyEnv fun env => (AttrGen.applyToAdditive env decl.fullName none NameMap.empty hasSimp).1
      if attrs.contains (Name.simple (str% "to_dual")) then
        modifyEnv fun env => (AttrGen.applyToDual env decl.fullName none NameMap.empty hasSimp).1
      if attrs.contains (Name.simple (str% "simps")) then
        modifyEnv fun env => (AttrGen.applySimpsAttr env decl.fullName).1
      runAttrGenLoop rest
  runAttrGenLoop decls.toList

def elabValueSCC (decls : Array ModuleDecl) (isRecursive : Bool := true) (fuel : Nat := 128) : IxElabM Unit :=
  elabValueSCCWith elabTerm decls isRecursive fuel

/-! ## Whole-Module Elaboration Entry Points -/

/-- Elaborate a `ModuleSchedule` (produced by Pass 1 + Pass 2 + Pass 3) into an `IxElabEnv`. -/
def elabModuleScheduleWith (elabTermFn : Nat → Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (sched : ModuleSchedule)
    (initEnv : IxElabEnv := IxElabEnv.empty)
    (seedPrelude : Bool := true) : Except ElabError IxElabEnv := do
  let baseEnv := initEnv.withImportMap (initEnv.importMap.merge sched.modIdx.importMap)
  let baseEnv := baseEnv.addMacroRules sched.modIdx.macroRules.toList
  let baseEnv := if seedPrelude then seedCorePreludeIfMissing baseEnv sched.modIdx else baseEnv
  baseEnv.bindEnv fun baseEnv' => do
    let initState : ElabState := { env := baseEnv' }
    let initCtx : ElabContext := { modIdx := sched.modIdx }
    let declList := sched.modIdx.decls.toList
    let rec runSccs : List ScheduledSCC → IxElabM Unit
      | [] => pure ()
      | scc :: rest => do
        let sccDecls := Array.mk (scc.declIdxs.toList.filterMap fun idx => Syntax.listGet? declList idx)
        if !sccDecls.isEmpty then
          let allInd := sccDecls.toList.all fun d => d.kind == .ind || d.kind == .struct || d.kind == .cls
          if allInd then
            elabInductiveSCCWith elabTermFn sccDecls 128
          else
            elabValueSCCWith elabTermFn sccDecls (scc.kind != .singleNonRec) 128
        runSccs rest
    let (_, finalState) ← IxElabM.run (runSccs sched.sccs.toList) initCtx initState
    return finalState.env

def elabModuleSchedule (sched : ModuleSchedule)
    (initEnv : IxElabEnv := IxElabEnv.empty)
    (seedPrelude : Bool := true) : Except ElabError IxElabEnv :=
  elabModuleScheduleWith elabTerm sched initEnv seedPrelude

/-- Elaborate a parsed `Stx` module AST (`SyntaxKind.moduleKind`) into an `IxElabEnv`. -/
def elabModuleSyntaxWith (elabTermFn : Nat → Stx → Option Ix.Expr → IxElabM Ix.Expr)
    (moduleStx : Stx)
    (initEnv : IxElabEnv := IxElabEnv.empty)
    (seedPrelude : Bool := true) : Except String IxElabEnv := do
  let modIdx ← buildModuleIndex moduleStx
  let baseEnv := if seedPrelude then seedCorePreludeIfMissing initEnv modIdx else initEnv
  baseEnv.bindEnv fun baseEnv' => do
    let sched ← scheduleModuleDecls modIdx
      (fun n => baseEnv'.contains n)
      (fun n => baseEnv'.isCtor n)
    match elabModuleScheduleWith elabTermFn sched baseEnv' false with
    | .ok env  => return AttrGen.processModuleHeaderDirectives moduleStx env
    | .error e => throw e.msg

def elabModuleSyntax (moduleStx : Stx)
    (initEnv : IxElabEnv := IxElabEnv.empty)
    (seedPrelude : Bool := true) : Except String IxElabEnv :=
  elabModuleSyntaxWith elabTerm moduleStx initEnv seedPrelude

/-- Core module elaborator for ZK circuits: elaborates all declarations, structures,
    inductives, recursors, pattern matches, typeclasses, universes, and contracts
    without pulling in the heavy tactic engine (`Elab/Tactic.lean`). -/
def elabModuleSyntaxCore (moduleStx : Stx)
    (initEnv : IxElabEnv := IxElabEnv.empty)
    (seedPrelude : Bool := true) : Except String IxElabEnv :=
  elabModuleSyntaxWith elabTermCore moduleStx initEnv seedPrelude

/-- Parse and elaborate a `.ix` / `.lean` source string into a pure `IxElabEnv` (zero `IO`). -/
def elabSource (input : String) (fileName : String := (str% "<input>"))
    (initEnv : IxElabEnv := IxElabEnv.empty)
    (seedPrelude : Bool := true) : Except String IxElabEnv := do
  let (stx, _) ← parseModuleWithEnv input fileName
  elabModuleSyntax stx initEnv seedPrelude

/-! ## Track 2: Certificate-Guided Elaboration (`ElabHints` / `elabModuleWithHints`) -/

/-- Certificate hint for a single top-level declaration in `elabModuleWithHints`.
    Supplies the candidate elaborated signature and body so the in-circuit elaborator
    can verify structural alignment with the parsed `Stx` AST in `O(|stx|)`
    without metavariable unification (`isDefEq`), `whnf`, or typeclass search (`synthInstance?`). -/
structure DeclHint where
  fullName        : Ix.Name
  levelParams     : Array Ix.Name := #[]
  type            : Ix.Expr
  value?          : Option Ix.Expr := none
  defKind         : Ix.DefKind := .defn
  hints           : Lean.ReducibilityHints := .regular 1
  binderContracts : Array Ixon.BinderContract := #[]
  retContract     : Ixon.ValueContract := {}
  letContracts    : Array Ixon.LetContract := #[]
  isInstance      : Bool := false
  className?      : Option Ix.Name := none
  isSimp          : Bool := false
  deriving Repr, BEq

/-- Collection of declaration hints keyed by full declaration name. -/
structure ElabHints where
  declHints : NameMap DeclHint := NameMap.empty

namespace ElabHints

def empty : ElabHints := {}

@[inline] def bindHints (h : ElabHints) (k : ElabHints → α) : α :=
  match h with
  | ⟨declHints⟩ => declHints.bindMap fun dh' => k ⟨dh'⟩

def insert (h : ElabHints) (d : DeclHint) : ElabHints :=
  match h with
  | ⟨declHints⟩ => (declHints.insert d.fullName d).bindMap fun dh' => ⟨dh'⟩

def find? (h : ElabHints) (nm : Ix.Name) : Option DeclHint :=
  h.declHints.get? nm

end ElabHints

/-- Lookup De Bruijn index of `nm` in `bvars` (`0` = innermost binder). -/
def bvarIndexOf (nm : Ix.Name) : List Ix.Name → Nat → Option Nat
  | [], _ => none
  | b :: bs, idx => if b == nm then some idx else bvarIndexOf nm bs (idx + 1)

/-- Extract the head constant name from a nested `.app` spine without allocating an array. -/
def exprHeadConst? : Ix.Expr → Option Ix.Name
  | .const nm _ _ => some nm
  | .app f _ _    => exprHeadConst? f
  | .mdata _ e _  => exprHeadConst? e
  | _             => none

/-- Peel the outermost two `.app` arguments `(fn, lhs, rhs)` without allocating an array. -/
def peelApp2? : Ix.Expr → Option (Ix.Expr × Ix.Expr × Ix.Expr)
  | .mdata _ e _ => peelApp2? e
  | .app f rhs _ =>
    match stripMData f with
    | .app fn lhs _ => some (fn, lhs, rhs)
    | _             => none
  | _ => none

/-- Check whether `fn` has a valid constant head for binary operator symbol `sym`,
    returning `(matchesHead, swappedArgs)`. -/
def checkBinOpHead (sym : String) (fn : Ix.Expr) : Bool × Bool :=
  match exprHeadConst? fn with
  | none => (false, false)
  | some cName =>
    if sym == (str% "+") then
      (cName == Name.mkStr2 (str% "HAdd") (str% "hAdd") || cName == Name.mkStr2 (str% "Add") (str% "add") || cName == Name.mkStr2 (str% "Nat") (str% "add"), false)
    else if sym == (str% "-") then
      (cName == Name.mkStr2 (str% "HSub") (str% "hSub") || cName == Name.mkStr2 (str% "Sub") (str% "sub") || cName == Name.mkStr2 (str% "Nat") (str% "sub"), false)
    else if sym == (str% "*") then
      (cName == Name.mkStr2 (str% "HMul") (str% "hMul") || cName == Name.mkStr2 (str% "Mul") (str% "mul") || cName == Name.mkStr2 (str% "Nat") (str% "mul"), false)
    else if sym == (str% "/") then
      (cName == Name.mkStr2 (str% "HDiv") (str% "hDiv") || cName == Name.mkStr2 (str% "Div") (str% "div") || cName == Name.mkStr2 (str% "Nat") (str% "div"), false)
    else if sym == (str% "%") then
      (cName == Name.mkStr2 (str% "HMod") (str% "hMod") || cName == Name.mkStr2 (str% "Mod") (str% "mod") || cName == Name.mkStr2 (str% "Nat") (str% "mod"), false)
    else if sym == (str% "^") then
      (cName == Name.mkStr2 (str% "HPow") (str% "hPow") || cName == Name.mkStr2 (str% "Pow") (str% "pow") || cName == Name.mkStr2 (str% "Nat") (str% "pow"), false)
    else if sym == (str% "=") then
      (cName == Name.simple (str% "Eq"), false)
    else if sym == (str% "≠") || sym == (str% "!=") then
      (cName == Name.simple (str% "Ne"), false)
    else if sym == (str% "≤") || sym == (str% "<=") then
      (cName == Name.mkStr2 (str% "LE") (str% "le") || cName == Name.mkStr2 (str% "Nat") (str% "ble"), false)
    else if sym == (str% "<") then
      (cName == Name.mkStr2 (str% "LT") (str% "lt") || cName == Name.mkStr2 (str% "Nat") (str% "blt"), false)
    else if sym == (str% ">") then
      if cName == Name.mkStr2 (str% "GT") (str% "gt") then (true, false)
      else if cName == Name.mkStr2 (str% "LT") (str% "lt") then (true, true)
      else (false, false)
    else if sym == (str% "≥") || sym == (str% ">=") then
      if cName == Name.mkStr2 (str% "GE") (str% "ge") then (true, false)
      else if cName == Name.mkStr2 (str% "LE") (str% "le") then (true, true)
      else (false, false)
    else if sym == (str% "∧") || sym == (str% "/\\") then
      (cName == Name.simple (str% "And"), false)
    else if sym == (str% "∨") || sym == (str% "\\/") then
      (cName == Name.simple (str% "Or"), false)
    else if sym == (str% "↔") || sym == (str% "<->") then
      (cName == Name.simple (str% "Iff"), false)
    else if sym == (str% "==") then
      (cName == Name.mkStr2 (str% "BEq") (str% "beq") || cName == Name.mkStr2 (str% "Nat") (str% "beq"), false)
    else if sym == (str% "&&") then
      (cName == Name.simple (str% "and") || cName == Name.mkStr2 (str% "Bool") (str% "and"), false)
    else if sym == (str% "||") then
      (cName == Name.simple (str% "or") || cName == Name.mkStr2 (str% "Bool") (str% "or"), false)
    else if sym == (str% "++") then
      (cName == Name.mkStr2 (str% "HAppend") (str% "hAppend") || cName == Name.mkStr2 (str% "List") (str% "append") || cName == Name.mkStr2 (str% "String") (str% "append"), false)
    else
      (false, false)

/-- Match an explicit application `fnStx arg_1 ... arg_k` from outermost argument (`arg_k`) inward. -/
def checkAppSpineMatches (checkTerm : List Ix.Name → Stx → Ix.Expr → Bool)
    (bvars : List Ix.Name) (fnStx : Stx) :
    List Stx → Ix.Expr → Bool
  | [], remFn => checkTerm bvars fnStx remFn
  | lastArgStx :: prevArgStxs, e =>
    match stripMData e with
    | .app f a _ =>
      checkTerm bvars lastArgStx a &&
      checkAppSpineMatches checkTerm bvars fnStx prevArgStxs f
    | _ => false

/-- Peel `.forallE` binders for a single `ParsedBinderGroup`'s names `nms : List Ix.Name`. -/
def peelGroupType (checkTerm : List Ix.Name → Stx → Ix.Expr → Bool)
    (bvarsAtGroupStart : List Ix.Name) (biExpected : Lean.BinderInfo) (typeStx? : Option Stx) :
    List Ix.Name → Bool → Option Ix.Expr → List Ix.Name → Ix.Expr → Option (List Ix.Name × Ix.Expr)
  | [], _, _, curBvars, curTy => some (curBvars, curTy)
  | nm :: nms, isFirst, firstDom?, curBvars, curTy =>
    match stripMData curTy with
    | .forallE _ dom cod bi _ =>
      if bi != biExpected then none
      else
        let domOk :=
          if isFirst then
            match typeStx? with
            | some tyStx => checkTerm bvarsAtGroupStart tyStx dom
            | none       => true
          else
            match firstDom? with
            | some d0 => dom == d0
            | none    => true
        if !domOk then none
        else peelGroupType checkTerm bvarsAtGroupStart biExpected typeStx? nms false (some dom) (nm :: curBvars) cod
    | _ => none

/-- Peel `.forallE` binders corresponding to `groups : List ParsedBinderGroup` from `ty`. -/
def checkBindersType (checkTerm : List Ix.Name → Stx → Ix.Expr → Bool)
    (bvars : List Ix.Name) :
    List ParsedBinderGroup → Ix.Expr → Option (List Ix.Name × Ix.Expr)
  | [], ty => some (bvars, ty)
  | bg :: rest, ty =>
    match peelGroupType checkTerm bvars bg.binderInfo bg.typeStx? bg.names.toList true none bvars ty with
    | some (bvars', ty') => checkBindersType checkTerm bvars' rest ty'
    | none               => none

/-- Peel `.lam` binders for a single `ParsedBinderGroup`'s names `nms : List Ix.Name`. -/
def peelGroupLam (checkTerm : List Ix.Name → Stx → Ix.Expr → Bool)
    (bvarsAtGroupStart : List Ix.Name) (biExpected : Lean.BinderInfo) (typeStx? : Option Stx) :
    List Ix.Name → Bool → Option Ix.Expr → List Ix.Name → Ix.Expr → Option (List Ix.Name × Ix.Expr)
  | [], _, _, curBvars, curVal => some (curBvars, curVal)
  | nm :: nms, isFirst, firstDom?, curBvars, curVal =>
    match stripMData curVal with
    | .lam _ dom body bi _ =>
      if bi != biExpected then none
      else
        let domOk :=
          if isFirst then
            match typeStx? with
            | some tyStx => checkTerm bvarsAtGroupStart tyStx dom
            | none       => true
          else
            match firstDom? with
            | some d0 => dom == d0
            | none    => true
        if !domOk then none
        else peelGroupLam checkTerm bvarsAtGroupStart biExpected typeStx? nms false (some dom) (nm :: curBvars) body
    | _ => none

/-- Peel `.lam` binders corresponding to `groups : List ParsedBinderGroup` from `val`. -/
def checkBindersLam (checkTerm : List Ix.Name → Stx → Ix.Expr → Bool)
    (bvars : List Ix.Name) :
    List ParsedBinderGroup → Ix.Expr → Option (List Ix.Name × Ix.Expr)
  | [], val => some (bvars, val)
  | bg :: rest, val =>
    match peelGroupLam checkTerm bvars bg.binderInfo bg.typeStx? bg.names.toList true none bvars val with
    | some (bvars', val') => checkBindersLam checkTerm bvars' rest val'
    | none                => none

/-- Verify in `O(|stx|)` (zero metavariables, zero `whnf`) that a closed De Bruijn expression `e`
    structurally matches surface syntax `stx` under `bvars : List Ix.Name`. -/
def checkTermMatchesSyntax (fuel : Nat) (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (env : IxElabEnv) (bvars : List Ix.Name) (rawStx : Stx) (e : Ix.Expr) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    let stx := if env.macroRules.isEmpty then rawStx else expandTopMacroPure 8 env.macroRules rawStx
    let e := stripMData e
    let checkSub (bv : List Ix.Name) (s : Stx) (ex : Ix.Expr) : Bool :=
      checkTermMatchesSyntax fuel scope modIdx env bv s ex
    match stx with
    | .missing => true
    | .snil | .scons .. => false
    | .atom _ vSym =>
      let v := Sym.toString vSym
      if v == (str% "_") then true
      else if v == (str% "Prop") then
        match e with | .sort (.zero _) _ => true | _ => false
      else false
    | .ident _ _ idF =>
      let id := FName.toIxName idF
      match bvarIndexOf id bvars 0 with
      | some idx =>
        match e with
        | .bvar j _ => idx == j
        | _         => false
      | none =>
        let resolved := resolveIdentInScope scope modIdx (fun n => env.contains n) id
        match exprHeadConst? e with
        | some cName => cName == resolved
        | none       => false
    | .node _ kindF args =>
      let kind := FName.toIxName kindF
      if kind == SyntaxKind.nullKind then
        match args.toList with
        | [single] => checkSub bvars single e
        | _        => false
      else if kind == SyntaxKind.parenTerm then
        checkSub bvars (Syntax.listGetD args.toList 1 .missing) e
      else if kind == SyntaxKind.holeTerm then
        true
      else if kind == SyntaxKind.byTactic || kind == SyntaxKind.calcTerm then
        !hasLooseBVarsAt e bvars.length
      else if kind == SyntaxKind.propTerm then
        match e with
        | .sort (.zero _) _ => true
        | _                 => false
      else if kind == SyntaxKind.typeTerm || kind == SyntaxKind.sortTerm then
        match e with
        | .sort _ _ => true
        | _         => false
      else if kind == SyntaxKind.numLit then
        let numStr := Syntax.getAtomVal (Syntax.listGetD args.toList 0 .missing)
        match parseNatLiteral numStr with
        | none => false
        | some n =>
          match e with
          | .lit (.natVal m) _ => n == m
          | .app (.app (.app (.const cNm _ _) _ _) (.lit (.natVal m) _) _) _ _ =>
            cNm == Name.mkStr2 (str% "OfNat") (str% "ofNat") && n == m
          | _ => false
      else if kind == SyntaxKind.strLit then
        let strVal := Syntax.getAtomVal (Syntax.listGetD args.toList 0 .missing)
        match e with
        | .lit (.strVal s) _ => s == strVal
        | _                  => false
      else if kind == SyntaxKind.hashRef then
        let hexStr := Syntax.getAtomVal (Syntax.listGetD args.toList 0 .missing)
        match parseHexAddress hexStr, exprHeadConst? e with
        | some addr, some cName =>
          Name.computeHash cName == addr || env.importMap.lookupName? cName == some addr
        | _, _ => false
      else if kind == SyntaxKind.arrowTerm then
        let domStx := Syntax.listGetD args.toList 0 .missing
        let codStx := Syntax.listGetD args.toList 3 .missing
        match e with
        | .forallE _ dom cod _ _ =>
          checkSub bvars domStx dom &&
          checkSub (Name.mkAnon :: bvars) codStx cod
        | _ => false
      else if kind == SyntaxKind.forallTerm then
        let isKw := match Syntax.listGetD args.toList 0 .missing with
          | .atom _ kw => Sym.beq kw (s% "forall") || Sym.beq kw (s% "∀")
          | _          => false
        let bindersNode := Syntax.listGetD args.toList (if isKw then 1 else 0) .missing
        let bodyStx     := Syntax.listGetD args.toList (if isKw then 4 else 3) .missing
        let groups := (Syntax.getArgs bindersNode).toList.map decodeBinderNode
        match checkBindersType checkSub bvars groups e with
        | some (bvars', remBody) =>
          checkSub bvars' bodyStx remBody
        | none => false
      else if kind == SyntaxKind.funTerm then
        let bindersNode := Syntax.listGetD args.toList 1 .missing
        let bodyStx     := Syntax.listGetD args.toList 3 .missing
        let groups := (Syntax.getArgs bindersNode).toList.map decodeBinderNode
        match checkBindersLam checkSub bvars groups e with
        | some (bvars', remBody) =>
          checkSub bvars' bodyStx remBody
        | none => false
      else if kind == SyntaxKind.letTerm || kind == SyntaxKind.haveTerm then
        let idStx   := Syntax.listGetD args.toList 1 .missing
        let optTy   := Syntax.listGetD args.toList 3 .missing
        let valStx  := Syntax.listGetD args.toList 5 .missing
        let bodyStx := Syntax.listGetD args.toList 7 .missing
        let nm := match idStx with | .ident _ _ iF => FName.toIxName iF | _ => Name.mkAnon
        match e with
        | .letE _ ty val body _ _ =>
          let tyOk := if Syntax.isNone optTy || Syntax.isMissing optTy then true
                      else checkSub bvars optTy ty
          tyOk &&
          checkSub bvars valStx val &&
          checkSub (nm :: bvars) bodyStx body
        | _ => false
      else if kind == SyntaxKind.ifTerm then
        match exprHeadConst? e with
        | some cNm =>
          (cNm == Name.simple (str% "ite") || cNm == Name.simple (str% "dite")) && !hasLooseBVarsAt e bvars.length
        | none => false
      else if kind == SyntaxKind.anonCtor || kind == SyntaxKind.structInst || kind == SyntaxKind.matchTerm then
        !hasLooseBVarsAt e bvars.length
      else if kind == SyntaxKind.projTerm then
        match e with
        | .proj _ _ s _ => checkSub bvars (Syntax.listGetD args.toList 0 .missing) s
        | .app _ _ _    => !hasLooseBVarsAt e bvars.length
        | _             => false
      else if kind == SyntaxKind.explicitTerm then
        let innerIdx :=
          if args.size >= 2 && Syntax.getAtomVal (Syntax.listGetD args.toList 0 .missing) == (str% "@") then 1 else 0
        checkSub bvars (Syntax.listGetD args.toList innerIdx .missing) e
      else if kind == SyntaxKind.typeAscription then
        let termStx := Syntax.listGetD args.toList 1 .missing
        checkSub bvars termStx e
      else if kind == SyntaxKind.binOpTerm then
        let lhsStx := Syntax.listGetD args.toList 0 .missing
        let opAtom := Syntax.listGetD args.toList 1 .missing
        let rhsStx := Syntax.listGetD args.toList 2 .missing
        let sym := Syntax.getAtomVal opAtom
        if (sym == (str% "≠") || sym == (str% "!=")) then
          match peelApp2? e with
          | some (fn, lhs, rhs) =>
            let (okHead, _) := checkBinOpHead sym fn
            okHead &&
            checkSub bvars lhsStx lhs &&
            checkSub bvars rhsStx rhs
          | none =>
            match e with
            | .app (.const notNm _ _) innerEq _ =>
              if notNm != Name.simple (str% "Not") then false
              else match peelApp2? innerEq with
                | some (fn, lhs, rhs) =>
                  exprHeadConst? fn == some (Name.simple (str% "Eq")) &&
                  checkSub bvars lhsStx lhs &&
                  checkSub bvars rhsStx rhs
                | none => false
            | _ => false
        else
          match peelApp2? e with
          | some (fn, a1, a2) =>
            let (okHead, swapped) := checkBinOpHead sym fn
            if !okHead then false
            else if swapped then
              checkSub bvars lhsStx a2 &&
              checkSub bvars rhsStx a1
            else
              checkSub bvars lhsStx a1 &&
              checkSub bvars rhsStx a2
          | none => false
      else if kind == SyntaxKind.unaryOpTerm then
        let opAtom := Syntax.listGetD args.toList 0 .missing
        let argStx := Syntax.listGetD args.toList 1 .missing
        let sym := Syntax.getAtomVal opAtom
        match e with
        | .app fn arg _ =>
          let okHead := match exprHeadConst? fn with
            | some cNm =>
              (sym == (str% "¬") && cNm == Name.simple (str% "Not")) ||
              (sym == (str% "!") && (cNm == Name.simple (str% "not") || cNm == Name.mkStr2 (str% "Bool") (str% "not")))
            | none => false
          okHead && checkSub bvars argStx arg
        | _ => false
      else if kind == SyntaxKind.appTerm then
        let fnStx   := Syntax.listGetD args.toList 0 .missing
        let argStxs := (Syntax.getArgs (Syntax.listGetD args.toList 1 .missing)).toList
        checkAppSpineMatches checkSub bvars fnStx argStxs.reverse e
      else
        false

/-- Peel `.forallE` from `ty` and `.lam` from `val` for a single `ParsedBinderGroup`. -/
def peelGroupTypeAndVal (fuel : Nat) (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (env : IxElabEnv) (bvarsAtGroupStart : List Ix.Name) (biExpected : Lean.BinderInfo)
    (typeStx? : Option Stx) :
    List Ix.Name → Bool → Option Ix.Expr → List Ix.Name → Ix.Expr → Ix.Expr → Option (List Ix.Name × Ix.Expr × Ix.Expr)
  | [], _, _, curBvars, curTy, curVal => some (curBvars, curTy, curVal)
  | nm :: nms, isFirst, firstDom?, curBvars, curTy, curVal =>
    match stripMData curTy, stripMData curVal with
    | .forallE _ domT codT biT _, .lam _ domV bodyV biV _ =>
      if biT != biExpected || biV != biExpected || domT != domV then none
      else
        let domOk :=
          if isFirst then
            match typeStx? with
            | some tyStx => checkTermMatchesSyntax fuel scope modIdx env bvarsAtGroupStart tyStx domT
            | none       => true
          else
            match firstDom? with
            | some d0 => domT == d0
            | none    => true
        if !domOk then none
        else peelGroupTypeAndVal fuel scope modIdx env bvarsAtGroupStart biExpected typeStx? nms false (some domT) (nm :: curBvars) codT bodyV
    | _, _ => none

/-- Peel `.forallE` from `ty` and `.lam` from `val` simultaneously for top-level declaration parameters. -/
def checkBindersTypeAndVal (fuel : Nat) (scope : ScopeSnapshot) (modIdx : ModuleIndex)
    (env : IxElabEnv) (bvars : List Ix.Name) :
    List ParsedBinderGroup → Ix.Expr → Ix.Expr → Option (List Ix.Name × Ix.Expr × Ix.Expr)
  | [], ty, val => some (bvars, ty, val)
  | bg :: rest, ty, val =>
    match peelGroupTypeAndVal fuel scope modIdx env bvars bg.binderInfo bg.typeStx? bg.names.toList true none bvars ty val with
    | some (bvars', ty', val') => checkBindersTypeAndVal fuel scope modIdx env bvars' rest ty' val'
    | none                     => none

/-- Verify in `O(|stx|)` that `hint : DeclHint` matches a single non-recursive `decl : ModuleDecl`. -/
def checkDeclMatchesSyntax (fuel : Nat) (modIdx : ModuleIndex) (env : IxElabEnv)
    (decl : ModuleDecl) (hint : DeclHint) : Bool :=
  if decl.fullName != hint.fullName then false
  else
    let cmd := decl.stx
    let k := Syntax.getKind cmd
    let vPrefNode := Syntax.getArg cmd 5
    let retContract := (decodeContractPrefix vPrefNode).toValueContract
    if retContract != hint.retContract then false
    else
      let rawVarGroups := decl.scope.varBinders.toList.map decodeBinderNode
      let rawParamGroups := (Syntax.getArgs (Syntax.getArg cmd 4)).toList.map decodeBinderNode
      let optTypeNode := Syntax.getArg cmd 6
      let bodyStxs : List Stx :=
        if k == SyntaxKind.axiomDecl then [optTypeNode]
        else if Syntax.getNumArgs cmd >= 9 then [optTypeNode, Syntax.getArg cmd 8]
        else if Syntax.getNumArgs cmd == 8 then [optTypeNode, Syntax.getArg cmd 7]
        else [optTypeNode]
      let varGroups := filterUsedVarGroups rawVarGroups rawParamGroups bodyStxs
      let explicitGroups := varGroups ++ rawParamGroups
      let checkWithGroups (paramGroups : List ParsedBinderGroup) : Bool :=
        if k == SyntaxKind.axiomDecl then
          match hint.value? with
          | some _ => false
          | none =>
            let checkSub (bv : List Ix.Name) (s : Stx) (ex : Ix.Expr) : Bool :=
              checkTermMatchesSyntax fuel decl.scope modIdx env bv s ex
            match checkBindersType checkSub [] paramGroups hint.type with
            | none => false
            | some (bvars, remType) =>
              if Syntax.isNone optTypeNode || Syntax.isMissing optTypeNode then false
              else checkTermMatchesSyntax fuel decl.scope modIdx env bvars optTypeNode remType
        else if Syntax.getNumArgs cmd == 8 || (k == SyntaxKind.instanceDecl && Syntax.getAtomVal (Syntax.getArg cmd 7) == (str% "where")) then
          -- Pattern-matching defs and `instance ... where` desugar syntax; fall back to full elaborator
          false
        else
          match hint.value? with
          | none => false
          | some fullVal =>
            match checkBindersTypeAndVal fuel decl.scope modIdx env [] paramGroups hint.type fullVal with
            | none => false
            | some (bvars, remType, remVal) =>
              let tyOk :=
                if Syntax.isNone optTypeNode || Syntax.isMissing optTypeNode then true
                else checkTermMatchesSyntax fuel decl.scope modIdx env bvars optTypeNode remType
              let bodyStx := Syntax.getArg cmd 8
              tyOk && checkTermMatchesSyntax fuel decl.scope modIdx env bvars bodyStx remVal
      if checkWithGroups explicitGroups then
        true
      else
        let autoGroups := collectAutoImplicitGroups decl.scope modIdx env varGroups rawParamGroups optTypeNode
        if autoGroups.isEmpty then false
        else checkWithGroups (varGroups ++ autoGroups ++ rawParamGroups)

/-- Check if `e` references a constant `target` within `fuel` steps. -/
def exprRefsConst : Nat → Ix.Name → Ix.Expr → Bool
  | 0, _, _ => false
  | _, target, .const nm _ _ => nm == target
  | fuel + 1, target, .app f a _ => exprRefsConst fuel target f || exprRefsConst fuel target a
  | fuel + 1, target, .lam _ d b _ _ => exprRefsConst fuel target d || exprRefsConst fuel target b
  | fuel + 1, target, .forallE _ d b _ _ => exprRefsConst fuel target d || exprRefsConst fuel target b
  | fuel + 1, target, .letE _ t v b _ _ =>
    exprRefsConst fuel target t || exprRefsConst fuel target v || exprRefsConst fuel target b
  | fuel + 1, target, .proj _ _ s _ => exprRefsConst fuel target s
  | fuel + 1, target, .mdata _ b _ => exprRefsConst fuel target b
  | _, _, _ => false

/-- True when `hint`'s value mentions the decision-oracle axiom `_Ix.decideCert` and `env` does not
    carry it (`decisionOracleEnabled`). Such a hint is refused: the hinted path never adds the
    axiom, exactly as the tactic engine never does (`closeWithDecisionCert`). -/
def hintNeedsDisabledOracle (env : IxElabEnv) (hint : DeclHint) : Bool :=
  match hint.value? with
  | some val => exprRefsConst 1000000 decisionCertName val && !decisionOracleEnabled env
  | none     => false

/-- Apply a verified `DeclHint` directly to `IxElabEnv` without running `elabValueSCC`.
    It adds the hinted constant only. In particular it does not add `_Ix.decideCert`: callers
    refuse a hint that needs it first (`hintNeedsDisabledOracle`). -/
def applyVerifiedDeclHint (env : IxElabEnv) (decl : ModuleDecl) (hint : DeclHint) : IxElabEnv :=
  let cmd := decl.stx
  let k := Syntax.getKind cmd
  let (isUnsafe, isPartial) := extractSafetyModifiers (Syntax.getArg cmd 0)
  let safety : Lean.DefinitionSafety :=
    if isUnsafe then .unsafe
    else if isPartial then .partial
    else .safe
  if k == SyntaxKind.axiomDecl then
    let ax : Ix.AxiomVal := {
      cnst := { name := hint.fullName, levelParams := hint.levelParams, type := hint.type }
      isUnsafe := isUnsafe
    }
    env.addConst (.axiomInfo ax)
  else
    let val := hint.value?.getD (Expr.mkBVar 0)
    let env := env.addContracts hint.fullName hint.binderContracts hint.retContract hint.letContracts
    let env :=
      if hint.isInstance then
        match hint.className? with
        | some clsNm => env.addInstance { instName := hint.fullName, className := clsNm }
        | none       => env
      else env
    let env :=
      if hint.isSimp then
        env.addInstance { instName := hint.fullName, className := Name.mkStr2 (str% "_Ix") (str% "simpLemma") }
      else env
    let ci : Ix.ConstantInfo := match hint.defKind with
      | .thm => .thmInfo {
          cnst  := { name := hint.fullName, levelParams := hint.levelParams, type := hint.type }
          value := val
          all   := #[hint.fullName]
        }
      | .opaq => .opaqueInfo {
          cnst     := { name := hint.fullName, levelParams := hint.levelParams, type := hint.type }
          value    := val
          isUnsafe := isUnsafe
          all      := #[hint.fullName]
        }
      | .defn => .defnInfo {
          cnst   := { name := hint.fullName, levelParams := hint.levelParams, type := hint.type }
          value  := val
          hints  := hint.hints
          safety := safety
          all    := #[hint.fullName]
        }
    env.addConst ci

/-- Elaborate a `ModuleSchedule` using `hints : ElabHints` for `O(|stx|)` certificate verification
    on single non-recursive declarations, falling back to `elabValueSCC` when no hint is provided. -/
def elabModuleScheduleWithHints (sched : ModuleSchedule) (hints : ElabHints)
    (initEnv : IxElabEnv := IxElabEnv.empty)
    (seedPrelude : Bool := true) : Except ElabError IxElabEnv := do
  let baseEnv := initEnv.withImportMap (initEnv.importMap.merge sched.modIdx.importMap)
  let baseEnv := if seedPrelude then seedCorePreludeIfMissing baseEnv sched.modIdx else baseEnv
  let baseEnv :=
    if sched.modIdx.macroRules.isEmpty then baseEnv
    else baseEnv.addMacroRules sched.modIdx.macroRules.toList
  baseEnv.bindEnv fun baseEnv' => do
    let initState : ElabState := { env := baseEnv' }
    let initCtx : ElabContext := { modIdx := sched.modIdx }
    let declList := sched.modIdx.decls.toList
    let act : IxElabM Unit := do
      for scc in sched.sccs.toList do
        let sccDecls := Array.mk (scc.declIdxs.toList.filterMap fun idx => Syntax.listGet? declList idx)
        if !sccDecls.isEmpty then
          let allInd := sccDecls.toList.all fun d => d.kind == .ind || d.kind == .struct || d.kind == .cls
          if allInd then
            elabInductiveSCC sccDecls
          else
            match scc.kind, sccDecls.toList with
            | .singleNonRec, [decl] =>
              match hints.find? decl.fullName with
              | some hint =>
                let stNow ← get
                if hintNeedsDisabledOracle stNow.env hint then
                  throwElabError s!"ElabHint for declaration '{decl.fullName}' uses the decision oracle '_Ix.decideCert', which is off by default (opt in with enableDecisionOracle / 'ix elab --decide-oracle')" (some decl.stx)
                else if checkDeclMatchesSyntax 128 sched.modIdx stNow.env decl hint then
                  modifyEnv (fun env => applyVerifiedDeclHint env decl hint)
                else
                  throwElabError s!"ElabHint verification failed for declaration '{decl.fullName}'" (some decl.stx)
              | none =>
                elabValueSCC sccDecls false
            | _, _ =>
              elabValueSCC sccDecls (scc.kind != .singleNonRec)
    let (_, finalState) ← IxElabM.run act initCtx initState
    return finalState.env

/-- Fast path: when all declarations in `modIdx.decls` are value/axiom declarations
    supplied in `hints : ElabHints`, verify and apply them in source order in `O(|stx|)`
    without running Pass 2 (`extractDeclDeps`) or Pass 3 (`scheduleModuleDecls`).
    Returns `none` if any declaration is an inductive or lacks a hint in `hints`. -/
def tryVerifyDeclsInOrder (modIdx : ModuleIndex) (hints : ElabHints) (env : IxElabEnv) :
    List ModuleDecl → Option (Except String IxElabEnv)
  | [] => some (.ok env)
  | decl :: rest =>
    if decl.kind == .ind || decl.kind == .struct || decl.kind == .cls then
      none
    else
      match hints.find? decl.fullName with
      | none => none
      | some hint =>
        if hintNeedsDisabledOracle env hint then
          some (.error s!"ElabHint for declaration '{decl.fullName}' uses the decision oracle '_Ix.decideCert', which is off by default (opt in with enableDecisionOracle / 'ix elab --decide-oracle')")
        else if checkDeclMatchesSyntax 128 modIdx env decl hint then
          (applyVerifiedDeclHint env decl hint).bindEnv fun env' =>
            tryVerifyDeclsInOrder modIdx hints env' rest
        else
          some (.error s!"ElabHint verification failed for declaration '{decl.fullName}'")

/-- Elaborate a parsed `Stx` module AST with `hints : ElabHints`. -/
def elabModuleWithHints (moduleStx : Stx) (hints : ElabHints)
    (initEnv : IxElabEnv := IxElabEnv.empty)
    (seedPrelude : Bool := true) : Except String IxElabEnv := do
  let modIdx ← buildModuleIndex moduleStx
  let baseEnv := if seedPrelude then seedCorePreludeIfMissing initEnv modIdx else initEnv
  let baseEnv :=
    if modIdx.macroRules.isEmpty then baseEnv
    else baseEnv.addMacroRules modIdx.macroRules.toList
  baseEnv.bindEnv fun baseEnv' =>
  hints.bindHints fun hints' => do
    match tryVerifyDeclsInOrder modIdx hints' baseEnv' modIdx.decls.toList with
    | some res => res
    | none =>
      let sched ← scheduleModuleDecls modIdx
        (fun n => baseEnv'.contains n)
        (fun n => baseEnv'.isCtor n)
      match elabModuleScheduleWithHints sched hints' baseEnv' false with
      | .ok env  => return env
      | .error e => throw (toString e)

/-- Parse and elaborate a `.ix` / `.lean` source string with `hints : ElabHints`. -/
def elabSourceWithHints (input : String) (hints : ElabHints)
    (fileName : String := (str% "<input>"))
    (initEnv : IxElabEnv := IxElabEnv.empty)
    (seedPrelude : Bool := true) : Except String IxElabEnv := do
  let (stx, _) ← parseModuleWithEnv input fileName
  elabModuleWithHints stx hints initEnv seedPrelude

/-- Extract `ElabHints` from an already-elaborated `IxElabEnv` for all declarations in `modIdx`. -/
def extractElabHintsFromEnv (modIdx : ModuleIndex) (env : IxElabEnv) : ElabHints :=
  let simpSet := (env.instancesByClass.get? (Name.mkStr2 (str% "_Ix") (str% "simpLemma"))).getD []
  modIdx.decls.toList.foldl (fun acc decl =>
    let hasSimp := simpSet.any (fun e => e.instName == decl.fullName)
    match env.find? decl.fullName with
    | some (.axiomInfo aval) =>
      acc.insert {
        fullName    := decl.fullName
        levelParams := aval.cnst.levelParams
        type        := aval.cnst.type
        value?      := none
        isSimp      := hasSimp
      }
    | some (.defnInfo dval) =>
      let (bcs, retC) := env.binderContracts.get? decl.fullName |>.getD (#[], {})
      let letCs := env.letContracts.get? decl.fullName |>.getD #[]
      acc.insert {
        fullName        := decl.fullName
        levelParams     := dval.cnst.levelParams
        type            := dval.cnst.type
        value?          := some dval.value
        defKind         := .defn
        hints           := dval.hints
        binderContracts := bcs
        retContract     := retC
        letContracts    := letCs
        isSimp          := hasSimp
      }
    | some (.thmInfo tval) =>
      let (bcs, retC) := env.binderContracts.get? decl.fullName |>.getD (#[], {})
      let letCs := env.letContracts.get? decl.fullName |>.getD #[]
      acc.insert {
        fullName        := decl.fullName
        levelParams     := tval.cnst.levelParams
        type            := tval.cnst.type
        value?          := some tval.value
        defKind         := .thm
        hints           := .opaque
        binderContracts := bcs
        retContract     := retC
        letContracts    := letCs
        isSimp          := hasSimp
      }
    | some (.opaqueInfo oval) =>
      let (bcs, retC) := env.binderContracts.get? decl.fullName |>.getD (#[], {})
      let letCs := env.letContracts.get? decl.fullName |>.getD #[]
      acc.insert {
        fullName        := decl.fullName
        levelParams     := oval.cnst.levelParams
        type            := oval.cnst.type
        value?          := some oval.value
        defKind         := .opaq
        hints           := .opaque
        binderContracts := bcs
        retContract     := retC
        letContracts    := letCs
        isSimp          := hasSimp
      }
    | _ => acc
  ) ElabHints.empty

/-- Out-of-circuit generator that runs full elaboration on `input` and produces `ElabHints`
    for in-circuit `elabModuleWithHints` / `elabSourceWithHints` verification. -/
def generateElabHints (input : String) (fileName : String := (str% "<input>"))
    (initEnv : IxElabEnv := IxElabEnv.empty)
    (seedPrelude : Bool := true) : Except String ElabHints := do
  let (stx, _) ← parseModuleWithEnv input fileName
  let modIdx ← buildModuleIndex stx
  let env ← elabModuleSyntax stx initEnv seedPrelude
  return extractElabHintsFromEnv modIdx env

/-- Scan leading `import <ModName>` declarations at the top of `input` using the pure lexer
    (before full module parsing so imported operators and notations can be merged first). -/
def scanLeadingModuleImportsLoop (ctx : IxParserContext) : Nat → ParserState → List Ix.Name → List Ix.Name
  | 0, _, revAcc => revAcc.reverse
  | fuel + 1, s, revAcc =>
    bindPeek ctx s fun tok? s =>
      match tok? with
      | some (.atom _ (s% "import")) =>
        let s1 := tokenFn ctx s
        bindPeek ctx s1 fun nextTok? s2 =>
          match nextTok? with
          | some (.ident _ _ modNameF) =>
            let modName := FName.toIxName modNameF
            let s3 := tokenFn ctx s2
            bindPeek ctx s3 fun pinTok? s4 =>
              match pinTok? with
              | some (.atom _ (s% "@")) =>
                let s5 := tokenFn ctx (tokenFn ctx s4)
                scanLeadingModuleImportsLoop ctx fuel s5 (modName :: revAcc)
              | _ =>
                scanLeadingModuleImportsLoop ctx fuel s3 (modName :: revAcc)
          | some (.node _ k _) =>
            if k == SyntaxKindF.hashRef then
              scanLeadingModuleImportsLoop ctx fuel (tokenFn ctx s2) revAcc
            else
              revAcc.reverse
          | _ => revAcc.reverse
      | _ => revAcc.reverse

def scanLeadingModuleImports (input : String) : List Ix.Name :=
  let inputCtx := InputContext.mkInputContext input (str% "<import-scan>")
  let ctx : IxParserContext := { inputCtx, env := defaultParserEnv, prec := 0 }
  scanLeadingModuleImportsLoop ctx 64 (ParserState.init inputCtx.bytes) []

/-- Topologically schedule and elaborate a multi-module DAG `modules : List (Ix.Name × String)`,
    threading exported constants, structures, typeclass instances, declarative macros,
    custom operators, and mixfix notations across `import` edges. -/
def elabModuleDAG (modules : List (Ix.Name × String))
    (initElabEnv : IxElabEnv := IxElabEnv.empty)
    (initParserEnv : IxParserEnv := defaultParserEnv)
    (seedPrelude : Bool := true) : Except String (IxElabEnv × IxParserEnv) := do
  if modules.isEmpty then
    return (initElabEnv, initParserEnv)
  let modArr := Array.mk modules
  let idxMap : NameMap Nat := (List.range modArr.size).foldl (fun acc i =>
    let (nm, _) := arrayGetD modArr i (Name.mkAnon, (str% ""))
    acc.insert nm i) NameMap.empty
  let mut adjList : List (Array Nat) := []
  let mut importsByMod : NameMap (List Ix.Name) := NameMap.empty
  for (modName, src) in modules do
    let imps := scanLeadingModuleImports src
    importsByMod := importsByMod.insert modName imps
    let mut row : List Nat := []
    for impName in imps do
      match idxMap.get? impName with
      | some idx =>
        if !row.contains idx then row := row ++ [idx]
      | none =>
        throw s!"unknown imported module '{Name.toStringTotal impName}' in module '{Name.toStringTotal modName}'"
    adjList := adjList ++ [Array.mk row]
  let adj := Array.mk adjList
  let some cond := tarjanCondensation adj
    | throw (str% "module DAG Tarjan condensation fuel exhausted")
  let mut doneMap : NameMap (IxElabEnv × IxParserEnv) := NameMap.empty
  let mut finalElab := initElabEnv
  let mut finalParser := initParserEnv
  for comp in cond.comps.toList do
    if comp.size != 1 then
      let firstIdx := arrayGetD comp 0 0
      let (cycName, _) := arrayGetD modArr firstIdx (Name.mkAnon, (str% ""))
      throw s!"cyclic module import involving '{Name.toStringTotal cycName}'"
    let u := arrayGetD comp 0 0
    let uRow := arrayGetD adj u #[]
    if uRow.toList.contains u then
      let (selfName, _) := arrayGetD modArr u (Name.mkAnon, (str% ""))
      throw s!"module '{Name.toStringTotal selfName}' cannot import itself"
    let (modName, src) := arrayGetD modArr u (Name.mkAnon, (str% ""))
    let imps := importsByMod.get? modName |>.getD []
    let (mergedElab, mergedParser) := imps.foldl (fun (eAcc, pAcc) impNm =>
      match doneMap.get? impNm with
      | some (impE, impP) => (eAcc.merge impE, pAcc.merge impP)
      | none              => (eAcc, pAcc)) (initElabEnv, initParserEnv)
    let (stx, modParserEnv) ← parseModuleWithEnv src (Name.toStringTotal modName) mergedParser
    let modElabEnv ← elabModuleSyntax stx mergedElab seedPrelude
    doneMap := doneMap.insert modName (modElabEnv, modParserEnv)
    finalElab := finalElab.merge modElabEnv
    finalParser := finalParser.merge modParserEnv
  return (finalElab, finalParser)

end Ix.Frontend.Elab

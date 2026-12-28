/-
  Ix.Frontend.Elab.V2.Coe: Full Lean 4.37 Coercion Elaboration Engine.

  Supports the complete Lean 4.37 coercion class hierarchy:
  - `CoeT`, `CoeHTCT`, `CoeHTC`, `CoeTC`, `Coe`, `CoeOut`, `CoeDep`,
    `CoeHead`, `CoeTail`, `CoeFun`, `CoeSort`,
  - `OfNat` and `OfScientific` numeric literal coercions,
  - Multi-step coercion chains (e.g., `Nat → Int → Rat`) dispatched via
    `Ix.Frontend.Elab.Meta.TabledSynth` + `DiscrTree` (with explicit cycle-safe
    `CoeHead → (Coe | CoeOut)* → CoeTail` chain fallback when bridge instances are absent),
  - Expected-type bidirectional propagation with automatic postponement into `PostponeState`
    when source/target types carry unassigned head metavariables,
  - Application-position `CoeFun` insertion (`coerceToFunctionV2`) and type-position
    `CoeSort` insertion (`coerceToSortV2`).

  100% pure, total, deterministic Lean: zero `sorry`, zero `unsafe`, zero `WellFounded.fix`.
-/
module

public import Ix.Frontend.Elab.V2.Postpone

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.Elab.V2

open Ix.Frontend
open Ix.Frontend.Elab
open Ix.Frontend.Elab.Meta

/-! ## Canonical Lean 4.37 Coercion Constant Names -/

def coeName          : Ix.Name := Name.simple (str% "Coe")
def coeFnName        : Ix.Name := Name.mkStr2 (str% "Coe") (str% "coe")
def coeOutName       : Ix.Name := Name.simple (str% "CoeOut")
def coeOutFnName     : Ix.Name := Name.mkStr2 (str% "CoeOut") (str% "coe")
def coeHeadName      : Ix.Name := Name.simple (str% "CoeHead")
def coeHeadFnName    : Ix.Name := Name.mkStr2 (str% "CoeHead") (str% "coe")
def coeTailName      : Ix.Name := Name.simple (str% "CoeTail")
def coeTailFnName    : Ix.Name := Name.mkStr2 (str% "CoeTail") (str% "coe")
def coeTCName        : Ix.Name := Name.simple (str% "CoeTC")
def coeTCFnName      : Ix.Name := Name.mkStr2 (str% "CoeTC") (str% "coe")
def coeHTCName       : Ix.Name := Name.simple (str% "CoeHTC")
def coeHTCFnName     : Ix.Name := Name.mkStr2 (str% "CoeHTC") (str% "coe")
def coeHTCTName      : Ix.Name := Name.simple (str% "CoeHTCT")
def coeHTCTFnName    : Ix.Name := Name.mkStr2 (str% "CoeHTCT") (str% "coe")
def coeDepName       : Ix.Name := Name.simple (str% "CoeDep")
def coeDepFnName     : Ix.Name := Name.mkStr2 (str% "CoeDep") (str% "coe")
def coeTName         : Ix.Name := Name.simple (str% "CoeT")
def coeTFnName       : Ix.Name := Name.mkStr2 (str% "CoeT") (str% "coe")
def coeFunName       : Ix.Name := Name.simple (str% "CoeFun")
def coeFunFnName     : Ix.Name := Name.mkStr2 (str% "CoeFun") (str% "coe")
def coeSortName      : Ix.Name := Name.simple (str% "CoeSort")
def coeSortFnName    : Ix.Name := Name.mkStr2 (str% "CoeSort") (str% "coe")
def ofNatName        : Ix.Name := Name.simple (str% "OfNat")
def ofNatFnName      : Ix.Name := Name.mkStr2 (str% "OfNat") (str% "ofNat")
def ofSciName        : Ix.Name := Name.simple (str% "OfScientific")
def ofSciFnName      : Ix.Name := Name.mkStr2 (str% "OfScientific") (str% "ofScientific")

/-! ## Seeding Full Lean 4.37 Coercion Hierarchy into an `IxElabEnv` -/

/-- Register a 2-parameter coercion class `Cls (α : Sort u) (β : Sort v)` (optionally marking
    `β` with `outParam`) plus its projection `Cls.coe : {α} → {β} → [Cls α β] → α → β`. -/
def seedBinaryCoeClass (env : IxElabEnv) (clsNm fnNm : Ix.Name) (outParamSecond : Bool := false) :
    IxElabEnv :=
  let uN := Name.simple (str% "u")
  let vN := Name.simple (str% "v")
  let uL := Level.mkParam uN
  let vL := Level.mkParam vN
  let sortU := Expr.mkSort uL
  let sortV := Expr.mkSort vL
  let sortMax := Expr.mkSort (Level.mkMax (Level.mkSucc Level.mkZero) (Level.mkMax uL vL))
  let βDom :=
    if outParamSecond then
      Expr.mkApp (Expr.mkConst (Name.simple (str% "outParam")) #[]) sortV
    else sortV
  let env1 :=
    if env.contains clsNm then env
    else
      let clsTy := Expr.mkForallE (Name.simple (str% "α")) sortU
        (Expr.mkForallE (Name.simple (str% "β")) βDom sortMax .default) .default
      env.addConst (.axiomInfo { cnst := { name := clsNm, levelParams := #[uN, vN], type := clsTy }, isUnsafe := false })
  let env2 := { env1 with classSet := env1.classSet.insert clsNm }
  if env2.contains fnNm then env2
  else
    let clsApp := Expr.mkAppN (Expr.mkConst clsNm #[uL, vL]) #[Expr.mkBVar 1, Expr.mkBVar 0]
    let fnTy :=
      Expr.mkForallE (Name.simple (str% "α")) sortU
        (Expr.mkForallE (Name.simple (str% "β")) sortV
          (Expr.mkForallE (Name.simple (str% "self")) clsApp
            (Expr.mkArrow (Expr.mkBVar 2) (Expr.mkBVar 2)) .instImplicit) .implicit) .implicit
    env2.addConst (.axiomInfo { cnst := { name := fnNm, levelParams := #[uN, vN], type := fnTy }, isUnsafe := false })

/-- Seed the full Lean 4.37 coercion class hierarchy (`Coe`, `CoeOut`, `CoeHead`, `CoeTail`,
    `CoeTC`, `CoeHTC`, `CoeHTCT`, `CoeDep`, `CoeT`, `CoeFun`, `CoeSort`, `OfNat`, `OfScientific`)
    plus standard bridge instances into `env`. -/
def seedCoeHierarchyEnv (env : IxElabEnv) : IxElabEnv :=
  let uN := Name.simple (str% "u")
  let vN := Name.simple (str% "v")
  let uL := Level.mkParam uN
  let vL := Level.mkParam vN
  let sortU := Expr.mkSort uL
  let sortV := Expr.mkSort vL
  let sortMax := Expr.mkSort (Level.mkMax (Level.mkSucc Level.mkZero) (Level.mkMax uL vL))
  let outWrap (e : Ix.Expr) : Ix.Expr :=
    Expr.mkApp (Expr.mkConst (Name.simple (str% "outParam")) #[]) e
  -- Ensure `outParam` exists
  let env :=
    if env.contains (Name.simple (str% "outParam")) then env
    else env.addConst (.defnInfo {
      cnst := { name := Name.simple (str% "outParam"), levelParams := #[uN], type := Expr.mkArrow sortU sortU }
      value := Expr.mkLam (Name.simple (str% "α")) sortU (Expr.mkBVar 0) .default
      hints := .abbrev, safety := .safe, all := #[Name.simple (str% "outParam")]
    })
  -- Binary coercion classes
  let env := seedBinaryCoeClass env coeName coeFnName false
  let env := seedBinaryCoeClass env coeOutName coeOutFnName true
  let env := seedBinaryCoeClass env coeHeadName coeHeadFnName false
  let env := seedBinaryCoeClass env coeTailName coeTailFnName false
  let env := seedBinaryCoeClass env coeTCName coeTCFnName false
  let env := seedBinaryCoeClass env coeHTCName coeHTCFnName false
  let env := seedBinaryCoeClass env coeHTCTName coeHTCTFnName false
  -- `CoeDep (α : Sort u) (x : α) (β : Sort v)` + `CoeDep.coe`
  let env :=
    if env.contains coeDepName then env
    else
      let clsTy :=
        Expr.mkForallE (Name.simple (str% "α")) sortU
          (Expr.mkForallE (Name.simple (str% "x")) (Expr.mkBVar 0)
            (Expr.mkForallE (Name.simple (str% "β")) sortV sortMax .default) .default) .default
      let e1 := env.addConst (.axiomInfo { cnst := { name := coeDepName, levelParams := #[uN, vN], type := clsTy }, isUnsafe := false })
      let clsApp := Expr.mkAppN (Expr.mkConst coeDepName #[uL, vL]) #[Expr.mkBVar 2, Expr.mkBVar 1, Expr.mkBVar 0]
      let fnTy :=
        Expr.mkForallE (Name.simple (str% "α")) sortU
          (Expr.mkForallE (Name.simple (str% "x")) (Expr.mkBVar 0)
            (Expr.mkForallE (Name.simple (str% "β")) sortV
              (Expr.mkForallE (Name.simple (str% "self")) clsApp (Expr.mkBVar 1) .instImplicit)
              .implicit) .default) .implicit
      let e2 := e1.addConst (.axiomInfo { cnst := { name := coeDepFnName, levelParams := #[uN, vN], type := fnTy }, isUnsafe := false })
      { e2 with classSet := e2.classSet.insert coeDepName }
  -- `CoeT (α : Sort u) (x : α) (β : Sort v)` + `CoeT.coe`
  let env :=
    if env.contains coeTName then env
    else
      let clsTy :=
        Expr.mkForallE (Name.simple (str% "α")) sortU
          (Expr.mkForallE (Name.simple (str% "x")) (Expr.mkBVar 0)
            (Expr.mkForallE (Name.simple (str% "β")) sortV sortMax .default) .default) .default
      let e1 := env.addConst (.axiomInfo { cnst := { name := coeTName, levelParams := #[uN, vN], type := clsTy }, isUnsafe := false })
      let clsApp := Expr.mkAppN (Expr.mkConst coeTName #[uL, vL]) #[Expr.mkBVar 2, Expr.mkBVar 1, Expr.mkBVar 0]
      let fnTy :=
        Expr.mkForallE (Name.simple (str% "α")) sortU
          (Expr.mkForallE (Name.simple (str% "x")) (Expr.mkBVar 0)
            (Expr.mkForallE (Name.simple (str% "β")) sortV
              (Expr.mkForallE (Name.simple (str% "self")) clsApp (Expr.mkBVar 1) .instImplicit)
              .implicit) .default) .implicit
      let e2 := e1.addConst (.axiomInfo { cnst := { name := coeTFnName, levelParams := #[uN, vN], type := fnTy }, isUnsafe := false })
      { e2 with classSet := e2.classSet.insert coeTName }
  -- `CoeFun (α : Sort u) (γ : outParam (α → Sort v))` + `CoeFun.coe : {α} → {γ} → [CoeFun α γ] → (f : α) → γ f`
  let env :=
    if env.contains coeFunName then env
    else
      let γTy := Expr.mkArrow (Expr.mkBVar 0) sortV
      let clsTy :=
        Expr.mkForallE (Name.simple (str% "α")) sortU
          (Expr.mkForallE (Name.simple (str% "γ")) (outWrap γTy) sortMax .default) .default
      let e1 := env.addConst (.axiomInfo { cnst := { name := coeFunName, levelParams := #[uN, vN], type := clsTy }, isUnsafe := false })
      let clsApp := Expr.mkAppN (Expr.mkConst coeFunName #[uL, vL]) #[Expr.mkBVar 1, Expr.mkBVar 0]
      let fnTy :=
        Expr.mkForallE (Name.simple (str% "α")) sortU
          (Expr.mkForallE (Name.simple (str% "γ")) γTy
            (Expr.mkForallE (Name.simple (str% "self")) clsApp
              (Expr.mkForallE (Name.simple (str% "f")) (Expr.mkBVar 2)
                (Expr.mkApp (Expr.mkBVar 2) (Expr.mkBVar 0)) .default) .instImplicit) .implicit) .implicit
      let e2 := e1.addConst (.axiomInfo { cnst := { name := coeFunFnName, levelParams := #[uN, vN], type := fnTy }, isUnsafe := false })
      { e2 with classSet := e2.classSet.insert coeFunName }
  -- `CoeSort (α : Sort u) (β : outParam (Sort v))` + `CoeSort.coe : {α} → {β} → [CoeSort α β] → α → β`
  let env :=
    if env.contains coeSortName then env
    else
      let clsTy :=
        Expr.mkForallE (Name.simple (str% "α")) sortU
          (Expr.mkForallE (Name.simple (str% "β")) (outWrap sortV) sortMax .default) .default
      let e1 := env.addConst (.axiomInfo { cnst := { name := coeSortName, levelParams := #[uN, vN], type := clsTy }, isUnsafe := false })
      let clsApp := Expr.mkAppN (Expr.mkConst coeSortName #[uL, vL]) #[Expr.mkBVar 1, Expr.mkBVar 0]
      let fnTy :=
        Expr.mkForallE (Name.simple (str% "α")) sortU
          (Expr.mkForallE (Name.simple (str% "β")) sortV
            (Expr.mkForallE (Name.simple (str% "self")) clsApp
              (Expr.mkArrow (Expr.mkBVar 2) (Expr.mkBVar 2)) .instImplicit) .implicit) .implicit
      let e2 := e1.addConst (.axiomInfo { cnst := { name := coeSortFnName, levelParams := #[uN, vN], type := fnTy }, isUnsafe := false })
      { e2 with classSet := e2.classSet.insert coeSortName }
  -- `OfNat (α : Type u) (n : Nat)` + `OfNat.ofNat : (α : Type u) → (n : Nat) → [OfNat α n] → α`
  let natC := Expr.mkConst (Name.simple (str% "Nat")) #[]
  let boolC := Expr.mkConst (Name.simple (str% "Bool")) #[]
  let typeU := Expr.mkSort (Level.mkSucc uL)
  let env :=
    if env.contains ofNatName then env
    else
      let clsTy := Expr.mkForallE (Name.simple (str% "α")) typeU (Expr.mkArrow natC typeU) .default
      let e1 := env.addConst (.axiomInfo { cnst := { name := ofNatName, levelParams := #[uN], type := clsTy }, isUnsafe := false })
      let clsApp := Expr.mkAppN (Expr.mkConst ofNatName #[uL]) #[Expr.mkBVar 1, Expr.mkBVar 0]
      let fnTy :=
        Expr.mkForallE (Name.simple (str% "α")) typeU
          (Expr.mkForallE (Name.simple (str% "n")) natC
            (Expr.mkForallE (Name.simple (str% "self")) clsApp (Expr.mkBVar 2) .instImplicit)
            .default) .default
      let e2 := e1.addConst (.axiomInfo { cnst := { name := ofNatFnName, levelParams := #[uN], type := fnTy }, isUnsafe := false })
      { e2 with classSet := e2.classSet.insert ofNatName }
  -- `OfScientific (α : Type u)` + `OfScientific.ofScientific : (α : Type u) → [OfScientific α] → Nat → Bool → Nat → α`
  let env :=
    if env.contains ofSciName then env
    else
      let clsTy := Expr.mkArrow typeU typeU
      let e1 := env.addConst (.axiomInfo { cnst := { name := ofSciName, levelParams := #[uN], type := clsTy }, isUnsafe := false })
      let clsApp := Expr.mkApp (Expr.mkConst ofSciName #[uL]) (Expr.mkBVar 0)
      let fnTy :=
        Expr.mkForallE (Name.simple (str% "α")) typeU
          (Expr.mkForallE (Name.simple (str% "self")) clsApp
            (Expr.mkArrow natC (Expr.mkArrow boolC (Expr.mkArrow natC (Expr.mkBVar 4))))
            .instImplicit) .default
      let e2 := e1.addConst (.axiomInfo { cnst := { name := ofSciFnName, levelParams := #[uN], type := fnTy }, isUnsafe := false })
      { e2 with classSet := e2.classSet.insert ofSciName }
  -- Standard bridge instances lifting `Coe` / `CoeOut` / `CoeDep` → `CoeTC` → `CoeHTC` → `CoeHTCT` → `CoeT`!
  let addBridge (e : IxElabEnv) (instNm clsNm : Ix.Name) (lps : Array Ix.Name) (ty : Ix.Expr) (prio : Nat := 1000) :
      IxElabEnv :=
    if e.contains instNm then e
    else
      let e1 := e.addConst (.axiomInfo { cnst := { name := instNm, levelParams := lps, type := ty }, isUnsafe := false })
      e1.addInstance { instName := instNm, className := clsNm, prio }
  let wN := Name.simple (str% "w")
  let wL := Level.mkParam wN
  let sortW := Expr.mkSort wL
  -- `instCoeTCBase : [Coe α β] → CoeTC α β`
  let env := addBridge env (Name.simple (str% "instCoeTCBase")) coeTCName #[uN, vN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "β")) sortV
        (Expr.mkForallE (Name.simple (str% "h")) (Expr.mkAppN (Expr.mkConst coeName #[uL, vL]) #[Expr.mkBVar 1, Expr.mkBVar 0])
          (Expr.mkAppN (Expr.mkConst coeTCName #[uL, vL]) #[Expr.mkBVar 2, Expr.mkBVar 1])
          .instImplicit) .implicit) .implicit) 1000
  -- `instCoeTCOut : [CoeOut α β] → CoeTC α β`
  let env := addBridge env (Name.simple (str% "instCoeTCOut")) coeTCName #[uN, vN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "β")) sortV
        (Expr.mkForallE (Name.simple (str% "h")) (Expr.mkAppN (Expr.mkConst coeOutName #[uL, vL]) #[Expr.mkBVar 1, Expr.mkBVar 0])
          (Expr.mkAppN (Expr.mkConst coeTCName #[uL, vL]) #[Expr.mkBVar 2, Expr.mkBVar 1])
          .instImplicit) .implicit) .implicit) 950
  -- `instCoeTCTrans : [Coe α β] → [CoeTC β γ] → CoeTC α γ` (right-recursive, lower prio)
  let env := addBridge env (Name.simple (str% "instCoeTCTrans")) coeTCName #[uN, vN, wN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "β")) sortV
        (Expr.mkForallE (Name.simple (str% "γ")) sortW
          (Expr.mkForallE (Name.simple (str% "h1")) (Expr.mkAppN (Expr.mkConst coeName #[uL, vL]) #[Expr.mkBVar 2, Expr.mkBVar 1])
            (Expr.mkForallE (Name.simple (str% "h2")) (Expr.mkAppN (Expr.mkConst coeTCName #[vL, wL]) #[Expr.mkBVar 2, Expr.mkBVar 1])
              (Expr.mkAppN (Expr.mkConst coeTCName #[uL, wL]) #[Expr.mkBVar 4, Expr.mkBVar 2])
              .instImplicit) .instImplicit) .implicit) .implicit) .implicit) 500
  -- `instCoeHTCBase : [CoeTC α β] → CoeHTC α β`
  let env := addBridge env (Name.simple (str% "instCoeHTCBase")) coeHTCName #[uN, vN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "β")) sortV
        (Expr.mkForallE (Name.simple (str% "h")) (Expr.mkAppN (Expr.mkConst coeTCName #[uL, vL]) #[Expr.mkBVar 1, Expr.mkBVar 0])
          (Expr.mkAppN (Expr.mkConst coeHTCName #[uL, vL]) #[Expr.mkBVar 2, Expr.mkBVar 1])
          .instImplicit) .implicit) .implicit) 1000
  -- `instCoeHTCHead : [CoeHead α β] → [CoeTC β γ] → CoeHTC α γ`
  let env := addBridge env (Name.simple (str% "instCoeHTCHead")) coeHTCName #[uN, vN, wN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "β")) sortV
        (Expr.mkForallE (Name.simple (str% "γ")) sortW
          (Expr.mkForallE (Name.simple (str% "h1")) (Expr.mkAppN (Expr.mkConst coeHeadName #[uL, vL]) #[Expr.mkBVar 2, Expr.mkBVar 1])
            (Expr.mkForallE (Name.simple (str% "h2")) (Expr.mkAppN (Expr.mkConst coeTCName #[vL, wL]) #[Expr.mkBVar 2, Expr.mkBVar 1])
              (Expr.mkAppN (Expr.mkConst coeHTCName #[uL, wL]) #[Expr.mkBVar 4, Expr.mkBVar 2])
              .instImplicit) .instImplicit) .implicit) .implicit) .implicit) 900
  -- `instCoeHTCTBase : [CoeHTC α β] → CoeHTCT α β`
  let env := addBridge env (Name.simple (str% "instCoeHTCTBase")) coeHTCTName #[uN, vN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "β")) sortV
        (Expr.mkForallE (Name.simple (str% "h")) (Expr.mkAppN (Expr.mkConst coeHTCName #[uL, vL]) #[Expr.mkBVar 1, Expr.mkBVar 0])
          (Expr.mkAppN (Expr.mkConst coeHTCTName #[uL, vL]) #[Expr.mkBVar 2, Expr.mkBVar 1])
          .instImplicit) .implicit) .implicit) 1000
  -- `instCoeHTCTTail : [CoeHTC α β] → [CoeTail β γ] → CoeHTCT α γ`
  let env := addBridge env (Name.simple (str% "instCoeHTCTTail")) coeHTCTName #[uN, vN, wN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "β")) sortV
        (Expr.mkForallE (Name.simple (str% "γ")) sortW
          (Expr.mkForallE (Name.simple (str% "h1")) (Expr.mkAppN (Expr.mkConst coeHTCName #[uL, vL]) #[Expr.mkBVar 2, Expr.mkBVar 1])
            (Expr.mkForallE (Name.simple (str% "h2")) (Expr.mkAppN (Expr.mkConst coeTailName #[vL, wL]) #[Expr.mkBVar 2, Expr.mkBVar 1])
              (Expr.mkAppN (Expr.mkConst coeHTCTName #[uL, wL]) #[Expr.mkBVar 4, Expr.mkBVar 2])
              .instImplicit) .instImplicit) .implicit) .implicit) .implicit) 900
  -- `instCoeT : [CoeHTCT α β] → CoeT α x β`
  let env := addBridge env (Name.simple (str% "instCoeT")) coeTName #[uN, vN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "x")) (Expr.mkBVar 0)
        (Expr.mkForallE (Name.simple (str% "β")) sortV
          (Expr.mkForallE (Name.simple (str% "h")) (Expr.mkAppN (Expr.mkConst coeHTCTName #[uL, vL]) #[Expr.mkBVar 2, Expr.mkBVar 0])
            (Expr.mkAppN (Expr.mkConst coeTName #[uL, vL]) #[Expr.mkBVar 3, Expr.mkBVar 2, Expr.mkBVar 1])
            .instImplicit) .implicit) .implicit) .implicit) 1000
  -- `instCoeTDep : [CoeDep α x β] → CoeT α x β`
  let env := addBridge env (Name.simple (str% "instCoeTDep")) coeTName #[uN, vN]
    (Expr.mkForallE (Name.simple (str% "α")) sortU
      (Expr.mkForallE (Name.simple (str% "x")) (Expr.mkBVar 0)
        (Expr.mkForallE (Name.simple (str% "β")) sortV
          (Expr.mkForallE (Name.simple (str% "h")) (Expr.mkAppN (Expr.mkConst coeDepName #[uL, vL]) #[Expr.mkBVar 2, Expr.mkBVar 1, Expr.mkBVar 0])
            (Expr.mkAppN (Expr.mkConst coeTName #[uL, vL]) #[Expr.mkBVar 3, Expr.mkBVar 2, Expr.mkBVar 1])
            .instImplicit) .implicit) .implicit) .implicit) 1100
  env

/-! ## Coercion Result Kind & Helpers -/

/-- Classification of how a coercion was resolved. -/
inductive CoeKind where
  | identity
  | parentSubobject (toParentName : Ix.Name)
  | coeT
  | coeHTCT
  | coeChain (steps : Nat)
  | coeFun
  | coeSort
  | ofNat
  | ofScientific
  | postponed (mvarId : Ix.Name)
  deriving BEq, Repr, Inhabited

/-- Structured output of a coercion elaboration query. -/
structure CoeResult where
  expr       : Ix.Expr
  resultType : Ix.Expr
  kind       : CoeKind
  witnesses  : Array SynthWitnessRecord := #[]
  deriving Repr, Inhabited

/-- Infer the sort universe level `u` of type `ty : Sort u`. -/
def coeInferSortLevel (ctx : ElabContext) (ps : PostponeState) (ty : Ix.Expr) :
    Ix.Level × PostponeState :=
  match inferTypeV2 ctx ps.cfg.withInferTypeConfig 32 ps.metaState ty with
  | (some sTy, ms1) =>
    let (sW, ms2) := whnfV2 ctx ps.cfg.withInferTypeConfig 16 ms1 sTy
    match stripMData sW with
    | .sort u _ => (normalizeLevel u, { ps with metaState := ms2 })
    | _         => (Level.mkSucc Level.mkZero, { ps with metaState := ms2 })
  | (none, ms1) => (Level.mkSucc Level.mkZero, { ps with metaState := ms1 })

/-- Try synthesizing a single typeclass goal via `TabledSynth`, updating `PostponeState`. -/
def trySynthCoeClass (ctx : ElabContext) (ps : PostponeState) (goal : Ix.Expr) :
    Option (Ix.Expr × Array SynthWitnessRecord) × PostponeState :=
  let (res?, ms1, xc1, stats) :=
    synthInstanceV2? ctx ps.cfg ps.idt ps.reg ps.filter ps.xcache ps.metaState goal
  let ps1 := { ps with metaState := ms1, xcache := xc1 }
  match res? with
  | some inst => (some (inst, stats.witnesses), ps1)
  | none      => (none, ps1)

/-! ## Structure Parent Subobject Coercion (`Child.toParent`) -/

def tryParentsWith
    (recFind : Ix.Name → Ix.Expr → NameSet → PostponeState → Option (Ix.Expr × Ix.Name) × PostponeState)
    (ctx : ElabContext) (env : IxElabEnv) (dstStruct curStruct : Ix.Name)
    (sInfo : StructInfo) (curExpr : Ix.Expr) (visited' : NameSet) :
    List Ix.Name → PostponeState → Option (Ix.Expr × Ix.Name) × PostponeState
  | [], stP => (none, stP)
  | pNm :: rest, stP =>
    let pShort := (Name.components pNm).getLastD (str% "")
    let toParentNm := Name.mkStr curStruct (strAppendPure (str% "to") pShort)
    let stepExpr? : Option (Ix.Expr × PostponeState) :=
      if env.contains toParentNm then
        match mkConstWithFreshMVarLevelsPure ctx stP.metaState.elabState toParentNm with
        | .ok (tpC, tpTy) elab1 =>
          let ((tpApp, _, _), elab2) := insertImplicitArgsPure ctx elab1 16 tpC tpTy []
          let msA := { stP.metaState with elabState := elab2, memo := stP.metaState.memo.bumpAssignEpoch }
          some (Expr.mkApp tpApp curExpr, { stP with metaState := msA })
        | .error _ => none
      else
        match sInfo.fields.find? (fun f => f.isSubobject && Name.beqStruct f.fieldName (Name.simple (strAppendPure (str% "to") pShort))) with
        | some fi => some (Expr.mkProj curStruct fi.fieldIdx curExpr, stP)
        | none => none
    match stepExpr? with
    | none => tryParentsWith recFind ctx env dstStruct curStruct sInfo curExpr visited' rest stP
    | some (nextExpr, stNext) =>
      if Name.beqStruct pNm dstStruct then
        (some (nextExpr, toParentNm), stNext)
      else
        match recFind pNm nextExpr visited' stNext with
        | (some (finalE, _), stDone) => (some (finalE, toParentNm), stDone)
        | (none, stBack) => tryParentsWith recFind ctx env dstStruct curStruct sInfo curExpr visited' rest stBack

def findParentPathFuel (ctx : ElabContext) (env : IxElabEnv) (dstStruct : Ix.Name) :
    Nat → Ix.Name → Ix.Expr → NameSet → PostponeState →
    Option (Ix.Expr × Ix.Name) × PostponeState
  | 0, _, _, _, st => (none, st)
  | fuel + 1, curStruct, curExpr, visited, st =>
    if Name.beqStruct curStruct dstStruct then (some (curExpr, curStruct), st)
    else if visited.contains curStruct then (none, st)
    else
      let visited' := visited.insert curStruct
      match env.structTable.get? curStruct with
      | none => (none, st)
      | some sInfo =>
        tryParentsWith (findParentPathFuel ctx env dstStruct fuel)
          ctx env dstStruct curStruct sInfo curExpr visited' sInfo.parents.toList st

/-- Check for a direct or transitive structure parent subobject coercion `srcType → dstType`. -/
def tryParentSubobjectCoe (ctx : ElabContext) (ps : PostponeState)
    (term srcType dstType : Ix.Expr) : Option CoeResult × PostponeState :=
  let (srcW, ms1) := whnfV2 ctx ps.cfg 32 ps.metaState srcType
  let (dstW, ms2) := whnfV2 ctx ps.cfg 32 ms1 dstType
  let ps1 := { ps with metaState := ms2 }
  let (srcFn, _) := getAppFnArgs (stripMData srcW)
  let (dstFn, _) := getAppFnArgs (stripMData dstW)
  match srcFn, dstFn with
  | .const srcStruct _ _, .const dstStruct _ _ =>
    let env := ps1.metaState.elabState.env
    match findParentPathFuel ctx env dstStruct 8 srcStruct term NameSet.empty ps1 with
    | (some (coerced, toParentNm), ps2) =>
      let (ok, msChk) := match inferTypeV2 ctx ps2.cfg.withInferTypeConfig 32 ps2.metaState coerced with
        | (some cTy, msT) => isDefEqV2 ctx ps2.cfg 32 msT cTy dstW
        | (none, msT) => (true, msT)
      if ok then
        (some { expr := coerced, resultType := dstW, kind := .parentSubobject toParentNm },
         { ps2 with metaState := msChk })
      else (none, { ps2 with metaState := msChk })
    | (none, ps2) => (none, ps2)
  | _, _ => (none, ps1)

/-! ## Direct & Multi-Step Coercion Chain Synthesis (`Nat → Int → Rat`) -/

/-- Try synthesizing a 2-parameter coercion class `(clsNm, fnNm)` from `srcTy` to `dstTy`. -/
def tryBinaryCoeClass (ctx : ElabContext) (ps : PostponeState) (clsNm fnNm : Ix.Name)
    (term srcTy dstTy : Ix.Expr) :
    Option (Ix.Expr × Array SynthWitnessRecord) × PostponeState :=
  if !ps.metaState.elabState.env.contains clsNm then (none, ps)
  else
    let (u, ps1) := coeInferSortLevel ctx ps srcTy
    let (v, ps2) := coeInferSortLevel ctx ps1 dstTy
    let goal := Expr.mkAppN (Expr.mkConst clsNm #[u, v]) #[srcTy, dstTy]
    match trySynthCoeClass ctx ps2 goal with
    | (none, ps3) => (none, ps3)
    | (some (inst, wits), ps3) =>
      let coerced := Expr.mkAppN (Expr.mkConst fnNm #[u, v]) #[srcTy, dstTy, inst, term]
      (some (coerced, wits), ps3)

/-- Try synthesizing dependent `CoeT srcTy term dstTy` (or `CoeDep`) via `TabledSynth`. -/
def tryCoeTClass (ctx : ElabContext) (ps : PostponeState)
    (term srcTy dstTy : Ix.Expr) :
    Option (Ix.Expr × Array SynthWitnessRecord) × PostponeState :=
  if !ps.metaState.elabState.env.contains coeTName then (none, ps)
  else
    let (u, ps1) := coeInferSortLevel ctx ps srcTy
    let (v, ps2) := coeInferSortLevel ctx ps1 dstTy
    let goal := Expr.mkAppN (Expr.mkConst coeTName #[u, v]) #[srcTy, term, dstTy]
    match trySynthCoeClass ctx ps2 goal with
    | (none, ps3) => (none, ps3)
    | (some (inst, wits), ps3) =>
      let coerced := Expr.mkAppN (Expr.mkConst coeTFnName #[u, v]) #[srcTy, term, dstTy, inst]
      (some (coerced, wits), ps3)

/-- Discover all direct 1-hop `Coe` / `CoeOut` / `CoeHead` / `CoeTail` outgoing edges from `curTy`
    using `InstanceDiscrTree`, returning `(nextTy, fnNm, clsNm, instExpr, witnesses)`. -/
def discoverOutgoingCoeSteps (ctx : ElabContext) (ps : PostponeState)
    (clsNm fnNm : Ix.Name) (curExpr curTy : Ix.Expr) :
    List (Ix.Expr × Ix.Expr × Array SynthWitnessRecord) × PostponeState :=
  if !ps.metaState.elabState.env.contains clsNm then ([], ps)
  else
    let (u, ps1) := coeInferSortLevel ctx ps curTy
    let v := Level.mkSucc Level.mkZero
    -- Query `InstanceDiscrTree` with wildcard target `.star` (`Cls curTy ?β`)!
    let (mvDst, _, ms1) := MetaV2State.mkFreshExprMVar ctx ps1.metaState (Expr.mkSort v) Name.mkAnon .natural false
    let queryGoal := Expr.mkAppN (Expr.mkConst clsNm #[u, v]) #[curTy, mvDst]
    let (cands, _) := ps1.idt.getUnifyFiltered ps1.filter queryGoal #[1]
    let rec tryCands : List InstEntry → PostponeState → List (Ix.Expr × Ix.Expr × Array SynthWitnessRecord) →
        List (Ix.Expr × Ix.Expr × Array SynthWitnessRecord) × PostponeState
      | [], st, revAcc => (revAcc.reverse, st)
      | entry :: rest, st, revAcc =>
        let snap := st.saveSnapshot
        let (mvBeta, _, msA) := MetaV2State.mkFreshExprMVar ctx st.metaState (Expr.mkSort v) Name.mkAnon .natural false
        let goal := Expr.mkAppN (Expr.mkConst clsNm #[u, v]) #[curTy, mvBeta]
        let (_, goalMvId, msB) := MetaV2State.mkFreshExprMVar ctx msA goal Name.mkAnon .natural true
        match tryResolveCandidate ctx st.cfg msB goalMvId goal (.globalInst entry) with
        | (some [], msC) =>
          let (betaInst, msD) := instantiateMVarsV2 msC 32 mvBeta
          let (instVal, _) := instantiateMVarsV2 msD 32 (Expr.mkMVar goalMvId)
          if hasExprMVar betaInst || hasExprMVar instVal then
            tryCands rest (st.restoreSnapshot snap) revAcc
          else
            let coerced := Expr.mkAppN (Expr.mkConst fnNm #[u, v]) #[curTy, betaInst, instVal, curExpr]
            let wit : SynthWitnessRecord := {
              className := clsNm, chosenInstName := entry.instName
              chosenPriority := entry.priority, goalType := goal, isCoercion := true
            }
            let stRestored := st.restoreSnapshot snap
            tryCands rest stRestored ((coerced, betaInst, #[wit]) :: revAcc)
        | (_, msC) =>
          tryCands rest ({ st with metaState := msC }.restoreSnapshot snap) revAcc
    tryCands cands.toList { ps1 with metaState := ms1 } []

/-- Cycle-safe bounded BFS chain search for multi-step coercions (`Nat → Int → Rat`, etc.)
    when direct `CoeT`/`CoeHTCT` bridge instances did not close the chain directly!
    Explores `CoeHead → (Coe | CoeOut)* → CoeTail` up to `maxHops` steps. -/
def searchCoeChainBFS (ctx : ElabContext) (ps : PostponeState)
    (term srcTy dstTy : Ix.Expr) (maxHops : Nat := 4) :
    Option CoeResult × PostponeState :=
  let (srcId, a0) := ps.metaState.arena.internExpr srcTy
  let ps0 := { ps with metaState := { ps.metaState with arena := a0 } }
  let rec bfs : Nat → List (Ix.Expr × Ix.Expr × Nat × Array SynthWitnessRecord) →
      List ExprId → PostponeState → Option CoeResult × PostponeState
    | 0, _, _, st => (none, st)
    | _, [], _, st => (none, st)
    | fuel + 1, (curE, curT, depth, wits) :: queue, visited, st =>
      if depth >= maxHops then
        bfs fuel queue visited st
      else
        -- Try direct final step (`Coe`, `CoeOut`, `CoeTail`) to `dstTy` first!
        let tryDirectStep (clsNm fnNm : Ix.Name) (stD : PostponeState) :
            Option CoeResult × PostponeState :=
          match tryBinaryCoeClass ctx stD clsNm fnNm curE curT dstTy with
          | (some (eFinal, wFinal), st1) =>
            (some { expr := eFinal, resultType := dstTy
                    kind := .coeChain (depth + 1)
                    witnesses := arrAppendMeta wits wFinal }, st1)
          | (none, st1) => (none, st1)
        match tryDirectStep coeName coeFnName st with
        | (some r, st1) => (some r, st1)
        | (none, st1) =>
          match tryDirectStep coeOutName coeOutFnName st1 with
          | (some r, st2) => (some r, st2)
          | (none, st2) =>
            match tryDirectStep coeTailName coeTailFnName st2 with
            | (some r, st3) => (some r, st3)
            | (none, st3) =>
              -- Expand outgoing 1-hop neighbors (`CoeHead` at depth 0, then `Coe` + `CoeOut`)
              let (hEdges, st4) :=
                if depth == 0 then discoverOutgoingCoeSteps ctx st3 coeHeadName coeHeadFnName curE curT
                else ([], st3)
              let (cEdges, st5) := discoverOutgoingCoeSteps ctx st4 coeName coeFnName curE curT
              let (oEdges, st6) := discoverOutgoingCoeSteps ctx st5 coeOutName coeOutFnName curE curT
              let allEdges := hEdges ++ cEdges ++ oEdges
              let rec enqueue : List (Ix.Expr × Ix.Expr × Array SynthWitnessRecord) →
                  List (Ix.Expr × Ix.Expr × Nat × Array SynthWitnessRecord) →
                  List ExprId → PostponeState →
                  List (Ix.Expr × Ix.Expr × Nat × Array SynthWitnessRecord) × List ExprId × PostponeState
                | [], q, vis, stE => (q, vis, stE)
                | (nextE, nextT, w) :: rest, q, vis, stE =>
                  let (tid, aE) := stE.metaState.arena.internExpr nextT
                  let stE1 := { stE with metaState := { stE.metaState with arena := aE } }
                  let seen := vis.any (fun id => id == tid)
                  if seen then enqueue rest q vis stE1
                  else
                    enqueue rest (q ++ [(nextE, nextT, depth + 1, arrAppendMeta wits w)]) (tid :: vis) stE1
              let (queue', visited', st7) := enqueue allEdges queue visited st6
              bfs fuel queue' visited' st7
  bfs 32 [(term, srcTy, 0, #[])] [srcId] ps0

/-! ## Application-Position `CoeFun` & Type-Position `CoeSort` -/

/-- Application-position coercion (`coerceToFunctionV2`):
    If `fnType` does not reduce to a `.forallE` arrow, synthesizes `CoeFun fnType ?γ`
    (with `outParam` at index 1!) via `TabledSynth` and returns `@CoeFun.coe fnType γ inst fnExpr`
    along with its instantiated function type `γ fnExpr`! -/
def coerceToFunctionV2 (ctx : ElabContext) (ps : PostponeState)
    (fnExpr fnType : Ix.Expr) : Option CoeResult × PostponeState :=
  let (tyInst, ms1) := instantiateMVarsV2 ps.metaState 32 fnType
  let (tyW, ms2) := whnfV2 ctx ps.cfg 32 ms1 tyInst
  let ps1 := { ps with metaState := ms2 }
  match stripMData tyW with
  | .forallE .. =>
    (some { expr := fnExpr, resultType := tyW, kind := .identity }, ps1)
  | _ =>
    if !ps1.metaState.elabState.env.contains coeFunName then (none, ps1)
    else
      let (u, ps2) := coeInferSortLevel ctx ps1 tyW
      let (v, elabV) := mkFreshLevelMVarPure ps2.metaState.elabState
      let msV := { ps2.metaState with elabState := elabV, memo := ps2.metaState.memo.bumpAssignEpoch }
      let γDom := Expr.mkArrow tyW (Expr.mkSort v)
      let (mvγ, _, ms3) := MetaV2State.mkFreshExprMVar ctx msV γDom Name.mkAnon .natural false
      let ps3 := { ps2 with metaState := ms3 }
      let goal := Expr.mkAppN (Expr.mkConst coeFunName #[u, v]) #[tyW, mvγ]
      match trySynthCoeClass ctx ps3 goal with
      | (none, ps4) => (none, ps4)
      | (some (inst, wits), ps4) =>
        let vInst := normalizeLevel (instantiateLevelMVarsPure ps4.metaState.elabState.mctx 32 v)
        let (γInst, ms5) := instantiateMVarsV2 ps4.metaState 32 mvγ
        let coerced := Expr.mkAppN (Expr.mkConst coeFunFnName #[u, vInst]) #[tyW, γInst, inst, fnExpr]
        let (retTy, ms6) := whnfV2 ctx ps4.cfg 32 ms5 (Expr.mkApp γInst fnExpr)
        (some { expr := coerced, resultType := retTy, kind := .coeFun, witnesses := wits },
         { ps4 with metaState := ms6 })

/-- Type-position coercion (`coerceToSortV2`):
    If `tyOfExpr` does not reduce to `.sort u`, synthesizes `CoeSort tyOfExpr ?S`
    (with `outParam` at index 1!) via `TabledSynth` and returns `@CoeSort.coe tyOfExpr S inst expr`! -/
def coerceToSortV2 (ctx : ElabContext) (ps : PostponeState)
    (expr tyOfExpr : Ix.Expr) : Option CoeResult × PostponeState :=
  let (tyInst, ms1) := instantiateMVarsV2 ps.metaState 32 tyOfExpr
  let (tyW, ms2) := whnfV2 ctx ps.cfg 32 ms1 tyInst
  let ps1 := { ps with metaState := ms2 }
  match stripMData tyW with
  | .sort .. =>
    (some { expr := expr, resultType := tyW, kind := .identity }, ps1)
  | _ =>
    if !ps1.metaState.elabState.env.contains coeSortName then (none, ps1)
    else
      let (u, ps2) := coeInferSortLevel ctx ps1 tyW
      let (v, elabV) := mkFreshLevelMVarPure ps2.metaState.elabState
      let msV := { ps2.metaState with elabState := elabV, memo := ps2.metaState.memo.bumpAssignEpoch }
      let (mvSort, _, ms3) := MetaV2State.mkFreshExprMVar ctx msV (Expr.mkSort v) Name.mkAnon .natural false
      let ps3 := { ps2 with metaState := ms3 }
      let goal := Expr.mkAppN (Expr.mkConst coeSortName #[u, v]) #[tyW, mvSort]
      match trySynthCoeClass ctx ps3 goal with
      | (none, ps4) => (none, ps4)
      | (some (inst, wits), ps4) =>
        let vInst := normalizeLevel (instantiateLevelMVarsPure ps4.metaState.elabState.mctx 32 v)
        let (sortInst, ms5) := instantiateMVarsV2 ps4.metaState 32 mvSort
        let coerced := Expr.mkAppN (Expr.mkConst coeSortFnName #[u, vInst]) #[tyW, sortInst, inst, expr]
        (some { expr := coerced, resultType := sortInst, kind := .coeSort, witnesses := wits },
         { ps4 with metaState := ms5 })

/-! ## Bidirectional Term Coercion (`coerceTermV2`) & Postponement Integration -/

/-- Full Lean 4.37 expected-type coercion (`coerceTermV2`):
    1. Fast path: if `isDefEqV2 actualType expectedType`, returns `term` unchanged.
    2. Bidirectional postponement: if `allowPostpone = true` and head of `actualType` or
       `expectedType` is an unassigned MVar, allocates a `SyntheticMVarKind.coercion` in `PostponeState`!
    3. Structure parent subobject (`Child.toParent`).
    4. `CoeT` (covering `CoeDep` + `CoeHTCT` + `CoeHTC` + `CoeTC` + `Coe` + `CoeOut` + `CoeHead` + `CoeTail`).
    5. Direct `CoeHTCT` / `CoeTC` / `Coe` / `CoeOut` + cycle-safe BFS chain (`Nat → Int → Rat`).
    6. `CoeSort` when `expectedType` is a `Sort u`.
    7. `CoeFun` when `expectedType` is a `.forallE` arrow. -/
def coerceTermV2 (ctx : ElabContext) (ps : PostponeState)
    (term actualType expectedType : Ix.Expr) (allowPostpone : Bool := true) :
    Option CoeResult × PostponeState :=
  let (actInst, ms1) := instantiateMVarsV2 ps.metaState 32 actualType
  let (expInst, ms2) := instantiateMVarsV2 ms1 32 expectedType
  let snapDefEq := ms2.saveSnapshot
  let (eqOk, ms3) := isDefEqV2 ctx ps.cfg 64 ms2 actInst expInst
  if eqOk then
    (some { expr := term, resultType := expInst, kind := .identity }, { ps with metaState := ms3 })
  else
    let msClean := ms3.restoreSnapshot snapDefEq
    let (actW, ms4) := whnfV2 ctx ps.cfg 32 msClean actInst
    let (expW, ms5) := whnfV2 ctx ps.cfg 32 ms4 expInst
    let ps1 := { ps with metaState := ms5 }
    -- Check for unassigned MVar heads → postpone!
    let actHeadIsMVar := match getAppFn (stripMData actW) with
      | .mvar mv _ => !ps1.isAssigned mv
      | _ => false
    let expHeadIsMVar := match getAppFn (stripMData expW) with
      | .mvar mv _ => !ps1.isAssigned mv
      | _ => false
    if allowPostpone && (actHeadIsMVar || expHeadIsMVar) then
      let (mvExpr, mvId, psQ) := ps1.mkSyntheticMVar ctx expW (.coercion actW expW term) (Name.simple (str% "coe"))
      (some { expr := mvExpr, resultType := expW, kind := .postponed mvId }, psQ)
    else
      -- 3. Parent structure subobject coercion
      match tryParentSubobjectCoe ctx ps1 term actW expW with
      | (some r, ps2) => (some r, ps2)
      | (none, ps2) =>
        -- 4. `CoeT` (via `TabledSynth` + `DiscrTree`)
        match tryCoeTClass ctx ps2 term actW expW with
        | (some (eC, wits), ps3) =>
          (some { expr := eC, resultType := expW, kind := .coeT, witnesses := wits }, ps3)
        | (none, ps3) =>
          -- 5. Direct `CoeHTCT` / `CoeTC` / BFS chain fallback (`Nat → Int → Rat`)
          match tryBinaryCoeClass ctx ps3 coeHTCTName coeHTCTFnName term actW expW with
          | (some (eC, wits), ps4) =>
            (some { expr := eC, resultType := expW, kind := .coeHTCT, witnesses := wits }, ps4)
          | (none, ps4) =>
            match searchCoeChainBFS ctx ps4 term actW expW 4 with
            | (some rChain, ps5) => (some rChain, ps5)
            | (none, ps5) =>
              -- 6. `CoeSort` if expected type is `Sort u`
              match stripMData expW with
              | .sort .. =>
                coerceToSortV2 ctx ps5 term actW
              | .forallE .. =>
                -- 7. `CoeFun` if expected type is a function arrow
                match coerceToFunctionV2 ctx ps5 term actW with
                | (some rFun, ps6) =>
                  let (okTy, msF) := isDefEqV2 ctx ps6.cfg 32 ps6.metaState rFun.resultType expW
                  if okTy then (some rFun, { ps6 with metaState := msF })
                  else (none, { ps6 with metaState := msF })
                | (none, ps6) => (none, ps6)
              | _ => (none, ps5)

/-! ## Numeric Literal Coercions (`OfNat` & `OfScientific`) -/

/-- Elaborate a natural number literal `n : Nat` with expected type `expectedType?` via `OfNat`!
    - If `expectedType? = none` or an unassigned MVar: registers a `defaultParam Nat` on the
      type MVar and a `typeClass` MVar for `OfNat ?α n` in `PostponeState` (matching Lean 4.37!).
    - If `expectedType? = some expTy` (known): synthesizes `OfNat expTy n` via `TabledSynth`,
      with fallback to `OfNat Nat n` coerced via `coerceTermV2` (`Nat → Int → Rat`)! -/
def elabNatLitCoeV2 (ctx : ElabContext) (ps : PostponeState) (n : Nat)
    (expectedType? : Option Ix.Expr) : Option CoeResult × PostponeState :=
  let natC := Expr.mkConst (Name.simple (str% "Nat")) #[]
  let rawLit := Expr.mkNatLit n
  match expectedType? with
  | none =>
    -- Create fresh `?α : Type` with `defaultParam Nat`, plus `OfNat ?α n` typeclass MVar!
    let (mvTy, mvTyId, ps1) := ps.mkSyntheticMVar ctx Expr.mkType (.defaultParam natC) (Name.simple (str% "numTy")) 500
    let _ := mvTyId
    let ofNatGoal := Expr.mkAppN (Expr.mkConst ofNatName #[Level.mkZero]) #[mvTy, rawLit]
    let (mvInst, _, ps2) := ps1.mkSyntheticMVar ctx ofNatGoal .typeClass (Name.simple (str% "instOfNat")) 1000
    let res := Expr.mkAppN (Expr.mkConst ofNatFnName #[Level.mkZero]) #[mvTy, rawLit, mvInst]
    (some { expr := res, resultType := mvTy, kind := .ofNat }, ps2)
  | some expTy =>
    let (expInst, ms1) := instantiateMVarsV2 ps.metaState 32 expTy
    let (expW, ms2) := whnfV2 ctx ps.cfg 32 ms1 expInst
    let ps1 := { ps with metaState := ms2 }
    match stripMData expW with
    | .mvar mvId _ =>
      if !ps1.isAssigned mvId then
        -- Unassigned expected type MVar: attach `defaultParam Nat` + postponed `OfNat ?α n`!
        let ps2 := ps1.enqueueSynthetic mvId (.defaultParam natC) ctx.lctx 500
        let ofNatGoal := Expr.mkAppN (Expr.mkConst ofNatName #[Level.mkZero]) #[expW, rawLit]
        let (mvInst, _, ps3) := ps2.mkSyntheticMVar ctx ofNatGoal .typeClass (Name.simple (str% "instOfNat")) 1000
        let res := Expr.mkAppN (Expr.mkConst ofNatFnName #[Level.mkZero]) #[expW, rawLit, mvInst]
        (some { expr := res, resultType := expW, kind := .ofNat }, ps3)
      else
        (none, ps1)
    | _ =>
      let (uSort, ps2) := coeInferSortLevel ctx ps1 expW
      let u := match uSort with | .succ x _ => x | _ => Level.mkZero
      let goal := Expr.mkAppN (Expr.mkConst ofNatName #[u]) #[expW, rawLit]
      match trySynthCoeClass ctx ps2 goal with
      | (some (inst, wits), ps3) =>
        let res := Expr.mkAppN (Expr.mkConst ofNatFnName #[u]) #[expW, rawLit, inst]
        (some { expr := res, resultType := expW, kind := .ofNat, witnesses := wits }, ps3)
      | (none, ps3) =>
        -- Fallback: coerce `rawLit : Nat` to `expW` via `CoeT` / chain (`Nat → Int → Rat`)!
        coerceTermV2 ctx ps3 rawLit natC expW false

/-- Elaborate a scientific literal `(mantissa, exponentSign, exponent)` (e.g. `3.14` = `(314, true, 2)`)
    via `OfScientific` + `TabledSynth`! -/
def elabScientificLitCoeV2 (ctx : ElabContext) (ps : PostponeState)
    (mantissa : Nat) (exponentSign : Bool) (exponent : Nat)
    (expectedType : Ix.Expr) : Option CoeResult × PostponeState :=
  let (expInst, ms1) := instantiateMVarsV2 ps.metaState 32 expectedType
  let (expW, ms2) := whnfV2 ctx ps.cfg 32 ms1 expInst
  let ps1 := { ps with metaState := ms2 }
  let (uSort, ps2) := coeInferSortLevel ctx ps1 expW
  let u := match uSort with | .succ x _ => x | _ => Level.mkZero
  let goal := Expr.mkApp (Expr.mkConst ofSciName #[u]) expW
  match trySynthCoeClass ctx ps2 goal with
  | (none, ps3) => (none, ps3)
  | (some (inst, wits), ps3) =>
    let signExpr := Expr.mkConst
      (Name.mkStr2 (str% "Bool") (if exponentSign then str% "true" else str% "false")) #[]
    let res := Expr.mkAppN (Expr.mkConst ofSciFnName #[u])
      #[expW, inst, Expr.mkNatLit mantissa, signExpr, Expr.mkNatLit exponent]
    (some { expr := res, resultType := expW, kind := .ofScientific, witnesses := wits }, ps3)

/-! ## Wiring `Coe` Directly into `Postpone.SyntheticHandlers` -/

/-- Build `SyntheticHandlers` with `resolveCoercion` backed by `coerceTermV2` (so postponed
    coercion MVars in `PostponeState` resolve automatically once their types stabilize!). -/
def mkCoeSyntheticHandlers (base : SyntheticHandlers := {}) : SyntheticHandlers :=
  { base with
    resolveCoercion := fun ctx ps decl srcTy dstTy term =>
      match coerceTermV2 ctx ps term srcTy dstTy false with
      | (some r, ps1) =>
        let ps2 := ps1.assignMVar decl.mvarId r.expr
        (.solved, ps2)
      | (none, ps1) =>
        (.failed (.coercionFailed srcTy dstTy), ps1) }

end Ix.Frontend.Elab.V2

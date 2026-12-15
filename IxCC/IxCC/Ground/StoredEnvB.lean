import IxCC.Ground.Syntax
import IxCK.Kernel.Level

/-!
# The stored environment's first-order facts, decided (`IxCC.Ground.StoredEnvB`)

`storedEnvB env` decides the six facts the kernel's rules read about a stored environment
(`Ix.Kernel.Open.StoredEnv`): closed stored terms, telescope arities, projection tables, the η
rules' level parameters, table bodies and recursor rule shapes. Each is a property of the finite
constant list and of `find?` on it, so each is one pass over `env.consts` with the lookups
computed. A table's level bound (`TowerO5`) is decided by `Level.leq fieldSort structSort`.
Soundness (`storedEnvB_sound`) is in `IxCCGrounding.StoredEnv`.
-/

namespace IxCC.Grounding

open Ix.Kernel

def closedAtB (k : Nat) (e : Expr .anon) : Bool := !e.hasFvar && e.looseBVarsBounded k

def storedClosedB (env : KEnv) : Bool :=
  env.consts.all fun c =>
    closedAtB 0 c.toConstantVal.type &&
    match c with
    | .defnInfo _ v _ => closedAtB 0 v
    | .recInfo _ _ _ rules => rules.all fun r => closedAtB 0 r.rhs
    | _ => true

def storedAritiesB (env : KEnv) : Bool :=
  env.consts.all fun c =>
    match c with
    | .indInfo cvT caps =>
      (!caps.unitlike || (cvT.type.stripPis caps.unitParams).isSome) &&
      (!caps.eta || (cvT.type.stripPis caps.etaParams).isSome)
    | .recInfo cv mI _ rules =>
      rules.all fun rl => rl.fire == .inert || (cv.type.stripPis (mI + 1)).isSome
    | _ => true

/-- `TowerO5`, sufficiently: at a non-`Prop` structure the field sort is below the structure's. -/
def towerO5B (entry : ProjEntry .anon) : Bool :=
  (Level.isEquiv entry.structSort .zero == some true) ||
    Level.leq entry.fieldSort entry.structSort == some true

def tableCtorResult (T : Key .anon) (entry : ProjEntry .anon) : Expr .anon :=
  Expr.mkAppN (.const T (entry.levelParams.map .param))
    ((List.range entry.numParams).map fun k => .bvar (entry.numFields + entry.numParams - 1 - k))

def entryOkB (env : KEnv) (T : Key .anon) (entry : ProjEntry .anon) : Bool :=
  entry.structName == T && towerO5B entry &&
  (match env.find? T with
   | some (.indInfo _ capsT) =>
     !capsT.eta || (capsT.etaCtor == some entry.ctor && capsT.etaParams == entry.numParams &&
       capsT.etaFields == entry.numFields && decide (entry.off ≤ 1))
   | some _ => false
   | none => true) &&
  (match env.find? entry.ctor with
   | some (.ctorInfo cvC nP nF) =>
     nP == entry.numParams && nF == entry.numFields && cvC.levelParams == entry.levelParams &&
     match cvC.type.stripPis (entry.numParams + entry.numFields) with
     | some (_, r) => r == tableCtorResult T entry
     | none => false
   | _ => true) &&
  !entry.body.hasFvar && entry.body.looseBVarsBounded (entry.numParams + 1)

/-- The structure a table key names (`projTableName T = auxKey T .projTable`). -/
def tableOwner? : Key .anon → Option (Key .anon)
  | .aux T .projTable => some T
  | _ => none

/-- Tables and their bodies (`StoredTables`, `StoredBodies`): every entry of every table that
`findProj?` can reach. A table reachable by `find?` is the first constant of its name, and the
check is run on every table, so it covers that one. -/
def storedTablesB (env : KEnv) : Bool :=
  env.consts.all fun c =>
    match c with
    | .projInfo tbl =>
      match tableOwner? c.name with
      | some T => (List.range tbl.numFields).all fun i => entryOkB env T (tbl.entry i)
      | none => true
    | _ => true

def storedEtaRulesB (env : KEnv) : Bool :=
  env.consts.all fun c =>
    match c with
    | .recInfo _ _ _ rules =>
      rules.all fun rl => !rl.eta ||
        match env.find? rl.ctor with
        | some (.ctorInfo cvj _ _) =>
          match cvj.type.piResult.getAppFn with
          | .const T _ =>
            match env.find? T with
            | some (.indInfo cvT _) => cvj.levelParams == cvT.levelParams
            | _ => true
          | _ => true
        | _ => true
    | _ => true

def nestedShapeB (cvType : Expr .anon) (mI rP : Nat) (rl : RecRule .anon) (lvls : List Level)
    (pins : List (Expr .anon)) : Bool :=
  pins.length == rl.ctorParams &&
  pins.all (fun pin => !pin.hasFvar && pin.looseBVarsBounded rP) &&
  match cvType.stripPis mI with
  | some (_, .forallE dom _ _) =>
    (match dom.getAppFn with
     | .const _ lv => lv == lvls
     | _ => false) &&
    dom.getAppArgs ==
      pins.map (Expr.liftLooseBVars (mI - rP) 0) ++
        (List.range (mI - rP)).map (fun i => Expr.bvar (mI - rP - 1 - i))
  | _ => false

def storedRulesB (env : KEnv) : Bool :=
  env.consts.all fun c =>
    match c with
    | .recInfo cv mI rP rules =>
      rules.all fun rl => rl.fire == .inert || (
        decide (rP ≤ mI) &&
        (match env.find? rl.ctor with
         | some (.ctorInfo cvC nP nF) =>
           nP == rl.ctorParams && nF == rl.nfields && Expr.ctorTeleOk cvC.type (nP + nF) &&
           (rl.fire != .plain || Expr.recRulePlain cv.type mI rP nP cvC.levelParams)
         | _ => true) &&
        match rl.fire with
        | .nested lvls pins => nestedShapeB cv.type mI rP rl lvls pins
        | _ => true)
    | _ => true

def storedEnvB (env : KEnv) : Bool :=
  storedClosedB env && storedAritiesB env && storedTablesB env && storedEtaRulesB env &&
    storedRulesB env

end IxCC.Grounding

import IxCC.Ground.Syntax
import IxCK.Kernel.DeclCheck

/-! # The kernel environment's syntactic well-formedness, decided

`envWFB env` decides, constant by constant, the syntactic conditions the cached kernel core's
simulation of the fueled kernel assumes of the environment it runs over (`Ix.Kernel.EnvWF`):
every stored term is closed, names only its constant's universe parameters, and names only
constants the environment stores; nested recursor rules have their major's shape; projection
tables have one body per field; and the capability arities hold. Constant references are
resolved through the environment's index (`mkFEnv`), not the linear `Env.find?`. -/

namespace IxCC.Grounding

open Ix.Kernel

/-- The four conditions on one stored term: no free variable, universe parameters among `lps`,
every constant stored, loose bound variables below `k`. -/
def termWFB (fe : FEnv .anon) (lps : List LevelParam) (k : Nat) (e : KExpr) : Bool :=
  !e.hasFvar && e.allLevelParamsDefined lps && e.constsResolveF fe && e.looseBVarsBounded k

/-- A nested recursor rule's major premise: the `mI`-th binder of the recursor's type is the
nested inductive `D lvls` applied to the lifted pins and the remaining parameters. -/
def nestedMajorB (ty : KExpr) (mI rP : Nat) (lvls : List Level) (pins : List KExpr) : Bool :=
  match ty.stripPis mI with
  | some (_, .forallE dom _ _) =>
    (match dom.getAppFn with
      | .const _ ls => decide (ls = lvls)
      | _ => false) &&
    decide (dom.getAppArgs = pins.map (Expr.liftLooseBVars (mI - rP) 0) ++
      (List.range (mI - rP)).map fun i => Expr.bvar (mI - rP - 1 - i))
  | _ => false

/-- One recursor rule's conditions. -/
def ruleWFB (fe : FEnv .anon) (cv : ConstantVal .anon) (mI rP : Nat) (r : RecRule .anon) : Bool :=
  termWFB fe cv.levelParams 0 r.rhs &&
  match r.fire with
  | .nested lvls pins =>
    decide (rP ≤ mI) && lvls.all (·.allParamsDefined cv.levelParams) &&
      pins.all (termWFB fe cv.levelParams rP) && nestedMajorB cv.type mI rP lvls pins
  | _ => true

/-- One stored constant's conditions, beyond its type's. -/
def constBodyWFB (fe : FEnv .anon) : ConstantInfo .anon → Bool
  | .defnInfo cv v _ => termWFB fe cv.levelParams 0 v
  | .recInfo cv mI rP rules => rules.all (ruleWFB fe cv mI rP)
  | .projInfo tbl =>
    decide (tbl.bodies.size = tbl.numFields) &&
      tbl.bodies.all (termWFB fe tbl.levelParams (tbl.numParams + 1))
  | .indInfo cv caps =>
    (!caps.unitlike || (cv.type.stripPis caps.unitParams).isSome) &&
      (!caps.eta || (cv.type.stripPis caps.etaParams).isSome)
  | _ => true

/-- One stored constant's conditions. -/
def constWFB (fe : FEnv .anon) (c : ConstantInfo .anon) : Bool :=
  termWFB fe c.toConstantVal.levelParams 0 c.toConstantVal.type && constBodyWFB fe c

/-- Every stored constant is well formed. -/
def envWFB (env : KEnv) : Bool :=
  let fe := mkFEnv env
  env.consts.all (constWFB fe)

end IxCC.Grounding

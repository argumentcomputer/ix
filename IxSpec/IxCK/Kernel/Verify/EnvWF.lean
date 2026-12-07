module

public import IxCK.Kernel.Core

public section

/-!
# Environment well-formedness (`EnvWF`)

Extracted from `IxCK/Kernel/Verify/EnvWF.lean` (definitions only).
`EnvWF` collects the syntactic facts the checker establishes for every accepted
constant — closed, level parameters within the declared list, referenced
constants resolving — as an invariant of the environment.
-/

namespace Ix.Kernel

/-- The stored table's projection offset of structure `T` (`0` when no table is stored). -/
@[expose] def Env.projOff (env : Env md) (T : Key md) : Nat :=
  match env.find? (projTableName T) with
  | some (.projInfo tbl) => tbl.off
  | _ => 0

/-- Capability arity well-formedness of an inductive constant. -/
@[expose] def IndCapsWF (c : ConstantInfo md) : Prop :=
  ∀ cv caps, c = .indInfo cv caps →
    (caps.unitlike = true → (cv.type.stripPis caps.unitParams).isSome = true) ∧
    (caps.eta = true → (cv.type.stripPis caps.etaParams).isSome = true)

/-- Syntactic well-formedness of one stored constant w.r.t. `env`. -/
@[expose] def ConstWF (env : Env md) (c : ConstantInfo md) : Prop :=
  c.toConstantVal.type.hasFvar = false ∧
  c.toConstantVal.type.allLevelParamsDefined c.toConstantVal.levelParams = true ∧
  c.toConstantVal.type.constsResolve env = true ∧
  c.toConstantVal.type.looseBVarsBounded 0 = true ∧
  (∀ cv value hint, c = .defnInfo cv value hint →
    value.hasFvar = false ∧
    value.allLevelParamsDefined cv.levelParams = true ∧
    value.constsResolve env = true ∧
    value.looseBVarsBounded 0 = true) ∧
  (∀ cv mI rP rules, c = .recInfo cv mI rP rules →
    ∀ r, r ∈ rules →
      (RecRule.rhs r).hasFvar = false ∧
      (RecRule.rhs r).allLevelParamsDefined cv.levelParams = true ∧
      (RecRule.rhs r).constsResolve env = true ∧
      (RecRule.rhs r).looseBVarsBounded 0 = true ∧
      ∀ lvls pins, RecRule.fire r = .nested lvls pins →
        rP ≤ mI ∧
        (∀ l ∈ lvls, l.allParamsDefined cv.levelParams = true) ∧
        (∀ pin ∈ pins, pin.hasFvar = false ∧
          pin.allLevelParamsDefined cv.levelParams = true ∧
          pin.constsResolve env = true ∧
          pin.looseBVarsBounded rP = true) ∧
        ∃ pre dom body bm D,
          cv.type.stripPis mI = some (pre, .forallE dom body bm) ∧
          dom.getAppFn = .const D lvls ∧
          dom.getAppArgs =
            pins.map (Expr.liftLooseBVars (mI - rP) 0) ++
              (List.range (mI - rP)).map
                (fun i => Expr.bvar (mI - rP - 1 - i))) ∧
  (∀ tbl, c = .projInfo tbl →
    tbl.bodies.size = tbl.numFields ∧
    ∀ (i : Nat) (b : Expr md), tbl.bodies[i]? = some b →
      b.hasFvar = false ∧
      b.allLevelParamsDefined tbl.levelParams = true ∧
      b.constsResolve env = true ∧
      b.looseBVarsBounded (tbl.numParams + 1) = true) ∧
  IndCapsWF c

/-- Every stored constant is syntactically well-formed. -/
@[expose] def EnvWF (env : Env md) : Prop := ∀ c ∈ env.consts, ConstWF env c

end Ix.Kernel

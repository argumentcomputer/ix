import Aiur.MultiStarkSpec

/-! # The arithmetic of multi-stark's frontend expressions

A circuit's expressions reach multi-stark's graph compiler as `multi_stark::expr::Expr` values,
and every Rust lowering builds them with `Expr`'s operators (`multi-stark/src/expr.rs`,
`impl Add/Sub/Mul/Neg for Expr`), which fold constants as they build:

* `a + b`: two constants fold; a zero constant operand gives the other operand;
* `a - b`: two constants fold; subtracting zero gives `a`; `0 - b` is `-b`;
* `a * b`: two constants fold; a zero constant operand gives the constant zero (the other operand
  is dropped); a one constant operand gives the other operand;
* `-a`: a constant folds; `-(-a)` is `a`.

The graph compiler interns the constants of the expression it is given before it folds, so the
node vector depends on these build-time folds: `AirExpr.ofOps` rebuilds an expression bottom-up
with the operators, and `CircuitInput.ofOps` the expressions of a circuit input. Evaluation is
unchanged (`AirExpr.eval_ofOps`).
-/

namespace Aiur.MultiStarkSpec

variable {F : Type} [Ring F] [DecidableEq F]

/-- `Expr + Expr`. -/
def AirExpr.addOp : AirExpr F → AirExpr F → AirExpr F
  | .const a, .const b => .const (a + b)
  | .const z, x => if z = 0 then x else .add (.const z) x
  | x, .const z => if z = 0 then x else .add x (.const z)
  | a, b => .add a b

/-- `-Expr`. -/
def AirExpr.negOp : AirExpr F → AirExpr F
  | .const c => .const (-c)
  | .neg inner => inner
  | e => .neg e

/-- `Expr - Expr`. -/
def AirExpr.subOp : AirExpr F → AirExpr F → AirExpr F
  | .const a, .const b => .const (a - b)
  | x, .const z => if z = 0 then x else .sub x (.const z)
  | .const z, x => if z = 0 then x.negOp else .sub (.const z) x
  | a, b => .sub a b

/-- `Expr * Expr`. -/
def AirExpr.mulOp : AirExpr F → AirExpr F → AirExpr F
  | .const a, .const b => .const (a * b)
  | .const z, x => if z = 0 then .const 0 else if z = 1 then x else .mul (.const z) x
  | x, .const z => if z = 0 then .const 0 else if z = 1 then x else .mul x (.const z)
  | a, b => .mul a b

/-- An expression as the operators of `multi_stark::expr::Expr` build it, bottom-up. -/
def AirExpr.ofOps : AirExpr F → AirExpr F
  | .add a b => a.ofOps.addOp b.ofOps
  | .sub a b => a.ofOps.subOp b.ofOps
  | .mul a b => a.ofOps.mulOp b.ofOps
  | .neg a => a.ofOps.negOp
  | e => e

/-- A lookup with its expressions built by the operators. -/
def AirLookup.ofOps (l : AirLookup F) : AirLookup F :=
  ⟨l.multiplicity.ofOps, l.args.map AirExpr.ofOps⟩

/-- A circuit input with its expressions built by the operators. -/
def CircuitInput.ofOps (c : CircuitInput F) : CircuitInput F :=
  { c with
    constraints := c.constraints.map AirExpr.ofOps
    lookups := c.lookups.map AirLookup.ofOps }

section Eval

variable (mainRow nextRow prepRow : Nat → F) (isFirst isLast isTrans : F)

omit [DecidableEq F] in
theorem AirExpr.eval_negOp (a : AirExpr F) :
    a.negOp.eval mainRow nextRow prepRow isFirst isLast isTrans =
      -(a.eval mainRow nextRow prepRow isFirst isLast isTrans) := by
  cases a <;> simp [AirExpr.negOp, AirExpr.eval]

theorem AirExpr.eval_addOp (a b : AirExpr F) :
    (a.addOp b).eval mainRow nextRow prepRow isFirst isLast isTrans =
      a.eval mainRow nextRow prepRow isFirst isLast isTrans +
        b.eval mainRow nextRow prepRow isFirst isLast isTrans := by
  unfold AirExpr.addOp
  split <;> (try split_ifs) <;> simp_all [AirExpr.eval]

theorem AirExpr.eval_subOp (a b : AirExpr F) :
    (a.subOp b).eval mainRow nextRow prepRow isFirst isLast isTrans =
      a.eval mainRow nextRow prepRow isFirst isLast isTrans -
        b.eval mainRow nextRow prepRow isFirst isLast isTrans := by
  unfold AirExpr.subOp
  split <;> (try split_ifs) <;> simp_all [AirExpr.eval, AirExpr.eval_negOp]

theorem AirExpr.eval_mulOp (a b : AirExpr F) :
    (a.mulOp b).eval mainRow nextRow prepRow isFirst isLast isTrans =
      a.eval mainRow nextRow prepRow isFirst isLast isTrans *
        b.eval mainRow nextRow prepRow isFirst isLast isTrans := by
  unfold AirExpr.mulOp
  split <;> (try split_ifs) <;> simp_all [AirExpr.eval]

/-- Building an expression with the operators does not change its value. -/
theorem AirExpr.eval_ofOps (e : AirExpr F) :
    e.ofOps.eval mainRow nextRow prepRow isFirst isLast isTrans =
      e.eval mainRow nextRow prepRow isFirst isLast isTrans := by
  induction e with
  | add a b iha ihb => simp only [AirExpr.ofOps, AirExpr.eval_addOp, AirExpr.eval, iha, ihb]
  | sub a b iha ihb => simp only [AirExpr.ofOps, AirExpr.eval_subOp, AirExpr.eval, iha, ihb]
  | mul a b iha ihb => simp only [AirExpr.ofOps, AirExpr.eval_mulOp, AirExpr.eval, iha, ihb]
  | neg a iha => simp only [AirExpr.ofOps, AirExpr.eval_negOp, AirExpr.eval, iha]
  | _ => rfl

end Eval

end Aiur.MultiStarkSpec

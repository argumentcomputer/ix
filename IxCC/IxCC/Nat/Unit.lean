import IxCC.Nat.Proof.Entry
import IxCC.Nat.Proof.Prim
import IxMP.Spec.Ops

/-! # Certified `NatUnit` Contract & `spec_of_check` Bridge (`IxCC.Nat.Unit`)

On `jcb/ix-1.0`, the legacy uncertified `--bignat` / `BigNatReplay` route has been completely
retired (`f6de5ab97f` / `061676ae18`). Every slow `Nat` primitive routes directly to a pure Lean
entry of `IxCC.NatEntry` backed by `IxMP.Natural`, whose exact equations against `Nat` are
proved unconditionally in `IxCC.Nat.Proof.Entry`, `IxCC.Nat.Proof.LibEqns`, and
`IxCC.Nat.Proof.Prim`.

This module packages the self-contained certified `NatUnit` descriptor, its decidable row/entry
checker (`checkNatUnit`), and its unconditional soundness theorem (`spec_of_check`), tying
`IxCC.NatEntry` directly to `IxMP.Spec.NatOp.sem` and `IxCC.Lam.Prim.sem` with zero JSON,
zero replay bypass, and strictly the standard three axioms.
-/

set_option autoImplicit false

namespace IxCC.NatUnit

open IxCC.NatEntry
open IxCC.Src (PrimResult)
open IxMP.Spec (NatOp NatResult)

/-- A certified binding row connecting an `IxMP.Spec.NatOp` operation to its `IxCC.Lam.Prim`
evaluator primitive (if any) and its `IxCC.NatEntry` constant name. -/
structure Row where
  /-- The abstract specification operation. -/
  op : NatOp
  /-- The corresponding `IxCC.Lam.Prim` primitive (`none` for `log2`). -/
  lamPrim : Option IxCC.Lam.Prim
  /-- The Lean constant name of the `IxCC.NatEntry` implementation. -/
  entryName : String
  deriving DecidableEq, Repr

/-- The complete table of the 17 operations covered by `IxCC.NatEntry`. -/
def canonicalRows : List Row :=
  [ ⟨.add,        some .natAdd,  "IxCC.NatEntry.add"⟩
  , ⟨.sub,        some .natSub,  "IxCC.NatEntry.sub"⟩
  , ⟨.pred,       some .natPred, "IxCC.NatEntry.pred"⟩
  , ⟨.mul,        some .natMul,  "IxCC.NatEntry.mul"⟩
  , ⟨.div,        some .natDiv,  "IxCC.NatEntry.div"⟩
  , ⟨.mod,        some .natMod,  "IxCC.NatEntry.mod"⟩
  , ⟨.pow,        some .natPow,  "IxCC.NatEntry.pow"⟩
  , ⟨.gcd,        some .natGcd,  "IxCC.NatEntry.gcd"⟩
  , ⟨.beq,        some .natBeq,  "IxCC.NatEntry.beq"⟩
  , ⟨.ble,        some .natBle,  "IxCC.NatEntry.ble"⟩
  , ⟨.blt,        some .natBlt,  "IxCC.NatEntry.blt"⟩
  , ⟨.land,       some .natLand, "IxCC.NatEntry.land"⟩
  , ⟨.lor,        some .natLor,  "IxCC.NatEntry.lor"⟩
  , ⟨.xor,        some .natXor,  "IxCC.NatEntry.xor"⟩
  , ⟨.shiftLeft,  some .natShl,  "IxCC.NatEntry.shiftLeft"⟩
  , ⟨.shiftRight, some .natShr,  "IxCC.NatEntry.shiftRight"⟩
  , ⟨.log2,       none,          "IxCC.NatEntry.log2"⟩
  ]

/-- Embed an `IxMP.Spec.NatResult` into `IxCC.Src.PrimResult`. -/
def toPrimResult : NatResult → PrimResult
  | .nat n => .nat n
  | .bool b => .bool b

/-- Evaluates a `NatUnit` row on literal natural arguments through `IxCC.NatEntry`. -/
def evalRow (r : Row) (ns : List Nat) : Option PrimResult :=
  match r.op, ns with
  | .add,        [a, b] => some (.nat (add a b))
  | .sub,        [a, b] => some (.nat (sub a b))
  | .pred,       [a]    => some (.nat (pred a))
  | .mul,        [a, b] => some (.nat (mul a b))
  | .div,        [a, b] => some (.nat (div a b))
  | .mod,        [a, b] => some (.nat (mod a b))
  | .pow,        [a, b] => some (.nat (pow a b))
  | .gcd,        [a, b] => some (.nat (gcd a b))
  | .beq,        [a, b] => some (.bool (beq a b))
  | .ble,        [a, b] => some (.bool (ble a b))
  | .blt,        [a, b] => some (.bool (blt a b))
  | .land,       [a, b] => some (.nat (land a b))
  | .lor,        [a, b] => some (.nat (lor a b))
  | .xor,        [a, b] => some (.nat (xor a b))
  | .shiftLeft,  [a, b] => some (.nat (shiftLeft a b))
  | .shiftRight, [a, b] => some (.nat (shiftRight a b))
  | .log2,       [a]    => some (.nat (log2 a))
  | _,           _      => none

/-- Functional contract for a single `Row`: matches `IxMP.Spec.NatOp.sem` on every input list,
and matches `IxCC.Lam.Prim.sem` whenever `lamPrim = some p`. -/
def RowFunctional (r : Row) : Prop :=
  (∀ ns : List Nat, evalRow r ns = (r.op.sem ns).map toPrimResult) ∧
  (∀ p : IxCC.Lam.Prim, r.lamPrim = some p → ∀ ns : List Nat, evalRow r ns = p.sem ns)

/-- Descriptor of a certified `NatUnit`. -/
structure UnitDesc where
  /-- The rows bound by the unit. -/
  rows : List Row
  /-- Representation primitives (`toLimbs`, `ofLimbs`). -/
  reps : List String
  /-- Whether decimal conversion (`toDecimal`, `ofDecimal`) is included. -/
  hasDecimal : Bool
  deriving DecidableEq, Repr

/-- The canonical `IxCC.NatEntry` unit descriptor. -/
def canonicalUnit : UnitDesc where
  rows := canonicalRows
  reps := repConstNames
  hasDecimal := true

/-- Functional specification of a `UnitDesc`: every bound row satisfies `RowFunctional`, and when
`hasDecimal = true` the decimal codecs round-trip and match `toString`. -/
def Functional (u : UnitDesc) : Prop :=
  (∀ r ∈ u.rows, RowFunctional r) ∧
  (u.hasDecimal = true →
    (∀ a : Nat, toDecimal a = toString a) ∧
    (∀ a : Nat, ofDecimal (toDecimal a) = some a))

/-- Decidable check for a single `Row` against the canonical `IxCC.NatEntry` bindings. -/
def checkRow (r : Row) : Bool :=
  canonicalRows.contains r && entryConstNames.contains r.entryName

/-- Decidable core check for a `UnitDesc` (replaces uncertified `BigNatReplay` checks). -/
def checkUnitCore (u : UnitDesc) : Bool :=
  u.rows.all checkRow && (u.reps == repConstNames)

private theorem evalRow_eq_sem (r : Row) (hr : r ∈ canonicalRows) (ns : List Nat) :
    evalRow r ns = (r.op.sem ns).map toPrimResult := by
  simp only [canonicalRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    all_goals
      simp only [evalRow, NatOp.sem, Option.map, toPrimResult,
        add_eq, sub_eq, pred_eq, mul_eq, div_eq, mod_eq, pow_eq, gcd_eq,
        beq_eq, ble_eq, blt_eq, land_eq, lor_eq, xor_eq,
        shiftLeft_eq, shiftRight_eq, log2_eq]
      try rfl

private theorem evalRow_eq_lamPrim (r : Row) (hr : r ∈ canonicalRows)
    (p : IxCC.Lam.Prim) (hp : r.lamPrim = some p) (ns : List Nat) :
    evalRow r ns = p.sem ns := by
  simp only [canonicalRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Option.some.injEq, reduceCtorEq] at hp
  all_goals subst hp
  all_goals
    rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    all_goals
      first
      | rfl
      | (simp only [evalRow, IxCC.Lam.Prim.sem, IxCC.Src.PrimOp.eval2,
          add_eq, sub_eq, pred_eq, mul_eq, div_eq_sem, mod_eq_sem, pow_eq, gcd_eq,
          beq_eq, ble_eq, blt_eq, land_eq, lor_eq, xor_eq,
          shiftLeft_eq_mul, shiftRight_eq_sem]
         try rfl)

/-- **`spec_of_check`:** any `UnitDesc` accepted by `checkUnitCore` unconditionally satisfies
`Functional`, with zero replay assumptions and strictly standard axioms. -/
theorem spec_of_check (u : UnitDesc) (h : checkUnitCore u = true) : Functional u := by
  unfold checkUnitCore at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun r hr => ?_, fun _ => ⟨toDecimal_eq, ofDecimal_toDecimal⟩⟩
  have hrow := h.1 r hr
  unfold checkRow at hrow
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hrow
  exact ⟨evalRow_eq_sem r hrow.1, evalRow_eq_lamPrim r hrow.1⟩

/-- The canonical unit passes `checkUnitCore`. -/
theorem checkUnitCore_canonical : checkUnitCore canonicalUnit = true := by
  decide

/-- The canonical unit satisfies `Functional` unconditionally. -/
theorem canonicalUnit_functional : Functional canonicalUnit :=
  spec_of_check canonicalUnit checkUnitCore_canonical

/-- info: 'IxCC.NatUnit.spec_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatUnit.spec_of_check

/-- info: 'IxCC.NatUnit.canonicalUnit_functional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatUnit.canonicalUnit_functional

end IxCC.NatUnit

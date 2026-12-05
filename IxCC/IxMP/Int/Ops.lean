import IxMP.Int.Basic

/-!
# The integer operations (`IxMP.Int.Ops`)

On `IxMP.Integer` (sign and magnitude): `neg`, `natAbs`, `add`, `sub`, `mul` (on lane A's
`Natural.mulFast`), the comparison `cmp` and the tests `beq`, `blt`, `ble`, `nonneg`, and the
conversions `ofNat`, `negSucc`, `toNatural` (Lean's `Int.toNat`). Each has an equation with no side
condition in `IxMP.Int.Proof.Ops` (`(add x y).toInt = x.toInt + y.toInt`, …); the meanings are
`IxMP.Spec.Int`'s.

The magnitudes go through lane M's `Natural.add`, `Natural.sub` and `Natural.cmp` and lane A's
`Natural.mulFast`; the signs are `Bool`s. `add` of operands of different signs compares the
magnitudes first and subtracts the smaller from the larger, so no subtraction truncates.
-/

set_option autoImplicit false

namespace IxMP.Integer

/-- **Negation.** -/
def neg (x : Integer) : Integer := mk' (!x.isNeg) x.mag

/-- **The absolute value**, a natural (Lean's `Int.natAbs`). -/
def natAbs (x : Integer) : Natural := x.mag

/-- **A natural number as an integer** (Lean's `Int.ofNat`). -/
def ofNat (v : Nat) : Integer := ofNatural (Natural.ofNat v)

/-- **`-(v + 1)`** (Lean's `Int.negSucc`). -/
def negSucc (v : Nat) : Integer := mk' true (Natural.ofNat (v + 1))

/-- **The integer as a natural, `0` for a negative one** (Lean's `Int.toNat`). The negative case
returns the magnitude minus itself (zero), not a literal empty array (lane S's R10). -/
def toNatural (x : Integer) : Natural :=
  if x.isNeg then Natural.sub x.mag x.mag else x.mag

/-- **Addition.** -/
def add (x y : Integer) : Integer :=
  if x.isNeg == y.isNeg then mk' x.isNeg (Natural.add x.mag y.mag)
  else
    match Natural.cmp x.mag y.mag with
    | .lt => mk' y.isNeg (Natural.sub y.mag x.mag)
    | _ => mk' x.isNeg (Natural.sub x.mag y.mag)

/-- **Subtraction.** -/
def sub (x y : Integer) : Integer :=
  if x.isNeg == y.isNeg then
    match Natural.cmp x.mag y.mag with
    | .lt => mk' (!x.isNeg) (Natural.sub y.mag x.mag)
    | _ => mk' x.isNeg (Natural.sub x.mag y.mag)
  else mk' x.isNeg (Natural.add x.mag y.mag)

/-- **Multiplication** (the magnitudes by `Natural.mulFast`). -/
def mul (x y : Integer) : Integer := mk' (x.isNeg != y.isNeg) (Natural.mulFast x.mag y.mag)

/-- **Comparison.** -/
def cmp (x y : Integer) : Ordering :=
  if x.isNeg then
    if y.isNeg then Natural.cmp y.mag x.mag else .lt
  else
    if y.isNeg then .gt else Natural.cmp x.mag y.mag

/-- Equality test (Lean's `Int.decEq`). -/
def beq (x y : Integer) : Bool :=
  match cmp x y with
  | .eq => true
  | _ => false

/-- `<` test (Lean's `Int.decLt`). -/
def blt (x y : Integer) : Bool :=
  match cmp x y with
  | .lt => true
  | _ => false

/-- `≤` test (Lean's `Int.decLe`). -/
def ble (x y : Integer) : Bool :=
  match cmp x y with
  | .gt => false
  | _ => true

/-- `0 ≤ x` test (Lean's `Int.decNonneg`). -/
def nonneg (x : Integer) : Bool := !x.isNeg

instance : Neg Integer := ⟨neg⟩
instance : Add Integer := ⟨add⟩
instance : Sub Integer := ⟨sub⟩
instance : Mul Integer := ⟨mul⟩

end IxMP.Integer

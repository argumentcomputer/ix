import IxMP.Nat.Basic
import IxMP.Nat.Small
import IxMP.Mpn.Row

/-!
# Schoolbook multiplication of naturals (`IxMP.Nat.Mul`)

`mulLimbs a b`: one accumulator of `a.size + b.size` limbs; row 0 is `IxMP.Mpn.mulRow`
(`acc[0, a.size + 1) := a * b[0]`), subsequent rows advance two at a time via `IxMP.Mpn.addMul2Row`
with a one-row `IxMP.Mpn.addMulRow` tail when `b.size` is even. No allocation per row: each row
updates the accumulator in place. The accumulator starts as `a ++ b` in a fresh array (`initAcc`:
limbs pushed from the operands, never an array of literals, lane S's R5; the operands are only read,
R8); the rows overwrite every limb. Any arrays (canonical or not).
`Natural.mul` (in `IxMP.Nat.MulFast`) runs these rows over the shorter operand below the Karatsuba
threshold. Proved in `IxMP.Nat.Proof.Mul`.
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- `acc` with the limbs `b[i ..]` appended. -/
def appendFrom (acc b : Array UInt64) (i : Nat) : Array UInt64 :=
  if h : i < b.size then appendFrom (acc.push b[i]) b (i + 1) else acc
termination_by b.size - i

/-- The initial accumulator of a product: `a ++ b` in a fresh array (its limbs are overwritten by the
rows; built from the operands, which are only read: lane S's R5 and R8). -/
def initAcc (a b : Array UInt64) : Array UInt64 :=
  appendFrom (appendFrom (Array.emptyWithCapacity (a.size + b.size)) a 0) b 0

/-- Structural helper for `mulRows` driven by `fuel` (`b.size - j ≤ fuel` suffices). -/
def mulRowsFuel (a b acc : Array UInt64) (j : Nat) : Nat → Array UInt64
  | 0 => acc
  | fuel + 1 =>
    if hj1 : j + 1 < b.size then
      let m0 := b[j]'(by omega)
      let m1 := b[j + 1]
      mulRowsFuel a b (Mpn.addMul2Row acc j a m0 m1) (j + 2) fuel
    else if hj : j < b.size then Mpn.addMulRow acc j a b[j]
    else acc

/-- Rows `j ..< b.size` of the schoolbook product into `acc`, two rows per pass (`addMul2Row`)
with a one-row tail (`addMulRow`). -/
def mulRows (a b acc : Array UInt64) (j : Nat) : Array UInt64 :=
  mulRowsFuel a b acc j (b.size - j)

/-- **The limbs of `a * b`** (`a.size + b.size` of them when `b` is not empty), for any limb arrays
(not normalized). -/
def mulLimbs (a b : Array UInt64) : Array UInt64 :=
  if hb : 0 < b.size then mulRows a b (Mpn.mulRow (initAcc a b) a b[0]) 1
  else #[]

end IxMP.Natural

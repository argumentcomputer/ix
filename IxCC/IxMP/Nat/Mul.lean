import IxMP.Nat.Basic
import IxMP.Nat.Small
import IxMP.Mpn.Row

/-!
# Schoolbook multiplication of naturals (`IxMP.Nat.Mul`)

`mulLimbs a b`: one accumulator of `a.size + b.size` limbs; row 0 is `IxMP.Mpn.mulRow`
(`acc[0, a.size + 1) := a * b[0]`), row `j` is `IxMP.Mpn.addMulRow` at offset `j`
(`acc[j, j + a.size + 1) := acc[j, j + a.size) + a * b[j]`). No allocation per row: each row updates
the accumulator in place. The accumulator starts as `a ++ b` in a fresh array (`initAcc`: limbs pushed
from the operands, never an array of literals, lane S's R5; the operands are only read, R8); the rows
overwrite every limb. Any arrays (canonical or not).
`Natural.mul` runs the rows over the shorter operand. Proved in `IxMP.Nat.Proof.Mul`.

The rows are six-parameter loops (lane M finding 9); the window kernels `IxMP.Mpn.mul1`/`addMul1`
compute the same rows, but at a run-time offset they are not if-converted.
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

/-- Rows `j ..< b.size` of the schoolbook product into `acc`. -/
def mulRows (a b acc : Array UInt64) (j : Nat) : Array UInt64 :=
  if hj : j < b.size then mulRows a b (Mpn.addMulRow acc j a b[j]) (j + 1) else acc
termination_by b.size - j

/-- **The limbs of `a * b`** (`a.size + b.size` of them when `b` is not empty), for any limb arrays
(not normalized). -/
def mulLimbs (a b : Array UInt64) : Array UInt64 :=
  if hb : 0 < b.size then mulRows a b (Mpn.mulRow (initAcc a b) a b[0]) 1
  else #[]

/-- **Multiplication** (schoolbook; the rows run over the shorter operand). The straight-line `mul11`
(`IxMP.Nat.Small`) measured no faster at one limb (138 against 130 cycles, `ixmp-nsmall`), so it is not
dispatched. -/
def mul (x y : Natural) : Natural :=
  if y.limbs.size ≤ x.limbs.size then ofLimbs (mulLimbs x.limbs y.limbs)
  else ofLimbs (mulLimbs y.limbs x.limbs)

instance : Mul Natural := ⟨mul⟩

end IxMP.Natural

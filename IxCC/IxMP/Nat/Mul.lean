import IxMP.Nat.Basic
import IxMP.Nat.Small
import IxMP.Mpn.Row

/-!
# Schoolbook multiplication of naturals (`IxMP.Nat.Mul`)

`mulLimbs a b`:
* when `b.size = 0`, empty;
* when `b.size = 1`, single-pass `IxMP.Mpn.mul1Push a b[0]` (`0 → empty`, `1 → a`, zero pre-fill copy);
* otherwise, one accumulator of `a.size + b.size` limbs; row 0 is `IxMP.Mpn.mulRow`, subsequent rows
  advance four at a time via `IxMP.Mpn.addMul4Row`, then `IxMP.Mpn.addMul2Row`, then a one-row
  `IxMP.Mpn.addMulRow` tail. No allocation per row: each row updates the accumulator in place.
Proved in `IxMP.Nat.Proof.Mul`.
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- Loop fallback of `appendFrom`. -/
def appendFromLoop (acc b : Array UInt64) (i : Nat) : Array UInt64 :=
  if h : i < b.size then appendFromLoop (acc.push b[i]) b (i + 1) else acc
termination_by b.size - i

private theorem af4_0 {i n : Nat} (h : i + 3 < n) : i < n := by omega
private theorem af4_1 {i n : Nat} (h : i + 3 < n) : i + 1 < n := by omega
private theorem af4_2 {i n : Nat} (h : i + 3 < n) : i + 2 < n := by omega

/-- 4×-unrolled structural loop for `appendFrom`. -/
def appendFrom4Fuel (acc b : Array UInt64) (i : Nat) : Nat → Array UInt64
  | 0 => appendFromLoop acc b i
  | fuel + 1 =>
    if h3 : i + 3 < b.size then
      let acc1 := (((acc.push (b[i]'(af4_0 h3))).push (b[i + 1]'(af4_1 h3))).push
        (b[i + 2]'(af4_2 h3))).push (b[i + 3]'h3)
      appendFrom4Fuel acc1 b (i + 4) fuel
    else appendFromLoop acc b i

/-- `acc` with the limbs `b[i ..]` appended (4× unrolled). -/
def appendFrom (acc b : Array UInt64) (i : Nat) : Array UInt64 :=
  appendFrom4Fuel acc b i (b.size - i)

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
with a one-row (`addMulRow`) tail. -/
def mulRows (a b acc : Array UInt64) (j : Nat) : Array UInt64 :=
  mulRowsFuel a b acc j (b.size - j)

/-- **The limbs of `a * b`**, for any limb arrays (not normalized). Single-limb `b` takes the
zero-prefill `Mpn.mul1Push` fast path. -/
def mulLimbs (a b : Array UInt64) : Array UInt64 :=
  if hb0 : b.size = 0 then Array.emptyWithCapacity 0
  else if hb1 : b.size = 1 then
    let m := b[0]'(by omega)
    if m = 0 then Array.emptyWithCapacity 0
    else if m = 1 then a
    else Mpn.mul1Push a m
  else mulRows a b (Mpn.mulRow (initAcc a b) a (b[0]'(by omega))) 1

end IxMP.Natural

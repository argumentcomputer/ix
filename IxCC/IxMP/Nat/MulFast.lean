import IxMP.Nat.Mul
import IxMP.Mpn.Toom3
import IxMP.Mpn.Sqr

/-!
# Subquadratic multiplication of naturals (`IxMP.Nat.MulFast`)

`Natural.mulFast x y`: Toom-3 and Karatsuba in a work buffer (`IxMP.Mpn.mulTW`) from
`mulBufferThreshold` limbs in the shorter operand, lane M's schoolbook `mulLimbs` below;
`Natural.sqrFast x` likewise with Toom-3 and Karatsuba squaring (`IxMP.Mpn.sqrTW`). Proved in
`IxMP.Nat.Proof.MulFast` (`toNat_mulFast : (mulFast x y).toNat = x.toNat * y.toNat`, `toNat_sqrFast`, no
side condition), for every value of the constants (`mulFastWith3 top thr t3`, `mulFastWith top thr`,
`sqrFastWith3 top thr t3`, `sqrFastWith top thr`).

**The constants.** `top` decides whether the work buffer is used at all (below it, lane M's rows over
the operands themselves, which need no setup); `thr` is the Karatsuba recursion's threshold inside
the buffer (`mulTW`, `sqrTW`), `t3` the Toom-3 one (`mulTW`, `sqrTW`). Every value of each is correct.

**The work buffers.**
* Multiplication (`workBuffer`, `7n + 2m` limbs; `toomBuffer`, `10n + 2m` limbs): `w[0, n + m)` the
  product, `w[n + m, n)` a copy of `a`, `w[2n + m, m)` a copy of `b`, and scratch above `2n + 2m`.
* Squaring (`sqrBuffer`, `8n` limbs; `toomSqrBuffer`, `10n` limbs): `w[0, 2n)` the square,
  `w[2n, 3n)` a copy of `a`, and scratch above `3n` (`5n` for Karatsuba, `7n` for recursive Toom-3).
A node that finds too little scratch falls back (Toom-3 to Karatsuba, Karatsuba to the schoolbook
product/square), so the size matters for speed only. The buffer is filled by pushing the operands'
limbs (never literals: lane S's R5); the operands are only read (R8). At the end the buffer is popped
down to the product's limbs and normalized.
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- The committed Karatsuba threshold inside the work buffer (limbs of the shorter operand of a node).
Every value is correct. -/
def karatsubaThreshold : Nat := 24

/-- The committed size (limbs of the shorter operand) from which a product uses the work buffer.
Every value is correct. -/
def mulBufferThreshold : Nat := 48

/-- The work buffer of a product `a * b` pre-sized to `cap` limbs: `a ++ b` (the product's room),
`a`, `b`, then `a` five times (scratch). -/
def workBufferWith (cap : Nat) (a b : Array UInt64) : Array UInt64 :=
  let w := Array.emptyWithCapacity cap
  let w := appendFrom (appendFrom w a 0) b 0
  let w := appendFrom (appendFrom w a 0) b 0
  appendFrom (appendFrom (appendFrom (appendFrom (appendFrom w a 0) a 0) a 0) a 0) a 0

/-- The work buffer of a product `a * b`: `a ++ b` (the product's room), `a`, `b`, then `a` five times
(scratch). -/
def workBuffer (a b : Array UInt64) : Array UInt64 :=
  workBufferWith (7 * a.size + 2 * b.size) a b

/-- The committed Toom-3 threshold inside the work buffer (limbs of the shorter operand of a node).
Every value is correct. -/
def toom3Threshold : Nat := 300

/-- The work buffer of a product that may use Toom-3: `workBufferWith (10n + 2m) a b` with three more
copies of `a` (`8n` limbs of scratch, pre-allocated once with zero reallocation). -/
def toomBuffer (a b : Array UInt64) : Array UInt64 :=
  appendFrom (appendFrom (appendFrom (workBufferWith (10 * a.size + 2 * b.size) a b) a 0) a 0) a 0

/-- **The limbs of `a * b`** for `b.size ≤ a.size` (`a.size + b.size` limbs when `b` is not empty):
lane M's `mulLimbs` below `max top 2` limbs of `b`; above, `mulTW thr t3` (Toom-3 from `t3`, Karatsuba
from `thr`) in the work buffer, the larger one (`toomBuffer`) from `t3` limbs of `b`. -/
def mulFastLimbs3 (top thr t3 : Nat) (a b : Array UInt64) : Array UInt64 :=
  if b.size < top || b.size < 2 then mulLimbs a b
  else
    let n := a.size
    let m := b.size
    if m < t3 then
      popTo (Mpn.mulTW thr t3 (workBuffer a b) 0 (n + m) (2 * n + m) n m (2 * n + 2 * m)) (n + m)
    else
      popTo (Mpn.mulTW thr t3 (toomBuffer a b) 0 (n + m) (2 * n + m) n m (2 * n + 2 * m)) (n + m)

/-- **The limbs of `a * b`** with the committed Toom-3 threshold. -/
def mulFastLimbs (top thr : Nat) (a b : Array UInt64) : Array UInt64 :=
  mulFastLimbs3 top thr toom3Threshold a b

/-- **Multiplication with constants `top`, `thr`, `t3`** (the shorter operand first). -/
def mulFastWith3 (top thr t3 : Nat) (x y : Natural) : Natural :=
  if y.limbs.size ≤ x.limbs.size then ofLimbs (mulFastLimbs3 top thr t3 x.limbs y.limbs)
  else ofLimbs (mulFastLimbs3 top thr t3 y.limbs x.limbs)

/-- **Multiplication with constants `top`, `thr`** and the committed Toom-3 threshold. -/
def mulFastWith (top thr : Nat) (x y : Natural) : Natural := mulFastWith3 top thr toom3Threshold x y

/-- **Multiplication** (Toom-3 and Karatsuba in a work buffer from `mulBufferThreshold` limbs of the
shorter operand, recursion thresholds `karatsubaThreshold`, `toom3Threshold`; lane M's schoolbook
below). -/
def mulFast (x y : Natural) : Natural := mulFastWith mulBufferThreshold karatsubaThreshold x y

/-- **Multiplication** (`mulFast`: Karatsuba from `mulBufferThreshold` limbs of the shorter operand,
Toom-3 from `toom3Threshold`; the schoolbook rows below). -/
def mul (x y : Natural) : Natural := mulFast x y

instance : Mul Natural := ⟨mul⟩

/-! ## Squaring -/

/-- The committed Karatsuba squaring threshold inside the work buffer (limbs). Every value is
correct. -/
def karatsubaSqrThreshold : Nat := 48

/-- The committed size (limbs) from which a squaring uses the work buffer (its schoolbook squaring
computes each off-diagonal product once). Every value is correct. -/
def sqrBufferThreshold : Nat := 28

/-- The committed Toom-3 squaring threshold inside the work buffer (limbs). Every value is correct. -/
def toom3SqrThreshold : Nat := 300

/-- The work buffer of a squaring `a²` pre-sized to `cap` limbs: `2n` output, `a` at `2n`, and `5n`
scratch from `3n`. -/
def sqrBufferWith (cap : Nat) (a : Array UInt64) : Array UInt64 :=
  let w := Array.emptyWithCapacity cap
  let w := appendFrom (appendFrom w a 0) a 0
  let w := appendFrom w a 0
  appendFrom (appendFrom (appendFrom (appendFrom (appendFrom w a 0) a 0) a 0) a 0) a 0

/-- The work buffer of a Karatsuba squaring `a²`: `2n` output, `a` at `2n`, and `5n` scratch from
`3n` (`8n` limbs total). -/
def sqrBuffer (a : Array UInt64) : Array UInt64 :=
  sqrBufferWith (8 * a.size) a

/-- The work buffer of a Toom-3 squaring `a²`: `sqrBufferWith (10n) a` with two more copies of `a`
(`7n` limbs of scratch from `3n`, pre-allocated once with zero reallocation). -/
def toomSqrBuffer (a : Array UInt64) : Array UInt64 :=
  appendFrom (appendFrom (sqrBufferWith (10 * a.size) a) a 0) a 0

/-- **The limbs of `a²`** (`2 · a.size` limbs when `a` is not empty): `sqrTW thr t3` in the
squaring work buffer from `max top 2` limbs (`toomSqrBuffer` from `t3`), lane M's `mulLimbs a a`
below. -/
def sqrFastLimbs3 (top thr t3 : Nat) (a : Array UInt64) : Array UInt64 :=
  if a.size < top || a.size < 2 then mulLimbs a a
  else if a.size < t3 then
    popTo (Mpn.sqrTW thr t3 (sqrBuffer a) 0 (2 * a.size) a.size (3 * a.size)) (2 * a.size)
  else
    popTo (Mpn.sqrTW thr t3 (toomSqrBuffer a) 0 (2 * a.size) a.size (3 * a.size)) (2 * a.size)

/-- **The limbs of `a²`** with the committed Toom-3 squaring threshold. -/
def sqrFastLimbs (top thr : Nat) (a : Array UInt64) : Array UInt64 :=
  sqrFastLimbs3 top thr toom3SqrThreshold a

/-- **Squaring with constants `top`, `thr`, `t3`.** -/
def sqrFastWith3 (top thr t3 : Nat) (x : Natural) : Natural :=
  ofLimbs (sqrFastLimbs3 top thr t3 x.limbs)

/-- **Squaring with constants `top`, `thr`** and the committed Toom-3 squaring threshold. -/
def sqrFastWith (top thr : Nat) (x : Natural) : Natural :=
  sqrFastWith3 top thr toom3SqrThreshold x

/-- **Squaring** (Toom-3 and Karatsuba squaring in a work buffer from `sqrBufferThreshold` limbs,
recursion thresholds `karatsubaSqrThreshold`, `toom3SqrThreshold`; lane M's schoolbook below). -/
def sqrFast (x : Natural) : Natural := sqrFastWith sqrBufferThreshold karatsubaSqrThreshold x

end IxMP.Natural

import IxMP.Nat.Mul
import IxMP.Mpn.Toom3
import IxMP.Mpn.Sqr

/-!
# Subquadratic multiplication of naturals (`IxMP.Nat.MulFast`)

`Natural.mulFast x y`: Toom-3 and Karatsuba in a work buffer (`IxMP.Mpn.mulTW`) from
`mulBufferThreshold` limbs in the shorter operand, lane M's schoolbook `mulLimbs` below;
`Natural.sqrFast x` likewise with the squarings (`IxMP.Mpn.sqrKW`). Proved in
`IxMP.Nat.Proof.MulFast` (`toNat_mulFast : (mulFast x y).toNat = x.toNat * y.toNat`, `toNat_sqrFast`, no
side condition), for every value of the constants (`mulFastWith3 top thr t3`, `mulFastWith top thr`,
`sqrFastWith top thr`).

**The constants.** `top` decides whether the work buffer is used at all (below it, lane M's rows over
the operands themselves, which need no setup); `thr` is the Karatsuba recursion's threshold inside
the buffer (`mulTW`, `sqrKW`), `t3` the Toom-3 one (`mulTW`). `top` and `thr` differ because building
and popping the buffer costs about `16 n` array operations per product, which only pays from a larger
size than one Karatsuba level does (lane A's scan, `notes/algs.md`). Every value of each is correct.

**The work buffer.** One fresh array `w` of `7n + 2m` limbs for `n ≥ m` limbs of operands:
`w[0, n + m)` the product, `w[n + m, n)` a copy of `a`, `w[2n + m, m)` a copy of `b`, and `w[2n + 2m, 5n)`
scratch (enough for every Karatsuba node: about `4n` limbs); from `t3` limbs of `b`, three more copies
of `a` (`toomBuffer`, scratch `8n`, enough for Toom-3 nodes over Toom-3 nodes: about `6.5n`). A node that
finds too little scratch falls back (Toom-3 to Karatsuba, Karatsuba to the schoolbook product), so the
size matters for speed only. The buffer is filled by pushing the operands' limbs (never literals: lane
S's R5); the operands are only read (R8). At the end the buffer is popped down to the product's `n + m`
limbs and normalized.
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- The committed Karatsuba threshold inside the work buffer (limbs of the shorter operand of a node).
Every value is correct. -/
def karatsubaThreshold : Nat := 24

/-- The committed size (limbs of the shorter operand) from which a product uses the work buffer.
Every value is correct. -/
def mulBufferThreshold : Nat := 48

/-- The work buffer of a product `a * b`: `a ++ b` (the product's room), `a`, `b`, then `a` five times
(scratch). -/
def workBuffer (a b : Array UInt64) : Array UInt64 :=
  let w := Array.emptyWithCapacity (7 * a.size + 2 * b.size)
  let w := appendFrom (appendFrom w a 0) b 0
  let w := appendFrom (appendFrom w a 0) b 0
  appendFrom (appendFrom (appendFrom (appendFrom (appendFrom w a 0) a 0) a 0) a 0) a 0

/-- The committed Toom-3 threshold inside the work buffer (limbs of the shorter operand of a node).
Every value is correct. -/
def toom3Threshold : Nat := 512

/-- The work buffer of a product that may use Toom-3: `workBuffer a b` with three more copies of `a`
(`8n` limbs of scratch; a Toom-3 node needs `13⌈n/3⌉ + 13` and its sub-products about `2n` more). -/
def toomBuffer (a b : Array UInt64) : Array UInt64 :=
  appendFrom (appendFrom (appendFrom (workBuffer a b) a 0) a 0) a 0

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
def karatsubaSqrThreshold : Nat := 64

/-- The committed size (limbs) from which a squaring uses the work buffer (its schoolbook squaring
computes each off-diagonal product once). Every value is correct. -/
def sqrBufferThreshold : Nat := 28

/-- **The limbs of `a²`** (`2 · a.size` limbs when `a` is not empty): the work buffer and
`sqrKW thr` from `max top 2` limbs, lane M's `mulLimbs a a` below. The work buffer is the product's
(`workBuffer a a`): `a` at `2n`, scratch from `4n`. -/
def sqrFastLimbs (top thr : Nat) (a : Array UInt64) : Array UInt64 :=
  if a.size < top || a.size < 2 then mulLimbs a a
  else popTo (Mpn.sqrKW thr (workBuffer a a) 0 (2 * a.size) a.size (4 * a.size)) (2 * a.size)

/-- **Squaring with constants `top`, `thr`.** -/
def sqrFastWith (top thr : Nat) (x : Natural) : Natural := ofLimbs (sqrFastLimbs top thr x.limbs)

/-- **Squaring** (Karatsuba squaring in a work buffer from `sqrBufferThreshold` limbs, recursion
threshold `karatsubaSqrThreshold`; lane M's schoolbook below). -/
def sqrFast (x : Natural) : Natural := sqrFastWith sqrBufferThreshold karatsubaSqrThreshold x

end IxMP.Natural

import IxMP.Nat.Mul
import IxMP.Mpn.Karatsuba
import IxMP.Mpn.Sqr

/-!
# Subquadratic multiplication of naturals (`IxMP.Nat.MulFast`)

`Natural.mulFast x y`: Karatsuba (`IxMP.Mpn.mulKW`) above `karatsubaThreshold` limbs in the shorter
operand, lane M's schoolbook `mulLimbs` below. Proved in `IxMP.Nat.Proof.MulFast`
(`toNat_mulFast : (mulFast x y).toNat = x.toNat * y.toNat`, no side condition), for every value of
the threshold (`mulFastWith thr`, `toNat_mulFastWith`).

**The work buffer.** One fresh array `w` of `7n + 2m` limbs for `n ≥ m` limbs of operands:
`w[0, n + m)` the product, `w[n + m, n)` a copy of `a`, `w[2n + m, m)` a copy of `b`, and `w[2n + 2m, 5n)`
scratch (enough for every node: about `4n` limbs; a node that finds too little falls back to the
schoolbook product, so the size matters for speed only). The buffer is filled by pushing the
operands' limbs (never literals: lane S's R5); the operands are only read (R8). At the end the buffer
is popped down to the product's `n + m` limbs and normalized.
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- The committed Karatsuba threshold (limbs of the shorter operand). Every value is correct. -/
def karatsubaThreshold : Nat := 32

/-- Pop `w` down to `k` limbs. -/
def popTo (w : Array UInt64) (k : Nat) : Array UInt64 :=
  if k < w.size then popTo w.pop k else w
termination_by w.size
decreasing_by rw [Array.size_pop]; omega

/-- The work buffer of a product `a * b`: `a ++ b` (the product's room), `a`, `b`, then `a` five times
(scratch). -/
def workBuffer (a b : Array UInt64) : Array UInt64 :=
  let w := Array.emptyWithCapacity (7 * a.size + 2 * b.size)
  let w := appendFrom (appendFrom w a 0) b 0
  let w := appendFrom (appendFrom w a 0) b 0
  appendFrom (appendFrom (appendFrom (appendFrom (appendFrom w a 0) a 0) a 0) a 0) a 0

/-- **The limbs of `a * b`** for `b.size ≤ a.size` (`a.size + b.size` limbs when `b` is not
empty), Karatsuba above `max thr 2` limbs of `b`. -/
def mulFastLimbs (thr : Nat) (a b : Array UInt64) : Array UInt64 :=
  if b.size < thr ∨ b.size < 2 then mulLimbs a b
  else
    let n := a.size
    let m := b.size
    popTo (Mpn.mulKW thr (workBuffer a b) 0 (n + m) (2 * n + m) n m (2 * n + 2 * m)) (n + m)

/-- **Multiplication with threshold `thr`** (Karatsuba above `max thr 2` limbs of the shorter operand). -/
def mulFastWith (thr : Nat) (x y : Natural) : Natural :=
  if y.limbs.size ≤ x.limbs.size then ofLimbs (mulFastLimbs thr x.limbs y.limbs)
  else ofLimbs (mulFastLimbs thr y.limbs x.limbs)

/-- **Multiplication** (Karatsuba above `karatsubaThreshold` limbs of the shorter operand). -/
def mulFast (x y : Natural) : Natural := mulFastWith karatsubaThreshold x y

/-! ## Squaring -/

/-- The committed Karatsuba squaring threshold (limbs). Every value is correct. -/
def karatsubaSqrThreshold : Nat := 32

/-- **The limbs of `a²`** (`2 · a.size` limbs when `a` is not empty): Karatsuba squaring above
`max thr 2` limbs, schoolbook squaring in the work buffer below; lane M's `mulLimbs` for fewer than
two limbs. The work buffer is the product's (`workBuffer a a`): `a` at `2n`, scratch from `4n`. -/
def sqrFastLimbs (thr : Nat) (a : Array UInt64) : Array UInt64 :=
  if a.size < 2 then mulLimbs a a
  else popTo (Mpn.sqrKW thr (workBuffer a a) 0 (2 * a.size) a.size (4 * a.size)) (2 * a.size)

/-- **Squaring with threshold `thr`.** -/
def sqrFastWith (thr : Nat) (x : Natural) : Natural := ofLimbs (sqrFastLimbs thr x.limbs)

/-- **Squaring** (Karatsuba squaring above `karatsubaSqrThreshold` limbs). -/
def sqrFast (x : Natural) : Natural := sqrFastWith karatsubaSqrThreshold x

end IxMP.Natural

import IxMP.Nat.Mul
import IxMP.Nat.Bits
import IxMP.Mpn.Toom3
import IxMP.Mpn.Toom4
import IxMP.Mpn.NttMul
import IxMP.Mpn.Sqr

/-!
# Subquadratic multiplication of naturals (`IxMP.Nat.MulFast`)

Dispatch ladder (proved unconditionally for every threshold value in `IxMP.Nat.Proof.MulFast`):
* `b.size = 0` → empty;
* `b.size = 1` → single-pass `Mpn.mul1Push` (`0 → empty`, `1 → a`, zero pre-fill copy);
* `b.size < top` → `mulLimbs` (4-row fused `addMul4Row` schoolbook);
* `top ≤ b.size < t3` → `mulTW` (Karatsuba + schoolbook) in `workBuffer` (`7n + 2m`);
* `t3 ≤ b.size < t4` → `mulTW` (Toom-3 + Karatsuba) in `toomBuffer` (`10n + 2m`);
* `t4 ≤ b.size < nttMulThreshold` → `mulT4W` (Toom-4 + Toom-3 + Karatsuba) in `toom4Buffer` (`12n + 2m`);
* `nttMulThreshold ≤ b.size` and `canNttMul a.size b.size` → exact 3-prime NTT `Mpn.nttMulLimbs`
  (`Mpn.nttSqrLimbs` for squaring!).

All work buffers allocate `Array.emptyWithCapacity cap` once, zero-fill with `zeroPush` (computed
zero, rule R5), and copy each operand **once** (eliminating the legacy `8× appendFrom w a 0` bug).
Equal-size operands above `t3` check `eqLimbs` in O(1) mismatch / O(n) match and route `a * a` to
the faster squaring path.
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- The committed Karatsuba threshold inside the work buffer (limbs of the shorter operand). -/
def karatsubaThreshold : Nat := 28

/-- The committed size (limbs of the shorter operand) from which a product uses the work buffer. -/
def mulBufferThreshold : Nat := 32

/-- The committed Toom-3 threshold inside the work buffer (limbs of the shorter operand). -/
def toom3Threshold : Nat := 192

/-- The committed Toom-4 threshold inside the work buffer (limbs of the shorter operand). -/
def toom4Threshold : Nat := 1024

/-- Power-of-two utilization guard for 3-prime NTT dispatch (`m ≤ n`): uses NTT unconditionally
from `Mpn.nttMulThreshold` (`256`), and also routes well-packed `N = 512` (`m ≥ 192, n + m ≤ 512`)
sizes directly to L1-cache NTT without 2× padding cliffs. -/
def useNttMul (n m : Nat) : Bool :=
  (Mpn.nttMulThreshold ≤ m || (192 ≤ m && n + m ≤ 512)) &&
    Mpn.canNttMul n m

/-- Single-reservation work buffer for `a * b`: `n + m` zeroed output limbs, **one** copy of `a`,
**one** copy of `b`, and `cap - (2n + 2m)` zeroed scratch limbs (zero reallocation, zero redundant
operand copies). -/
def workBufferWith (cap : Nat) (a b : Array UInt64) : Array UInt64 :=
  let z : UInt64 := UInt64.ofNat cap - UInt64.ofNat cap
  let w := zeroPush (Array.emptyWithCapacity cap) z (a.size + b.size)
  let w := appendFrom w a 0
  let w := appendFrom w b 0
  zeroPush w z (cap - (2 * a.size + 2 * b.size))

/-- The Karatsuba work buffer of `a * b`: `7n + 2m` limbs (`5n` scratch). -/
def workBuffer (a b : Array UInt64) : Array UInt64 :=
  workBufferWith (7 * a.size + 2 * b.size) a b

/-- The Toom-3 work buffer of `a * b`: `10n + 2m` limbs (`8n` scratch). -/
def toomBuffer (a b : Array UInt64) : Array UInt64 :=
  workBufferWith (10 * a.size + 2 * b.size) a b

/-- The Toom-4 work buffer of `a * b`: `12n + 2m` limbs (`10n` scratch). -/
def toom4Buffer (a b : Array UInt64) : Array UInt64 :=
  workBufferWith (12 * a.size + 2 * b.size) a b

/-- Structural loop checking limb-by-limb equality of equal-length arrays (uses `UInt64`
decidable equality directly so no `toNat` boxing or `LawfulBEq` instance is pulled in). -/
def eqLimbsLoop (a b : Array UInt64) (i : Nat) : Bool :=
  if h1 : i < a.size then
    if h2 : i < b.size then
      if a[i] = b[i] then eqLimbsLoop a b (i + 1) else false
    else false
  else true
termination_by a.size - i

/-- Check whether two limb arrays are identical (`a.size == b.size` and elementwise equal). -/
def eqLimbs (a b : Array UInt64) : Bool :=
  if a.size == b.size then eqLimbsLoop a b 0 else false

/-- **The limbs of `a * b`** for `b.size ≤ a.size` with Toom-3 (kept for API compatibility). -/
def mulFastLimbs3 (top thr t3 : Nat) (a b : Array UInt64) : Array UInt64 :=
  if hb0 : b.size = 0 then Array.emptyWithCapacity 0
  else if hb1 : b.size = 1 then
    let m := b[0]'(by omega)
    if m = 0 then Array.emptyWithCapacity 0
    else if m = 1 then a
    else Mpn.mul1Push a m
  else if b.size < top || b.size < 2 then mulLimbs a b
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

/-! ## Squaring -/

/-- The committed Karatsuba squaring threshold inside the work buffer (limbs). -/
def karatsubaSqrThreshold : Nat := 40

/-- The committed size (limbs) from which a squaring uses the work buffer. -/
def sqrBufferThreshold : Nat := 28

/-- The committed Toom-3 squaring threshold inside the work buffer (limbs). -/
def toom3SqrThreshold : Nat := 192

/-- The committed Toom-4 squaring threshold inside the work buffer (limbs). -/
def toom4SqrThreshold : Nat := 1024

/-- Single-reservation work buffer for `a²`: `2n` zeroed output limbs, **one** copy of `a`, and
`cap - 3n` zeroed scratch limbs (zero reallocation, zero redundant operand copies). -/
def sqrBufferWith (cap : Nat) (a : Array UInt64) : Array UInt64 :=
  let z : UInt64 := UInt64.ofNat cap - UInt64.ofNat cap
  let w := zeroPush (Array.emptyWithCapacity cap) z (2 * a.size)
  let w := appendFrom w a 0
  zeroPush w z (cap - 3 * a.size)

/-- The Karatsuba squaring buffer of `a`: `8n` limbs (`5n` scratch). -/
def sqrBuffer (a : Array UInt64) : Array UInt64 :=
  sqrBufferWith (8 * a.size) a

/-- The Toom-3 squaring buffer of `a`: `10n` limbs (`7n` scratch). -/
def toomSqrBuffer (a : Array UInt64) : Array UInt64 :=
  sqrBufferWith (10 * a.size) a

/-- The Toom-4 squaring buffer of `a`: `10n` limbs (`7n` scratch). -/
def toom4SqrBuffer (a : Array UInt64) : Array UInt64 :=
  sqrBufferWith (10 * a.size) a

/-- **The limbs of `a²`** with Toom-3 (kept for API compatibility). -/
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

/-- **Squaring with constants `top`, `thr`.** -/
def sqrFastWith (top thr : Nat) (x : Natural) : Natural :=
  sqrFastWith3 top thr toom3SqrThreshold x

/-- **The limbs of `a²`** dispatching schoolbook → Karatsuba → Toom-3 → Toom-4 → 3-prime NTT. -/
def sqrFastLimbs4 (top thr t3 t4 : Nat) (a : Array UInt64) : Array UInt64 :=
  if a.size < top || a.size < 2 then mulLimbs a a
  else if useNttMul a.size a.size then
    Mpn.nttSqrLimbs a
  else if a.size < t3 then
    popTo (Mpn.sqrTW thr t3 (sqrBuffer a) 0 (2 * a.size) a.size (3 * a.size)) (2 * a.size)
  else if a.size < t4 then
    popTo (Mpn.sqrTW thr t3 (toomSqrBuffer a) 0 (2 * a.size) a.size (3 * a.size)) (2 * a.size)
  else
    popTo (Mpn.sqrT4W thr t3 t4 (toom4SqrBuffer a) 0 (2 * a.size) a.size (3 * a.size)) (2 * a.size)

/-- **The limbs of `a * b`** for `b.size ≤ a.size`, dispatching single-limb `mul1Push` →
2-row schoolbook → Karatsuba → Toom-3 → Toom-4 → exact 3-prime NTT. -/
def mulFastLimbs4 (top thr t3 t4 : Nat) (a b : Array UInt64) : Array UInt64 :=
  if hb0 : b.size = 0 then Array.emptyWithCapacity 0
  else if hb1 : b.size = 1 then
    let m := b[0]'(by omega)
    if m = 0 then Array.emptyWithCapacity 0
    else if m = 1 then a
    else Mpn.mul1Push a m
  else if b.size < top || b.size < 2 then mulLimbs a b
  else
    let n := a.size
    let m := b.size
    if useNttMul n m then
      Mpn.nttMulLimbs a b
    else if m < t3 then
      popTo (Mpn.mulTW thr t3 (workBuffer a b) 0 (n + m) (2 * n + m) n m (2 * n + 2 * m)) (n + m)
    else if m < t4 then
      popTo (Mpn.mulTW thr t3 (toomBuffer a b) 0 (n + m) (2 * n + m) n m (2 * n + 2 * m)) (n + m)
    else
      popTo (Mpn.mulT4W thr t3 t4 (toom4Buffer a b) 0 (n + m) (2 * n + m) n m (2 * n + 2 * m)) (n + m)

/-- **Multiplication with constants `top`, `thr`, `t3`, `t4`** (the shorter operand first;
equal operands above `sqrBufferThreshold` take the squaring path). -/
def mulFastWith4 (top thr t3 t4 : Nat) (x y : Natural) : Natural :=
  if y.limbs.size = x.limbs.size && sqrBufferThreshold ≤ x.limbs.size && eqLimbs x.limbs y.limbs then
    ofLimbs (sqrFastLimbs4 sqrBufferThreshold karatsubaSqrThreshold toom3SqrThreshold toom4SqrThreshold x.limbs)
  else if y.limbs.size ≤ x.limbs.size then
    ofLimbs (mulFastLimbs4 top thr t3 t4 x.limbs y.limbs)
  else
    ofLimbs (mulFastLimbs4 top thr t3 t4 y.limbs x.limbs)

/-- **Squaring** (schoolbook → Karatsuba → Toom-3 → Toom-4 → 3-prime NTT). -/
def sqrFast (x : Natural) : Natural :=
  ofLimbs (sqrFastLimbs4 sqrBufferThreshold karatsubaSqrThreshold toom3SqrThreshold toom4SqrThreshold x.limbs)

/-- **Multiplication** (`mulFast`: single-limb → 4-row schoolbook → Karatsuba → Toom-3 → Toom-4
→ 3-prime NTT). -/
def mulFast (x y : Natural) : Natural :=
  mulFastWith4 mulBufferThreshold karatsubaThreshold toom3Threshold toom4Threshold x y

/-- **Multiplication** (`mulFast`). -/
def mul (x y : Natural) : Natural := mulFast x y

instance : Mul Natural := ⟨mul⟩

end IxMP.Natural

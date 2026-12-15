import IxMP.Word

/-!
# Constant-time fixed-width limb arithmetic (`IxMP.Fixed.Ops`)

Pure-Lean constant-time unsigned arithmetic for fixed limb widths (`U128`, `U256`, `U384`, `U512`)
represented as flat `UInt64` structures in little-endian limb order.

Every secret-bearing operation is strictly branchless (bitwise and arithmetic `UInt64` operations
only, with zero secret-dependent `if`/`match` branches and zero secret-indexed memory accesses):

* Word-level constant-time masks and comparisons: `ctMask`, `ctMaskBit`, `ctSelectU64`, `ctSwapU64`,
  `ctEqU64`, `ctLtU64`, `adcU64`, `sbbU64`, `macU64`.
* Fixed-limb arithmetic across `U128`, `U256`, `U384`, `U512`: `addWithCarry`, `subWithBorrow`,
  `ctSelect`, `ctSwap`, `ctEq`, `ctLt`, `addMod`, `subMod`.
* Schoolbook widening multiplication: `U128.mul` (`U128 × U128 → U256`) and `U256.mul`
  (`U256 × U256 → U512`).
* Constant-time 256-bit Montgomery reduction and CIOS multiplication: `montN0`, `montReduce256`,
  `montMul256`, `toMont256`, `fromMont256`.
* Constant-time 256-bit Barrett reduction: `barrettMu256`, `barrettReduce256`.
-/

set_option autoImplicit false

namespace IxMP.Fixed

/-! ## Branchless word-level constant-time primitives -/

/-- The all-ones 64-bit mask (`2^64 - 1`). -/
@[inline] def ctAllOnes : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- Convert a `Bool` to a full-width mask (`0` for `false`, `0xFFFFFFFFFFFFFFFF` for `true`). -/
@[inline] def ctMask (b : Bool) : UInt64 := 0 - b.toUInt64

/-- Convert the low bit (`0` or `1`) of a word to a full-width mask (`0` or `0xFFFFFFFFFFFFFFFF`). -/
@[inline] def ctMaskBit (bit : UInt64) : UInt64 := 0 - (bit &&& 1)

/-- Return `1` if `x ≠ 0` and `0` if `x = 0`, using pure bitwise and arithmetic ops. -/
@[inline] def ctIsNonZeroBit (x : UInt64) : UInt64 := (x ||| (0 - x)) >>> 63

/-- Return `0xFFFFFFFFFFFFFFFF` if `x ≠ 0` and `0` if `x = 0`. -/
@[inline] def ctIsNonZeroMask (x : UInt64) : UInt64 := 0 - ctIsNonZeroBit x

/-- Return `0xFFFFFFFFFFFFFFFF` if `x = 0` and `0` if `x ≠ 0`. -/
@[inline] def ctIsZeroMask (x : UInt64) : UInt64 := ctIsNonZeroBit x - 1

/-- Constant-time word selection: returns `a` when `mask = ctAllOnes` and `b` when `mask = 0`. -/
@[inline] def ctSelectU64 (mask a b : UInt64) : UInt64 := b ^^^ ((a ^^^ b) &&& mask)

/-- Constant-time conditional word swap: returns `(b, a)` when `mask = ctAllOnes` and `(a, b)` when `mask = 0`. -/
@[inline] def ctSwapU64 (mask a b : UInt64) : UInt64 × UInt64 :=
  let diff := (a ^^^ b) &&& mask
  (a ^^^ diff, b ^^^ diff)

/-- Constant-time word equality mask: `ctAllOnes` iff `a = b`, else `0`. -/
@[inline] def ctEqU64 (a b : UInt64) : UInt64 := ctIsZeroMask (a ^^^ b)

/-- Constant-time unsigned less-than bit: `1` iff `a < b`, else `0`. -/
@[inline] def ctLtBitU64 (a b : UInt64) : UInt64 :=
  IxMP.Word.subBorrowOut a b 0

/-- Constant-time unsigned less-than mask: `ctAllOnes` iff `a < b`, else `0`. -/
@[inline] def ctLtU64 (a b : UInt64) : UInt64 := 0 - ctLtBitU64 a b

/-- Branchless 64-bit add-with-carry for an already-boolean carry-in (`cin ∈ {0, 1}`):
returns `(sum, carryOut)` where `carryOut ∈ {0, 1}` via hardware `addCarryLo`/`addCarryOut`. -/
@[inline] def adcU64Bit (a b cin : UInt64) : UInt64 × UInt64 :=
  let s := IxMP.Word.addCarryLo a b cin
  let co := IxMP.Word.addCarryOut a b cin
  (s, co)

/-- Branchless 64-bit subtract-with-borrow for an already-boolean borrow-in (`bin ∈ {0, 1}`):
returns `(diff, borrowOut)` where `borrowOut ∈ {0, 1}` via hardware
`subBorrowLo`/`subBorrowOut`. -/
@[inline] def sbbU64Bit (a b bin : UInt64) : UInt64 × UInt64 :=
  let d := IxMP.Word.subBorrowLo a b bin
  let bo := IxMP.Word.subBorrowOut a b bin
  (d, bo)

/-- Branchless 64-bit add-with-carry: returns `(sum, carryOut)` where `carryOut ∈ {0, 1}`
and the low bit of `cin` is used as the carry-in. -/
@[inline] def adcU64 (a b cin : UInt64) : UInt64 × UInt64 :=
  let c := cin &&& 1
  let s := IxMP.Word.addCarryLo a b c
  let co := IxMP.Word.addCarryOut a b c
  (s, co)

/-- Branchless 64-bit subtract-with-borrow: returns `(diff, borrowOut)` where `borrowOut ∈ {0, 1}`
and the low bit of `bin` is used as the borrow-in. -/
@[inline] def sbbU64 (a b bin : UInt64) : UInt64 × UInt64 :=
  let b0 := bin &&& 1
  let d := IxMP.Word.subBorrowLo a b b0
  let bo := IxMP.Word.subBorrowOut a b b0
  (d, bo)

/-- Branchless 64-bit multiply-accumulate `acc + a * b + cin`: returns `(lo, hi)` with
`lo + hi * 2^64 = acc + a * b + cin` (never overflows `2^128`), structured so the LIR GVN
pass fuses the wide product and both carry-adds into one `mulAddCarry64`. -/
@[inline] def macU64 (acc a b cin : UInt64) : UInt64 × UInt64 :=
  let hiP := IxMP.Word.mulWideHi a b
  let loP := IxMP.Word.mulWideLo a b
  let s1 := IxMP.Word.addCarryLo loP acc 0
  let c1 := IxMP.Word.addCarryOut loP acc 0
  let lo := IxMP.Word.addCarryLo s1 cin 0
  let c2 := IxMP.Word.addCarryOut s1 cin 0
  (lo, hiP + c1 + c2)

/-! ## Fixed-width unsigned limb structures -/

/-- Fixed 128-bit unsigned integer (2 × `UInt64`, little-endian). -/
structure U128 where
  l0 : UInt64
  l1 : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Fixed 256-bit unsigned integer (4 × `UInt64`, little-endian). -/
structure U256 where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Fixed 384-bit unsigned integer (6 × `UInt64`, little-endian). -/
structure U384 where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64
  l4 : UInt64
  l5 : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Fixed 512-bit unsigned integer (8 × `UInt64`, little-endian). -/
structure U512 where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64
  l4 : UInt64
  l5 : UInt64
  l6 : UInt64
  l7 : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Internal 320-bit unsigned integer (5 × `UInt64`, little-endian) used by Barrett reduction. -/
structure Limbs5 where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64
  l4 : UInt64
  deriving DecidableEq, Repr, Inhabited

/-! ## `U128` operations -/

namespace U128

def zero : U128 := ⟨0, 0⟩
def one : U128 := ⟨1, 0⟩
def maxVal : U128 := ⟨ctAllOnes, ctAllOnes⟩

def toNat (x : U128) : Nat :=
  x.l0.toNat + x.l1.toNat * 2 ^ 64

def ofNat (n : Nat) : U128 :=
  ⟨UInt64.ofNat n, UInt64.ofNat (n / 2 ^ 64)⟩

def addWithCarry (a b : U128) (cin : UInt64) : U128 × UInt64 :=
  let (r0, c0) := adcU64 a.l0 b.l0 cin
  let (r1, c1) := adcU64Bit a.l1 b.l1 c0
  (⟨r0, r1⟩, c1)

def subWithBorrow (a b : U128) (bin : UInt64) : U128 × UInt64 :=
  let (r0, b0) := sbbU64 a.l0 b.l0 bin
  let (r1, b1) := sbbU64Bit a.l1 b.l1 b0
  (⟨r0, r1⟩, b1)

def ctSelect (mask : UInt64) (a b : U128) : U128 :=
  ⟨ctSelectU64 mask a.l0 b.l0, ctSelectU64 mask a.l1 b.l1⟩

def ctSwap (mask : UInt64) (a b : U128) : U128 × U128 :=
  let (x0, y0) := ctSwapU64 mask a.l0 b.l0
  let (x1, y1) := ctSwapU64 mask a.l1 b.l1
  (⟨x0, x1⟩, ⟨y0, y1⟩)

def ctEq (a b : U128) : UInt64 :=
  ctIsZeroMask ((a.l0 ^^^ b.l0) ||| (a.l1 ^^^ b.l1))

def ctLt (a b : U128) : UInt64 :=
  0 - (subWithBorrow a b 0).2

def addMod (a b m : U128) : U128 :=
  let (s, carry) := addWithCarry a b 0
  let (d, borrow) := subWithBorrow s m 0
  let useS := (0 - borrow) &&& (carry - 1)
  ctSelect useS s d

def subMod (a b m : U128) : U128 :=
  let (d, borrow) := subWithBorrow a b 0
  let (dPlusM, _) := addWithCarry d m 0
  ctSelect (0 - borrow) dPlusM d

/-- Schoolbook widening multiplication `U128 × U128 → U256`. -/
def mul (a b : U128) : U256 :=
  let (r0, c0) := macU64 0 a.l0 b.l0 0
  let (t1, t2) := macU64 0 a.l0 b.l1 c0
  let (r1, c1) := macU64 t1 a.l1 b.l0 0
  let (r2, r3) := macU64 t2 a.l1 b.l1 c1
  ⟨r0, r1, r2, r3⟩

end U128

/-! ## `U256` operations -/

namespace U256

def zero : U256 := ⟨0, 0, 0, 0⟩
def one : U256 := ⟨1, 0, 0, 0⟩
def maxVal : U256 := ⟨ctAllOnes, ctAllOnes, ctAllOnes, ctAllOnes⟩

def toNat (x : U256) : Nat :=
  x.l0.toNat + x.l1.toNat * 2 ^ 64 + x.l2.toNat * 2 ^ 128 + x.l3.toNat * 2 ^ 192

def ofNat (n : Nat) : U256 :=
  ⟨UInt64.ofNat n,
   UInt64.ofNat (n / 2 ^ 64),
   UInt64.ofNat (n / 2 ^ 128),
   UInt64.ofNat (n / 2 ^ 192)⟩

def addWithCarry (a b : U256) (cin : UInt64) : U256 × UInt64 :=
  let (r0, c0) := adcU64 a.l0 b.l0 cin
  let (r1, c1) := adcU64Bit a.l1 b.l1 c0
  let (r2, c2) := adcU64Bit a.l2 b.l2 c1
  let (r3, c3) := adcU64Bit a.l3 b.l3 c2
  (⟨r0, r1, r2, r3⟩, c3)

def subWithBorrow (a b : U256) (bin : UInt64) : U256 × UInt64 :=
  let (r0, b0) := sbbU64 a.l0 b.l0 bin
  let (r1, b1) := sbbU64Bit a.l1 b.l1 b0
  let (r2, b2) := sbbU64Bit a.l2 b.l2 b1
  let (r3, b3) := sbbU64Bit a.l3 b.l3 b2
  (⟨r0, r1, r2, r3⟩, b3)

def ctSelect (mask : UInt64) (a b : U256) : U256 :=
  ⟨ctSelectU64 mask a.l0 b.l0,
   ctSelectU64 mask a.l1 b.l1,
   ctSelectU64 mask a.l2 b.l2,
   ctSelectU64 mask a.l3 b.l3⟩

def ctSwap (mask : UInt64) (a b : U256) : U256 × U256 :=
  let (x0, y0) := ctSwapU64 mask a.l0 b.l0
  let (x1, y1) := ctSwapU64 mask a.l1 b.l1
  let (x2, y2) := ctSwapU64 mask a.l2 b.l2
  let (x3, y3) := ctSwapU64 mask a.l3 b.l3
  (⟨x0, x1, x2, x3⟩, ⟨y0, y1, y2, y3⟩)

def ctEq (a b : U256) : UInt64 :=
  ctIsZeroMask ((a.l0 ^^^ b.l0) ||| (a.l1 ^^^ b.l1) ||| (a.l2 ^^^ b.l2) ||| (a.l3 ^^^ b.l3))

def ctLt (a b : U256) : UInt64 :=
  0 - (subWithBorrow a b 0).2

def addMod (a b m : U256) : U256 :=
  let (s, carry) := addWithCarry a b 0
  let (d, borrow) := subWithBorrow s m 0
  let useS := (0 - borrow) &&& (carry - 1)
  ctSelect useS s d

def subMod (a b m : U256) : U256 :=
  let (d, borrow) := subWithBorrow a b 0
  let (dPlusM, _) := addWithCarry d m 0
  ctSelect (0 - borrow) dPlusM d

/-- One multiply-accumulate row: `(acc0..acc3) + ai * b` as 5 limbs `(r0..r4)`. -/
def mulRow4 (acc0 acc1 acc2 acc3 ai : UInt64) (b : U256) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let (r0, c0) := macU64 acc0 ai b.l0 0
  let (r1, c1) := macU64 acc1 ai b.l1 c0
  let (r2, c2) := macU64 acc2 ai b.l2 c1
  let (r3, r4) := macU64 acc3 ai b.l3 c2
  (r0, r1, r2, r3, r4)

/-- Schoolbook widening multiplication `U256 × U256 → U512`. -/
def mul (a b : U256) : U512 :=
  let (r0, t1, t2, t3, t4) := mulRow4 0 0 0 0 a.l0 b
  let (r1, t2, t3, t4, t5) := mulRow4 t1 t2 t3 t4 a.l1 b
  let (r2, t3, t4, t5, t6) := mulRow4 t2 t3 t4 t5 a.l2 b
  let (r3, r4, r5, r6, r7) := mulRow4 t3 t4 t5 t6 a.l3 b
  ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩

/-- Off-diagonal upper triangle of `a * a`: returns `t : U384` with
`t.toNat = a0*a1 + a0*a2*2^64 + (a0*a3 + a1*a2)*2^128 + a1*a3*2^192 + a2*a3*2^256`. -/
@[inline] def sqrOffDiag (a : U256) : U384 :=
  let (t1, c0) := macU64 0 a.l0 a.l1 0
  let (t2, c1) := macU64 0 a.l0 a.l2 c0
  let (t3, t4) := macU64 0 a.l0 a.l3 c1
  let (t3, c2) := macU64 t3 a.l1 a.l2 0
  let (t4, t5) := macU64 t4 a.l1 a.l3 c2
  let (t5, t6) := macU64 t5 a.l2 a.l3 0
  ⟨t1, t2, t3, t4, t5, t6⟩

/-- Double a 6-limb value `t : U384` via a hardware carry chain, returning `(lo, carryOut)`. -/
@[inline] def sqrDouble (t : U384) : U384 × UInt64 :=
  let (d0, c0) := adcU64Bit t.l0 t.l0 0
  let (d1, c1) := adcU64Bit t.l1 t.l1 c0
  let (d2, c2) := adcU64Bit t.l2 t.l2 c1
  let (d3, c3) := adcU64Bit t.l3 t.l3 c2
  let (d4, c4) := adcU64Bit t.l4 t.l4 c3
  let (d5, c5) := adcU64Bit t.l5 t.l5 c4
  (⟨d0, d1, d2, d3, d4, d5⟩, c5)

/-- Add the 4 diagonal squares `a_i^2` into the doubled off-diagonal sum `(d, d7)`. -/
@[inline] def sqrAddDiag (a : U256) (d : U384) (d7 : UInt64) : U512 :=
  let (r0, k0) := macU64 0 a.l0 a.l0 0
  let (r1, k1) := adcU64Bit d.l0 k0 0
  let (r2, k2) := macU64 d.l1 a.l1 a.l1 k1
  let (r3, k3) := adcU64Bit d.l2 k2 0
  let (r4, k4) := macU64 d.l3 a.l2 a.l2 k3
  let (r5, k5) := adcU64Bit d.l4 k4 0
  let (r6, k6) := macU64 d.l5 a.l3 a.l3 k5
  ⟨r0, r1, r2, r3, r4, r5, r6, d7 + k6⟩

/-- Dedicated 10-multiply widening squaring `U256 → U512`:
accumulates the 6 off-diagonal products `a_i * a_j` (`i < j`), doubles them via a carry chain,
then adds the 4 diagonal squares `a_i * a_i`. -/
def sqr (a : U256) : U512 :=
  let (d, d7) := sqrDouble (sqrOffDiag a)
  sqrAddDiag a d d7

end U256

/-! ## `U384` operations -/

namespace U384

def zero : U384 := ⟨0, 0, 0, 0, 0, 0⟩
def one : U384 := ⟨1, 0, 0, 0, 0, 0⟩
def maxVal : U384 := ⟨ctAllOnes, ctAllOnes, ctAllOnes, ctAllOnes, ctAllOnes, ctAllOnes⟩

def toNat (x : U384) : Nat :=
  x.l0.toNat +
  x.l1.toNat * 2 ^ 64 +
  x.l2.toNat * 2 ^ 128 +
  x.l3.toNat * 2 ^ 192 +
  x.l4.toNat * 2 ^ 256 +
  x.l5.toNat * 2 ^ 320

def ofNat (n : Nat) : U384 :=
  ⟨UInt64.ofNat n,
   UInt64.ofNat (n / 2 ^ 64),
   UInt64.ofNat (n / 2 ^ 128),
   UInt64.ofNat (n / 2 ^ 192),
   UInt64.ofNat (n / 2 ^ 256),
   UInt64.ofNat (n / 2 ^ 320)⟩

def addWithCarry (a b : U384) (cin : UInt64) : U384 × UInt64 :=
  let (r0, c0) := adcU64 a.l0 b.l0 cin
  let (r1, c1) := adcU64Bit a.l1 b.l1 c0
  let (r2, c2) := adcU64Bit a.l2 b.l2 c1
  let (r3, c3) := adcU64Bit a.l3 b.l3 c2
  let (r4, c4) := adcU64Bit a.l4 b.l4 c3
  let (r5, c5) := adcU64Bit a.l5 b.l5 c4
  (⟨r0, r1, r2, r3, r4, r5⟩, c5)

def subWithBorrow (a b : U384) (bin : UInt64) : U384 × UInt64 :=
  let (r0, b0) := sbbU64 a.l0 b.l0 bin
  let (r1, b1) := sbbU64Bit a.l1 b.l1 b0
  let (r2, b2) := sbbU64Bit a.l2 b.l2 b1
  let (r3, b3) := sbbU64Bit a.l3 b.l3 b2
  let (r4, b4) := sbbU64Bit a.l4 b.l4 b3
  let (r5, b5) := sbbU64Bit a.l5 b.l5 b4
  (⟨r0, r1, r2, r3, r4, r5⟩, b5)

def ctSelect (mask : UInt64) (a b : U384) : U384 :=
  ⟨ctSelectU64 mask a.l0 b.l0,
   ctSelectU64 mask a.l1 b.l1,
   ctSelectU64 mask a.l2 b.l2,
   ctSelectU64 mask a.l3 b.l3,
   ctSelectU64 mask a.l4 b.l4,
   ctSelectU64 mask a.l5 b.l5⟩

def ctSwap (mask : UInt64) (a b : U384) : U384 × U384 :=
  let (x0, y0) := ctSwapU64 mask a.l0 b.l0
  let (x1, y1) := ctSwapU64 mask a.l1 b.l1
  let (x2, y2) := ctSwapU64 mask a.l2 b.l2
  let (x3, y3) := ctSwapU64 mask a.l3 b.l3
  let (x4, y4) := ctSwapU64 mask a.l4 b.l4
  let (x5, y5) := ctSwapU64 mask a.l5 b.l5
  (⟨x0, x1, x2, x3, x4, x5⟩, ⟨y0, y1, y2, y3, y4, y5⟩)

def ctEq (a b : U384) : UInt64 :=
  ctIsZeroMask
    ((a.l0 ^^^ b.l0) ||| (a.l1 ^^^ b.l1) ||| (a.l2 ^^^ b.l2) |||
     (a.l3 ^^^ b.l3) ||| (a.l4 ^^^ b.l4) ||| (a.l5 ^^^ b.l5))

def ctLt (a b : U384) : UInt64 :=
  0 - (subWithBorrow a b 0).2

def addMod (a b m : U384) : U384 :=
  let (s, carry) := addWithCarry a b 0
  let (d, borrow) := subWithBorrow s m 0
  let useS := (0 - borrow) &&& (carry - 1)
  ctSelect useS s d

def subMod (a b m : U384) : U384 :=
  let (d, borrow) := subWithBorrow a b 0
  let (dPlusM, _) := addWithCarry d m 0
  ctSelect (0 - borrow) dPlusM d

end U384

/-! ## `U512` operations -/

namespace U512

def zero : U512 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def one : U512 := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
def maxVal : U512 :=
  ⟨ctAllOnes, ctAllOnes, ctAllOnes, ctAllOnes, ctAllOnes, ctAllOnes, ctAllOnes, ctAllOnes⟩

def ofU256 (x : U256) : U512 :=
  ⟨x.l0, x.l1, x.l2, x.l3, 0, 0, 0, 0⟩

def toNat (x : U512) : Nat :=
  x.l0.toNat +
  x.l1.toNat * 2 ^ 64 +
  x.l2.toNat * 2 ^ 128 +
  x.l3.toNat * 2 ^ 192 +
  x.l4.toNat * 2 ^ 256 +
  x.l5.toNat * 2 ^ 320 +
  x.l6.toNat * 2 ^ 384 +
  x.l7.toNat * 2 ^ 448

def ofNat (n : Nat) : U512 :=
  ⟨UInt64.ofNat n,
   UInt64.ofNat (n / 2 ^ 64),
   UInt64.ofNat (n / 2 ^ 128),
   UInt64.ofNat (n / 2 ^ 192),
   UInt64.ofNat (n / 2 ^ 256),
   UInt64.ofNat (n / 2 ^ 320),
   UInt64.ofNat (n / 2 ^ 384),
   UInt64.ofNat (n / 2 ^ 448)⟩

def addWithCarry (a b : U512) (cin : UInt64) : U512 × UInt64 :=
  let (r0, c0) := adcU64 a.l0 b.l0 cin
  let (r1, c1) := adcU64Bit a.l1 b.l1 c0
  let (r2, c2) := adcU64Bit a.l2 b.l2 c1
  let (r3, c3) := adcU64Bit a.l3 b.l3 c2
  let (r4, c4) := adcU64Bit a.l4 b.l4 c3
  let (r5, c5) := adcU64Bit a.l5 b.l5 c4
  let (r6, c6) := adcU64Bit a.l6 b.l6 c5
  let (r7, c7) := adcU64Bit a.l7 b.l7 c6
  (⟨r0, r1, r2, r3, r4, r5, r6, r7⟩, c7)

def subWithBorrow (a b : U512) (bin : UInt64) : U512 × UInt64 :=
  let (r0, b0) := sbbU64 a.l0 b.l0 bin
  let (r1, b1) := sbbU64Bit a.l1 b.l1 b0
  let (r2, b2) := sbbU64Bit a.l2 b.l2 b1
  let (r3, b3) := sbbU64Bit a.l3 b.l3 b2
  let (r4, b4) := sbbU64Bit a.l4 b.l4 b3
  let (r5, b5) := sbbU64Bit a.l5 b.l5 b4
  let (r6, b6) := sbbU64Bit a.l6 b.l6 b5
  let (r7, b7) := sbbU64Bit a.l7 b.l7 b6
  (⟨r0, r1, r2, r3, r4, r5, r6, r7⟩, b7)

def ctSelect (mask : UInt64) (a b : U512) : U512 :=
  ⟨ctSelectU64 mask a.l0 b.l0,
   ctSelectU64 mask a.l1 b.l1,
   ctSelectU64 mask a.l2 b.l2,
   ctSelectU64 mask a.l3 b.l3,
   ctSelectU64 mask a.l4 b.l4,
   ctSelectU64 mask a.l5 b.l5,
   ctSelectU64 mask a.l6 b.l6,
   ctSelectU64 mask a.l7 b.l7⟩

def ctSwap (mask : UInt64) (a b : U512) : U512 × U512 :=
  let (x0, y0) := ctSwapU64 mask a.l0 b.l0
  let (x1, y1) := ctSwapU64 mask a.l1 b.l1
  let (x2, y2) := ctSwapU64 mask a.l2 b.l2
  let (x3, y3) := ctSwapU64 mask a.l3 b.l3
  let (x4, y4) := ctSwapU64 mask a.l4 b.l4
  let (x5, y5) := ctSwapU64 mask a.l5 b.l5
  let (x6, y6) := ctSwapU64 mask a.l6 b.l6
  let (x7, y7) := ctSwapU64 mask a.l7 b.l7
  (⟨x0, x1, x2, x3, x4, x5, x6, x7⟩, ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩)

def ctEq (a b : U512) : UInt64 :=
  ctIsZeroMask
    ((a.l0 ^^^ b.l0) ||| (a.l1 ^^^ b.l1) ||| (a.l2 ^^^ b.l2) ||| (a.l3 ^^^ b.l3) |||
     (a.l4 ^^^ b.l4) ||| (a.l5 ^^^ b.l5) ||| (a.l6 ^^^ b.l6) ||| (a.l7 ^^^ b.l7))

def ctLt (a b : U512) : UInt64 :=
  0 - (subWithBorrow a b 0).2

def addMod (a b m : U512) : U512 :=
  let (s, carry) := addWithCarry a b 0
  let (d, borrow) := subWithBorrow s m 0
  let useS := (0 - borrow) &&& (carry - 1)
  ctSelect useS s d

def subMod (a b m : U512) : U512 :=
  let (d, borrow) := subWithBorrow a b 0
  let (dPlusM, _) := addWithCarry d m 0
  ctSelect (0 - borrow) dPlusM d

end U512

/-! ## Constant-time 256-bit Montgomery multiplication and CIOS reduction -/

/-- Constant-time Newton-Raphson computation of `n0 = -m0⁻¹ mod 2^64` for odd `m0`.
Starting from `y = 1` (exact mod 2), 6 iterations reach precision `2^64`. -/
def montN0 (m0 : UInt64) : UInt64 :=
  let y1 := (1 : UInt64) * (2 - m0 * 1)
  let y2 := y1 * (2 - m0 * y1)
  let y3 := y2 * (2 - m0 * y2)
  let y4 := y3 * (2 - m0 * y3)
  let y5 := y4 * (2 - m0 * y4)
  let y6 := y5 * (2 - m0 * y5)
  0 - y6

/-- Single 64-bit Montgomery reduction step on a 5-limb window `(w0..w4)`:
adds `q * m` where `q = w0 * n0`, cancelling `w0` modulo `2^64`, and shifts right by 1 limb. -/
def montRedStep256 (w0 w1 w2 w3 w4 : UInt64) (m : U256) (n0 : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let q := w0 * n0
  let (_, c0) := macU64 w0 q m.l0 0
  let (r0, c1) := macU64 w1 q m.l1 c0
  let (r1, c2) := macU64 w2 q m.l2 c1
  let (r2, c3) := macU64 w3 q m.l3 c2
  let (r3, cout) := adcU64 w4 c3 0
  (r0, r1, r2, r3, cout)

/-- One CIOS iteration: adds `ai * b` to `(t0..t4)`, then adds `q * m` and divides by `2^64`. -/
def montCiosStep256 (t0 t1 t2 t3 t4 ai : UInt64) (b m : U256) (n0 : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let (s0, s1, s2, s3, c) := U256.mulRow4 t0 t1 t2 t3 ai b
  let (s4, s5) := adcU64 t4 c 0
  let (u0, u1, u2, u3, c2) := montRedStep256 s0 s1 s2 s3 s4 m n0
  (u0, u1, u2, u3, s5 + c2)

/-- Branchless conditional subtraction of `m` from `u + hi * 2^256` (for `hi ∈ {0, 1}`,
`u + hi * 2^256 < 2 * m`). -/
def ctCondSub256 (u : U256) (hi : UInt64) (m : U256) : U256 :=
  let (d, borrow) := U256.subWithBorrow u m 0
  let useU := (0 - borrow) &&& (hi - 1)
  U256.ctSelect useU u d

/-- Constant-time 256-bit Montgomery reduction of `x : U512` (for `x < m * 2^256`,
`(m.l0 * n0 + 1) % 2^64 = 0`): returns `r < m` with `r * 2^256 ≡ x [MOD m]`. -/
def montReduce256 (x : U512) (m : U256) (n0 : UInt64) : U256 :=
  let (a0, a1, a2, a3, c0) := montRedStep256 x.l0 x.l1 x.l2 x.l3 x.l4 m n0
  let (a4, k0) := adcU64 x.l5 c0 0
  let (a5, k1) := adcU64 x.l6 k0 0
  let (a6, a7) := adcU64 x.l7 k1 0
  let (b0, b1, b2, b3, c1) := montRedStep256 a0 a1 a2 a3 a4 m n0
  let (b4, j0) := adcU64 a5 c1 0
  let (b5, j1) := adcU64 a6 j0 0
  let b6 := a7 + j1
  let (d0, d1, d2, d3, c2) := montRedStep256 b0 b1 b2 b3 b4 m n0
  let (d4, h0) := adcU64 b5 c2 0
  let d5 := b6 + h0
  let (e0, e1, e2, e3, c3) := montRedStep256 d0 d1 d2 d3 d4 m n0
  let e4 := d5 + c3
  ctCondSub256 ⟨e0, e1, e2, e3⟩ e4 m

/-- Constant-time 256-bit CIOS Montgomery multiplication: for `b < m` and
`(m.l0 * n0 + 1) % 2^64 = 0`, returns `r < m` with `r * 2^256 ≡ a * b [MOD m]`. -/
def montMul256 (a b m : U256) (n0 : UInt64) : U256 :=
  let (t0, t1, t2, t3, t4) := montCiosStep256 0 0 0 0 0 a.l0 b m n0
  let (t0, t1, t2, t3, t4) := montCiosStep256 t0 t1 t2 t3 t4 a.l1 b m n0
  let (t0, t1, t2, t3, t4) := montCiosStep256 t0 t1 t2 t3 t4 a.l2 b m n0
  let (t0, t1, t2, t3, t4) := montCiosStep256 t0 t1 t2 t3 t4 a.l3 b m n0
  ctCondSub256 ⟨t0, t1, t2, t3⟩ t4 m

/-- Constant-time 256-bit Montgomery squaring using the 10-multiply `U256.sqr` kernel:
for `a < m` and `(m.l0 * n0 + 1) % 2^64 = 0`, returns `r < m` with
`r * 2^256 ≡ a * a [MOD m]`. -/
def montSqr256 (a m : U256) (n0 : UInt64) : U256 :=
  montReduce256 (U256.sqr a) m n0

/-- Convert `a` into Montgomery form given precomputed `r2 = 2^512 % m`. -/
def toMont256 (a r2 m : U256) (n0 : UInt64) : U256 :=
  montMul256 a r2 m n0

/-- Convert `a` out of Montgomery form (`a * 2^(-256) mod m`). -/
def fromMont256 (a m : U256) (n0 : UInt64) : U256 :=
  montMul256 a U256.one m n0

/-! ## Constant-time 256-bit Barrett reduction -/

namespace Limbs5

def toNat (x : Limbs5) : Nat :=
  x.l0.toNat +
  x.l1.toNat * 2 ^ 64 +
  x.l2.toNat * 2 ^ 128 +
  x.l3.toNat * 2 ^ 192 +
  x.l4.toNat * 2 ^ 256

def subWithBorrow (a b : Limbs5) (bin : UInt64) : Limbs5 × UInt64 :=
  let (r0, b0) := sbbU64 a.l0 b.l0 bin
  let (r1, b1) := sbbU64Bit a.l1 b.l1 b0
  let (r2, b2) := sbbU64Bit a.l2 b.l2 b1
  let (r3, b3) := sbbU64Bit a.l3 b.l3 b2
  let (r4, b4) := sbbU64Bit a.l4 b.l4 b3
  (⟨r0, r1, r2, r3, r4⟩, b4)

def ctSelect (mask : UInt64) (a b : Limbs5) : Limbs5 :=
  ⟨ctSelectU64 mask a.l0 b.l0,
   ctSelectU64 mask a.l1 b.l1,
   ctSelectU64 mask a.l2 b.l2,
   ctSelectU64 mask a.l3 b.l3,
   ctSelectU64 mask a.l4 b.l4⟩

/-- Branchless conditional subtraction of a 4-limb modulus `m` from a 5-limb accumulator `r`. -/
def ctSubIfGeU256 (r : Limbs5) (m : U256) : Limbs5 :=
  let (d, borrow) := subWithBorrow r ⟨m.l0, m.l1, m.l2, m.l3, 0⟩ 0
  ctSelect (0 - borrow) r d

end Limbs5

/-- One multiply-accumulate row `(acc0..acc5) + ai * b` for 6-limb `b : U384`, returning 7 limbs. -/
def mulRow6 (acc0 acc1 acc2 acc3 acc4 acc5 ai : UInt64) (b : U384) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let (r0, c0) := macU64 acc0 ai b.l0 0
  let (r1, c1) := macU64 acc1 ai b.l1 c0
  let (r2, c2) := macU64 acc2 ai b.l2 c1
  let (r3, c3) := macU64 acc3 ai b.l3 c2
  let (r4, c4) := macU64 acc4 ai b.l4 c3
  let (r5, r6) := macU64 acc5 ai b.l5 c4
  (r0, r1, r2, r3, r4, r5, r6)

/-- Limbs `5..9` of the 5×6-limb product `a * b` (exact `(a * b) / 2^320` whenever `a * b < 2^640`). -/
def mul5x6Top5 (a : Limbs5) (b : U384) : Limbs5 :=
  let (_, t1, t2, t3, t4, t5, t6) := mulRow6 0 0 0 0 0 0 a.l0 b
  let (_, t2, t3, t4, t5, t6, t7) := mulRow6 t1 t2 t3 t4 t5 t6 a.l1 b
  let (_, t3, t4, t5, t6, t7, t8) := mulRow6 t2 t3 t4 t5 t6 t7 a.l2 b
  let (_, t4, t5, t6, t7, t8, t9) := mulRow6 t3 t4 t5 t6 t7 t8 a.l3 b
  let (_, p5, p6, p7, p8, p9, _) := mulRow6 t4 t5 t6 t7 t8 t9 a.l4 b
  ⟨p5, p6, p7, p8, p9⟩

/-- Low 5 limbs of the 5×4-limb product `a * b` (exact `(a * b) % 2^320`). -/
def mul5x4Low5 (a : Limbs5) (b : U256) : Limbs5 :=
  let (r0, t1, t2, t3, t4) := U256.mulRow4 0 0 0 0 a.l0 b
  let (r1, c10) := macU64 t1 a.l1 b.l0 0
  let (t2, c11) := macU64 t2 a.l1 b.l1 c10
  let (t3, c12) := macU64 t3 a.l1 b.l2 c11
  let t4 := t4 + a.l1 * b.l3 + c12
  let (r2, c20) := macU64 t2 a.l2 b.l0 0
  let (t3, c21) := macU64 t3 a.l2 b.l1 c20
  let t4 := t4 + a.l2 * b.l2 + c21
  let (r3, c30) := macU64 t3 a.l3 b.l0 0
  let t4 := t4 + a.l3 * b.l1 + c30
  let r4 := t4 + a.l4 * b.l0
  ⟨r0, r1, r2, r3, r4⟩

/-- Precomputed public Barrett parameter `μ = ⌊2^512 / m⌋` for a 4-limb modulus `m ≥ 2^192`. -/
def barrettMu256 (m : U256) : U384 :=
  U384.ofNat ((2 ^ 512) / m.toNat)

/-- Constant-time 256-bit Barrett reduction: given `x : U512`, 4-limb modulus `m` (`2^192 ≤ m`),
and precomputed `mu = ⌊2^512 / m⌋`, returns `x mod m` in strictly branchless time. -/
def barrettReduce256 (x : U512) (m : U256) (mu : U384) : U256 :=
  let q1 : Limbs5 := ⟨x.l3, x.l4, x.l5, x.l6, x.l7⟩
  let q3 : Limbs5 := mul5x6Top5 q1 mu
  let r1 : Limbs5 := ⟨x.l0, x.l1, x.l2, x.l3, x.l4⟩
  let r2 : Limbs5 := mul5x4Low5 q3 m
  let (r, _) := Limbs5.subWithBorrow r1 r2 0
  let r := Limbs5.ctSubIfGeU256 r m
  let r := Limbs5.ctSubIfGeU256 r m
  ⟨r.l0, r.l1, r.l2, r.l3⟩

/-! ## Constant-time 384-bit Montgomery multiplication and CIOS reduction -/

/-- Single 64-bit Montgomery reduction step on a 7-limb window `(w, w6)`:
adds `q * m` where `q = w.l0 * n0`, cancelling `w.l0` modulo `2^64`, and shifts right by 1 limb. -/
def montRedStep384 (w : U384) (w6 : UInt64) (m : U384) (n0 : UInt64) : U384 × UInt64 :=
  let q := w.l0 * n0
  let (_, c0) := macU64 w.l0 q m.l0 0
  let (r0, c1) := macU64 w.l1 q m.l1 c0
  let (r1, c2) := macU64 w.l2 q m.l2 c1
  let (r2, c3) := macU64 w.l3 q m.l3 c2
  let (r3, c4) := macU64 w.l4 q m.l4 c3
  let (r4, c5) := macU64 w.l5 q m.l5 c4
  let (r5, cout) := adcU64 w6 c5 0
  (⟨r0, r1, r2, r3, r4, r5⟩, cout)

/-- One 384-bit CIOS iteration: adds `ai * b` to `acc`, then adds `q * m` and divides by `2^64`. -/
def montCiosStep384 (acc : U384 × UInt64) (ai : UInt64) (b m : U384) (n0 : UInt64) :
    U384 × UInt64 :=
  let (s0, s1, s2, s3, s4, s5, c) :=
    mulRow6 acc.1.l0 acc.1.l1 acc.1.l2 acc.1.l3 acc.1.l4 acc.1.l5 ai b
  let (s6, s7) := adcU64 acc.2 c 0
  let (u, c2) := montRedStep384 ⟨s0, s1, s2, s3, s4, s5⟩ s6 m n0
  (u, s7 + c2)

/-- Branchless conditional subtraction of `m` from `u + hi * 2^384` (for `hi ∈ {0, 1}`,
`u + hi * 2^384 < 2 * m`). -/
def ctCondSub384 (u : U384) (hi : UInt64) (m : U384) : U384 :=
  let (d, borrow) := U384.subWithBorrow u m 0
  let useU := (0 - borrow) &&& (hi - 1)
  U384.ctSelect useU u d

/-- Constant-time 384-bit CIOS Montgomery multiplication: for `b < m` and
`(m.l0 * n0 + 1) % 2^64 = 0`, returns `r < m` with `r * 2^384 ≡ a * b [MOD m]`. -/
def montMul384 (a b m : U384) (n0 : UInt64) : U384 :=
  let s0 := montCiosStep384 (U384.zero, 0) a.l0 b m n0
  let s1 := montCiosStep384 s0 a.l1 b m n0
  let s2 := montCiosStep384 s1 a.l2 b m n0
  let s3 := montCiosStep384 s2 a.l3 b m n0
  let s4 := montCiosStep384 s3 a.l4 b m n0
  let s5 := montCiosStep384 s4 a.l5 b m n0
  ctCondSub384 s5.1 s5.2 m

/-- Convert `a` into 384-bit Montgomery form given precomputed `r2 = 2^768 % m`. -/
def toMont384 (a r2 m : U384) (n0 : UInt64) : U384 :=
  montMul384 a r2 m n0

/-- Convert `a` out of 384-bit Montgomery form (`a * 2^(-384) mod m`). -/
def fromMont384 (a m : U384) (n0 : UInt64) : U384 :=
  montMul384 a U384.one m n0

end IxMP.Fixed

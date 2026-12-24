/-!
# `IxCC.Word.Ops`: Hardware Bit-Ops & Fixed-Width Arithmetic Library

Pure, kernel-checkable fixed-width operations on `UInt64`, `UInt32`, and `UInt16`:
- Widening multiplication (`mulHi64`, `mul128`, `mulHi32`, `mul64`),
- Multi-precision add-with-carry and sub-with-borrow (`addCarry64`, `subBorrow64`,
  `addCarry32`, `subBorrow32`),
- Bit rotations (`rotl64`, `rotr64`, `rotl32`, `rotr32`),
- Byte swaps (`bswap64`, `bswap32`, `bswap16`),
- Population counts (`popcnt64`, `popcnt32`),
- Leading and trailing zero counts (`clz64`, `ctz64`, `clz32`, `ctz32`),
- Exact signed two's-complement T-rounding division/remainder matching Lean `Init/Data/SInt`
  (`sdiv64`, `srem64`, `sdiv32`, `srem32`: `x / 0 = 0`, `MIN / -1 = MIN`),
- Wrapping and saturating arithmetic helpers.
-/

namespace IxCC.Word

/-! ## Widening Multiplication -/

/-- High 64 bits of the unsigned 128-bit product `a * b`. -/
def mulHi64 (a b : UInt64) : UInt64 :=
  UInt64.ofNat ((a.toNat * b.toNat) / 2 ^ 64)

/-- Full unsigned 128-bit product `(lo, hi)` of `a` and `b`. -/
def mul128 (a b : UInt64) : UInt64 × UInt64 :=
  (a * b, mulHi64 a b)

/-- High 32 bits of the unsigned 64-bit product `a * b`. -/
def mulHi32 (a b : UInt32) : UInt32 :=
  UInt32.ofNat ((a.toNat * b.toNat) / 2 ^ 32)

/-- Full unsigned 64-bit product `(lo, hi)` of two `UInt32` values. -/
def mul64 (a b : UInt32) : UInt32 × UInt32 :=
  (a * b, mulHi32 a b)

/-! ## Add-with-Carry and Sub-with-Borrow -/

/-- 64-bit unsigned addition with carry-in, returning `(sum, carryOut)`. -/
def addCarry64 (a b : UInt64) (carryIn : Bool) : UInt64 × Bool :=
  let c : Nat := if carryIn then 1 else 0
  let total : Nat := a.toNat + b.toNat + c
  (UInt64.ofNat total, decide (2 ^ 64 ≤ total))

/-- 64-bit unsigned subtraction with borrow-in, returning `(diff, borrowOut)`. -/
def subBorrow64 (a b : UInt64) (borrowIn : Bool) : UInt64 × Bool :=
  let c : Nat := if borrowIn then 1 else 0
  let borrowOut : Bool := decide (a.toNat < b.toNat + c)
  let diff : UInt64 := UInt64.ofNat ((2 ^ 64 + a.toNat) - (b.toNat + c))
  (diff, borrowOut)

/-- 32-bit unsigned addition with carry-in, returning `(sum, carryOut)`. -/
def addCarry32 (a b : UInt32) (carryIn : Bool) : UInt32 × Bool :=
  let c : Nat := if carryIn then 1 else 0
  let total : Nat := a.toNat + b.toNat + c
  (UInt32.ofNat total, decide (2 ^ 32 ≤ total))

/-- 32-bit unsigned subtraction with borrow-in, returning `(diff, borrowOut)`. -/
def subBorrow32 (a b : UInt32) (borrowIn : Bool) : UInt32 × Bool :=
  let c : Nat := if borrowIn then 1 else 0
  let borrowOut : Bool := decide (a.toNat < b.toNat + c)
  let diff : UInt32 := UInt32.ofNat ((2 ^ 32 + a.toNat) - (b.toNat + c))
  (diff, borrowOut)

/-! ## Bit Rotations -/

/-- 64-bit rotate left by `k` (count reduced modulo 64). -/
def rotl64 (x k : UInt64) : UInt64 :=
  UInt64.ofBitVec (x.toBitVec.rotateLeft k.toNat)

/-- 64-bit rotate right by `k` (count reduced modulo 64). -/
def rotr64 (x k : UInt64) : UInt64 :=
  UInt64.ofBitVec (x.toBitVec.rotateRight k.toNat)

/-- 32-bit rotate left by `k` (count reduced modulo 32). -/
def rotl32 (x k : UInt32) : UInt32 :=
  UInt32.ofBitVec (x.toBitVec.rotateLeft k.toNat)

/-- 32-bit rotate right by `k` (count reduced modulo 32). -/
def rotr32 (x k : UInt32) : UInt32 :=
  UInt32.ofBitVec (x.toBitVec.rotateRight k.toNat)

/-! ## Byte Swaps -/

/-- Reverse the 2 bytes of a 16-bit word. -/
def bswap16 (x : UInt16) : UInt16 :=
  (x >>> 8) ||| (x <<< 8)

/-- Reverse the 4 bytes of a 32-bit word. -/
def bswap32 (x : UInt32) : UInt32 :=
  ((x &&& 0x000000ff) <<< 24) |||
  ((x &&& 0x0000ff00) <<< 8) |||
  ((x &&& 0x00ff0000) >>> 8) |||
  ((x &&& 0xff000000) >>> 24)

/-- Reverse the 8 bytes of a 64-bit word. -/
def bswap64 (x : UInt64) : UInt64 :=
  ((x &&& 0x00000000000000ff) <<< 56) |||
  ((x &&& 0x000000000000ff00) <<< 40) |||
  ((x &&& 0x0000000000ff0000) <<< 24) |||
  ((x &&& 0x00000000ff000000) <<< 8) |||
  ((x &&& 0x000000ff00000000) >>> 8) |||
  ((x &&& 0x0000ff0000000000) >>> 24) |||
  ((x &&& 0x00ff000000000000) >>> 40) |||
  ((x &&& 0xff00000000000000) >>> 56)

/-! ## Population Count, Leading Zeros, Trailing Zeros -/

/-- Number of set bits among bit indices `0 .. k - 1` of `x`. -/
def popcntBits : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (if x.testBit k then 1 else 0) + popcntBits k x

/-- Number of set bits in a 64-bit word (`0..64`). -/
def popcnt64 (x : UInt64) : UInt64 :=
  UInt64.ofNat (popcntBits 64 x.toNat)

/-- Number of set bits in a 32-bit word (`0..32`). -/
def popcnt32 (x : UInt32) : UInt32 :=
  UInt32.ofNat (popcntBits 32 x.toNat)

/-- Count leading zero bits in the low `k` bits of `x` (from bit `k - 1` down to `0`). -/
def clzBits : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => if x.testBit k then 0 else 1 + clzBits k x

/-- Count leading zero bits in a 64-bit word (`clz64 0 = 64`). -/
def clz64 (x : UInt64) : UInt64 :=
  UInt64.ofNat (clzBits 64 x.toNat)

/-- Count leading zero bits in a 32-bit word (`clz32 0 = 32`). -/
def clz32 (x : UInt32) : UInt32 :=
  UInt32.ofNat (clzBits 32 x.toNat)

/-- Count trailing zero bits of `x` scanning upward from bit `i` for `rem` bits. -/
def ctzBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | rem + 1, i, x => if x.testBit i then 0 else 1 + ctzBits rem (i + 1) x

/-- Count trailing zero bits in a 64-bit word (`ctz64 0 = 64`). -/
def ctz64 (x : UInt64) : UInt64 :=
  UInt64.ofNat (ctzBits 64 0 x.toNat)

/-- Count trailing zero bits in a 32-bit word (`ctz32 0 = 32`). -/
def ctz32 (x : UInt32) : UInt32 :=
  UInt32.ofNat (ctzBits 32 0 x.toNat)

/-! ## Signed Two's-Complement Division & Remainder (T-Rounding) -/

/-- Exact signed 64-bit two's-complement truncating division (`x / 0 = 0`, `MIN / -1 = MIN`),
matching Lean `Int64.div` (`/`) and `BitVec.sdiv`. -/
def sdiv64 (a b : UInt64) : UInt64 :=
  UInt64.ofBitVec (a.toBitVec.sdiv b.toBitVec)

/-- Exact signed 64-bit two's-complement truncating remainder (`x % 0 = x`, `MIN % -1 = 0`),
matching Lean `Int64.mod` (`%`) and `BitVec.srem`. -/
def srem64 (a b : UInt64) : UInt64 :=
  UInt64.ofBitVec (a.toBitVec.srem b.toBitVec)

/-- Exact signed 32-bit two's-complement truncating division (`x / 0 = 0`, `MIN / -1 = MIN`),
matching Lean `Int32.div` (`/`) and `BitVec.sdiv`. -/
def sdiv32 (a b : UInt32) : UInt32 :=
  UInt32.ofBitVec (a.toBitVec.sdiv b.toBitVec)

/-- Exact signed 32-bit two's-complement truncating remainder (`x % 0 = x`, `MIN % -1 = 0`),
matching Lean `Int32.mod` (`%`) and `BitVec.srem`. -/
def srem32 (a b : UInt32) : UInt32 :=
  UInt32.ofBitVec (a.toBitVec.srem b.toBitVec)

/-! ## Wrapping & Saturating Arithmetic Helpers -/

/-- Wrapping 64-bit addition (`mod 2^64`). -/
def wrappingAdd64 (a b : UInt64) : UInt64 := a + b

/-- Wrapping 64-bit subtraction (`mod 2^64`). -/
def wrappingSub64 (a b : UInt64) : UInt64 := a - b

/-- Wrapping 64-bit multiplication (`mod 2^64`). -/
def wrappingMul64 (a b : UInt64) : UInt64 := a * b

/-- Saturating unsigned 64-bit addition (clamped at `2^64 - 1`). -/
def saturatingAdd64 (a b : UInt64) : UInt64 :=
  if 2 ^ 64 ≤ a.toNat + b.toNat then UInt64.ofNat (2 ^ 64 - 1) else a + b

/-- Saturating unsigned 64-bit subtraction (clamped at `0`). -/
def saturatingSub64 (a b : UInt64) : UInt64 :=
  if a < b then 0 else a - b

/-- Wrapping 32-bit addition (`mod 2^32`). -/
def wrappingAdd32 (a b : UInt32) : UInt32 := a + b

/-- Wrapping 32-bit subtraction (`mod 2^32`). -/
def wrappingSub32 (a b : UInt32) : UInt32 := a - b

/-- Wrapping 32-bit multiplication (`mod 2^32`). -/
def wrappingMul32 (a b : UInt32) : UInt32 := a * b

/-- Saturating unsigned 32-bit addition (clamped at `2^32 - 1`). -/
def saturatingAdd32 (a b : UInt32) : UInt32 :=
  if 2 ^ 32 ≤ a.toNat + b.toNat then UInt32.ofNat (2 ^ 32 - 1) else a + b

/-- Saturating unsigned 32-bit subtraction (clamped at `0`). -/
def saturatingSub32 (a b : UInt32) : UInt32 :=
  if a < b then 0 else a - b

end IxCC.Word

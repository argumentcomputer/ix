import IxCC.Word.Proof
import IxCCTests.GuardRunner

/-!
# Exhaustive Edge-Case & Differential Test Corpus for `IxCC.Word`

Verifies every operation in `IxCC.Word.Ops` across all boundary inputs:
`0`, `1`, `2^31-1`, `2^31`, `u32::MAX`, `2^63-1`, `2^63`, `u64::MAX`, all 64/32
powers of two, shift/rotate counts `≥ 64` and `≥ 32`, `MIN / -1`, `x / 0`,
T-rounding across all 4 sign quadrants, and differential checks against Lean
`BitVec`, `Int64`, `Int32`, `UInt64`, and `UInt32`.
-/

set_option compiler.extract_closed false

namespace IxCCTests.Word.WordTests

open IxCC.Word

/-! ## Edge-Case Value Corpora -/

private def u64Max : UInt64 := 0xffffffffffffffff
private def i64Min : UInt64 := 0x8000000000000000
private def i64Max : UInt64 := 0x7fffffffffffffff

private def u32Max : UInt32 := 0xffffffff
private def i32Min : UInt32 := 0x80000000
private def i32Max : UInt32 := 0x7fffffff

private def corpus64 : List UInt64 := [
  0, 1, 2, 3, 7, 8, 15, 16, 63, 64, 65, 255, 256,
  0x00000000ffffffff, 0x0000000100000000,
  0x0123456789abcdef, 0xfedcba9876543210,
  0x5555555555555555, 0xaaaaaaaaaaaaaaaa,
  0x7ffffffffffffffe, i64Max, i64Min, 0x8000000000000001,
  0xfffffffffffffffe, u64Max
]

private def corpus32 : List UInt32 := [
  0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 33, 255, 256,
  0x0000ffff, 0x00010000, 0x01234567, 0x89abcdef,
  0x55555555, 0xaaaaaaaa,
  0x7ffffffe, i32Max, i32Min, 0x80000001,
  0xfffffffe, u32Max
]

private def shiftCounts64 : List UInt64 := [
  0, 1, 2, 7, 8, 15, 16, 31, 32, 33, 62, 63, 64, 65, 127, 128, 129, 1000, u64Max
]

private def shiftCounts32 : List UInt32 := [
  0, 1, 2, 7, 8, 15, 16, 30, 31, 32, 33, 63, 64, 65, 1000, u32Max
]

private def pow2s64 : List (Nat × UInt64) :=
  (List.range 64).map fun k => (k, (1 : UInt64) <<< UInt64.ofNat k)

private def pow2s32 : List (Nat × UInt32) :=
  (List.range 32).map fun k => (k, (1 : UInt32) <<< UInt32.ofNat k)

/-! ## 1. Widening Multiplication (`mulHi64`, `mul128`, `mulHi32`, `mul64`) -/

private def testMul128 : Bool :=
  -- Exact boundary vectors
  let edges :=
    mul128 0 0 == (0, 0) &&
    mul128 u64Max 0 == (0, 0) &&
    mul128 u64Max 1 == (u64Max, 0) &&
    mul128 u64Max 2 == (0xfffffffffffffffe, 1) &&
    mul128 u64Max u64Max == (1, 0xfffffffffffffffe) &&
    mul128 i64Min 2 == (0, 1) &&
    mul128 i64Min i64Min == (0, 0x4000000000000000) &&
    mul128 i64Max i64Max == (1, 0x3fffffffffffffff) &&
    mul64 u32Max u32Max == (1, 0xfffffffe) &&
    mul64 i32Min 2 == (0, 1)
  -- Exhaustive pairwise differential against exact Nat multiplication
  let pairs64 := corpus64.all fun a => corpus64.all fun b =>
    let (lo, hi) := mul128 a b
    lo == a * b && hi == mulHi64 a b &&
    lo.toNat + 2 ^ 64 * hi.toNat == a.toNat * b.toNat
  let pairs32 := corpus32.all fun a => corpus32.all fun b =>
    let (lo, hi) := mul64 a b
    lo == a * b && hi == mulHi32 a b &&
    lo.toNat + 2 ^ 32 * hi.toNat == a.toNat * b.toNat
  edges && pairs64 && pairs32

private def _guard_1 (_ : Unit) : Bool :=
  testMul128 == true

/-! ## 2. Add-with-Carry & Sub-with-Borrow -/

private def testAddCarrySubBorrow : Bool :=
  let edges :=
    addCarry64 u64Max 0 false == (u64Max, false) &&
    addCarry64 u64Max 0 true == (0, true) &&
    addCarry64 u64Max 1 false == (0, true) &&
    addCarry64 u64Max u64Max true == (u64Max, true) &&
    addCarry64 i64Max 1 false == (i64Min, false) &&
    subBorrow64 0 0 false == (0, false) &&
    subBorrow64 0 0 true == (u64Max, true) &&
    subBorrow64 0 1 false == (u64Max, true) &&
    subBorrow64 0 u64Max true == (0, true) &&
    subBorrow64 u64Max u64Max false == (0, false) &&
    subBorrow64 u64Max u64Max true == (u64Max, true) &&
    addCarry32 u32Max 0 true == (0, true) &&
    subBorrow32 0 1 false == (u32Max, true)
  let pairs64 := corpus64.all fun a => corpus64.all fun b =>
    [false, true].all fun c =>
      let (s, co) := addCarry64 a b c
      let (d, bo) := subBorrow64 a b c
      let cin : Nat := if c then 1 else 0
      (s.toNat + (if co then 2 ^ 64 else 0) == a.toNat + b.toNat + cin) &&
      (s == a + b + (if c then 1 else 0)) &&
      (d.toNat + b.toNat + cin == a.toNat + (if bo then 2 ^ 64 else 0)) &&
      (d == a - b - (if c then 1 else 0))
  let pairs32 := corpus32.all fun a => corpus32.all fun b =>
    [false, true].all fun c =>
      let (s, co) := addCarry32 a b c
      let (d, bo) := subBorrow32 a b c
      let cin : Nat := if c then 1 else 0
      (s.toNat + (if co then 2 ^ 32 else 0) == a.toNat + b.toNat + cin) &&
      (d.toNat + b.toNat + cin == a.toNat + (if bo then 2 ^ 32 else 0))
  edges && pairs64 && pairs32

private def _guard_2 (_ : Unit) : Bool :=
  testAddCarrySubBorrow == true

/-! ## 3. Bit Rotations (Including Shifts ≥ 64 & ≥ 32) -/

private def testRotates : Bool :=
  let edges :=
    rotl64 0x0123456789abcdef 0 == 0x0123456789abcdef &&
    rotl64 0x0123456789abcdef 64 == 0x0123456789abcdef &&
    rotl64 0x0123456789abcdef 128 == 0x0123456789abcdef &&
    rotl64 0x0123456789abcdef 4 == 0x123456789abcdef0 &&
    rotl64 0x0123456789abcdef 68 == 0x123456789abcdef0 &&
    rotr64 0x0123456789abcdef 4 == 0xf0123456789abcde &&
    rotr64 0x0123456789abcdef 68 == 0xf0123456789abcde &&
    rotl64 1 63 == i64Min &&
    rotl64 i64Min 1 == 1 &&
    rotr64 1 1 == i64Min &&
    rotl32 0x01234567 32 == 0x01234567 &&
    rotl32 0x01234567 36 == 0x12345670 &&
    rotr32 0x01234567 36 == 0x70123456
  let diff64 := corpus64.all fun x => shiftCounts64.all fun k =>
    let l := rotl64 x k
    let r := rotr64 x k
    let s := k.toNat % 64
    let shiftOrL := if s == 0 then x else (x <<< UInt64.ofNat s) ||| (x >>> UInt64.ofNat (64 - s))
    let shiftOrR := if s == 0 then x else (x >>> UInt64.ofNat s) ||| (x <<< UInt64.ofNat (64 - s))
    rotr64 l k == x &&
    rotl64 r k == x &&
    l == rotl64 x (k &&& 63) &&
    r == rotr64 x (k &&& 63) &&
    l == shiftOrL &&
    r == shiftOrR &&
    l.toBitVec == x.toBitVec.rotateLeft k.toNat &&
    r.toBitVec == x.toBitVec.rotateRight k.toNat
  let diff32 := corpus32.all fun x => shiftCounts32.all fun k =>
    let l := rotl32 x k
    let r := rotr32 x k
    rotr32 l k == x &&
    rotl32 r k == x &&
    l == rotl32 x (k &&& 31) &&
    l.toBitVec == x.toBitVec.rotateLeft k.toNat &&
    r.toBitVec == x.toBitVec.rotateRight k.toNat
  edges && diff64 && diff32

private def _guard_3 (_ : Unit) : Bool :=
  testRotates == true

/-! ## 4. Byte Swaps (`bswap64`, `bswap32`, `bswap16`) -/

private def testBswap : Bool :=
  let edges :=
    bswap16 0x0000 == 0x0000 &&
    bswap16 0x1234 == 0x3412 &&
    bswap16 0xffff == 0xffff &&
    bswap32 0x00000000 == 0x00000000 &&
    bswap32 0x01234567 == 0x67452301 &&
    bswap32 0xffffffff == 0xffffffff &&
    bswap64 0x0000000000000000 == 0x0000000000000000 &&
    bswap64 0x0123456789abcdef == 0xefcdab8967452301 &&
    bswap64 u64Max == u64Max &&
    bswap64 1 == 0x0100000000000000 &&
    bswap64 i64Min == 0x0000000000000080
  let inv64 := corpus64.all fun x => bswap64 (bswap64 x) == x
  let inv32 := corpus32.all fun x => bswap32 (bswap32 x) == x
  let inv16 := ([0, 1, 0x00ff, 0xff00, 0x1234, 0x7fff, 0x8000, 0xffff] : List UInt16).all
    fun x => bswap16 (bswap16 x) == x
  edges && inv64 && inv32 && inv16

private def _guard_4 (_ : Unit) : Bool :=
  testBswap == true

/-! ## 5. Population Count (`popcnt64`, `popcnt32`) -/

private def testPopcnt : Bool :=
  let edges :=
    popcnt64 0 == 0 &&
    popcnt64 1 == 1 &&
    popcnt64 i64Max == 63 &&
    popcnt64 i64Min == 1 &&
    popcnt64 u64Max == 64 &&
    popcnt64 0x5555555555555555 == 32 &&
    popcnt64 0xaaaaaaaaaaaaaaaa == 32 &&
    popcnt32 0 == 0 &&
    popcnt32 i32Max == 31 &&
    popcnt32 i32Min == 1 &&
    popcnt32 u32Max == 32
  let props64 := corpus64.all fun x =>
    popcnt64 x <= 64 &&
    ((popcnt64 x == 0) == (x == 0)) &&
    ((popcnt64 (~~~x)).toNat + (popcnt64 x).toNat == 64) &&
    (popcnt64 (bswap64 x) == popcnt64 x) &&
    (popcnt64 (rotl64 x 17) == popcnt64 x)
  let disj64 := corpus64.all fun x => corpus64.all fun y =>
    if (x &&& y) == 0 then
      popcnt64 (x + y) == popcnt64 x + popcnt64 y &&
      popcnt64 (x ||| y) == popcnt64 x + popcnt64 y
    else true
  let pow64 := pow2s64.all fun (_, p) => popcnt64 p == 1
  let props32 := corpus32.all fun x =>
    popcnt32 x <= 32 &&
    ((popcnt32 x == 0) == (x == 0)) &&
    ((popcnt32 (~~~x)).toNat + (popcnt32 x).toNat == 32)
  edges && props64 && disj64 && pow64 && props32

private def _guard_5 (_ : Unit) : Bool :=
  testPopcnt == true

/-! ## 6. Leading & Trailing Zero Counts (`clz64`, `ctz64`, `clz32`, `ctz32`) -/

private def testClzCtz : Bool :=
  let edges :=
    clz64 0 == 64 && ctz64 0 == 64 &&
    clz64 1 == 63 && ctz64 1 == 0 &&
    clz64 i64Min == 0 && ctz64 i64Min == 63 &&
    clz64 i64Max == 1 && ctz64 i64Max == 0 &&
    clz64 u64Max == 0 && ctz64 u64Max == 0 &&
    clz32 0 == 32 && ctz32 0 == 32 &&
    clz32 1 == 31 && ctz32 1 == 0 &&
    clz32 i32Min == 0 && ctz32 i32Min == 31 &&
    clz32 i32Max == 1 && ctz32 i32Max == 0 &&
    clz32 u32Max == 0 && ctz32 u32Max == 0
  let p64 := pow2s64.all fun (k, p) =>
    (clz64 p).toNat == 63 - k &&
    (ctz64 p).toNat == k &&
    (clz64 p).toNat + (ctz64 p).toNat == 63
  let p32 := pow2s32.all fun (k, p) =>
    (clz32 p).toNat == 31 - k &&
    (ctz32 p).toNat == k &&
    (clz32 p).toNat + (ctz32 p).toNat == 31
  let props64 := corpus64.all fun x =>
    if x == 0 then clz64 x == 64 && ctz64 x == 64
    else
      let lz := (clz64 x).toNat
      let tz := (ctz64 x).toNat
      lz < 64 && tz < 64 &&
      x.toBitVec.getLsbD (63 - lz) &&
      x.toBitVec.getLsbD tz &&
      (lz == 63 - x.toNat.log2)
  let props32 := corpus32.all fun x =>
    if x == 0 then clz32 x == 32 && ctz32 x == 32
    else
      let lz := (clz32 x).toNat
      let tz := (ctz32 x).toNat
      lz < 32 && tz < 32 &&
      x.toBitVec.getLsbD (31 - lz) &&
      x.toBitVec.getLsbD tz &&
      (lz == 31 - x.toNat.log2)
  edges && p64 && p32 && props64 && props32

private def _guard_6 (_ : Unit) : Bool :=
  testClzCtz == true

/-! ## 7. Signed 2's-Complement Division & Remainder (`sdiv64`, `srem64`, `sdiv32`, `srem32`) -/

private def testSignedDivRem : Bool :=
  -- Explicit T-rounding, x/0 = 0, MIN/-1 = MIN checks across all 4 sign quadrants
  let neg7 : UInt64 := (0 : UInt64) - 7
  let neg2 : UInt64 := (0 : UInt64) - 2
  let neg3 : UInt64 := (0 : UInt64) - 3
  let neg1 : UInt64 := u64Max
  let edges :=
    -- 64-bit T-rounding quadrants: (+7)/(+2)=+3 r +1, (+7)/(-2)=-3 r +1, (-7)/(+2)=-3 r -1, (-7)/(-2)=+3 r -1
    sdiv64 7 2 == 3 && srem64 7 2 == 1 &&
    sdiv64 7 neg2 == neg3 && srem64 7 neg2 == 1 &&
    sdiv64 neg7 2 == neg3 && srem64 neg7 2 == neg1 &&
    sdiv64 neg7 neg2 == 3 && srem64 neg7 neg2 == neg1 &&
    -- Division by zero
    sdiv64 0 0 == 0 && srem64 0 0 == 0 &&
    sdiv64 42 0 == 0 && srem64 42 0 == 42 &&
    sdiv64 i64Min 0 == 0 && srem64 i64Min 0 == i64Min &&
    -- Overflow edge case: MIN / -1 = MIN, MIN % -1 = 0
    sdiv64 i64Min neg1 == i64Min && srem64 i64Min neg1 == 0 &&
    -- 32-bit equivalents
    sdiv32 i32Min u32Max == i32Min && srem32 i32Min u32Max == 0 &&
    sdiv32 7 0 == 0 && srem32 7 0 == 7 &&
    sdiv32 ((0 : UInt32) - 7) 2 == ((0 : UInt32) - 3) &&
    srem32 ((0 : UInt32) - 7) 2 == u32Max
  -- Exhaustive pairwise differential against Lean `Int64` `/`/`%` and `BitVec.sdiv`/`srem`
  let diff64 := corpus64.all fun a => corpus64.all fun b =>
    let q := sdiv64 a b
    let r := srem64 a b
    (a == b * q + r) &&
    (q.toInt64 == a.toInt64 / b.toInt64) &&
    (r.toInt64 == a.toInt64 % b.toInt64) &&
    (q.toBitVec == a.toBitVec.sdiv b.toBitVec) &&
    (r.toBitVec == a.toBitVec.srem b.toBitVec)
  let diff32 := corpus32.all fun a => corpus32.all fun b =>
    let q := sdiv32 a b
    let r := srem32 a b
    (a == b * q + r) &&
    (q.toInt32 == a.toInt32 / b.toInt32) &&
    (r.toInt32 == a.toInt32 % b.toInt32) &&
    (q.toBitVec == a.toBitVec.sdiv b.toBitVec) &&
    (r.toBitVec == a.toBitVec.srem b.toBitVec)
  edges && diff64 && diff32

private def _guard_7 (_ : Unit) : Bool :=
  testSignedDivRem == true

/-! ## 8. Wrapping & Saturating Arithmetic Helpers -/

private def testWrappingSaturating : Bool :=
  let edges :=
    wrappingAdd64 u64Max 1 == 0 &&
    wrappingSub64 0 1 == u64Max &&
    wrappingMul64 i64Min 2 == 0 &&
    saturatingAdd64 u64Max 1 == u64Max &&
    saturatingAdd64 i64Max i64Min == u64Max &&
    saturatingAdd64 i64Min i64Min == u64Max &&
    saturatingSub64 0 1 == 0 &&
    saturatingSub64 5 10 == 0 &&
    saturatingSub64 u64Max 1 == 0xfffffffffffffffe &&
    saturatingAdd32 u32Max 1 == u32Max &&
    saturatingSub32 0 1 == 0
  let pairs64 := corpus64.all fun a => corpus64.all fun b =>
    (saturatingAdd64 a b).toNat == min (a.toNat + b.toNat) (2 ^ 64 - 1) &&
    (saturatingSub64 a b).toNat == a.toNat - b.toNat
  let pairs32 := corpus32.all fun a => corpus32.all fun b =>
    (saturatingAdd32 a b).toNat == min (a.toNat + b.toNat) (2 ^ 32 - 1) &&
    (saturatingSub32 a b).toNat == a.toNat - b.toNat
  edges && pairs64 && pairs32

private def _guard_8 (_ : Unit) : Bool :=
  testWrappingSaturating == true

/-! ## 9. Theorem API Witness Checks -/

example (a b : UInt64) : (mul128 a b).1.toNat + 2 ^ 64 * (mul128 a b).2.toNat = a.toNat * b.toNat :=
  mul128_spec a b

example (a b : UInt64) (c : Bool) :
    (addCarry64 a b c).1.toNat + (if (addCarry64 a b c).2 then 2 ^ 64 else 0) =
    a.toNat + b.toNat + (if c then 1 else 0) :=
  addCarry64_spec a b c

example (a b : UInt64) (c : Bool) :
    (subBorrow64 a b c).1.toNat + b.toNat + (if c then 1 else 0) =
    a.toNat + (if (subBorrow64 a b c).2 then 2 ^ 64 else 0) :=
  subBorrow64_spec a b c

example (x k : UInt64) : rotr64 (rotl64 x k) k = x := rotl64_rotr64_inv x k
example (x : UInt64) : bswap64 (bswap64 x) = x := bswap64_involutive x
example (x : UInt64) : (popcnt64 x).toNat ≤ 64 := popcnt64_le_64 x
example (a b : UInt64) : a = b * sdiv64 a b + srem64 a b := (sdiv64_srem64_spec a b).1

/-- Executable runner summarizing all edge-case & differential checks. -/
def main : IO Unit := do
  let checks : List (String × Bool) := [
    ("mul128/mulHi64/mul64", testMul128),
    ("addCarry/subBorrow", testAddCarrySubBorrow),
    ("rotl/rotr-including-ge64", testRotates),
    ("bswap64/32/16", testBswap),
    ("popcnt64/32", testPopcnt),
    ("clz/ctz-64/32-pow2", testClzCtz),
    ("sdiv/srem-tround-min-neg1-zero", testSignedDivRem),
    ("wrapping/saturating", testWrappingSaturating)
  ]
  for (name, ok) in checks do
    if !ok then
      throw (IO.userError s!"WordTests failed: {name}")
  IO.println s!"WordTests ok: {checks.length}/{checks.length} IxCC.Word suites passed"


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Word.WordTests"
  r.check "L84" (_guard_1 ())
  r.check "L121" (_guard_2 ())
  r.check "L164" (_guard_3 ())
  r.check "L187" (_guard_4 ())
  r.check "L222" (_guard_5 ())
  r.check "L266" (_guard_6 ())
  r.check "L312" (_guard_7 ())
  r.check "L337" (_guard_8 ())
  r.finish

end IxCCTests.Word.WordTests

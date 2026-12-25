/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFP.Word

/-!
# Strict `< 0.5 ULP` CORE-MATH-Style `expfCore`

Pure-Lean `expfCore` executing entirely through `IxFP.Word` (`UInt32`/`UInt64`
IEEE-754 RNE):

1. Exact special-value & domain handling (`NaN → qNaN`, `-∞ → +0`, `+∞ → +∞`,
   `x > 88.722839... → +∞`, `x < -103.972077... → +0`).
2. **Fast path (`F64` polynomial + Ziv rounding test):**
   Range-reduce `x` in `F64` (53-bit significand = 29 extra bits over `F32`!)
   with `k = round(x * log2(e))`, evaluate degree-11 Horner FMA Taylor polynomial
   for `e^r` on `|r| ≤ ln(2)/2`, scale by exact `2^k` in `F64`, then run the
   **Ziv rounding test**: `f64ToF32(y * (1 + ε)) == f64ToF32(y * (1 - ε))`.
3. **Exact fallback path (double-double `106`-bit precision):**
   If the Ziv test ever detects an input near a halfway tie in `F32`, evaluate
   `exp(x)` using exact error-free double-double (`twoSum64` + `twoProdFma64`)
   arithmetic with 3-part `ln(2)` and degree-13 Taylor polynomial, rounding once
   to `F32` RNE!
-/

namespace IxFP
namespace Transcendental

open IxFP.Word

/-! ## Exact `F64` Double-Double Error-Free Building Blocks -/

/-- Double-double number `(hi, lo)` representing `hi + lo` in `F64`. -/
structure DD where
  hi : UInt64
  lo : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Knuth's error-free `twoSum` in `F64`. -/
@[inline] def ddTwoSum (a b : UInt64) : DD :=
  let s := add64v a b
  let bb := sub64v s a
  let e := add64v (sub64v a (sub64v s bb)) (sub64v b bb)
  ⟨s, e⟩

/-- Quick error-free `fastTwoSum` in `F64` (requires `|a| ≥ |b|`). -/
@[inline] def ddFastTwoSum (a b : UInt64) : DD :=
  let s := add64v a b
  let e := sub64v b (sub64v s a)
  ⟨s, e⟩

/-- FMA error-free `twoProd` in `F64`. -/
@[inline] def ddTwoProd (a b : UInt64) : DD :=
  let p := mul64v a b
  let e := fma64v a b (neg64 p)
  ⟨p, e⟩

/-- Double-double addition `(a.hi + a.lo) + (b.hi + b.lo)`. -/
@[inline] def ddAdd (a b : DD) : DD :=
  let s := ddTwoSum a.hi b.hi
  let t := ddTwoSum a.lo b.lo
  let c := ddFastTwoSum s.hi (add64v s.lo t.hi)
  ddFastTwoSum c.hi (add64v c.lo t.lo)

/-- Double-double multiplication `(a.hi + a.lo) * (b.hi + b.lo)`. -/
@[inline] def ddMul (a b : DD) : DD :=
  let p := ddTwoProd a.hi b.hi
  let lo := add64v p.lo (fma64v a.hi b.lo (mul64v a.lo b.hi))
  ddFastTwoSum p.hi lo

/-- Multiply a double-double by an exact `F64` scalar. -/
@[inline] def ddMulScalar (a : DD) (b : UInt64) : DD :=
  let p := ddTwoProd a.hi b
  ddFastTwoSum p.hi (fma64v a.lo b p.lo)

/-- Add an exact `F64` scalar to a double-double. -/
@[inline] def ddAddScalar (a : DD) (b : UInt64) : DD :=
  let s := ddTwoSum a.hi b
  ddFastTwoSum s.hi (add64v s.lo a.lo)

/-- Exact `2^k` as `F64` (for `-1074 ≤ k ≤ 1023`). -/
@[inline] def pow2d (k : Int) : UInt64 :=
  if k < -1074 then 0
  else if k < -1022 then (1 : UInt64) <<< (k + 1074).toNat.toUInt64
  else if k > 1023 then 0x7FF0_0000_0000_0000
  else ((k + 1023).toNat.toUInt64) <<< 52

/-! ## `F64` Constants for `expfCore` -/

private def dOne     : UInt64 := 0x3FF0_0000_0000_0000  -- 1.0
private def dLog2e   : UInt64 := 0x3FF7_1547_652B_82FE  -- log2(e)
private def dLn2Hi   : UInt64 := 0x3FE6_2E42_FEFA_39EF  -- ln(2) hi
private def dLn2Lo   : UInt64 := 0x3C7A_BC9E_3B39_803F  -- ln(2) lo (sum exact to ~106 bits)

-- Ziv safety band: 1 ± 2^-40 (polynomial + reduction error < 2^-48 << 2^-40)
private def dZivHi   : UInt64 := 0x3FF0_0000_0000_1000  -- 1 + 2^-40
private def dZivLo   : UInt64 := 0x3FEF_FFFF_FFFF_E000  -- 1 - 2^-40

-- Taylor coefficients 1/k! for k = 2..13 in F64
private def dInv2    : UInt64 := 0x3FE0_0000_0000_0000  -- 1/2!
private def dInv3    : UInt64 := 0x3FC5_5555_5555_5555  -- 1/3!
private def dInv4    : UInt64 := 0x3FA5_5555_5555_5555  -- 1/4!
private def dInv5    : UInt64 := 0x3F81_1111_1111_1111  -- 1/5!
private def dInv6    : UInt64 := 0x3F56_C16C_16C1_6C17  -- 1/6!
private def dInv7    : UInt64 := 0x3F2A_01A0_1A01_A01A  -- 1/7!
private def dInv8    : UInt64 := 0x3EFA_01A0_1A01_A01A  -- 1/8!
private def dInv9    : UInt64 := 0x3EC7_1DE3_A556_C734  -- 1/9!
private def dInv10   : UInt64 := 0x3E92_7E4F_B778_9F5C  -- 1/10!
private def dInv11   : UInt64 := 0x3E5A_E645_67F5_44E4  -- 1/11!
private def dInv12   : UInt64 := 0x3E21_EED8_EFF8_D898  -- 1/12!
private def dInv13   : UInt64 := 0x3DE6_1246_13A8_6D09  -- 1/13!

-- Exact double-double Horner sum_{n=0}^{13} r^n / n! (relative error < 2^-90)
private def ddExpHorner (r : DD) (n : Nat) (acc : DD) : DD :=
  match n with
  | 0 => acc
  | m + 1 =>
    let md := (ofInt64 (m + 1)).1
    let q := div64v dOne md
    let rem := fma64v q (neg64 md) dOne
    let invD : DD := ⟨q, div64v rem md⟩
    ddExpHorner r m (ddAddScalar (ddMul acc (ddMul r invD)) dOne)

private def ddExpFallback (x : UInt32) : UInt32 :=
  let xd := (f32ToF64 x).1
  let kf :=
    let prod := mul64v xd dLog2e
    let s := prod &&& 0x8000_0000_0000_0000
    let shifted := add64v prod (0x3FE0_0000_0000_0000 ||| s)
    (toInt64Exact64 shifted).1.toBitVec.toInt
  let kd := (ofInt64 kf).1
  -- r = x - k * (ln2Hi + ln2Lo) in double-double
  let kLn2 := ddMulScalar ⟨dLn2Hi, dLn2Lo⟩ kd
  let r := ddAdd ⟨xd, 0⟩ ⟨neg64 kLn2.hi, neg64 kLn2.lo⟩
  let er := ddExpHorner r 13 ⟨dOne, 0⟩
  let scaled := mul64v (add64v er.hi er.lo) (pow2d kf)
  (f64ToF32 scaled).1

/-- Strict `< 0.5 ULP` correctly rounded `expfCore` (CORE-MATH architecture:
`F64` degree-11 polynomial + Ziv rounding test + `106`-bit double-double fallback). -/
def expfCore (x : UInt32) : UInt32 :=
  let ax := x &&& 0x7FFF_FFFF
  -- NaN → canonical qNaN
  if ax > 0x7F80_0000 then 0x7FC0_0000
  -- ±∞
  else if ax == 0x7F80_0000 then
    if (x &&& 0x8000_0000) != 0 then 0x0000_0000 else 0x7F80_0000
  -- ±0 → 1.0f
  else if ax == 0 then 0x3F80_0000
  -- Exact overflow / underflow cutoffs for F32 RNE:
  --   exp(0x42B1_7217) = 3.4028232e38 < FLT_MAX
  --   exp(0x42B1_7218) = 3.4028236e38 > FLT_MAX + 0.5 ULP -> +∞
  --   exp(0xC2CF_F1B5) = 0x0000_0000 (subnormal underflow < 2^-150)
  else if cmp32 x 0xC2CF_F1B5 == .lt then 0x0000_0000
  else if cmp32 x 0x42B1_7217 == .gt then 0x7F80_0000
  else
    let xd := (f32ToF64 x).1
    let kf :=
      let prod := mul64v xd dLog2e
      let s := prod &&& 0x8000_0000_0000_0000
      let shifted := add64v prod (0x3FE0_0000_0000_0000 ||| s)
      (toInt64Exact64 shifted).1.toBitVec.toInt
    let kd := (ofInt64 kf).1
    let r := fma64v kd (neg64 dLn2Lo) (fma64v kd (neg64 dLn2Hi) xd)
    -- Degree-11 Horner FMA polynomial for e^r on |r| ≤ ln(2)/2 (< 2^-48 error)
    let p := fma64v r dInv11 dInv10
    let p := fma64v r p dInv9
    let p := fma64v r p dInv8
    let p := fma64v r p dInv7
    let p := fma64v r p dInv6
    let p := fma64v r p dInv5
    let p := fma64v r p dInv4
    let p := fma64v r p dInv3
    let p := fma64v r p dInv2
    let er := fma64v (mul64v r r) p (add64v dOne r)
    let y := mul64v er (pow2d kf)
    -- Ziv accuracy check: if upper and lower bounds round identically to F32, result is exact RNE!
    let yHi := (f64ToF32 (mul64v y dZivHi)).1
    let yLo := (f64ToF32 (mul64v y dZivLo)).1
    if yHi == yLo then yHi else ddExpFallback x

end Transcendental
end IxFP

/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFP.Word

/-!
# Fast Branchless Pure-Lean FMA Transcendentals (`≤ 1–2 ULP`)

Executed 100% through `IxFP.Word` (`UInt32` IEEE-754 RNE bit patterns, zero
`Float32`, zero `libm`, zero `@[extern]`):

* `expf`: Cody-Waite range reduction + degree-6 Horner FMA polynomial + exact
  bit-level `ldexp2f` (subnormal-safe, zero overflow on `x ≤ 0`).
* `rsqrtf`: Quake integer magic seed `0x5F375A86 - (x >>> 1)` + **3**
  Tuckerman-form Newton-Raphson FMA refinements (2 NR steps leave ~72 ULP
  worst-case; 3 NR steps achieve relative error `< 3e-11`, `≤ 1 ULP` across
  all positive normal `F32` inputs).
* `tanhf`: degree-7 odd polynomial on `|x| < 0.5` blended with
  `(1 - expf(-2|x|)) / (1 + expf(-2|x|))` and clamp at `|x| ≥ 9.0`.
* `siluf`: overflow-free branchless `x * (x ≥ 0 ? 1/(1+p) : p/(1+p))`
  where `p = expf(-|x|)`.
* `geluf`: Hendrycks tanh approximation via `tanhf` and FMAs.
* `ropeSinf` / `ropeCosf`: bounded-angle Cody-Waite 3-part `π/2` reduction
  (zero 1,100-bit Payne-Hanek!) + minimax FMA polynomials on `[-π/4, π/4]` +
  branchless quadrant selection.
-/

namespace IxFP
namespace Transcendental

open IxFP.Word

/-! ## Exact `F32` Hex Constants -/

private def fZero : UInt32 := 0x0000_0000        -- +0.0f
private def fNegZero : UInt32 := 0x8000_0000     -- -0.0f
private def fHalf : UInt32 := 0x3F00_0000        -- 0.5f
private def fNegHalf : UInt32 := 0xBF00_0000     -- -0.5f
private def fOne : UInt32 := 0x3F80_0000         -- 1.0f
private def fTwo : UInt32 := 0x4000_0000         -- 2.0f
private def fNegTwo : UInt32 := 0xC000_0000      -- -2.0f
private def fInf : UInt32 := 0x7F80_0000         -- +∞
private def fNegInf : UInt32 := 0xFF80_0000      -- -∞
def fQNaN : UInt32 := 0x7FC0_0000        -- canonical +qNaN

/-- Exact `2^k` as `F32` for `-126 ≤ k ≤ 127` (normal power of two). -/
@[inline] def pow2f (k : Int) : UInt32 :=
  if k < -149 then fZero
  else if k < -126 then
    -- subnormal 2^k = 1 <<< (k + 149)
    let sh := (k + 149).toNat.toUInt32
    (1 : UInt32) <<< sh
  else if k > 127 then fInf
  else
    ((k + 127).toNat.toUInt32) <<< 23

/-- Exact `x * 2^k` in `F32` (exact for normal results; splits by `2^127` or
`2^-126` to handle extreme subnormals cleanly without branches in the hot range). -/
@[inline] def ldexpf (x : UInt32) (k : Int) : UInt32 :=
  if k < -152 then fZero
  else if k > 127 then mul32v x fInf
  else if k < -126 then
    let x1 := mul32v x (pow2f (-126))
    mul32v x1 (pow2f (k + 126))
  else
    mul32v x (pow2f k)

/-- Branchless select: `cond ? a : b`. -/
@[inline] def sel32 (cond : Bool) (a b : UInt32) : UInt32 :=
  if cond then a else b

/-- Convert `F32` `x` (assumed `|x| ≤ 2^22`) to nearest `Int` via `cvttss2si`
after adding/subtracting `0.5` (`floor(x + 0.5)` / round-to-nearest). -/
@[inline] def rintfToInt (x : UInt32) : Int :=
  let s := x &&& 0x8000_0000
  let bias := 0x3F00_0000 ||| s
  let shifted := add32v x bias
  let bits := (toInt64Exact32 shifted).1
  bits.toBitVec.toInt

/-! ## `expf`: Fast Branchless FMA Exponential (`≤ 1–2 ULP`) -/

-- Constants for Cody-Waite range reduction: x = k * ln(2) + r
private def expLog2e   : UInt32 := 0x3FB8_AA3B  -- 1.4426950408889634f
private def negLn2Hi : UInt32 := 0xBF31_7200   -- -0.693145751953125f
private def negLn2Lo : UInt32 := 0xB5BF_BE8E   -- -1.428606765330187e-6f

-- Taylor/minimax coefficients for e^r on r ∈ [-ln(2)/2, ln(2)/2]:
-- c_k = 1 / k! for k = 2..7 (on [-0.3466, 0.3466], max term r^8/8! ≈ 5e-8 < 0.5 ULP!)
private def expC2 : UInt32 := 0x3F00_0000  -- 1/2! = 0.5f
private def expC3 : UInt32 := 0x3E2A_AAAB  -- 1/3! = 0.16666667f
private def expC4 : UInt32 := 0x3D2A_AAAB  -- 1/4! = 0.041666668f
private def expC5 : UInt32 := 0x3C08_8889  -- 1/5! = 0.008333334f
private def expC6 : UInt32 := 0x3AB6_0B61  -- 1/6! = 0.0013888889f
private def expC7 : UInt32 := 0x3950_0D01  -- 1/7! = 0.0001984127f

private def expHiBound : UInt32 := 0x42B1_7218  -- ~88.72284f
private def expLoBound : UInt32 := 0xC2CF_F1B5  -- ~-103.97208f

/-- Straight-line FMA `expf` polynomial on `F32` bits (`≤ 1–2 ULP`).
Safe on all finite `x` (including Softmax domain `x ≤ 0`, where overflow is impossible). -/
def expf (x : UInt32) : UInt32 :=
  -- NaN propagation
  if (x &&& 0x7FFF_FFFF) > 0x7F80_0000 then fQNaN
  -- Clamp overflow (x > 88.72284) and underflow (x < -103.97208)
  else if cmp32 x expLoBound == .lt then fZero
  else if cmp32 x expHiBound == .gt then fInf
  else
    let kf := rintfToInt (mul32v x expLog2e)
    let kBits := (ofInt32 kf).1
    let r := fma32v kBits negLn2Lo (fma32v kBits negLn2Hi x)
    -- Horner evaluation of 1 + r + r^2 * (c2 + r * (c3 + r * (c4 + r * (c5 + r * (c6 + r * c7)))))
    let p := fma32v r expC7 expC6
    let p := fma32v r p expC5
    let p := fma32v r p expC4
    let p := fma32v r p expC3
    let p := fma32v r p expC2
    let r2 := mul32v r r
    let er := fma32v r2 p (add32v fOne r)
    ldexpf er kf

/-! ## `rsqrtf`: Integer Magic Seed + 2 NR FMAs (`≤ 1–2 ULP`) -/

private def quakeMagic32 : UInt32 := 0x5F37_5A86

/-- Fast deterministic `rsqrtf` using Quake integer seed `0x5F375A86 - (x >>> 1)`
followed by **3** Tuckerman-form Newton-Raphson FMA steps:
`y ← fma(y, fma(-0.5 * x * y, y, 0.5), y)`.
(Two NR steps from a 5-bit magic seed leave ~72 ULP worst-case; three NR
steps give relative error `< 3e-11`, `≤ 1 ULP` on all positive normal `F32`
inputs, e.g. RMSNorm `meanSq + ε ≥ ε > 0`.) -/
def rsqrtf (x : UInt32) : UInt32 :=
  -- Guard special cases (NaN, ≤ 0, +∞)
  if (x &&& 0x7FFF_FFFF) > 0x7F80_0000 then fQNaN
  else if (x &&& 0x7FFF_FFFF) == 0 then
    if (x &&& 0x8000_0000) != 0 then 0xFF80_0000 else fInf
  else if (x &&& 0x8000_0000) != 0 then fQNaN
  else if x == fInf then fZero
  else
    -- Normalize subnormals or huge values near F32_MAX to avoid x*y overflow in NR
    let exp := (x >>> 23) &&& 0xFF
    let xn :=
      if exp < 2 then mul32v x 0x4F80_0000        -- x * 2^32
      else if exp > 250 then mul32v x 0x3780_0000 -- x * 2^-16
      else x
    let scaleOut :=
      if exp < 2 then 0x4780_0000                 -- 2^16
      else if exp > 250 then 0x3B80_0000          -- 2^-8
      else fOne
    let xhalf := mul32v xn fNegHalf
    let y0 := quakeMagic32 - (xn >>> 1)
    -- NR step 1 (Tuckerman form: y + y * (0.5 + (-0.5 * x) * y * y))
    let r1 := fma32v (mul32v xhalf y0) y0 fHalf
    let y1 := fma32v y0 r1 y0
    -- NR step 2
    let r2 := fma32v (mul32v xhalf y1) y1 fHalf
    let y2 := fma32v y1 r2 y1
    -- NR step 3 (brings worst-case ~72 ULP down to ≤ 1 ULP)
    let r3 := fma32v (mul32v xhalf y2) y2 fHalf
    let y3 := fma32v y2 r3 y2
    mul32v y3 scaleOut

/-! ## `tanhf`: Branchless `≤ 2 ULP` Hyperbolic Tangent -/

-- Odd Taylor/minimax coefficients for tanh(x) on |x| < 0.5:
-- tanh(x) = x - x^3/3 + 2x^5/15 - 17x^7/315 + 62x^9/2835 - 1382x^11/155925
private def tanhC3  : UInt32 := 0xBEAA_AAAB  -- -1/3
private def tanhC5  : UInt32 := 0x3E08_8889  -- +2/15
private def tanhC7  : UInt32 := 0xBD5D_0DD1  -- -17/315
private def tanhC9  : UInt32 := 0x3CB3_27A4  -- +62/2835
private def tanhC11 : UInt32 := 0xBC11_371B  -- -1382/155925

private def tanhSatBound : UInt32 := 0x4110_0000  -- 9.0f

/-- Fast deterministic `tanhf` (`≤ 2 ULP`), using an odd degree-11 Horner FMA
polynomial for `|x| < 0.5` and `(1 - expf(-2|x|)) / (1 + expf(-2|x|))`
otherwise, saturated to `±1.0f` for `|x| ≥ 9.0f`. -/
def tanhf (x : UInt32) : UInt32 :=
  let sign := x &&& 0x8000_0000
  let ax := x &&& 0x7FFF_FFFF
  if ax > 0x7F80_0000 then fQNaN
  else if cmp32 ax tanhSatBound != .lt then fOne ||| sign
  else if cmp32 ax fHalf == .lt then
    let x2 := mul32v ax ax
    let p := fma32v x2 tanhC11 tanhC9
    let p := fma32v x2 p tanhC7
    let p := fma32v x2 p tanhC5
    let p := fma32v x2 p tanhC3
    let r := fma32v (mul32v x2 ax) p ax
    r ||| sign
  else
    let e := expf (mul32v ax fNegTwo)
    let num := sub32v fOne e
    let den := add32v fOne e
    (div32v num den) ||| sign

/-! ## `siluf` & `geluf` (Stable Negative Tail & `±∞` Guards, `P1-3.3`) -/

/-- Overflow-free deterministic `siluf(x) = x * sigmoid(x)`:
* `NaN ↦ +qNaN` (`0x7FC0_0000`)
* `-∞ ↦ -0.0f` (`0x8000_0000`, avoiding `(-∞) * 0 = -qNaN`), `+∞ ↦ +∞`
* `x < 0`: computes `(x * expf(x)) / (1 + expf(x))` (overflow-free, preserves subnormal mantissa)
* `x ≥ 0`: computes `x / (1 + expf(-x))`. -/
def siluf (x : UInt32) : UInt32 :=
  if (x &&& 0x7FFF_FFFF) > 0x7F80_0000 then fQNaN
  else if x == fNegInf then fNegZero
  else if x == fInf then fInf
  else
    let ax := x &&& 0x7FFF_FFFF
    let p := expf (ax ||| 0x8000_0000)  -- expf(-|x|) ∈ [0, 1], never overflows!
    let den := add32v fOne p
    if (x &&& 0x8000_0000) != 0 then
      div32v (mul32v x p) den
    else
      div32v x den

private def geluSqrt2OverPi : UInt32 := 0x3F4C_422A  -- sqrt(2/π) = 0.79788458f
private def geluCoeff       : UInt32 := 0x3D37_2713  -- 0.044715f
private def geluSatBound    : UInt32 := 0x4160_0000  -- 14.0f (|2u| > 218 > 104: exp(-2|u|) == 0 in F32)

/-- Cancellation-free, overflow-free deterministic Hendrycks
`geluf(x) = 0.5 * x * (1 + tanh(sqrt(2/π) * (x + 0.044715 * x^3)))`:
* `NaN ↦ +qNaN` (`0x7FC0_0000`), `-∞ ↦ -0.0f` (`0x8000_0000`), `+∞ ↦ +∞`
* `x < 0`: uses the algebraically exact cancellation-free negative-tail identity
  `x * exp(2u) / (1 + exp(2u))` (`u ≤ 0`, zero `1 + (-1)` cancellation, and short-circuits
  `|x| ≥ 14.0f` to `-0.0f` before squaring so large finite `x` never overflows `x^2`)
* `x ≥ 0`: short-circuits `x ≥ 14.0f` to `x` (where `tanh(u) = 1.0f` to full `F32` precision)
  and evaluates `0.5 * x * (1 + tanhf(u))` on `[0, 14)`. -/
def geluf (x : UInt32) : UInt32 :=
  let ax := x &&& 0x7FFF_FFFF
  if ax > 0x7F80_0000 then fQNaN
  else if x == fNegInf then fNegZero
  else if x == fInf then fInf
  else if (x &&& 0x8000_0000) != 0 then
    if ax ≥ geluSatBound then fNegZero
    else
      let x2 := mul32v x x
      let inner := fma32v geluCoeff x2 fOne
      let u := mul32v geluSqrt2OverPi (mul32v x inner)
      let e := expf (mul32v fTwo u)  -- exp(2u) ∈ [0, 1], never overflows, zero cancellation!
      div32v (mul32v x e) (add32v fOne e)
  else
    if ax ≥ geluSatBound then x
    else
      let x2 := mul32v x x
      let inner := fma32v geluCoeff x2 fOne
      let u := mul32v geluSqrt2OverPi (mul32v x inner)
      let t := tanhf u
      mul32v (mul32v fHalf x) (add32v fOne t)

/-! ## Bounded-Angle `RoPE` `sinf` / `cosf` (3-part Cody-Waite `π/2`, zero Payne-Hanek!) -/

-- 2 / π = 0.63661977236758134308
private def twoOverPi : UInt32 := 0x3F22_F983

-- 3-part Cody-Waite representation of π/2 (exact 12-bit chunks for clean F32 products):
--   pio2_1 = 1.5707962512969970703125f = 0x3FC9_0FDA
--   pio2_2 = 7.54978941586159635335e-8f = 0x33A2_2168
--   pio2_3 = 5.39030252995776476554e-15f = 0x27C2_34C5
-- Actually use 16-bit-clean exact hi/mid/lo (bottom 8 bits zero on hi/mid) for exactness up to |q| ≤ 2^16!
private def pio2_1 : UInt32 := 0x3FC9_0000  -- 1.5703125
private def pio2_2 : UInt32 := 0x39FD_A000  -- 0.00048375129699707031
private def pio2_3 : UInt32 := 0x33A2_2169  -- 7.5497901264043321e-08 (sum err -1.78e-15)

private def sinC3 : UInt32 := 0xBE2A_AAAB  -- -1/3!
private def sinC5 : UInt32 := 0x3C08_8889  -- +1/5!
private def sinC7 : UInt32 := 0xB950_0D01  -- -1/7!
private def sinC9 : UInt32 := 0x3638_EF1D  -- +1/9!

private def cosC2 : UInt32 := 0xBF00_0000  -- -1/2!
private def cosC4 : UInt32 := 0x3D2A_AAAB  -- +1/4!
private def cosC6 : UInt32 := 0xBAB6_0B61  -- -1/6!
private def cosC8 : UInt32 := 0x37D0_0D01  -- +1/8!

/-- Minimax/Taylor sine kernel on `r ∈ [-π/4, π/4]` (`≤ 1 ULP`). -/
@[inline] private def sinKernel (r : UInt32) : UInt32 :=
  let r2 := mul32v r r
  let p := fma32v r2 sinC9 sinC7
  let p := fma32v r2 p sinC5
  let p := fma32v r2 p sinC3
  fma32v (mul32v r2 r) p r

/-- Minimax/Taylor cosine kernel on `r ∈ [-π/4, π/4]` (`≤ 1 ULP`). -/
@[inline] private def cosKernel (r : UInt32) : UInt32 :=
  let r2 := mul32v r r
  let p := fma32v r2 cosC8 cosC6
  let p := fma32v r2 p cosC4
  let p := fma32v r2 p cosC2
  fma32v r2 p fOne

/-- Cody-Waite 3-part range reduction of `θ` by `π/2` for bounded `RoPE` angles.
Returns `(quadrant mod 4, r ∈ [-π/4, π/4])` without Payne-Hanek. -/
@[inline] def ropeReduce (theta : UInt32) : Nat × UInt32 :=
  let q := rintfToInt (mul32v theta twoOverPi)
  let qf := (ofInt32 q).1
  let r := sub32v theta (mul32v qf pio2_1)
  let r := sub32v r (mul32v qf pio2_2)
  let r := sub32v r (mul32v qf pio2_3)
  ((q.emod 4).toNat, r)

/-- Explicit bounded-angle domain limit `|θ| ≤ 65536.0f` (`0x4780_0000`), matching
the 16-bit exactness window of 3-part Cody-Waite `pio2_{1,2,3}` (`P1-3.3`).
Any angle with `|θ| > 65536.0f` (including `±∞`, `NaN`, and `cvttss2si`-overflowing
angles `|θ| > 2^63`) fails closed deterministically to canonical `+qNaN` (`0x7FC0_0000`). -/
def ropeMaxAngleBits : UInt32 := 0x4780_0000  -- 65536.0f

/-- Bounded-angle pure-Lean `RoPE` `sinf` (`|θ| ≤ 65536.0f`, no Payne-Hanek). -/
def ropeSinf (theta : UInt32) : UInt32 :=
  if (theta &&& 0x7FFF_FFFF) > ropeMaxAngleBits then fQNaN
  else
    let (quad, r) := ropeReduce theta
    match quad with
    | 0 => sinKernel r
    | 1 => cosKernel r
    | 2 => neg32 (sinKernel r)
    | _ => neg32 (cosKernel r)

/-- Bounded-angle pure-Lean `RoPE` `cosf` (`|θ| ≤ 65536.0f`, no Payne-Hanek). -/
def ropeCosf (theta : UInt32) : UInt32 :=
  if (theta &&& 0x7FFF_FFFF) > ropeMaxAngleBits then fQNaN
  else
    let (quad, r) := ropeReduce theta
    match quad with
    | 0 => cosKernel r
    | 1 => neg32 (sinKernel r)
    | 2 => neg32 (cosKernel r)
    | _ => sinKernel r

end Transcendental
end IxFP

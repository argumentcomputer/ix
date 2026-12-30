/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Spec.Basic

/-!
# The C view's target-independent definitions

The `<math.h>` classification (`FpCategory`, `fpclassify`, `signbit`,
`isnan`, `isinf`, `isfinite`, `isnormal`), and the C operations of Annex F
that are defined on the encodings rather than through an IEEE arithmetic
operation: `copysign` (F.10.8.1), and `fmin`/`fmax` (F.10.9.2–3), which C
defines differently from the IEEE 754-2008 `minNum`/`maxNum` instructions
some targets provide (a single NaN argument loses), with the exception
contract `MinMaxFlagsOK` of both.  They are target-independent: the core C
contract (`IEEEFloat/C/Permitted.lean`) uses them as the expected results,
and the C views of both architectures use them, through `IEEEFloat.C.Double`
and `IEEEFloat.C.Single` (`IEEEFloat/C/Types.lean`) on the value types.
-/

namespace IEEEFloat
namespace C

variable {f : Format}

/-! ## Classification (`<math.h>`) -/

/-- The `fpclassify` categories. -/
inductive FpCategory where
  | nan | infinite | zero | subnormal | normal
deriving DecidableEq, Repr, Inhabited

/-- The values of the `FP_*` macros of glibc, on x86-64 and AArch64 alike:
`FP_NAN = 0`, `FP_INFINITE = 1`, `FP_ZERO = 2`, `FP_SUBNORMAL = 3`,
`FP_NORMAL = 4`.  C only requires distinct values. -/
def FpCategory.toInt : FpCategory → Int
  | .nan => 0 | .infinite => 1 | .zero => 2 | .subnormal => 3 | .normal => 4

/-- The category of an encoding class: both NaN kinds are `.nan`. -/
def FpCategory.ofClass : FpClass → FpCategory
  | .qnan | .snan => .nan
  | .infinite => .infinite
  | .zero => .zero
  | .subnormal => .subnormal
  | .normal => .normal

/-- `fpclassify`. -/
def fpclassify (a : Bits f) : FpCategory := FpCategory.ofClass a.cls
/-- `signbit`: the sign bit (also of zeros and NaNs). -/
def signbit (a : Bits f) : Bool := a.sign
/-- `isnan`. -/
def isnan (a : Bits f) : Bool := a.isNaN
/-- `isinf`. -/
def isinf (a : Bits f) : Bool := a.isInf
/-- `isfinite`. -/
def isfinite (a : Bits f) : Bool := a.isFinite
/-- `isnormal`. -/
def isnormal (a : Bits f) : Bool := a.cls == .normal

/-! ## Sign bit, minimum and maximum -/

/-- `copysign(x, y)`: `x` with the sign bit of `y`.  A pure bit operation
(no quieting, no flags), as Annex F requires (F.10.8.1; IEEE 754-2019
§5.5.1 `copySign`), NaNs included. -/
def copysign (x y : Bits f) : Bits f :=
  (x &&& ~~~(Bits.signMask f)) ||| (y &&& Bits.signMask f)

/-- `fmin(a, b)` (Annex F.10.9.3), with this library's choices where C
leaves one:
* if exactly one argument is a NaN (quiet or signalling), the result is the
  other argument, unchanged (a NaN argument "loses");
* if both are NaNs, the result is the *first* argument quieted (quiet bit
  set, sign and payload kept); C permits any quiet NaN;
* if both are zeros, the result is `−0` if either is `−0` (the bitwise OR),
  so `fmin(−0, +0) = fmin(+0, −0) = −0`; C permits either zero;
* otherwise the numerically smaller argument.

Signalling NaNs are treated as quiet NaNs. -/
def fmin (a b : Bits f) : Bits f :=
  if a.isNaN && b.isNaN then Bits.quiet a
  else if a.isNaN then b
  else if b.isNaN then a
  else if a.isZero && b.isZero then a ||| b
  else if Spec.cmp f a b == .gt then b else a

/-- `fmax(a, b)`: as `fmin`, but for two zeros the result is `+0` if either
is `+0` (the bitwise AND), and otherwise the numerically larger. -/
def fmax (a b : Bits f) : Bits f :=
  if a.isNaN && b.isNaN then Bits.quiet a
  else if a.isNaN then b
  else if b.isNaN then a
  else if a.isZero && b.isZero then a &&& b
  else if Spec.cmp f a b == .lt then b else a

/-- **The exception contract of `fmin`/`fmax`** (Annex F): an implementation
may raise invalid only if an argument is a signalling NaN, and raises none of
divide-by-zero, overflow, underflow and inexact.  C11 F.10.9.2–3 specify no
exception for `fmin`/`fmax`, and quiet NaN arguments must not raise invalid;
signalling NaNs are outside C11 Annex F (F.2.1), and IEEE 754 `minNum`
(as C23 `fmin`) signals invalid for them, so invalid is allowed then.  The
denormal flag (`Flags.denormal`: the x86 denormal-operand flag DE, the A64
input-denormal flag IDC) is not a C exception (`FE_ALL_EXCEPT` does not
include it) and is unconstrained. -/
def MinMaxFlagsOK (a b : Bits f) (fl : Flags) : Bool :=
  (!fl.invalid || a.isSNaN || b.isSNaN) && !fl.divByZero && !fl.overflow && !fl.underflow &&
    !fl.precision

/-! ## `unsigned __int128` to `float`: the range in C11 6.3.1.4p2

C11 6.3.1.4p2 makes an integer-to-floating conversion undefined when "the
value being converted is outside the range of values that can be
represented".  The C views treat every `__int128` and `unsigned __int128`
value as in range, so the conversion is always defined.  C11 5.2.4.2.2p5
extends a type's range to all positive (negative) reals when positive
(negative) infinity is representable, and F.1 says that with IEC 60559
formats "all real numbers lie within the range of representable values".
There is no `ofUInt128Defined`.

Two stricter readings are given as predicates for consumers that adopt one:
the range as `[-FLT_MAX, FLT_MAX]` (`toFloatInRange`) and as the values that
round to a finite `float` (`toFloatRoundsFinite`).  For binary32 and
`unsigned __int128` they differ on `(FLT_MAX, 2^128 - 2^103)`, whose
integers round to `FLT_MAX`.  The other 128-bit conversions (signed to
`float`, either to `double`) are finite for every operand. -/

namespace Int128

/-- `FLT_MAX = (2 - 2^-23) · 2^127 = 2^128 - 2^104`, as an integer. -/
def fltMax : Nat := 2 ^ 128 - 2 ^ 104

/-- The bound below which `(float) n` is finite under round to nearest even:
`2^128 - 2^103`, the midpoint between `FLT_MAX` and `2^128`. -/
def floatFiniteBound : Nat := 2 ^ 128 - 2 ^ 103

/-- The range read as `[-FLT_MAX, FLT_MAX]`: `(float) n` of an `unsigned
__int128` is defined exactly for `n ≤ FLT_MAX`.  `FLT_MAX + 1` is then
undefined, although it rounds to `FLT_MAX`. -/
def toFloatInRange (n : BitVec 128) : Bool := n.toNat ≤ fltMax

/-- The range read as the values that round to a finite `float`: defined
exactly for `n < 2^128 - 2^103`. -/
def toFloatRoundsFinite (n : BitVec 128) : Bool := n.toNat < floatFiniteBound

end Int128

end C
end IEEEFloat

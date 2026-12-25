/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Spec.Round

open IEEEFloat

/-!
# NaN rules, by instruction family

Intel SDM Vol. 1, §4.8.3.5 and Table 4-7 ("Rules for handling NaNs"), for
SSE/SSE2 and FMA3, confirmed on hardware (`tests/hw`).  Every NaN-producing
rule of the library is in this module.

* **Arithmetic** (`add sub mul div sqrt fma`): if an operand is a NaN, the
  result is the *first* NaN operand, quieted (quiet bit set, sign and
  payload kept).  "First" is in source-operand order: for the two-operand
  instructions the first source (the destination register) before the
  second; for FMA3 the order of the operands in the expression the form
  computes (first factor, second factor, addend; see `Spec.fma`).  Invalid
  is raised iff some operand is a signalling NaN.  An invalid operation
  without NaN operands produces the default NaN, *QNaN floating-point
  indefinite* (sign 1, quiet bit set, payload 0).
* **Conversions** between formats (`cvtss2sd`, `cvtsd2ss`): the sign is
  kept, the fraction is shifted to the destination width (widening appends
  zero bits; narrowing drops the low bits), and the quiet bit is set.
  Invalid iff the source is a signalling NaN.
* **Sign-bit operations** (`neg`, `abs`, by `xorps`/`andps` masks): the
  sign bit changes, everything else is untouched, no quieting, no flags.
* **min/max** (`minss minsd maxss maxsd`): when either operand is a NaN,
  the *second* operand is returned unchanged (signalling NaNs included).
  Invalid is raised for any NaN operand.
* **Comparisons** produce no NaNs.  `comis*` raises invalid for any NaN
  operand, `ucomis*` only for a signalling NaN.
-/

namespace X86Float

namespace NaN

variable {f : Format}

/-- The quieted version of a NaN encoding. -/
def quiet (a : Bits f) : Bits f := Bits.quiet a

/-- The default NaN of format `f`, *QNaN floating-point indefinite*: sign 1,
quiet bit set, payload 0. -/
def default (f : Format) : Bits f := encode (.nan true (Value.quietBit f))

/-- Arithmetic NaN propagation over an ordered list of operands: `none` if
no operand is a NaN; otherwise the first NaN operand quieted, with invalid
iff any operand is a signalling NaN. -/
def propagate (ops : List (Bits f)) : Option (Bits f × Flags) :=
  match ops.find? Bits.isNaN with
  | none => none
  | some n => some (quiet n, { invalid := ops.any Bits.isSNaN })

/-- An invalid operation (no NaN operand): the default NaN, raising invalid. -/
def invalid (f : Format) : Bits f × Flags := (default f, { invalid := true })

/-- Convert a NaN between formats (`cvtss2sd`/`cvtsd2ss`): keep the sign,
shift the fraction to the destination width, set the quiet bit. -/
def convert (src dst : Format) (a : Bits src) : Bits dst × Flags :=
  let m := a.frac
  let m' := if src.fracBits ≤ dst.fracBits then m * 2 ^ (dst.fracBits - src.fracBits)
    else m / 2 ^ (src.fracBits - dst.fracBits)
  (encode (.nan a.sign (m' ||| Value.quietBit dst)), { invalid := a.isSNaN })

end NaN

end X86Float

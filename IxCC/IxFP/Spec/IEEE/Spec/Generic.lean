/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Policy

/-!
# The operations, generic in an architecture policy

(The comparisons `compare`, `eq`, `lt`, `le`, `unordered` and IEEE
`minimum`/`maximum` and their `…Number` forms are at the end.)

Each operation is specified once, for every policy `P`:

1. **unpack** the operands (`P.unpack1/2/3`: input flushing, whose flags are
   added to the result's);
2. **NaN operands**: if NaN processing (`P.nan.nan1/2/3`) gives a result,
   that is the result (for `fma`, `P.fmaZeroInfQNaN` may replace it by the
   default NaN when the factors are `0` and `∞` and the addend is a quiet
   NaN);
3. an explicit case split on the special values: invalid operations give
   `P.invalid` (the default NaN with invalid), infinities and exact zeros
   their IEEE 754 results, with the denormal flag of the operands that the
   policy raises (`P.denormalFlag`);
4. otherwise `P.finite` of the exact rational result: `Policy.round`, with
   the policy's tininess rule and output flushing, and the IEEE 754 §6.3
   sign of an exact zero.

Architecture layers instantiate `P` (`X86Float.x86Policy`,
`AArch64Float.aarch64Policy env`, …).  Operand order: `add P f rm a b` is `a + b`,
`fma` computes `x * y + z`; architecture layers map their instruction
operands onto these.
-/

namespace IEEEFloat

namespace Spec

/-- Tininess of the square root of a finite positive `x` (the value of a
representable number) under the rule `t`: after rounding, the root chosen
at the unbounded quantum is below `2^emin`; before rounding, `√x < 2^emin`,
that is `x < 2^(2·emin)`. -/
def sqrtTiny (t : Tininess) (f : Format) (rm : RoundingMode) (x : Rat) : Bool :=
  match t with
  | .afterRounding =>
    decide ((sqrtChoose rm x (Int.fdiv (floorLog2 x) 2 - f.fracBits)).1 < (2 : Rat) ^ f.emin)
  | .beforeRounding => decide (x < (2 : Rat) ^ (2 * f.emin))

/-- `sqrtPos` with the tininess rule `t` (`sqrtPosWith .afterRounding` is
`sqrtPos`, by `rfl`). -/
def sqrtPosWith (t : Tininess) (f : Format) (rm : RoundingMode) (x : Rat) : Bits f × Flags :=
  let E := Int.fdiv (floorLog2 x) 2
  let (r, exact) := sqrtChoose rm x (f.quantumExp E)
  let tiny := match t with
    | .afterRounding => decide ((sqrtChoose rm x (E - f.fracBits)).1 < (2 : Rat) ^ f.emin)
    | .beforeRounding => decide (x < (2 : Rat) ^ (2 * f.emin))
  ((roundBits f rm r).1, { precision := !exact, underflow := !exact && tiny })

theorem sqrtPosWith_afterRounding : sqrtPosWith .afterRounding = sqrtPos := rfl

/-- Round a finite value to an integer in mode `rm` (toward zero is
`truncate`). -/
def roundInt (f : Format) (rm : RoundingMode) (v : Value f) : Int :=
  match rm with
  | .towardZero => truncate f v
  | rm => if v.sign then -((roundToInt rm true (-v.rat) : Nat) : Int) else (roundToInt rm false v.rat : Int)

/-- Float to integer, specification form in mode `rm`: round to an integer;
`none` for a NaN or an infinity, or when the rounded integer is outside
`[lo, hi]`.  In `.towardZero` this is `toInt?`. -/
def toIntRound? (f : Format) (rm : RoundingMode) (lo hi : Int) (a : Bits f) : Option Int :=
  match decode a with
  | .finite .. => let t := roundInt f rm (decode a); if lo ≤ t ∧ t ≤ hi then some t else none
  | _ => none

theorem toIntRound?_towardZero (f : Format) : toIntRound? f .towardZero = toInt? f := rfl

variable (P : Policy) (f : Format) (rm : RoundingMode)

/-- Square root of a finite positive `x` under the policy (tininess and
output flushing). -/
def sqrtPosP (x : Rat) : Bits f × Flags :=
  match P.flushOutput f with
  | none =>
    let r := sqrtPosWith P.tininess f rm x
    bif P.exactTinyUnderflow && sqrtTiny P.tininess f rm x then (r.1, { r.2 with underflow := true })
    else r
  | some fl => if sqrtTiny P.tininess f rm x then (zero f false, fl) else sqrtPosWith P.tininess f rm x

/-! ## Arithmetic -/

/-- Addition `a + b`. -/
def add (a b : Bits f) : Bits f × Flags :=
  P.unpack2 a b fun a b =>
  match P.nan.nan2 a b with
  | some r => r
  | none =>
    match decode a, decode b with
    | .inf s, .inf t => if s == t then (inf f s, {}) else P.invalid f
    | .inf s, _ => (inf f s, P.denormalFlag f [b])
    | _, .inf t => (inf f t, P.denormalFlag f [a])
    | x, y =>
      let (r, fl) := P.finite f rm (x.rat + y.rat) (sumZeroSign f rm x y)
      (r, fl ||| P.denormalFlag f [a, b])

/-- Subtraction `a - b`. -/
def sub (a b : Bits f) : Bits f × Flags :=
  P.unpack2 a b fun a b =>
  match P.nan.nan2 a b with
  | some r => r
  | none =>
    match decode a, decode b with
    | .inf s, .inf t => if s != t then (inf f s, {}) else P.invalid f
    | .inf s, _ => (inf f s, P.denormalFlag f [b])
    | _, .inf t => (inf f (!t), P.denormalFlag f [a])
    | x, y =>
      let y' : Value f := match y with | .finite s be m => .finite (!s) be m | v => v
      let (r, fl) := P.finite f rm (x.rat - y.rat) (sumZeroSign f rm x y')
      (r, fl ||| P.denormalFlag f [a, b])

/-- Multiplication `a * b`. -/
def mul (a b : Bits f) : Bits f × Flags :=
  P.unpack2 a b fun a b =>
  match P.nan.nan2 a b with
  | some r => r
  | none =>
    let s := a.sign != b.sign
    match decode a, decode b with
    | .inf _, y => if y.isZero then P.invalid f else (inf f s, P.denormalFlag f [b])
    | x, .inf _ => if x.isZero then P.invalid f else (inf f s, P.denormalFlag f [a])
    | x, y =>
      let (r, fl) := P.finite f rm (x.rat * y.rat) s
      (r, fl ||| P.denormalFlag f [a, b])

/-- Division `a / b`. -/
def div (a b : Bits f) : Bits f × Flags :=
  P.unpack2 a b fun a b =>
  match P.nan.nan2 a b with
  | some r => r
  | none =>
    let s := a.sign != b.sign
    match decode a, decode b with
    | .inf _, .inf _ => P.invalid f
    | .inf _, _ => (inf f s, P.denormalFlag f [b])
    | _, .inf _ => (zero f s, P.denormalFlag f [a])
    | x, y =>
      if y.isZero then
        if x.isZero then P.invalid f else (inf f s, { divByZero := true })
      else
        let (r, fl) := P.finite f rm (x.rat / y.rat) s
        (r, fl ||| P.denormalFlag f [a, b])

/-- Square root.  `√(±0) = ±0`, `√+∞ = +∞`; a negative nonzero operand is
invalid. -/
def sqrt (a : Bits f) : Bits f × Flags :=
  P.unpack1 a fun a =>
  match P.nan.nan1 a with
  | some r => r
  | none =>
    match decode a with
    | .inf false => (inf f false, {})
    | .inf true => P.invalid f
    | x =>
      if x.isZero then (a, {})
      else if x.sign then P.invalid f
      else let (r, fl) := sqrtPosP P f rm x.rat; (r, fl ||| P.denormalFlag f [a])

/-- Fused multiply-add `x * y + z` with a single rounding. -/
def fma (x y z : Bits f) : Bits f × Flags :=
  P.unpack3 x y z fun x y z =>
  let vx := decode x
  let vy := decode y
  let vz := decode z
  let zeroInf := (vx.isZero && vy.isInf) || (vx.isInf && vy.isZero)
  match P.nan.nan3 x y z with
  | some r =>
    bif P.fmaZeroInfQNaN && zeroInf && z.isQNaN && !x.isNaN && !y.isNaN then P.invalid f else r
  | none =>
    if zeroInf then P.invalid f else
    let ps := vx.sign != vy.sign
    if vx.isInf || vy.isInf then
      if vz.isInf && vz.sign != ps then P.invalid f
      else (inf f ps, P.denormalFlag f [x, y, z])
    else if vz.isInf then (inf f vz.sign, P.denormalFlag f [x, y, z])
    else
      let p := vx.rat * vy.rat
      let zs := if p = 0 && vz.isZero && ps == vz.sign then ps else rm == .down
      let (r, fl) := P.finite f rm (p + vz.rat) zs
      (r, fl ||| P.denormalFlag f [x, y, z])

/-! ## Conversions -/

/-- Conversion between formats: the policy's `convertHook` if it applies;
otherwise NaNs by the NaN rules, infinities and zeros keep their sign,
finite values are rounded to `dst`. -/
def convert (src dst : Format) (a : Bits src) : Bits dst × Flags :=
  match P.convertHook rm src dst a with
  | some r => r
  | none =>
  P.unpack1 a fun a =>
  match decode a with
  | .nan _ _ => P.nan.convert src dst a
  | .inf s => (encode (Value.inf s), {})
  | x =>
    let (r, fl) := P.finite dst rm x.rat x.sign
    (r, fl ||| P.denormalValue x)

omit f rm in
/-- **Converting a finite input rounds its value** (with its sign for an exact
zero), when the policy has neither a conversion hook for it nor input
flushing for the source format.  The flags add the policy's denormal flag of
the input. -/
theorem convert_of_isFinite {P : Policy} {rm : RoundingMode} {src dst : Format} {a : Bits src}
    (hh : P.convertHook rm src dst a = none) (hi : P.flushInput src = none)
    (ha : a.isFinite = true) :
    convert P rm src dst a =
      ((P.finite dst rm (decode a).rat (decode a).sign).1,
        (P.finite dst rm (decode a).rat (decode a).sign).2 ||| P.denormalValue (decode a)) := by
  unfold convert Policy.unpack1
  rw [hh, hi]
  dsimp only
  unfold Bits.isFinite at ha
  generalize decode a = x at ha ⊢
  cases x <;> simp_all [Value.isFinite]

/-- Integer to float: round the integer; zero gives `+0`. -/
def ofInt (n : Int) : Bits f × Flags := P.finite f rm n false

/-- Float to a `w`-bit integer (`signed` or unsigned), rounding in mode
`rm`: the integer when it is in range, raising precision if inexact;
otherwise (NaN, infinity, out of range) the policy's `intInvalid`. -/
def toInt (signed : Bool) (w : Nat) (a : Bits f) : BitVec w × Flags :=
  P.unpack1 a fun a =>
  match toIntRound? f rm (bif signed then -(2 ^ (w - 1) : Int) else 0)
      (bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1) a with
  | none => P.intInvalid signed w a
  | some t => (BitVec.ofInt w t, { precision := ((t : Rat) != (decode a).rat) })

/-! ## Comparisons

IEEE 754-2019 §5.11: comparisons never raise anything but invalid, which
the quiet predicates (`compareQuietEqual`, `compareQuietUnordered`) raise
only for a signalling NaN operand and the signalling ones
(`compareSignalingLess`, `compareSignalingLessEqual`) for any NaN operand.
Under a policy the operands are unpacked first, so with input flushing a
subnormal compares as a zero of its sign (equal to the other zeros) and the
flush flags are raised; an unflushed subnormal operand of an ordered
comparison raises the denormal flag if the policy has one.  Architecture
layers map their instruction encodings (x86 `ucomis*`/`comis*` and their
RFLAGS, A64 `fcmp`/`fcmpe` and NZCV) onto `compare`. -/

/-- The flags of comparing `a` with `b` (already unpacked): invalid for a
signalling NaN, or for any NaN if `signaling`; the denormal flag of the
policy for an ordered pair with a subnormal. -/
def cmpFlags (signaling : Bool) (a b : Bits f) : Flags :=
  { invalid := bif signaling then a.isNaN || b.isNaN else a.isSNaN || b.isSNaN,
    denormal := P.denormalOperand && (!(a.isNaN || b.isNaN) && (a.isSubnormal || b.isSubnormal)) }

/-- The four-way comparison under the policy, with its flags. -/
def compare (signaling : Bool) (a b : Bits f) : Cmp × Flags :=
  P.unpack2 a b fun a b => (cmp f a b, cmpFlags P f signaling a b)

/-- IEEE `compareQuietEqual`. -/
def eq (a b : Bits f) : Bool × Flags :=
  let (c, fl) := compare P f false a b
  (c == .eq, fl)

/-- IEEE `compareSignalingLess`. -/
def lt (a b : Bits f) : Bool × Flags :=
  let (c, fl) := compare P f true a b
  (c == .lt, fl)

/-- IEEE `compareSignalingLessEqual`. -/
def le (a b : Bits f) : Bool × Flags :=
  let (c, fl) := compare P f true a b
  (c == .lt || c == .eq, fl)

/-- IEEE `compareQuietUnordered`. -/
def unordered (a b : Bits f) : Bool × Flags :=
  let (c, fl) := compare P f false a b
  (c == .unordered, fl)

/-! ## minimum and maximum

IEEE 754-2019 §9.6.  `minimum(x, y)` is `x` if `x < y`, `y` if `y < x`, and a
quiet NaN if either operand is a NaN; for this operation `−0` is less than
`+0`.  `minimumNumber` is the same except that a NaN operand loses to a
number: the result is a NaN only if both operands are.  `maximum` and
`maximumNumber` are the duals.  The only exception is invalid, for a
signalling NaN operand.  Under a policy the operands are unpacked first, a
NaN result is the policy's NaN processing, and, as for the ordered
comparisons, two operands that are not NaNs raise the policy's denormal flag
if one of them is subnormal. -/

/-- The lesser (`max = false`) or greater (`max = true`) of two operands that
are not NaNs, with `−0 < +0`.  Equal nonzero operands have the same encoding,
so which of them is returned does not matter. -/
def minMaxSel (max : Bool) (a b : Bits f) : Bits f :=
  if a.isZero && b.isZero then bif a.sign != max then a else b
  else if cmp f a b == .gt then (bif max then a else b) else (bif max then b else a)

/-- IEEE `minimum` (`max = false`) and `maximum` (`max = true`). -/
def minMax754 (max : Bool) (a b : Bits f) : Bits f × Flags :=
  P.unpack2 a b fun a b =>
  match P.nan.nan2 a b with
  | some r => r
  | none => (minMaxSel f max a b, P.denormalFlag f [a, b])

/-- IEEE `minimumNumber` (`max = false`) and `maximumNumber` (`max = true`). -/
def minMaxNumber754 (max : Bool) (a b : Bits f) : Bits f × Flags :=
  P.unpack2 a b fun a b =>
  if a.isNaN && b.isNaN then
    match P.nan.nan2 a b with
    | some r => r
    | none => (a, { invalid := a.isSNaN || b.isSNaN })
  else if a.isNaN then (b, { invalid := a.isSNaN })
  else if b.isNaN then (a, { invalid := b.isSNaN })
  else (minMaxSel f max a b, P.denormalFlag f [a, b])

/-- IEEE `minimum`. -/
def minimum (a b : Bits f) : Bits f × Flags := minMax754 P f false a b
/-- IEEE `maximum`. -/
def maximum (a b : Bits f) : Bits f × Flags := minMax754 P f true a b
/-- IEEE `minimumNumber`. -/
def minimumNumber (a b : Bits f) : Bits f × Flags := minMaxNumber754 P f false a b
/-- IEEE `maximumNumber`. -/
def maximumNumber (a b : Bits f) : Bits f × Flags := minMaxNumber754 P f true a b

omit rm in
/-- The flags of `minimum`/`maximum` on two numbers, without input flushing: the policy's
denormal flag of the operands. -/
theorem minMax754_flags {P : Policy} {f : Format} (hP : P.flushInput f = none) (hl : P.nan.Lawful)
    (max : Bool) {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    (minMax754 P f max a b).2 = P.denormalFlag f [a, b] := by
  unfold minMax754 Policy.unpack2
  rw [hP]
  simp only [hl.nan2_none a b ha hb]

omit rm in
/-- The same for `minimumNumber`/`maximumNumber`. -/
theorem minMaxNumber754_flags {P : Policy} {f : Format} (hP : P.flushInput f = none) (max : Bool)
    {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    (minMaxNumber754 P f max a b).2 = P.denormalFlag f [a, b] := by
  unfold minMaxNumber754 Policy.unpack2
  rw [hP]
  simp [ha, hb]

end Spec

end IEEEFloat

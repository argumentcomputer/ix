/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Spec.Basic
import IxFP.Spec.X86.Spec.NaN
import IxFP.Spec.X86.Policy

open IEEEFloat

/-!
# The x86 operations

The SSE/SSE2 and FMA3 scalar operations, with every exception masked and
neither DAZ nor FTZ (`X86Float.EnvOps` adds those), are the generic
operations of `IEEEFloat.Spec` at `x86Policy`:

| Instruction | Specification |
|---|---|
| `addss`/`addsd`, `subss`/`subsd` | `Spec.add x86Policy f rm a b`, `Spec.sub x86Policy f rm a b` |
| `mulss`/`mulsd`, `divss`/`divsd` | `Spec.mul x86Policy f rm a b`, `Spec.div x86Policy f rm a b` |
| `sqrtss`/`sqrtsd` | `Spec.sqrt x86Policy f rm a` |
| `vfmadd*` | `Spec.fma x86Policy f rm x y z`, and `fmadd132`/`fmadd213`/`fmadd231` below |
| `cvtss2sd`, `cvtsd2ss` | `Spec.convert x86Policy rm src dst a` |
| `cvtsi2ss`/`cvtsi2sd` | `Spec.ofInt x86Policy f rm n` |
| `cvttss2si`/`cvttsd2si` | `Spec.toInt x86Policy f .towardZero true w a` |
| `ucomiss`/`ucomisd`, `comiss`/`comisd` | `Spec.compare x86Policy f false a b`, `Spec.compare x86Policy f true a b` |
| IEEE predicates | `Spec.eq`, `Spec.lt`, `Spec.le`, `Spec.unordered` at `x86Policy` |

This module adds what has no generic counterpart: the RFLAGS encoding of a
comparison (`rflags`), the operand orders of the FMA3 forms, and
`minss`/`maxss`, which return an operand.  Results are bits, and every
operation also returns the flags it raises.

Exception priority (Intel SDM Vol. 1 §4.9.2), highest first:
1. invalid caused by a signalling NaN operand;
2. a quiet NaN operand (not an exception, but it suppresses the rest);
3. any other invalid operation, or divide-by-zero;
4. denormal operand;
5. overflow and underflow (with precision);
6. precision.
Only the denormal-operand condition lets lower-priority conditions be
reported as well, so the denormal flag is raised exactly when no condition
of priority 1–3 applies and some operand is subnormal.

Operand order: `Spec.add x86Policy f rm a b` is `addsd` with `a` in the
destination register (the first source) and `b` the second source;
similarly for the others.  The FMA NaN priority is `x`, then `y`, then
`z`: `0 × ∞ + qNaN` returns `z` with no invalid flag (Intel SDM Vol. 1
§14.5.2, Table 14-17; the AMD EPYC 9R14 agrees), and `0 × ∞` with a non-NaN addend
is invalid with the default NaN.
-/

namespace X86Float

namespace SSE
open IEEEFloat.Spec

/-- The RFLAGS bits set by `ucomis*`/`comis*` for a comparison result: ZF
(`0x40`), PF (`0x04`), CF (`0x01`); OF, SF and AF are cleared. -/
def rflags : Cmp → Nat
  | .unordered => 0x45
  | .gt => 0x00
  | .lt => 0x01
  | .eq => 0x40

variable (f : Format) (rm : RoundingMode)

/-- `vfmadd132`: `dest = dest * src3 + src2`; Intel operands `(a, b, c)`
are the destination, second and third source. -/
def fmadd132 (a b c : Bits f) : Bits f × Flags := Spec.fma x86Policy f rm a c b
/-- `vfmadd213`: `dest = src2 * dest + src3`. -/
def fmadd213 (a b c : Bits f) : Bits f × Flags := Spec.fma x86Policy f rm b a c
/-- `vfmadd231`: `dest = src2 * src3 + dest`. -/
def fmadd231 (a b c : Bits f) : Bits f × Flags := Spec.fma x86Policy f rm b c a

/-- The denormal flag of a comparison: no NaN operand and some subnormal. -/
def cmpDenormal (a b : Bits f) : Bool :=
  !(a.isNaN || b.isNaN) && (a.isSubnormal || b.isSubnormal)

/-! ## min and max -/

/-- `minss`/`minsd`: `a < b ? a : b`.  When either operand is a NaN, or
both are zeros, the second operand is returned unchanged.  Invalid for any
NaN operand. -/
def min (a b : Bits f) : Bits f × Flags :=
  let r := if cmp f a b == .lt then a else b
  (r, { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b })

/-- `maxss`/`maxsd`: `a > b ? a : b`, otherwise the second operand. -/
def max (a b : Bits f) : Bits f × Flags :=
  let r := if cmp f a b == .gt then a else b
  (r, { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b })

/-- `ucomis*`: the generic quiet comparison, invalid only for a signalling
NaN, the denormal flag by `cmpDenormal`. -/
theorem compare_quiet (a b : Bits f) : Spec.compare x86Policy f false a b =
    (cmp f a b, { invalid := a.isSNaN || b.isSNaN, denormal := cmpDenormal f a b }) := rfl

/-- `comis*`: the generic signalling comparison, invalid for any NaN. -/
theorem compare_signaling (a b : Bits f) : Spec.compare x86Policy f true a b =
    (cmp f a b, { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b }) := rfl

/-- IEEE `compareQuietEqual` at `x86Policy`: `cmp = .eq`, with the `ucomis*` flags. -/
theorem eq_cmp (a b : Bits f) : Spec.eq x86Policy f a b =
    (cmp f a b == .eq, { invalid := a.isSNaN || b.isSNaN, denormal := cmpDenormal f a b }) := rfl

/-- IEEE `compareSignalingLess` at `x86Policy`, with the `comis*` flags. -/
theorem lt_cmp (a b : Bits f) : Spec.lt x86Policy f a b =
    (cmp f a b == .lt, { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b }) := rfl

/-- IEEE `compareSignalingLessEqual` at `x86Policy`, with the `comis*` flags. -/
theorem le_cmp (a b : Bits f) : Spec.le x86Policy f a b =
    (cmp f a b == .lt || cmp f a b == .eq,
      { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b }) := rfl

/-- IEEE `compareQuietUnordered` at `x86Policy`, with the `ucomis*` flags. -/
theorem unordered_cmp (a b : Bits f) : Spec.unordered x86Policy f a b =
    (cmp f a b == .unordered, { invalid := a.isSNaN || b.isSNaN, denormal := cmpDenormal f a b }) := rfl

/-! ## The operations unfolded at `x86Policy`

Each operation is the generic one at `x86Policy`, which has no input or
output flushing, raises the denormal flag and rounds with tininess after
rounding.  These equations state it as the case split with the x86 NaN
rules (`NaN.propagate`, `NaN.invalid`, `NaN.convert`), `Spec.finite`,
`Spec.sqrtPos` and `Spec.toInt?`, all by definitional unfolding. -/

section
open IEEEFloat.Spec (finite denormalFlag inf zero sumZeroSign sqrtPos toInt?)

theorem add_eq_cases (a b : Bits f) : Spec.add x86Policy f rm a b =
    match NaN.propagate [a, b] with
    | some r => r
    | none =>
      match decode a, decode b with
      | .inf s, .inf t => if s == t then (inf f s, {}) else NaN.invalid f
      | .inf s, _ => (inf f s, denormalFlag f [b])
      | _, .inf t => (inf f t, denormalFlag f [a])
      | x, y =>
        let (r, fl) := finite f rm (x.rat + y.rat) (sumZeroSign f rm x y)
        (r, fl ||| denormalFlag f [a, b]) := rfl

theorem sub_eq_cases (a b : Bits f) : Spec.sub x86Policy f rm a b =
    match NaN.propagate [a, b] with
    | some r => r
    | none =>
      match decode a, decode b with
      | .inf s, .inf t => if s != t then (inf f s, {}) else NaN.invalid f
      | .inf s, _ => (inf f s, denormalFlag f [b])
      | _, .inf t => (inf f (!t), denormalFlag f [a])
      | x, y =>
        let y' : Value f := match y with | .finite s be m => .finite (!s) be m | v => v
        let (r, fl) := finite f rm (x.rat - y.rat) (sumZeroSign f rm x y')
        (r, fl ||| denormalFlag f [a, b]) := rfl

theorem mul_eq_cases (a b : Bits f) : Spec.mul x86Policy f rm a b =
    match NaN.propagate [a, b] with
    | some r => r
    | none =>
      let s := a.sign != b.sign
      match decode a, decode b with
      | .inf _, y => if y.isZero then NaN.invalid f else (inf f s, denormalFlag f [b])
      | x, .inf _ => if x.isZero then NaN.invalid f else (inf f s, denormalFlag f [a])
      | x, y =>
        let (r, fl) := finite f rm (x.rat * y.rat) s
        (r, fl ||| denormalFlag f [a, b]) := rfl

theorem div_eq_cases (a b : Bits f) : Spec.div x86Policy f rm a b =
    match NaN.propagate [a, b] with
    | some r => r
    | none =>
      let s := a.sign != b.sign
      match decode a, decode b with
      | .inf _, .inf _ => NaN.invalid f
      | .inf _, _ => (inf f s, denormalFlag f [b])
      | _, .inf _ => (zero f s, denormalFlag f [a])
      | x, y =>
        if y.isZero then
          if x.isZero then NaN.invalid f else (inf f s, { divByZero := true })
        else
          let (r, fl) := finite f rm (x.rat / y.rat) s
          (r, fl ||| denormalFlag f [a, b]) := rfl

theorem sqrt_eq_cases (a : Bits f) : Spec.sqrt x86Policy f rm a =
    match NaN.propagate [a] with
    | some r => r
    | none =>
      match decode a with
      | .inf false => (inf f false, {})
      | .inf true => NaN.invalid f
      | x =>
        if x.isZero then (a, {})
        else if x.sign then NaN.invalid f
        else let (r, fl) := sqrtPos f rm x.rat; (r, fl ||| denormalFlag f [a]) := rfl

theorem fma_eq_cases (x y z : Bits f) : Spec.fma x86Policy f rm x y z =
    let vx := decode x
    let vy := decode y
    let vz := decode z
    let zeroInf := (vx.isZero && vy.isInf) || (vx.isInf && vy.isZero)
    match NaN.propagate [x, y, z] with
    | some r => r
    | none =>
      if zeroInf then NaN.invalid f else
      let ps := vx.sign != vy.sign
      if vx.isInf || vy.isInf then
        if vz.isInf && vz.sign != ps then NaN.invalid f
        else (inf f ps, denormalFlag f [x, y, z])
      else if vz.isInf then (inf f vz.sign, denormalFlag f [x, y, z])
      else
        let p := vx.rat * vy.rat
        let zs := if p = 0 && vz.isZero && ps == vz.sign then ps else rm == .down
        let (r, fl) := finite f rm (p + vz.rat) zs
        (r, fl ||| denormalFlag f [x, y, z]) := rfl

theorem convert_eq_cases (src dst : Format) (a : Bits src) :
    Spec.convert x86Policy rm src dst a =
    match decode a with
    | .nan _ _ => NaN.convert src dst a
    | .inf s => (encode (Value.inf s), {})
    | x =>
      let (r, fl) := finite dst rm x.rat x.sign
      (r, fl ||| { denormal := x.isSubnormal }) := rfl

/-- Integer to float is `finite` of the integer, `+0` for zero. -/
theorem ofInt_eq_finite (n : Int) : Spec.ofInt x86Policy f rm n = finite f rm n false := rfl

/-- `cvtts*2si`: truncation; a NaN, an infinity or an out-of-range input
gives the integer indefinite value and raises invalid, an inexact
truncation raises precision, and there is no denormal flag. -/
theorem toInt_eq_toInt? (w : Nat) (a : Bits f) : Spec.toInt x86Policy f .towardZero true w a =
    match toInt? f (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
    | none => (intIndefinite w, { invalid := true })
    | some t => (BitVec.ofInt w t, { precision := ((t : Rat) != (decode a).rat) }) := rfl

end

end SSE

end X86Float

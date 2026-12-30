/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Ref.Basic
import IxFP.Spec.IEEE.Ref.Round
import IxFP.Spec.IEEE.Ref.Generic
import IxFP.Spec.IEEE.Spec.Round
import IxFP.Spec.X86.Spec.Ops

open IEEEFloat

/-!
# The reference implementation at `x86Policy`

The x86 reference implementation is the generic one, `IEEEFloat.Ref` at
`x86Policy`: the specification's case split on operand classes, with every
finite computation done in exact `Int`/`Nat` arithmetic.  It is generic in
the format and the rounding mode, and slow.  `IEEEFloat.Ref.add_eq_spec` and the
rest prove it equal to the specification.  This module states each
operation at `x86Policy` as the case split with the x86 NaN rules, for the
proofs of the fast implementation.
-/

namespace X86Float
namespace SSE
open IEEEFloat.Ref

variable (f : Format) (rm : RoundingMode)

open IEEEFloat.Spec (inf zero denormalFlag)

/-! ## The operations unfolded at `x86Policy`

The generic reference at `x86Policy` as the case split with the x86 NaN
rules, `Ref.finiteInt`, `Ref.roundBits` and `Ref.sqrtPos`, by definitional
unfolding. -/

theorem ref_add_eq_cases (a b : Bits f) : Ref.add x86Policy f rm a b =
    match NaN.propagate [a, b] with
    | some r => r
    | none =>
      match decode a, decode b with
      | .inf s, .inf t => if s == t then (inf f s, {}) else NaN.invalid f
      | .inf s, _ => (inf f s, denormalFlag f [b])
      | _, .inf t => (inf f t, denormalFlag f [a])
      | x, y =>
        let (s, k) := sumExact f x y
        let (r, fl) := finiteInt f rm s k (Spec.sumZeroSign f rm x y)
        (r, fl ||| denormalFlag f [a, b]) := rfl

theorem ref_sub_eq_cases (a b : Bits f) : Ref.sub x86Policy f rm a b =
    match NaN.propagate [a, b] with
    | some r => r
    | none =>
      match decode a, decode b with
      | .inf s, .inf t => if s != t then (inf f s, {}) else NaN.invalid f
      | .inf s, _ => (inf f s, denormalFlag f [b])
      | _, .inf t => (inf f (!t), denormalFlag f [a])
      | x, y =>
        let y' : Value f := match y with | .finite s be m => .finite (!s) be m | v => v
        let (s, k) := sumExact f x y'
        let (r, fl) := finiteInt f rm s k (Spec.sumZeroSign f rm x y')
        (r, fl ||| denormalFlag f [a, b]) := rfl

theorem ref_mul_eq_cases (a b : Bits f) : Ref.mul x86Policy f rm a b =
    match NaN.propagate [a, b] with
    | some r => r
    | none =>
      let s := a.sign != b.sign
      match decode a, decode b with
      | .inf _, y => if y.isZero then NaN.invalid f else (inf f s, denormalFlag f [b])
      | x, .inf _ => if x.isZero then NaN.invalid f else (inf f s, denormalFlag f [a])
      | x, y =>
        let p := x.sig * y.sig
        let (r, fl) := if p = 0 then (encode (Value.zero s), {})
          else roundBits f rm s p 1 (x.qexp + y.qexp)
        (r, fl ||| denormalFlag f [a, b]) := rfl

theorem ref_div_eq_cases (a b : Bits f) : Ref.div x86Policy f rm a b =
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
          let (r, fl) := if x.sig = 0 then (encode (Value.zero s), {})
            else roundBits f rm s x.sig y.sig (x.qexp - y.qexp)
          (r, fl ||| denormalFlag f [a, b]) := rfl

theorem ref_sqrt_eq_cases (a : Bits f) : Ref.sqrt x86Policy f rm a =
    match NaN.propagate [a] with
    | some r => r
    | none =>
      match decode a with
      | .inf false => (inf f false, {})
      | .inf true => NaN.invalid f
      | x =>
        if x.isZero then (a, {})
        else if x.sign then NaN.invalid f
        else let (r, fl) := sqrtPos f rm x.sig x.qexp; (r, fl ||| denormalFlag f [a]) := rfl

theorem ref_fma_eq_cases (x y z : Bits f) : Ref.fma x86Policy f rm x y z =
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
        let p : Int := (if ps then -1 else 1) * ((vx.sig * vy.sig : Nat) : Int)
        let kp := vx.qexp + vy.qexp
        let k := Min.min kp vz.qexp
        let s := p * 2 ^ (kp - k).toNat + sint f vz * 2 ^ (vz.qexp - k).toNat
        let zs := if p = 0 && vz.isZero && ps == vz.sign then ps else rm == .down
        let (r, fl) := finiteInt f rm s k zs
        (r, fl ||| denormalFlag f [x, y, z]) := rfl

theorem ref_convert_eq_cases (src dst : Format) (rm : RoundingMode) (a : Bits src) :
    Ref.convert x86Policy rm src dst a =
    match decode a with
    | .nan _ _ => NaN.convert src dst a
    | .inf s => (encode (Value.inf s), {})
    | x =>
      let (r, fl) := if x.sig = 0 then (encode (Value.zero x.sign), {})
        else roundBits dst rm x.sign x.sig 1 x.qexp
      (r, fl ||| { denormal := x.isSubnormal }) := rfl

theorem ref_ofInt_eq_finiteInt (n : Int) : Ref.ofInt x86Policy f rm n = finiteInt f rm n 0 false := rfl

end SSE
end X86Float

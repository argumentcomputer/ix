/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Ref.Round
import IxFP.Spec.IEEE.Spec.Basic

/-!
# Reference implementation: architecture-neutral helpers

Exact integer forms of finite values (`sint`), the rounding of an exact
`s · 2^k` (`finiteInt`), exact sums, the square-root choice in integer
arithmetic, truncation, the specification form of float to integer, and the
four-way comparison, all in exact `Nat`/`Int` arithmetic.
-/

namespace IEEEFloat
namespace Ref

variable (f : Format) (rm : RoundingMode)

/-- A finite value as a signed integer significand and exponent. -/
def sint (v : Value f) : Int := if v.sign then -(v.sig : Int) else v.sig

/-- Round the exact value `s · 2^k` (`s : Int`); an exact zero gets sign `zs`. -/
def finiteInt (s : Int) (k : Int) (zs : Bool) : Bits f × Flags :=
  if s = 0 then (encode (Value.zero zs), {}) else roundBits f rm (s < 0) s.natAbs 1 k

/-- Exact sum of two finite values, as `(s, k)` with value `s · 2^k`. -/
def sumExact (x y : Value f) : Int × Int :=
  let k := min x.qexp y.qexp
  (sint f x * 2 ^ (x.qexp - k).toNat + sint f y * 2 ^ (y.qexp - k).toNat, k)

/-- The square root of `sig · 2^qexp`, rounded to a multiple of `2^Q` by
direction: `m = isqrt ⌊x / 4^Q⌋`; nearest compares `x / 4^Q` with
`(m + 1/2)²`, i.e. `4N` with `(2m+1)² D`.  Returns the multiple and
exactness. -/
def sqrtChoose (sig : Nat) (qexp Q : Int) : Nat × Bool :=
  let (N, D) := scale sig 1 (qexp - 2 * Q)
  let m := Nat.sqrt (N / D)
  let exact := m * m * D = N
  let r := if exact then m else
    match rm with
    | .nearestEven | .nearestAway => if 4 * N < (2 * m + 1) * (2 * m + 1) * D then m else m + 1
    | .towardZero | .down => m
    | .up => m + 1
    | .odd => if m % 2 = 1 then m else m + 1
  (r, exact)

/-- Square root of the positive value `sig · 2^qexp` (see `Spec.sqrtPos`). -/
def sqrtPos (sig : Nat) (qexp : Int) : Bits f × Flags :=
  let E := Int.fdiv (log2 sig 1 qexp) 2
  let Q := f.quantumExp E
  let (r, exact) := sqrtChoose rm sig qexp Q
  let Qu := E - f.fracBits
  let tiny := Qu < f.emin && (sqrtChoose rm sig qexp Qu).1 < 2 ^ (f.emin - Qu).toNat
  ((roundBits f rm false r 1 Q).1, { precision := !exact, underflow := !exact && tiny })

/-- Truncation toward zero of a finite value, in integer arithmetic. -/
def truncate (v : Value f) : Int :=
  let t : Nat := if 0 ≤ v.qexp then v.sig * 2 ^ v.qexp.toNat else v.sig / 2 ^ (-v.qexp).toNat
  if v.sign then -(t : Int) else t

def toInt? (lo hi : Int) (a : Bits f) : Option Int :=
  match decode a with
  | .finite .. => let t := truncate f (decode a); if lo ≤ t ∧ t ≤ hi then some t else none
  | _ => none

/-- Comparison in integer arithmetic: compare `sint x · 2^(ex-k)` with
`sint y · 2^(ey-k)`. -/
def cmp (a b : Bits f) : Spec.Cmp :=
  let x := decode a
  let y := decode b
  if x.isNaN || y.isNaN then .unordered else
  let key (v : Value f) : Int := match v with | .inf s => if s then -1 else 1 | _ => 0
  if key x < key y then .lt else if key y < key x then .gt
  else if x.isInf then .eq else
  let k := min x.qexp y.qexp
  let sx := sint f x * 2 ^ (x.qexp - k).toNat
  let sy := sint f y * 2 ^ (y.qexp - k).toNat
  if sx < sy then .lt else if sy < sx then .gt else .eq

end Ref
end IEEEFloat

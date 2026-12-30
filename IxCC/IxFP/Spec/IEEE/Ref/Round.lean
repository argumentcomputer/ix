/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Spec.Round

/-!
# Reference rounding: exact `Nat`/`Int` arithmetic

`Ref.round f rm neg n d k` rounds the exact value `(-1)^neg · n/d · 2^k`
(with `n, d` natural numbers, `d > 0`) using only natural-number division
and remainders.  It is proved equal to `IEEEFloat.round` of that rational
(`Ref.round_eq`, `IEEEFloat/Ref/RoundCorrect.lean`).
-/

namespace IEEEFloat
namespace Ref

/-- Round `N / D` to an integer in direction `rm`; also report whether the
division was inexact.  `neg` gives the sign of the value being rounded. -/
def roundDiv (rm : RoundingMode) (neg : Bool) (N D : Nat) : Nat × Bool :=
  let t := N / D
  let r := N % D
  let m := match rm with
    | .nearestEven => if 2 * r < D then t else if D < 2 * r then t + 1 else if t % 2 = 0 then t else t + 1
    | .nearestAway => if 2 * r < D then t else t + 1
    | .towardZero => t
    | .up => if r = 0 || neg then t else t + 1
    | .down => if r = 0 || !neg then t else t + 1
    | .odd => if r = 0 || t % 2 = 1 then t else t + 1
  (m, r != 0)

/-- `(n · 2^s, d)` or `(n, d · 2^(-s))`: numerator and denominator of
`n/d · 2^s`. -/
def scale (n d : Nat) (s : Int) : Nat × Nat :=
  if 0 ≤ s then (n * 2 ^ s.toNat, d) else (n, d * 2 ^ (-s).toNat)

/-- `⌊log₂ (n/d · 2^k)⌋` for `n, d > 0`. -/
def log2 (n d : Nat) (k : Int) : Int :=
  let l : Int := (Nat.log2 n : Int) - (Nat.log2 d : Int)
  let (N, D) := scale n d (-l)
  (if D ≤ N then l else l - 1) + k

/-- Round `(-1)^neg · n/d · 2^k` to format `f`. -/
def round (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int) : Value f × Flags :=
  if n = 0 then (Value.zero false, {}) else
  let E := log2 n d k
  let Q := f.quantumExp E
  let (N, D) := scale n d (k - Q)
  let (m, inexact) := roundDiv rm neg N D
  let (m, Q) := if m = 2 ^ f.p then (2 ^ f.fracBits, Q + 1) else (m, Q)
  if f.maxQuantumExp < Q then
    (overflowValue f rm neg, { overflow := true, precision := true })
  else
    -- tininess after rounding: round to p bits with an unbounded exponent
    let Qu := E - f.fracBits
    let tiny :=
      if Qu < f.emin then
        let (Nu, Du) := scale n d (k - Qu)
        (roundDiv rm neg Nu Du).1 < 2 ^ (f.emin - Qu).toNat
      else false
    let fl : Flags := { precision := inexact, underflow := inexact && tiny }
    if m < 2 ^ f.fracBits then (.finite neg 0 m, fl)
    else (.finite neg (Q - (f.emin - f.fracBits) + 1).toNat (m - 2 ^ f.fracBits), fl)

def roundBits (f : Format) (rm : RoundingMode) (neg : Bool) (n d : Nat) (k : Int) : Bits f × Flags :=
  let (v, fl) := round f rm neg n d k
  (encode v, fl)

end Ref
end IEEEFloat

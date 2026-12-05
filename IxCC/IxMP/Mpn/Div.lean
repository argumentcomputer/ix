import IxMP.Word

/-!
# Division by one limb (`IxMP.Mpn.Div`)

Division of a limb window by a normalized limb `d` (`2^63 ≤ d`) with a precomputed reciprocal, the
method of Möller and Granlund ("Improved division by invariant integers", 2011, algorithm 4): one
`mulWideHi` (with the low word from the same `mul`), one low multiply and two selected corrections
per limb, no division instruction. Values in `IxMP.Mpn.Proof.Div`.

* `recip d`: `⌊(2^128 - 1) / d⌋ - 2^64`, computed once per division by `IxMP.Word.divWideQ`.
* `divQ d v r u0`, `divR d v r u0`: the quotient limb and the remainder of `r * 2^64 + u0` by `d`,
  for `r < d` and `v = recip d`.
* `divRem1N a k d` (in place): `a[0, k) := a[0, k) / d`, and the remainder into the last limb of `a`
  (`a[a.size - 1]`, for `k < a.size`).

**Code shape.** The loop takes five parameters (lane M finding 9) and runs from the top limb down;
its index is the loop variable. The limb is loaded right before the first binding that reads it
(lane M finding 8). Carries through `IxMP.Word.addCarryLo/Out`; each correction is a compare and a
select, each its own `let`.
-/

set_option autoImplicit false

namespace IxMP.Mpn

/-- **The reciprocal of a normalized divisor** `d` (`2^63 ≤ d`): `⌊(2^128 - 1) / d⌋ - 2^64`, the `v`
of Möller and Granlund (`0` for a divisor that is not normalized). -/
def recip (d : UInt64) : UInt64 :=
  if h : (0 : UInt64) - 1 - d < d then
    IxMP.Word.divWideQ ((0 : UInt64) - 1 - d) ((0 : UInt64) - 1) d h
  else 0

/-- **The quotient limb** of `r * 2^64 + u0` by the normalized `d` with reciprocal `v`, for `r < d`.
The loop of `divRem1N` computes it with these `let`s. -/
def divQ (d v r u0 : UInt64) : UInt64 :=
  let p1 := IxMP.Word.mulWideHi v r
  let p0 := IxMP.Word.mulWideLo v r
  let q0 := IxMP.Word.addCarryLo p0 u0 0
  let c := IxMP.Word.addCarryOut p0 u0 0
  let q1 := IxMP.Word.addCarryLo p1 r c + 1
  let t := u0 - q1 * d
  let b1 : UInt64 := if q0 < t then 1 else 0
  let t2 := if q0 < t then t + d else t
  let b2 : UInt64 := if d ≤ t2 then 1 else 0
  q1 - b1 + b2

/-- **The remainder** of `r * 2^64 + u0` by the normalized `d` with reciprocal `v`, for `r < d`. -/
def divR (d v r u0 : UInt64) : UInt64 :=
  let p1 := IxMP.Word.mulWideHi v r
  let p0 := IxMP.Word.mulWideLo v r
  let q0 := IxMP.Word.addCarryLo p0 u0 0
  let c := IxMP.Word.addCarryOut p0 u0 0
  let q1 := IxMP.Word.addCarryLo p1 r c + 1
  let t := u0 - q1 * d
  let t2 := if q0 < t then t + d else t
  if d ≤ t2 then t2 - d else t2

/-- The loop of `divRem1N`: divides `a[0, k)` (in place) with the remainder `r` carried in from above,
then writes the remainder into the last limb of `a`. -/
def divRem1NLoop (a : Array UInt64) (d v : UInt64) (k : Nat) (r : UInt64) : Array UInt64 :=
  if hk : 0 < k then
    if h : k - 1 < a.size then
      let p1 := IxMP.Word.mulWideHi v r
      let p0 := IxMP.Word.mulWideLo v r
      let u0 := a[k - 1]
      let q0 := IxMP.Word.addCarryLo p0 u0 0
      let c := IxMP.Word.addCarryOut p0 u0 0
      let q1 := IxMP.Word.addCarryLo p1 r c + 1
      let t := u0 - q1 * d
      let b1 : UInt64 := if q0 < t then 1 else 0
      let t2 := if q0 < t then t + d else t
      let b2 : UInt64 := if d ≤ t2 then 1 else 0
      let q := q1 - b1 + b2
      let r' := if d ≤ t2 then t2 - d else t2
      divRem1NLoop (a.set (k - 1) q h) d v (k - 1) r'
    else a
  else if h : 0 < a.size then a.set (a.size - 1) r (by omega) else a
termination_by k

/-- **`divRem1N`** (in place): `a[0, k) := a[0, k) / d` and `a[a.size - 1] := a[0, k) % d`, for a
normalized `d` (`2^63 ≤ d`) and `k < a.size`; the limbs `a[k, a.size - 1)` are unchanged. -/
def divRem1N (a : Array UInt64) (k : Nat) (d : UInt64) : Array UInt64 :=
  divRem1NLoop a d (recip d) k 0

end IxMP.Mpn

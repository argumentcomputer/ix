import IxMP.Word

/-!
# Division by one limb (`IxMP.Mpn.Div`)

Division of a limb window by a normalized limb `d` (`2^63 ≤ d`) with a precomputed reciprocal, the
method of Möller and Granlund ("Improved division by invariant integers", 2011, algorithm 4): one
`mulWideHi` (with the low word from the same `mul`), one low multiply and two selected corrections
per limb, no division instruction. Values in `IxMP.Mpn.Proof.Div`.

* `recip d`: `⌊(2^128 - 1) / d⌋ - 2^64`, computed once per division: an estimate by two word divisions
  on 32-bit digits (`recipEst`), accepted by a proved check (`recipOk`), else the 64-step bit loop of
  `IxMP.Word.divWideQ` (`recipSlow`).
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

/-- The reciprocal by `IxMP.Word.divWideQ` (a 64-step bit loop): the proved fallback of `recip`. -/
def recipSlow (d : UInt64) : UInt64 :=
  if h : (0 : UInt64) - 1 - d < d then
    IxMP.Word.divWideQ ((0 : UInt64) - 1 - d) ((0 : UInt64) - 1) d h
  else 0

/-- An estimate of the reciprocal by two word divisions on 32-bit digits (long division of
`(2^64 - 1 - d) 2^64 + 2^64 - 1` by `d`, each digit corrected at most twice by Knuth's test). Not
proved: `recip` accepts it only when `recipOk` holds. -/
def recipEst (d : UInt64) : UInt64 :=
  let nh := (0 : UInt64) - 1 - d
  let b : UInt64 := 4294967296
  let m : UInt64 := 4294967295
  let vn1 := d >>> 32
  let vn0 := d &&& m
  let q1 := nh / vn1
  let r1 := nh - q1 * vn1
  let a1 : UInt64 := if b ≤ q1 then 1 else if (r1 <<< 32) + m < q1 * vn0 then 1 else 0
  let q1 := q1 - a1
  let r1 := r1 + a1 * vn1
  let a2 : UInt64 :=
    if r1 < b then (if b ≤ q1 then 1 else if (r1 <<< 32) + m < q1 * vn0 then 1 else 0) else 0
  let q1 := q1 - a2
  let un21 := (nh <<< 32) + m - q1 * d
  let q0 := un21 / vn1
  let r0 := un21 - q0 * vn1
  let c1 : UInt64 := if b ≤ q0 then 1 else if (r0 <<< 32) + m < q0 * vn0 then 1 else 0
  let q0 := q0 - c1
  let r0 := r0 + c1 * vn1
  let c2 : UInt64 :=
    if r0 < b then (if b ≤ q0 then 1 else if (r0 <<< 32) + m < q0 * vn0 then 1 else 0) else 0
  let q0 := q0 - c2
  (q1 <<< 32) + q0

/-- The check of a candidate reciprocal `v`: `1` exactly when `(2^64 + v) d < 2^128 ≤ (2^64 + v + 1) d`
(no carry out of `hi + d`, a carry out of `(hi + d, lo) + d`, with `v d = hi 2^64 + lo`). -/
def recipOk (d v : UInt64) : UInt64 :=
  let hi := IxMP.Word.mulWideHi v d
  let lo := IxMP.Word.mulWideLo v d
  let c0 := IxMP.Word.addCarryOut hi d 0
  let c1 := IxMP.Word.addCarryOut lo d 0
  let c2 := IxMP.Word.addCarryOut hi d c1
  (1 - c0) * c2

/-- **The reciprocal of a normalized divisor** `d` (`2^63 ≤ d`): `⌊(2^128 - 1) / d⌋ - 2^64`, the `v`
of Möller and Granlund. Computed by `recipEst` (two word divisions) and accepted by the proved check
`recipOk`; otherwise by `recipSlow` (`IxMP.Spec.DivModOk`'s pattern: any candidate, a proved check,
a proved fallback). -/
def recip (d : UInt64) : UInt64 :=
  let v := recipEst d
  let ok := recipOk d v
  if ok = 1 then v else recipSlow d


/-- **The quotient limb** of `r * 2^64 + u0` by the normalized `d` with reciprocal `v`, for `r < d`.
Branchless via `subBorrowOut` (zero boxed `Decidable` branches). -/
def divQ (d v r u0 : UInt64) : UInt64 :=
  let p1 := IxMP.Word.mulWideHi v r
  let p0 := IxMP.Word.mulWideLo v r
  let q0 := IxMP.Word.addCarryLo p0 u0 0
  let c := IxMP.Word.addCarryOut p0 u0 0
  let q1 := p1 + (r + 1) + c
  let t := u0 - q1 * d
  let b1 := IxMP.Word.subBorrowOut q0 t 0
  let t2 := t + b1 * d
  let b2 := 1 - IxMP.Word.subBorrowOut t2 d 0
  q1 - b1 + b2

/-- **The remainder** of `r * 2^64 + u0` by the normalized `d` with reciprocal `v`, for `r < d`. -/
def divR (d v r u0 : UInt64) : UInt64 :=
  let p1 := IxMP.Word.mulWideHi v r
  let p0 := IxMP.Word.mulWideLo v r
  let q0 := IxMP.Word.addCarryLo p0 u0 0
  let c := IxMP.Word.addCarryOut p0 u0 0
  let q1 := p1 + (r + 1) + c
  let t := u0 - q1 * d
  let b1 := IxMP.Word.subBorrowOut q0 t 0
  let t2 := t + b1 * d
  let b2 := 1 - IxMP.Word.subBorrowOut t2 d 0
  t2 - b2 * d

/-- The loop fallback of `divRem1N`: divides `a[0, k)` in place with the remainder `r` carried in
from above, then writes the remainder into the last limb of `a`. Branchless bitmask corrections
(`neg`/`and`) avoid serial `imul`s on the remainder dependency chain. -/
def divRem1NLoop (a : Array UInt64) (d v : UInt64) (k : Nat) (r : UInt64) : Array UInt64 :=
  if hk : 0 < k then
    if h : k - 1 < a.size then
      let p1 := IxMP.Word.mulWideHi v r
      let p0 := IxMP.Word.mulWideLo v r
      let u0 := a[k - 1]
      let q0 := IxMP.Word.addCarryLo p0 u0 0
      let c := IxMP.Word.addCarryOut p0 u0 0
      let q1 := p1 + (r + 1) + c
      let t := u0 - q1 * d
      let b1 := IxMP.Word.subBorrowOut q0 t 0
      let m1 := 0 - b1
      let t2 := t + (m1 &&& d)
      let nb2 := IxMP.Word.subBorrowOut t2 d 0
      let m2 := nb2 - 1
      let q := q1 - b1 + (1 - nb2)
      let r' := t2 - (m2 &&& d)
      divRem1NLoop (a.set (k - 1) q h) d v (k - 1) r'
    else a
  else if h : 0 < a.size then a.set (a.size - 1) r (by omega) else a
termination_by k

/-- Proof-indexed fast loop of `divRem1N` with hoisted bound `hk : k < a.size` and branchless
bitmask remainder corrections (zero serial `imul`s on the remainder chain, zero per-limb size checks). -/
def divRem1NFast (a : Array UInt64) (d v : UInt64) (k : Nat) (hk : k < a.size) (r : UInt64) :
    Array UInt64 :=
  if h0 : 0 < k then
    let p1 := IxMP.Word.mulWideHi v r
    let p0 := IxMP.Word.mulWideLo v r
    let u0 := a[k - 1]'(by omega)
    let q0 := IxMP.Word.addCarryLo p0 u0 0
    let c := IxMP.Word.addCarryOut p0 u0 0
    let q1 := p1 + (r + 1) + c
    let t := u0 - q1 * d
    let b1 := IxMP.Word.subBorrowOut q0 t 0
    let m1 := 0 - b1
    let t2 := t + (m1 &&& d)
    let nb2 := IxMP.Word.subBorrowOut t2 d 0
    let m2 := nb2 - 1
    let q := q1 - b1 + (1 - nb2)
    let r' := t2 - (m2 &&& d)
    divRem1NFast (a.set (k - 1) q (by omega)) d v (k - 1) (by rw [Array.size_set]; omega) r'
  else a.set (a.size - 1) r (by omega)
termination_by k

/-- **`divRem1N`** (in place): `a[0, k) := a[0, k) / d` and `a[a.size - 1] := a[0, k) % d`, for a
normalized `d` (`2^63 ≤ d`) and `k < a.size`; the limbs `a[k, a.size - 1)` are unchanged. -/
def divRem1N (a : Array UInt64) (k : Nat) (d : UInt64) : Array UInt64 :=
  if hk : k < a.size then divRem1NFast a d (recip d) k hk 0
  else divRem1NLoop a d (recip d) k 0

end IxMP.Mpn

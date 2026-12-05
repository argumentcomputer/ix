import IxMP.Nat.DivSmall
import IxMP.Mpn.DivN

/-!
# Division of naturals (`IxMP.Nat.Div`)

`div x y` and `mod x y`: Lean's `x / y` and `x % y` (`x / 0 = 0`, `x % 0 = x`).

* `y` of one limb: `divW`, `modW` (`IxMP.Nat.DivSmall`: straight-line for `x` of one or two limbs,
  otherwise `divLimb`, `modLimb`);
* `x` shorter than `y`: the quotient is `0` and the remainder `x`;
* `x` and `y` of two limbs: `div22`, `mod22` (an estimate by `IxMP.Mpn.qhat`, multiplied back and
  checked; the long division when the check fails);
* otherwise `divModCore`: long division (`IxMP.Mpn.divLoop`) of `x * 2^s` by `y * 2^s`, where `s` is the
  number of leading zero bits of `y`'s top limb (so the divisor's top limb is at least `2^63`), both
  shifted by `IxMP.Mpn.lshiftPush` into fresh arrays: the numerator's array, `x.size + 1` limbs, is the
  working array, and after the loop it holds the remainder times `2^s` in its first `y.size` limbs and
  the quotient above them. The quotient is copied out (`appendFrom`); the remainder is cut to
  `y.size` limbs (`popTo`) and shifted back (`IxMP.Mpn.rshiftPush`).

Proved in `IxMP.Nat.Proof.Div` (`div_mod_ok`: `IxMP.Spec.DivModOk`, with no side condition).

**Code shape.** The divisor's normalized top limb, from which the reciprocal is computed, is built
with word operations from its two top limbs (`(t <<< s) + ((t2 >>> 1) >>> (63 - s))`), each loaded
limb read by the binding right after its load (lane M finding 8). The zero quotient is an array
built by `appendFrom` (finding 10), as in `divLimb`.
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- **The long division of `a` by `b`**, for `2 ≤ b.size ≤ a.size` with a non-zero top limb of `b`:
`a.size + 1` limbs, the remainder times `2^s` in `[0, b.size)` and the quotient in
`[b.size, a.size + 1)`, where `s = clz` of `b`'s top limb. -/
def divModCore (a b : Array UInt64) : Array UInt64 :=
  if h : 2 ≤ b.size then
    let t := b[b.size - 1]
    let s := IxMP.Word.clz t
    let sh := 63 - s
    let t2 := b[b.size - 2]
    let lo := (t2 >>> 1) >>> sh
    let v := (t <<< s) + lo
    Mpn.divLoop (Mpn.lshiftPush a s) (Mpn.lshiftPush b s).pop (Mpn.recip v) (a.size + 1 - b.size)
  else a

/-- The limbs of `a / b` (not normalized), for canonical `a`, `b` with `2 ≤ b.size ≤ a.size`. -/
def divLimbsN (a b : Array UInt64) : Array UInt64 :=
  appendFrom (Array.emptyWithCapacity (a.size + 1 - b.size)) (divModCore a b) b.size

/-- The limbs of `a % b` (not normalized), for canonical `a`, `b` with `2 ≤ b.size ≤ a.size`. -/
def modLimbsN (a b : Array UInt64) : Array UInt64 :=
  if h : 0 < b.size then
    let t := b[b.size - 1]
    let s := IxMP.Word.clz t
    Mpn.rshiftPush (popTo (divModCore a b) b.size) s
  else a

/-! ## Two limbs by two limbs

The quotient of `x = x1 2^64 + x0` by `y = y1 2^64 + y0` (`y1 ≠ 0`) is one word. `est22` estimates it;
`div22`, `mod22` multiply back and accept the estimate only after a check, otherwise they take the long
division (`IxMP.Spec.DivModOk`'s pattern: any candidate, a proved check, a proved fallback). -/

/-- The quotient estimate for two limbs by two limbs: `IxMP.Mpn.qhat` on the top words after the
normalization by `s = clz y1` (the window `u2 u1 u0 = x 2^s`, the divisor's top words `v1 v0 = y 2^s`).
Not proved: `div22` and `mod22` accept it only after their check. -/
def est22 (x1 x0 y1 y0 : UInt64) : UInt64 :=
  let s := IxMP.Word.clz y1
  let sh := 63 - s
  let v1 := (y1 <<< s) + ((y0 >>> 1) >>> sh)
  let v0 := y0 <<< s
  let u2 := (x1 >>> 1) >>> sh
  let u1 := (x1 <<< s) + ((x0 >>> 1) >>> sh)
  let u0 := x0 <<< s
  Mpn.qhat v1 v0 (Mpn.recip v1) u2 u1 u0

/-- **`x / y` for two limbs by two limbs**, else the long division. The estimate `q` times `y` is
three words `p2 (p1 + 2^64 k) p0`; `r1 r0` is `x - q y` modulo `2^128` and `o = p2 + k + b1` (with the
borrow `b1`) its overflow: `q y + r = x + 2^128 o`. Accepted when `o = 0` and `r < y` (quotient `q`),
or when `o = 1` and `r + y` carries out of two words (quotient `q - 1`). -/
def div22 (x y : Natural) : Natural :=
  if hx : x.limbs.size = 2 then
    if hy : y.limbs.size = 2 then
      let x1 := x.limbs[1]
      let x0 := x.limbs[0]
      let y1 := y.limbs[1]
      let y0 := y.limbs[0]
      let q := est22 x1 x0 y1 y0
      let p0 := IxMP.Word.mulWideLo q y0
      let c0 := IxMP.Word.mulWideHi q y0
      let m1 := IxMP.Word.mulWideLo q y1
      let p2 := IxMP.Word.mulWideHi q y1
      let p1 := IxMP.Word.addCarryLo m1 c0 0
      let k := IxMP.Word.addCarryOut m1 c0 0
      let r0 := IxMP.Word.subBorrowLo x0 p0 0
      let b0 := IxMP.Word.subBorrowOut x0 p0 0
      let r1 := IxMP.Word.subBorrowLo x1 p1 b0
      let b1 := IxMP.Word.subBorrowOut x1 p1 b0
      let o := p2 + k + b1
      if o = 0 then
        let c := IxMP.Word.subBorrowOut r0 y0 0
        let lt := IxMP.Word.subBorrowOut r1 y1 c
        if lt = 1 then ofLimbs ((Array.emptyWithCapacity 1).push q)
        else ofLimbs (divLimbsN x.limbs y.limbs)
      else if o = 1 then
        let c := IxMP.Word.addCarryOut r0 y0 0
        let kc := IxMP.Word.addCarryOut r1 y1 c
        if kc = 1 then ofLimbs ((Array.emptyWithCapacity 1).push (q - 1))
        else ofLimbs (divLimbsN x.limbs y.limbs)
      else ofLimbs (divLimbsN x.limbs y.limbs)
    else ofLimbs (divLimbsN x.limbs y.limbs)
  else ofLimbs (divLimbsN x.limbs y.limbs)

/-- **`x % y` for two limbs by two limbs**, else the long division: `div22`'s check, with the remainder
`r` (when `o = 0`) or `r + y - 2^128` (when `o = 1`) as the result. -/
def mod22 (x y : Natural) : Natural :=
  if hx : x.limbs.size = 2 then
    if hy : y.limbs.size = 2 then
      let x1 := x.limbs[1]
      let x0 := x.limbs[0]
      let y1 := y.limbs[1]
      let y0 := y.limbs[0]
      let q := est22 x1 x0 y1 y0
      let p0 := IxMP.Word.mulWideLo q y0
      let c0 := IxMP.Word.mulWideHi q y0
      let m1 := IxMP.Word.mulWideLo q y1
      let p2 := IxMP.Word.mulWideHi q y1
      let p1 := IxMP.Word.addCarryLo m1 c0 0
      let k := IxMP.Word.addCarryOut m1 c0 0
      let r0 := IxMP.Word.subBorrowLo x0 p0 0
      let b0 := IxMP.Word.subBorrowOut x0 p0 0
      let r1 := IxMP.Word.subBorrowLo x1 p1 b0
      let b1 := IxMP.Word.subBorrowOut x1 p1 b0
      let o := p2 + k + b1
      if o = 0 then
        let c := IxMP.Word.subBorrowOut r0 y0 0
        let lt := IxMP.Word.subBorrowOut r1 y1 c
        if lt = 1 then ofLimbs (((Array.emptyWithCapacity 2).push r0).push r1)
        else ofLimbs (modLimbsN x.limbs y.limbs)
      else if o = 1 then
        let s0 := IxMP.Word.addCarryLo r0 y0 0
        let c := IxMP.Word.addCarryOut r0 y0 0
        let s1 := IxMP.Word.addCarryLo r1 y1 c
        let kc := IxMP.Word.addCarryOut r1 y1 c
        if kc = 1 then ofLimbs (((Array.emptyWithCapacity 2).push s0).push s1)
        else ofLimbs (modLimbsN x.limbs y.limbs)
      else ofLimbs (modLimbsN x.limbs y.limbs)
    else ofLimbs (modLimbsN x.limbs y.limbs)
  else ofLimbs (modLimbsN x.limbs y.limbs)

/-- **`x / y`** (`0` when `y = 0`). -/
def div (x y : Natural) : Natural :=
  if h0 : y.limbs.size = 0 then
    ofLimbs (appendFrom (Array.emptyWithCapacity 0) x.limbs x.limbs.size)
  else if h1 : y.limbs.size = 1 then divW x (y.limbs[0]'(by omega))
  else if x.limbs.size < y.limbs.size then
    ofLimbs (appendFrom (Array.emptyWithCapacity 0) x.limbs x.limbs.size)
  else if x.limbs.size = 2 then div22 x y
  else ofLimbs (divLimbsN x.limbs y.limbs)

/-- **`x % y`** (`x` when `y = 0`). -/
def mod (x y : Natural) : Natural :=
  if h0 : y.limbs.size = 0 then x
  else if h1 : y.limbs.size = 1 then modW x (y.limbs[0]'(by omega))
  else if x.limbs.size < y.limbs.size then x
  else if x.limbs.size = 2 then mod22 x y
  else ofLimbs (modLimbsN x.limbs y.limbs)

/-- **`(x / y, x % y)`** with one long division for a divisor of two or more limbs (the quotient and
the remainder read from the same working array); the other cases as `div` and `mod`. -/
def divMod (x y : Natural) : Natural × Natural :=
  if h0 : y.limbs.size = 0 then
    (ofLimbs (appendFrom (Array.emptyWithCapacity 0) x.limbs x.limbs.size), x)
  else if h1 : y.limbs.size = 1 then
    (divW x (y.limbs[0]'(by omega)), modW x (y.limbs[0]'(by omega)))
  else if x.limbs.size < y.limbs.size then
    (ofLimbs (appendFrom (Array.emptyWithCapacity 0) x.limbs x.limbs.size), x)
  else if x.limbs.size = 2 then (div22 x y, mod22 x y)
  else
    let w := divModCore x.limbs y.limbs
    let q := appendFrom (Array.emptyWithCapacity (x.limbs.size + 1 - y.limbs.size)) w y.limbs.size
    let t := y.limbs[y.limbs.size - 1]'(by omega)
    let s := IxMP.Word.clz t
    let r := Mpn.rshiftPush (popTo w y.limbs.size) s
    (ofLimbs q, ofLimbs r)

instance : Div Natural := ⟨div⟩
instance : Mod Natural := ⟨mod⟩

end IxMP.Natural

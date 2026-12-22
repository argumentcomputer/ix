import IxMP.Word
import IxMP.Nat.Basic
import IxMP.Nat.Add
import IxMP.Nat.Sub
import IxMP.Nat.Cmp
import IxMP.Nat.Bits
import IxMP.Nat.MulFast
import IxMP.Nat.Div
import IxMP.Mpn.Row
import IxMP.Mpn.Div
import IxMP.Mpn.DivN

/-!
# Barrett / Newton subquadratic division (`IxMP.Mpn.Barrett`)

Subquadratic division above `barrettThreshold` limbs (256 limbs) using a recursive Newton
reciprocal `invertAppr` (unproved candidate) and checked Barrett division `barrettDivModNorm` with
fallback to `IxMP.Natural.divModBZ`.

All theorems are unconditional (`IxMP.Mpn.Proof.Barrett`): `invertAppr` carries zero proof burden.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Natural

/-- Divisor size (in limbs) from which `barrettDivMod` uses Barrett/Newton division. -/
def barrettThreshold : Nat := 256

/-- Recursive Newton reciprocal candidate for normalized `b` (`b.size = n ≥ 1`, top bit set):
approximates `⌊2^{128n} / b⌋`. Below 64 limbs uses `divModSchool`; above, uses the 2-mul Newton
step `v₂ = 2 · v₁ · B^k - ⌊v₁² · b / B^{2h}⌋` with `h = n / 2 + 1`, `k = n - h`. -/
def invertAppr (fuel : Nat) (b : Array UInt64) : Natural :=
  let n := b.size
  if n = 0 then ofNat 0
  else
    match fuel with
    | 0 => (divModSchool (shiftLeft (ofNat 1) (128 * n)) (ofLimbs b)).q
    | f + 1 =>
      if n < 64 then
        (divModSchool (shiftLeft (ofNat 1) (128 * n)) (ofLimbs b)).q
      else
        let h := n / 2 + 1
        let k := n - h
        let bHi := hiNat (ofLimbs b) k
        let v1 := invertAppr f bHi.limbs
        let t1 := shiftLeft v1 (64 * k + 1)
        let v1sq := mulFast v1 v1
        let t2 := hiNat (mulFast v1sq (ofLimbs b)) (2 * h)
        Natural.sub t1 t2

/-- Upward adjustment loop for Barrett division: maintains `q * y + r = x`, stepping
`(q, r) ↦ (q + 1, r - y)` until `r < y`, or falling back to `divModBZ`. -/
def barrettAdjustUp (fuel : Nat) (x y q r : Natural) : QR :=
  if Natural.blt r y = true then ⟨q, r⟩
  else
    match fuel with
    | 0 => divModBZ (x.limbs.size + y.limbs.size) x y
    | f + 1 =>
      barrettAdjustUp f x y (Natural.addIn q (ofNat 1)) (Natural.subIn r y)

/-- Adjustment loop for Barrett division given `p = q * y`: decrements `(q, p)` by `(1, y)` while
`p > x`, then forms `r = x - p` and runs `barrettAdjustUp` while `r ≥ y`. Falls back to `divModBZ`
if `fuel` runs out. -/
def barrettAdjust (fuel : Nat) (x y q p : Natural) : QR :=
  if Natural.blt x p = true then
    match fuel with
    | 0 => divModBZ (x.limbs.size + y.limbs.size) x y
    | f + 1 =>
      if q.limbs.size = 0 then divModBZ (x.limbs.size + y.limbs.size) x y
      else barrettAdjust f x y (Natural.pred q) (Natural.subIn p y)
  else
    let r := Natural.sub x p
    if Natural.blt r y = true then ⟨q, r⟩
    else barrettAdjustUp fuel x y q r

/-- Single-block normalized Barrett division for `x.limbs.size ≤ 2 * y.limbs.size`. -/
def barrettDivModBlock (x y mu : Natural) : QR :=
  let n := y.limbs.size
  if n = 0 then divModBZ (x.limbs.size + y.limbs.size) x y
  else
    let qHat := hiNat (mulFast (hiNat x (n - 1)) mu) (n + 1)
    let p := mulFast qHat y
    barrettAdjust 4 x y qHat p

/-- Multi-block normalized Barrett division processing `x` in blocks of `n = y.limbs.size` limbs. -/
def barrettDivModNormFuel (fuel : Nat) (x y mu : Natural) : QR :=
  let n := y.limbs.size
  if n = 0 then divModSchool x y
  else if x.limbs.size ≤ 2 * n then
    barrettDivModBlock x y mu
  else
    match fuel with
    | 0 => divModBZ (x.limbs.size + y.limbs.size) x y
    | f + 1 =>
      let xHi := hiNat x n
      let xLo := loNat x n
      let qr1 := barrettDivModNormFuel f xHi y mu
      let u := shiftAddNat qr1.r xLo n
      let qr2 :=
        if u.limbs.size ≤ 2 * n then barrettDivModBlock u y mu
        else divModBZ (u.limbs.size + y.limbs.size) u y
      ⟨shiftAddNat qr1.q qr2.q n, qr2.r⟩

/-- **Barrett division of `x` by normalized `y`** given reciprocal candidate `mu ≈ ⌊2^{128n} / y⌋`.
Processes `x` in `n`-limb blocks when `x.limbs.size > 2n`, or a single block otherwise, falling back
to `divModBZ` on any check failure. -/
def barrettDivModNorm (x y : Natural) (mu : Natural) : QR :=
  barrettDivModNormFuel (x.limbs.size + 1) x y mu

/-- **Subquadratic Barrett/Newton division** of `x` by `y`. Normalizes `(x, y)` once by
`s = clz y_top`, computes `mu := invertAppr yn.limbs.size yn.limbs`, runs `barrettDivModNorm`, and
unnormalizes the remainder. Falls back to `divModFast` below `barrettThreshold` or when `y = 0` or
`x < y`. -/
def barrettDivMod (x y : Natural) : QR :=
  if y.limbs.size < barrettThreshold || x.limbs.size < y.limbs.size then
    divModFast x y
  else if hy : 0 < y.limbs.size then
    let t := y.limbs[y.limbs.size - 1]'(by omega)
    let s := IxMP.Word.clz t
    if s = 0 then
      let mu := invertAppr y.limbs.size y.limbs
      barrettDivModNorm x y mu
    else
      let xn := ofLimbs (Mpn.lshiftPush x.limbs s)
      let yn := ofLimbs (Mpn.lshiftPush y.limbs s)
      let mu := invertAppr yn.limbs.size yn.limbs
      let res := barrettDivModNorm xn yn mu
      ⟨res.q, ofLimbs (Mpn.rshiftPush res.r.limbs s)⟩
  else
    divModFast x y

end IxMP.Mpn

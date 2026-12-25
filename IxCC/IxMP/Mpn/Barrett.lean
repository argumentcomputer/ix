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

/-- Minimum quotient limb count (`x.limbs.size - y.limbs.size`) from which `barrettDivMod` /
`barrettDiv` computes a Newton reciprocal; short-quotient divisions avoid `O(M(n))` reciprocal
computation and fall back to `O(1)` `divTopFast` / `O(qLen · n)` schoolbook division. -/
def barrettMinQ : Nat := 64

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
unnormalizes the remainder. Falls back to `divModFast` below `barrettThreshold`, when the quotient
has fewer than `barrettMinQ` limbs, or when `y = 0` or `x < y`. -/
def barrettDivMod (x y : Natural) : QR :=
  if y.limbs.size < barrettThreshold || x.limbs.size < y.limbs.size + barrettMinQ then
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

/-- **`O(1)` certified top-word exact quotient** for `2 ≤ y.limbs.size` and
`x.limbs.size ∈ {y.limbs.size, y.limbs.size + 1}`. Reads only the top 2–3 limbs of `x` and `y`,
normalizes by `s = clz y_top` so `v1 = ⌊y · 2^s / B^(n-1)⌋ ≥ 2^63` and
`u2 · B + u1 = ⌊x · 2^s / B^(n-1)⌋`, divides `(u2, u1)` by `v1` using `Mpn.recip`/`divQ`/`divR`,
and accepts `q` immediately whenever `q ≤ r` (provably exact: `q · y ≤ x < (q + 1) · y`).
Falls back to `divLimbsN` on boundary cases (`u2 ≥ v1`, overflow, or `r < q`). -/
def divTopFast (x y : Natural) : Natural :=
  if hy : 2 ≤ y.limbs.size then
    let n := y.limbs.size
    let y1 := y.limbs[n - 1]'(by omega)
    let y0 := y.limbs[n - 2]'(by omega)
    let s := IxMP.Word.clz y1
    let sh := 63 - s
    let v1 := (y1 <<< s) + ((y0 >>> 1) >>> sh)
    if hx0 : x.limbs.size = n then
      let x1 := x.limbs[n - 1]'(by omega)
      let x0 := x.limbs[n - 2]'(by omega)
      let u2 := (x1 >>> 1) >>> sh
      let u1 := (x1 <<< s) + ((x0 >>> 1) >>> sh)
      if u2 < v1 then
        let v := Mpn.recip v1
        let q := Mpn.divQ v1 v u2 u1
        let r := Mpn.divR v1 v u2 u1
        if q ≤ r then ofLimbs ((Array.emptyWithCapacity 1).push q)
        else ofLimbs (divLimbsN x.limbs y.limbs)
      else ofLimbs (divLimbsN x.limbs y.limbs)
    else if hx1 : x.limbs.size = n + 1 then
      let x2 := x.limbs[n]'(by omega)
      let ov := (x2 >>> 1) >>> sh
      if ov = 0 then
        let x1 := x.limbs[n - 1]'(by omega)
        let x0 := x.limbs[n - 2]'(by omega)
        let u2 := (x2 <<< s) + ((x1 >>> 1) >>> sh)
        let u1 := (x1 <<< s) + ((x0 >>> 1) >>> sh)
        if u2 < v1 then
          let v := Mpn.recip v1
          let q := Mpn.divQ v1 v u2 u1
          let r := Mpn.divR v1 v u2 u1
          if q ≤ r then ofLimbs ((Array.emptyWithCapacity 1).push q)
          else ofLimbs (divLimbsN x.limbs y.limbs)
        else ofLimbs (divLimbsN x.limbs y.limbs)
      else ofLimbs (divLimbsN x.limbs y.limbs)
    else ofLimbs (divLimbsN x.limbs y.limbs)
  else (divModSchool x y).q

/-- **Quotient-only division entry** (`IxCC.NatEntry.div`):
* `y = 0` or `x.size < y.size` → `0` in `O(1)`;
* `y.size = 1` → single-limb `divW`;
* `x.size = 2` → 2-limb `div22`;
* `x.size ≤ y.size + 1` → `O(1)` certified top-word `divTopFast`;
* short quotients (`< bzMinQ` or `y < bzThreshold`) → `divLimbsN` (no unused remainder unshift);
* medium quotients → `(divModFast x y).q`;
* large balanced divisions → `barrettDivModNorm` returning `.q` without unshifting the unused
  remainder. -/
def barrettDiv (x y : Natural) : Natural :=
  if h0 : y.limbs.size = 0 then
    ofLimbs (appendFrom (Array.emptyWithCapacity 0) x.limbs x.limbs.size)
  else if h1 : y.limbs.size = 1 then
    divW x (y.limbs[0]'(by omega))
  else if x.limbs.size < y.limbs.size then
    ofLimbs (appendFrom (Array.emptyWithCapacity 0) x.limbs x.limbs.size)
  else if x.limbs.size = 2 then
    div22 x y
  else if x.limbs.size ≤ y.limbs.size + 1 then
    divTopFast x y
  else if y.limbs.size < barrettThreshold || x.limbs.size < y.limbs.size + barrettMinQ then
    if y.limbs.size < bzThreshold || x.limbs.size < y.limbs.size + bzMinQ then
      ofLimbs (divLimbsN x.limbs y.limbs)
    else
      (divModFast x y).q
  else if hy : 0 < y.limbs.size then
    let t := y.limbs[y.limbs.size - 1]'(by omega)
    let s := IxMP.Word.clz t
    if s = 0 then
      let mu := invertAppr y.limbs.size y.limbs
      (barrettDivModNorm x y mu).q
    else
      let xn := ofLimbs (Mpn.lshiftPush x.limbs s)
      let yn := ofLimbs (Mpn.lshiftPush y.limbs s)
      let mu := invertAppr yn.limbs.size yn.limbs
      (barrettDivModNorm xn yn mu).q
  else
    ofLimbs (appendFrom (Array.emptyWithCapacity 0) x.limbs x.limbs.size)

end IxMP.Mpn

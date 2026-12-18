import IxMP.Mpn.Div

/-!
# Schoolbook division by a divisor of two or more limbs (`IxMP.Mpn.DivN`)

Long division (Knuth, TAOCP vol. 2, 4.3.1, algorithm D) in place, for a normalized divisor `b`
(`b.size ≥ 2`, top limb at least `2^63`). The working array `u` holds the normalized numerator; the
quotient digit `q_j` replaces the limb `u[j + b.size]` once the remainder of step `j` fits in
`u[j, j + b.size)`, so after the last step `u[0, b.size)` is the remainder and `u[b.size, ..)` the
quotient (the layout of `IxMP.Mpn.divRem1N`, one array, no pair). Values in `IxMP.Mpn.Proof.DivN`.

* `subMulRow dst j a m`: `dst[j, j + a.size) -= a * m` modulo `(2^64)^a.size`, the borrow limb into
  `dst[j + a.size]`, dispatched to proof-indexed `subMulRowFast` when `j + a.size < dst.size` (hoisting
  `n := a.size` and eliminating per-limb `[a+8]` / `[dst+8]` reloads and `j + i < dst.size` exit branches);
* `addRow dst j b`: `dst[j, j + b.size) += b` modulo `(2^64)^b.size`, the carry (0 or 1) into
  `dst[j + b.size]`;
* `qhat v1 v0 vinv u2 u1 u0`: the estimated quotient digit of the window whose top three limbs are
  `u2 u1 u0` by the divisor whose top two limbs are `v1 v0` (`vinv = recip v1`): the quotient of
  `u2 u1` by `v1` (Möller and Granlund's division with a reciprocal, as `divQ`/`divR`), lowered by one
  when Knuth's test `q̂ v0 > r̂ 2^64 + u0` holds, and `2^64 - 1` when `u2 ≥ v1`. It is never below the
  true digit (`IxMP.Mpn.qhat_spec`); its excess only costs add-backs.
* `addBackLoop u j b q dd`: while the deficit `dd` (the borrow limb out of `subMulRow` less the old top
  limb) is not zero, add `b` back and lower `q`; then store `q` at `u[j + b.size]`. It ends because
  `q` decreases (and with Knuth's bound after at most two rounds).
* `divLoop u b vinv k`: the quotient digits `k - 1` down to `0`.

**Code shape.** The rows use proof-indexed (`subMulRowFast`) or run-time bounds tests, the destination
limb loaded before the operand limb (finding 8), carries through `IxMP.Word`. The digit loop loads the
divisor's two top limbs and the window's three top limbs one after another, the last one read by the next
binding; every value of an `if` that is a full limb is read by the binding right after it (lane S's
R1); the choice of `2^64 - 1` is arithmetic (`qb + (lt - 1) (qb + 1)`), not a join. The limb after
a row (`IxMP.Spec.limbAt`, a read with a default) is read by the binding right after it.
-/

set_option autoImplicit false

namespace IxMP.Mpn

/-- The loop of `subMulRow` from limb `i`, with borrow limb `c`. -/
def subMulRowLoop (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m : UInt64) (i : Nat)
    (c : UInt64) : Array UInt64 :=
  if hi : i < a.size then
    if hk : j + i < dst.size then
      let d := dst[j + i]
      let x := a[i]
      let hw := IxMP.Word.mulWideHi x m
      let lw := IxMP.Word.mulWideLo x m
      let t := IxMP.Word.addCarryLo lw c 0
      let k1 := IxMP.Word.addCarryOut lw c 0
      let r := IxMP.Word.subBorrowLo d t 0
      let k2 := IxMP.Word.subBorrowOut d t 0
      let c' := hw + k1 + k2
      subMulRowLoop (dst.set (j + i) r hk) j a m (i + 1) c'
    else dst
  else if h : j + a.size < dst.size then dst.set (j + a.size) c h else dst
termination_by a.size - i

/-- Structural helper for `subMulRowFast` driven by `rem = n - i`. -/
def subMulRowFastFuel (dst : Array UInt64) (j : Nat) (a : Array UInt64) (n : Nat) (m : UInt64)
    (hd : j + n < dst.size) (ha : n ≤ a.size) (i : Nat) (c : UInt64) : Nat → Array UInt64
  | 0 => dst.set (j + n) c hd
  | rem + 1 =>
    if hi : i < n then
      let d := dst[j + i]'(by omega)
      let x := a[i]'(by omega)
      let hw := IxMP.Word.mulWideHi x m
      let lw := IxMP.Word.mulWideLo x m
      let t := IxMP.Word.addCarryLo lw c 0
      let k1 := IxMP.Word.addCarryOut lw c 0
      let r := IxMP.Word.subBorrowLo d t 0
      let k2 := IxMP.Word.subBorrowOut d t 0
      let c' := hw + k1 + k2
      subMulRowFastFuel (dst.set (j + i) r (by omega)) j a n m
        (by rw [Array.size_set]; exact hd) ha (i + 1) c' rem
    else dst.set (j + n) c hd

/-- Proof-indexed fast loop of `subMulRow` for `j + n < dst.size` and `n ≤ a.size`:
single invariant loop bound `n`, zero per-limb `[a+8]` header reload or `j + i < dst.size` exit branch. -/
def subMulRowFast (dst : Array UInt64) (j : Nat) (a : Array UInt64) (n : Nat) (m : UInt64)
    (hd : j + n < dst.size) (ha : n ≤ a.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  subMulRowFastFuel dst j a n m hd ha i c (n - i)

/-- **`subMulRow`**: `dst[j, j + a.size) := dst[j, j + a.size) - a * m` modulo `(2^64)^a.size`, and the
borrow limb into `dst[j + a.size]` (when `j + a.size < dst.size`). -/
def subMulRow (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m : UInt64) : Array UInt64 :=
  if h : j + a.size < dst.size then subMulRowFast dst j a a.size m h (Nat.le_refl _) 0 0
  else subMulRowLoop dst j a m 0 0

/-- The loop of `addRow` from limb `i`, with carry `c` (0 or 1). -/
def addRowLoop (dst : Array UInt64) (j : Nat) (b : Array UInt64) (i : Nat) (c : UInt64) :
    Array UInt64 :=
  if hi : i < b.size then
    if hk : j + i < dst.size then
      let x := dst[j + i]
      let y := b[i]
      let r := IxMP.Word.addCarryLo x y c
      let c' := IxMP.Word.addCarryOut x y c
      addRowLoop (dst.set (j + i) r hk) j b (i + 1) c'
    else dst
  else if h : j + b.size < dst.size then dst.set (j + b.size) c h else dst
termination_by b.size - i

/-- Structural helper for `addRowFast` driven by `rem = n - i`. -/
def addRowFastFuel (dst : Array UInt64) (j : Nat) (b : Array UInt64) (n : Nat)
    (hd : j + n < dst.size) (hb : n ≤ b.size) (i : Nat) (c : UInt64) : Nat → Array UInt64
  | 0 => dst.set (j + n) c hd
  | rem + 1 =>
    if hi : i < n then
      let x := dst[j + i]'(by omega)
      let y := b[i]'(by omega)
      let r := IxMP.Word.addCarryLo x y c
      let c' := IxMP.Word.addCarryOut x y c
      addRowFastFuel (dst.set (j + i) r (by omega)) j b n
        (by rw [Array.size_set]; exact hd) hb (i + 1) c' rem
    else dst.set (j + n) c hd

/-- Proof-indexed fast loop of `addRow` for `j + n < dst.size` and `n ≤ b.size`:
single invariant loop bound `n`, zero per-limb `[b+8]` reload or `j + i < dst.size` exit branch. -/
def addRowFast (dst : Array UInt64) (j : Nat) (b : Array UInt64) (n : Nat)
    (hd : j + n < dst.size) (hb : n ≤ b.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  addRowFastFuel dst j b n hd hb i c (n - i)

/-- **`addRow`**: `dst[j, j + b.size) := dst[j, j + b.size) + b` modulo `(2^64)^b.size`, and the carry
(0 or 1) into `dst[j + b.size]` (when `j + b.size < dst.size`). -/
def addRow (dst : Array UInt64) (j : Nat) (b : Array UInt64) : Array UInt64 :=
  if h : j + b.size < dst.size then addRowFast dst j b b.size h (Nat.le_refl _) 0 0
  else addRowLoop dst j b 0 0

/-- **The estimated quotient digit** (module docstring): `u2 u1 u0` are the window's top limbs, `v1 v0`
the divisor's (`2^63 ≤ v1`), `vinv = recip v1`. -/
def qhat (v1 v0 vinv u2 u1 u0 : UInt64) : UInt64 :=
  let p1 := IxMP.Word.mulWideHi vinv u2
  let p0 := IxMP.Word.mulWideLo vinv u2
  let q0 := IxMP.Word.addCarryLo p0 u1 0
  let c := IxMP.Word.addCarryOut p0 u1 0
  let q1 := p1 + (u2 + 1) + c
  let t := u1 - q1 * v1
  let b1 := IxMP.Word.subBorrowOut q0 t 0
  let t2 := t + b1 * v1
  let b2 := 1 - IxMP.Word.subBorrowOut t2 v1 0
  let qa := q1 - b1 + b2
  let ph := IxMP.Word.mulWideHi qa v0
  let pl := IxMP.Word.mulWideLo qa v0
  let bl := IxMP.Word.subBorrowOut u0 pl 0
  let ra := t2 - b2 * v1
  let bh := IxMP.Word.subBorrowOut ra ph bl
  let qb := qa - bh
  let lt := IxMP.Word.subBorrowOut u2 v1 0
  qb + (lt - 1) * (qb + 1)

/-- Structural inner loop for `addBackLoop`, counting down `lo` (`< 2^32`) and returning the
updated `(u, q, dd)` once `lo` hits `0` (or `dd = 0` / `q = 0`). -/
def addBackStep (u : Array UInt64) (j : Nat) (b : Array UInt64) (q dd : UInt64) :
    Array UInt64 × UInt64 × UInt64 :=
  let u' := addRow u j b
  let k := IxMP.Spec.limbAt u' (j + b.size)
  (u', q - 1, dd - k)

def addBackInner (j : Nat) (b : Array UInt64) :
    Nat → Array UInt64 → UInt64 → UInt64 → Array UInt64 × UInt64 × UInt64
  | 0, u, q, dd => (u, q, dd)
  | f + 1, u, q, dd =>
    if dd = 0 || q = 0 then (u, q, dd)
    else
      let (u', q', dd') := addBackStep u j b q dd
      addBackInner j b f u' q' dd'

def addBackOuter (j : Nat) (b : Array UInt64) (chunk : Nat) :
    Nat → Array UInt64 → UInt64 → UInt64 → Array UInt64
  | 0, u, q, dd =>
    if dd = 0 then if h : j + b.size < u.size then u.set (j + b.size) q h else u else u
  | hi + 1, u, q, dd =>
    if dd = 0 then if h : j + b.size < u.size then u.set (j + b.size) q h else u
    else if q = 0 then u
    else
      let (u', q', dd') := addBackInner j b chunk u q dd
      addBackOuter j b chunk hi u' q' dd'

/-- **Add-back** at digit position `j`: while the deficit `dd` is not zero, `u[j, j + b.size) += b`
and `q -= 1` (the carry out of each addition lowers the deficit); then `u[j + b.size] := q`. -/
def addBackLoop (u : Array UInt64) (j : Nat) (b : Array UInt64) (q dd : UInt64) : Array UInt64 :=
  if dd = 0 then
    if h : j + b.size < u.size then u.set (j + b.size) q h else u
  else if q = 0 then u
  else
    let (u1, q1, dd1) := addBackInner j b q.toUInt32.toNat u q dd
    addBackOuter j b 4294967296 (q >>> 32).toUInt32.toNat u1 q1 dd1

/-- **The digit loop** of the long division: digits `k - 1` down to `0` of the quotient of `u` by the
normalized `b` (`2 ≤ b.size`, `vinv = recip` of `b`'s top limb), in place. -/
def divLoop (u b : Array UInt64) (vinv : UInt64) : Nat → Array UInt64
  | 0 => u
  | k + 1 =>
    if h1 : k + b.size < u.size then
      if h2 : 2 ≤ b.size then
        let v1 := b[b.size - 1]
        let v0 := b[b.size - 2]
        let u0 := u[k + b.size - 2]
        let u1 := u[k + b.size - 1]
        let u2 := u[k + b.size]
        let q := qhat v1 v0 vinv u2 u1 u0
        let u' := subMulRow u k b q
        let c := IxMP.Spec.limbAt u' (k + b.size)
        let dd := c - u2
        divLoop (addBackLoop u' k b q dd) b vinv k
      else u
    else u

end IxMP.Mpn

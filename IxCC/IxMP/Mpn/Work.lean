import IxMP.Word
import IxMP.Mpn.Cmp

/-!
# Kernels over one work buffer (`IxMP.Mpn.Work`)

The linear kernels and the schoolbook product of the subquadratic multiplications
(`IxMP.Mpn.Karatsuba`), over windows of **one** array `w`: every operand window and the destination
window are windows of `w` itself. Values in `IxMP.Mpn.Proof.Work`.

**Why one array.** A recursive product writes operands for its own sub-products (`|a₀ - a₁|`,
`|b₀ - b₁|`) and must read them back in the recursive call. A function returns one array only (no
pair: lane S's R2), so those operands cannot live in a second array that is written at one level and
handed back; and passing one array both as the consumed destination and as a borrowed operand of the
same call makes the destination shared, so its first store copies all of it
(`rt_rc_arr_ensure_uniq_u64`). Lane M's kernels (`IxMP.Mpn.Add`, `Row`, …) take the destination and the
operands as separate arrays, which suits the top level but not this recursion. Here the work buffer is
the only array, consumed and returned by every kernel, and the operands are read from it.

* `copyW w d a e`: `w[d, n) := w[a, e)` (`n = e - a`).
* `addCW w d a e c`, `subCW w d a e c`: `w[d, n) := w[a, e) ± c`, the carry (borrow) into `w[d + n]`.
* `addW w d a b e c`, `subW w d a b e c`: `w[d, n) := w[a, e) ± w[b, n) ± c`, the carry (borrow) into
  `w[d + n]`.
* `addInW w d b e f c`, `subInW w d b e f c`: `w[d, f) ±= w[b, e) + c` modulo the window, the carry
  (borrow) run through `w[d + n, f)` by `incW`, `decW` and stopped as soon as it is absorbed.
* `isZeroW w a e`, `ltUnW w a na b nb`: tests (`ltUnW` compares an `na`-limb window with an
  `nb ≤ na`-limb one; the equal-length part is lane M's `cmpN`, with the same array on both sides,
  which only reads it).
* `absDiffW w d a na b nb lt`: `w[d, na) := |w[a, na) - w[b, nb)|` when `lt` says which is smaller.
* `mulRowW w d a e m c`, `addMulRowW w d a e m c`: the rows `w[d, n + 1) := (w[d, n) +) w[a, e) * m + c`.
* `addRowsW w d a e b f`, `mulBaseW w d a na b nb`: the schoolbook product
  `w[d, na + nb) := w[a, na) * w[b, nb)` (rows over `b`).

**Code shape** (lane S's R1–R8, lane M's findings 5, 8, 9; lane L's A2). Every loop takes at most six
parameters and no proof parameter; the bounds are tested at run time (under the specifications'
hypotheses the tests always pass); the running indices advance together and the loop ends at a
bound on the source index. Loads are proof-indexed and each loaded limb is read by the next binding or
followed by another load; in a multiply-add the destination limb is loaded first, the carry limb out
is bound before the store. Carries through `IxMP.Word.addCarryLo/Out`, `subBorrowLo/Out`. No pair, no
limb array in a constructor field, no array built from literals.
-/

set_option autoImplicit false

namespace IxMP.Mpn

/-! ## Copies and carries -/

/-- **`copyW w d a e`**: `w[d, d + (e - a)) := w[a, e)`. -/
def copyW (w : Array UInt64) (d a e : Nat) : Array UInt64 :=
  if a < e then
    if hd : d < w.size then
      if ha : a < w.size then copyW (w.set d w[a] hd) (d + 1) (a + 1) e
      else w
    else w
  else w
termination_by e - a

/-- **`addCW w d a e c`**: `w[d, n) := w[a, e) + c` (`n = e - a`, `c` of 0 or 1), the carry out into
`w[d + n]`. -/
def addCW (w : Array UInt64) (d a e : Nat) (c : UInt64) : Array UInt64 :=
  if a < e then
    if hd : d < w.size then
      if ha : a < w.size then
        let x := w[a]
        let r := IxMP.Word.addCarryLo x 0 c
        let c' := IxMP.Word.addCarryOut x 0 c
        addCW (w.set d r hd) (d + 1) (a + 1) e c'
      else w
    else w
  else if hd : d < w.size then w.set d c hd else w
termination_by e - a

/-- **`subCW w d a e c`**: `w[d, n) := w[a, e) - c` modulo `(2^64)^n` (`c` of 0 or 1), the borrow out
into `w[d + n]`. -/
def subCW (w : Array UInt64) (d a e : Nat) (c : UInt64) : Array UInt64 :=
  if a < e then
    if hd : d < w.size then
      if ha : a < w.size then
        let x := w[a]
        let r := IxMP.Word.subBorrowLo x 0 c
        let c' := IxMP.Word.subBorrowOut x 0 c
        subCW (w.set d r hd) (d + 1) (a + 1) e c'
      else w
    else w
  else if hd : d < w.size then w.set d c hd else w
termination_by e - a

/-! ## Addition and subtraction of two windows -/

/-- Loop fallback of `addW`: `w[d, n) := w[a, e) + w[b, n) + c` (`n = e - a`), carry out into `w[d + n]`. -/
def addWLoop (w : Array UInt64) (d a b e : Nat) (c : UInt64) : Array UInt64 :=
  if a < e then
    if hd : d < w.size then
      if ha : a < w.size then
        if hb : b < w.size then
          let x := w[a]
          let y := w[b]
          let r := IxMP.Word.addCarryLo x y c
          let c' := IxMP.Word.addCarryOut x y c
          addWLoop (w.set d r hd) (d + 1) (a + 1) (b + 1) e c'
        else w
      else w
    else w
  else if hd : d < w.size then w.set d c hd else w
termination_by e - a

/-- Structural helper for `addWFast` driven by `rem = n - i`. -/
def addWFastFuel (w : Array UInt64) (d a b n : Nat)
    (hd : d + n < w.size) (ha : a + n ≤ w.size) (hb : b + n ≤ w.size)
    (i : Nat) (c : UInt64) : Nat → Array UInt64
  | 0 => w.set (d + n) c hd
  | rem + 1 =>
    if hi : i < n then
      let x := w[a + i]'(by omega)
      let y := w[b + i]'(by omega)
      let r := IxMP.Word.addCarryLo x y c
      let c' := IxMP.Word.addCarryOut x y c
      addWFastFuel (w.set (d + i) r (by omega)) d a b n
        (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact ha)
        (by rw [Array.size_set]; exact hb) (i + 1) c' rem
    else w.set (d + n) c hd

/-- Proof-indexed fast loop of `addW` with hoisted bounds (`d + n < w.size`, `a + n ≤ w.size`,
`b + n ≤ w.size`) and single invariant loop index `i`. -/
def addWFast (w : Array UInt64) (d a b n : Nat)
    (hd : d + n < w.size) (ha : a + n ≤ w.size) (hb : b + n ≤ w.size)
    (i : Nat) (c : UInt64) : Array UInt64 :=
  addWFastFuel w d a b n hd ha hb i c (n - i)

/-- **`addW w d a b e c`**: `w[d, n) := w[a, e) + w[b, n) + c` (`n = e - a`), the carry out into
`w[d + n]`. Dispatches to proof-indexed `addWFast` when all window bounds hold. -/
def addW (w : Array UInt64) (d a b e : Nat) (c : UInt64) : Array UInt64 :=
  let n := e - a
  if hd : d + n < w.size then
    if ha : a + n ≤ w.size then
      if hb : b + n ≤ w.size then addWFast w d a b n hd ha hb 0 c
      else addWLoop w d a b e c
    else addWLoop w d a b e c
  else addWLoop w d a b e c

/-- Loop fallback of `subW`: `w[d, n) := w[a, e) - w[b, n) - c` modulo `(2^64)^n`, borrow out into `w[d + n]`. -/
def subWLoop (w : Array UInt64) (d a b e : Nat) (c : UInt64) : Array UInt64 :=
  if a < e then
    if hd : d < w.size then
      if ha : a < w.size then
        if hb : b < w.size then
          let x := w[a]
          let y := w[b]
          let r := IxMP.Word.subBorrowLo x y c
          let c' := IxMP.Word.subBorrowOut x y c
          subWLoop (w.set d r hd) (d + 1) (a + 1) (b + 1) e c'
        else w
      else w
    else w
  else if hd : d < w.size then w.set d c hd else w
termination_by e - a

/-- Structural helper for `subWFast` driven by `rem = n - i`. -/
def subWFastFuel (w : Array UInt64) (d a b n : Nat)
    (hd : d + n < w.size) (ha : a + n ≤ w.size) (hb : b + n ≤ w.size)
    (i : Nat) (c : UInt64) : Nat → Array UInt64
  | 0 => w.set (d + n) c hd
  | rem + 1 =>
    if hi : i < n then
      let x := w[a + i]'(by omega)
      let y := w[b + i]'(by omega)
      let r := IxMP.Word.subBorrowLo x y c
      let c' := IxMP.Word.subBorrowOut x y c
      subWFastFuel (w.set (d + i) r (by omega)) d a b n
        (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact ha)
        (by rw [Array.size_set]; exact hb) (i + 1) c' rem
    else w.set (d + n) c hd

/-- Proof-indexed fast loop of `subW` with hoisted bounds (`d + n < w.size`, `a + n ≤ w.size`,
`b + n ≤ w.size`) and single invariant loop index `i`. -/
def subWFast (w : Array UInt64) (d a b n : Nat)
    (hd : d + n < w.size) (ha : a + n ≤ w.size) (hb : b + n ≤ w.size)
    (i : Nat) (c : UInt64) : Array UInt64 :=
  subWFastFuel w d a b n hd ha hb i c (n - i)

/-- **`subW w d a b e c`**: `w[d, n) := w[a, e) - w[b, n) - c` modulo `(2^64)^n` (`n = e - a`), the
borrow out into `w[d + n]`. Dispatches to proof-indexed `subWFast` when all window bounds hold. -/
def subW (w : Array UInt64) (d a b e : Nat) (c : UInt64) : Array UInt64 :=
  let n := e - a
  if hd : d + n < w.size then
    if ha : a + n ≤ w.size then
      if hb : b + n ≤ w.size then subWFast w d a b n hd ha hb 0 c
      else subWLoop w d a b e c
    else subWLoop w d a b e c
  else subWLoop w d a b e c

/-! ## In place -/

/-- Add 1 to the window `w[d, f)` in place, stopping at the first limb that does not wrap. -/
def incW (w : Array UInt64) (d f : Nat) : Array UInt64 :=
  if d < f then
    if hd : d < w.size then
      let x := w[d]
      let r := x + 1
      if r < x then incW (w.set d r hd) (d + 1) f
      else w.set d r hd
    else w
  else w
termination_by f - d

/-- Subtract 1 from the window `w[d, f)` in place, stopping at the first limb that does not wrap. -/
def decW (w : Array UInt64) (d f : Nat) : Array UInt64 :=
  if d < f then
    if hd : d < w.size then
      let x := w[d]
      let r := x - 1
      if x < r then decW (w.set d r hd) (d + 1) f
      else w.set d r hd
    else w
  else w
termination_by f - d

/-- Loop fallback of `addInW`: `w[d, f) += w[b, e) + c` modulo `(2^64)^(f - d)`. -/
def addInWLoop (w : Array UInt64) (d b e f : Nat) (c : UInt64) : Array UInt64 :=
  if b < e then
    if hd : d < w.size then
      if hb : b < w.size then
        let x := w[d]
        let y := w[b]
        let r := IxMP.Word.addCarryLo x y c
        let c' := IxMP.Word.addCarryOut x y c
        addInWLoop (w.set d r hd) (d + 1) (b + 1) e f c'
      else w
    else w
  else if c = 0 then w else incW w d f
termination_by e - b

/-- Structural helper for `addInWFast` driven by `rem = n - i`. -/
def addInWFastFuel (w : Array UInt64) (d b n f : Nat)
    (hd : d + n ≤ w.size) (hb : b + n ≤ w.size) (i : Nat) (c : UInt64) : Nat → Array UInt64
  | 0 => if c = 0 then w else incW w (d + n) f
  | rem + 1 =>
    if hi : i < n then
      let x := w[d + i]'(by omega)
      let y := w[b + i]'(by omega)
      let r := IxMP.Word.addCarryLo x y c
      let c' := IxMP.Word.addCarryOut x y c
      addInWFastFuel (w.set (d + i) r (by omega)) d b n f
        (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact hb) (i + 1) c' rem
    else if c = 0 then w else incW w (d + n) f

/-- Proof-indexed fast loop of `addInW` with hoisted bounds (`d + n ≤ w.size`, `b + n ≤ w.size`)
and single invariant loop index `i`. -/
def addInWFast (w : Array UInt64) (d b n f : Nat)
    (hd : d + n ≤ w.size) (hb : b + n ≤ w.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  addInWFastFuel w d b n f hd hb i c (n - i)

/-- **`addInW w d b e f c`**: `w[d, f) := w[d, f) + w[b, e) + c` modulo `(2^64)^(f - d)`, for
`e - b ≤ f - d`; past the source the carry is run by `incW` and stops when absorbed. -/
def addInW (w : Array UInt64) (d b e f : Nat) (c : UInt64) : Array UInt64 :=
  let n := e - b
  if hd : d + n ≤ w.size then
    if hb : b + n ≤ w.size then addInWFast w d b n f hd hb 0 c
    else addInWLoop w d b e f c
  else addInWLoop w d b e f c

/-- Loop fallback of `subInW`: `w[d, f) -= w[b, e) + c` modulo `(2^64)^(f - d)`. -/
def subInWLoop (w : Array UInt64) (d b e f : Nat) (c : UInt64) : Array UInt64 :=
  if b < e then
    if hd : d < w.size then
      if hb : b < w.size then
        let x := w[d]
        let y := w[b]
        let r := IxMP.Word.subBorrowLo x y c
        let c' := IxMP.Word.subBorrowOut x y c
        subInWLoop (w.set d r hd) (d + 1) (b + 1) e f c'
      else w
    else w
  else if c = 0 then w else decW w d f
termination_by e - b

/-- Structural helper for `subInWFast` driven by `rem = n - i`. -/
def subInWFastFuel (w : Array UInt64) (d b n f : Nat)
    (hd : d + n ≤ w.size) (hb : b + n ≤ w.size) (i : Nat) (c : UInt64) : Nat → Array UInt64
  | 0 => if c = 0 then w else decW w (d + n) f
  | rem + 1 =>
    if hi : i < n then
      let x := w[d + i]'(by omega)
      let y := w[b + i]'(by omega)
      let r := IxMP.Word.subBorrowLo x y c
      let c' := IxMP.Word.subBorrowOut x y c
      subInWFastFuel (w.set (d + i) r (by omega)) d b n f
        (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact hb) (i + 1) c' rem
    else if c = 0 then w else decW w (d + n) f

/-- Proof-indexed fast loop of `subInW` with hoisted bounds (`d + n ≤ w.size`, `b + n ≤ w.size`)
and single invariant loop index `i`. -/
def subInWFast (w : Array UInt64) (d b n f : Nat)
    (hd : d + n ≤ w.size) (hb : b + n ≤ w.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  subInWFastFuel w d b n f hd hb i c (n - i)

/-- **`subInW w d b e f c`**: `w[d, f) := w[d, f) - w[b, e) - c` modulo `(2^64)^(f - d)`, for
`e - b ≤ f - d`; past the source the borrow is run by `decW` and stops when absorbed. -/
def subInW (w : Array UInt64) (d b e f : Nat) (c : UInt64) : Array UInt64 :=
  let n := e - b
  if hd : d + n ≤ w.size then
    if hb : b + n ≤ w.size then subInWFast w d b n f hd hb 0 c
    else subInWLoop w d b e f c
  else subInWLoop w d b e f c

/-! ## Tests and the absolute difference -/

/-- **`isZeroW w a e`**: every limb of `w[a, e)` is zero. -/
def isZeroW (w : Array UInt64) (a e : Nat) : Bool :=
  if a < e then
    if ha : a < w.size then
      if w[a] = 0 then isZeroW w (a + 1) e else false
    else true
  else true
termination_by e - a

/-- **`ltUnW w a na b nb`**: the window `w[a, na)` is below the window `w[b, nb)`, for `nb ≤ na`:
the limbs of the first above `nb` are zero and its low `nb` limbs compare below the second. -/
def ltUnW (w : Array UInt64) (a na b nb : Nat) : Bool :=
  if h1 : a + nb ≤ w.size then
    if h2 : b + nb ≤ w.size then
      isZeroW w (a + nb) (a + na) && cmpN w a w b nb h1 h2 == .lt
    else false
  else false

/-- The high limbs of `absDiffW`: `w[d + nb, na - nb) := w[a + nb, na - nb) - w[d + nb]` (the borrow
of the low part, read back from the limb it was written to), the last borrow into `w[d + na]`. -/
def absDiffHiW (w : Array UInt64) (d a na nb : Nat) : Array UInt64 :=
  if h : d + nb < w.size then subCW w (d + nb) (a + nb) (a + na) w[d + nb] else w

/-- **`absDiffW w d a na b nb lt`**: `w[d, na) := |w[a, na) - w[b, nb)|` for `nb ≤ na`, where `lt`
says that the first window is the smaller (`ltUnW`). The low `nb` limbs are one subtraction (its
borrow into `w[d + nb]`); the limbs above take the first window's limbs less that borrow
(`absDiffHiW`; zero limbs and a zero borrow when `lt`). The limb `w[d + na]` receives the last
borrow. -/
def absDiffW (w : Array UInt64) (d a na b nb : Nat) (lt : Bool) : Array UInt64 :=
  if lt then absDiffHiW (subW w d b a (b + nb) 0) d a na nb
  else absDiffHiW (subW w d a b (a + nb) 0) d a na nb

/-! ## Schoolbook rows and product -/

/-- Loop fallback of `mulRowW`: `w[d, n) := w[a, e) * m + c`, carry limb into `w[d + n]`. -/
def mulRowWLoop (w : Array UInt64) (d a e : Nat) (m c : UInt64) : Array UInt64 :=
  if a < e then
    if hd : d < w.size then
      if ha : a < w.size then
        let x := w[a]
        let hw := IxMP.Word.mulWideHi x m
        let lw := IxMP.Word.mulWideLo x m
        let r := IxMP.Word.addCarryLo lw c 0
        let k := IxMP.Word.addCarryOut lw c 0
        let c' := hw + k
        mulRowWLoop (w.set d r hd) (d + 1) (a + 1) e m c'
      else w
    else w
  else if hd : d < w.size then w.set d c hd else w
termination_by e - a

/-- Structural helper for `mulRowWFast` driven by `rem = n - i`. -/
def mulRowWFastFuel (w : Array UInt64) (d a n : Nat) (m : UInt64)
    (hd : d + n < w.size) (ha : a + n ≤ w.size) (i : Nat) (c : UInt64) : Nat → Array UInt64
  | 0 => w.set (d + n) c hd
  | rem + 1 =>
    if hi : i < n then
      let x := w[a + i]'(by omega)
      let hw := IxMP.Word.mulWideHi x m
      let lw := IxMP.Word.mulWideLo x m
      let r := IxMP.Word.addCarryLo lw c 0
      let k := IxMP.Word.addCarryOut lw c 0
      let c' := hw + k
      mulRowWFastFuel (w.set (d + i) r (by omega)) d a n m
        (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact ha) (i + 1) c' rem
    else w.set (d + n) c hd

/-- Proof-indexed fast loop of `mulRowW` with hoisted bounds (`d + n < w.size`, `a + n ≤ w.size`)
and single invariant loop index `i`. -/
def mulRowWFast (w : Array UInt64) (d a n : Nat) (m : UInt64)
    (hd : d + n < w.size) (ha : a + n ≤ w.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  mulRowWFastFuel w d a n m hd ha i c (n - i)

/-- **`mulRowW w d a e m c`**: `w[d, n) := w[a, e) * m + c` (`n = e - a`), the carry limb into
`w[d + n]`. Dispatches to proof-indexed `mulRowWFast` when window bounds hold. -/
def mulRowW (w : Array UInt64) (d a e : Nat) (m c : UInt64) : Array UInt64 :=
  let n := e - a
  if hd : d + n < w.size then
    if ha : a + n ≤ w.size then mulRowWFast w d a n m hd ha 0 c
    else mulRowWLoop w d a e m c
  else mulRowWLoop w d a e m c

/-- Loop fallback of `addMulRowW`: `w[d, n) := w[d, n) + w[a, e) * m + c`, carry limb into `w[d + n]`. -/
def addMulRowWLoop (w : Array UInt64) (d a e : Nat) (m c : UInt64) : Array UInt64 :=
  if a < e then
    if hd : d < w.size then
      if ha : a < w.size then
        let t := w[d]
        let x := w[a]
        let hw := IxMP.Word.mulWideHi x m
        let lw := IxMP.Word.mulWideLo x m
        let s := IxMP.Word.addCarryLo lw t 0
        let k1 := IxMP.Word.addCarryOut lw t 0
        let r := IxMP.Word.addCarryLo s c 0
        let k2 := IxMP.Word.addCarryOut s c 0
        let c' := hw + k1 + k2
        addMulRowWLoop (w.set d r hd) (d + 1) (a + 1) e m c'
      else w
    else w
  else if hd : d < w.size then w.set d c hd else w
termination_by e - a

/-- Structural helper for `addMulRowWFast` driven by `rem = n - i`. -/
def addMulRowWFastFuel (w : Array UInt64) (d a n : Nat) (m : UInt64)
    (hd : d + n < w.size) (ha : a + n ≤ w.size) (i : Nat) (c : UInt64) : Nat → Array UInt64
  | 0 => w.set (d + n) c hd
  | rem + 1 =>
    if hi : i < n then
      let t := w[d + i]'(by omega)
      let x := w[a + i]'(by omega)
      let hw := IxMP.Word.mulWideHi x m
      let lw := IxMP.Word.mulWideLo x m
      let s := IxMP.Word.addCarryLo lw t 0
      let k1 := IxMP.Word.addCarryOut lw t 0
      let r := IxMP.Word.addCarryLo s c 0
      let k2 := IxMP.Word.addCarryOut s c 0
      let c' := hw + k1 + k2
      addMulRowWFastFuel (w.set (d + i) r (by omega)) d a n m
        (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact ha) (i + 1) c' rem
    else w.set (d + n) c hd

/-- Proof-indexed fast loop of `addMulRowW` with hoisted bounds (`d + n < w.size`, `a + n ≤ w.size`)
and single invariant loop index `i`. -/
def addMulRowWFast (w : Array UInt64) (d a n : Nat) (m : UInt64)
    (hd : d + n < w.size) (ha : a + n ≤ w.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  addMulRowWFastFuel w d a n m hd ha i c (n - i)

/-- **`addMulRowW w d a e m c`**: `w[d, n) := w[d, n) + w[a, e) * m + c` (`n = e - a`), the carry
limb into `w[d + n]` (the old limb there is overwritten). -/
def addMulRowW (w : Array UInt64) (d a e : Nat) (m c : UInt64) : Array UInt64 :=
  let n := e - a
  if hd : d + n < w.size then
    if ha : a + n ≤ w.size then addMulRowWFast w d a n m hd ha 0 c
    else addMulRowWLoop w d a e m c
  else addMulRowWLoop w d a e m c

/-- Rows `b ..< f` of a schoolbook product: row `j` adds `w[a, e) * w[b + j]` at `d + j`. -/
def addRowsW (w : Array UInt64) (d a e b f : Nat) : Array UInt64 :=
  if b < f then
    if hb : b < w.size then
      let m := w[b]
      addRowsW (addMulRowW w d a e m 0) (d + 1) a e (b + 1) f
    else w
  else w
termination_by f - b

/-- Loop fallback of `addMul2RowW`. -/
def addMul2RowWLoop (w : Array UInt64) (d a e : Nat) (m0 m1 c0 c1 : UInt64) : Array UInt64 :=
  if a < e then
    if hd : d < w.size then
      if ha : a < w.size then
        let t := w[d]
        let x := w[a]
        let h0 := IxMP.Word.mulWideHi x m0
        let l0 := IxMP.Word.mulWideLo x m0
        let s0 := IxMP.Word.addCarryLo l0 t 0
        let k1 := IxMP.Word.addCarryOut l0 t 0
        let r := IxMP.Word.addCarryLo s0 c0 0
        let k2 := IxMP.Word.addCarryOut s0 c0 0
        let mid := h0 + k1 + k2
        let h1 := IxMP.Word.mulWideHi x m1
        let l1 := IxMP.Word.mulWideLo x m1
        let s1 := IxMP.Word.addCarryLo l1 c1 0
        let k3 := IxMP.Word.addCarryOut l1 c1 0
        let c0' := IxMP.Word.addCarryLo s1 mid 0
        let k4 := IxMP.Word.addCarryOut s1 mid 0
        let c1' := h1 + k3 + k4
        addMul2RowWLoop (w.set d r hd) (d + 1) (a + 1) e m0 m1 c0' c1'
      else w
    else w
  else if hd1 : d + 1 < w.size then
    (w.set d c0 (by omega)).set (d + 1) c1 (by rw [Array.size_set]; exact hd1)
  else w
termination_by e - a

/-- Structural helper for `addMul2RowWFast` driven by `rem = n - i`. -/
def addMul2RowWFastFuel (w : Array UInt64) (d a n : Nat) (m0 m1 : UInt64)
    (hd : d + n + 1 < w.size) (ha : a + n ≤ w.size) (i : Nat) (c0 c1 : UInt64) : Nat → Array UInt64
  | 0 =>
    (w.set (d + n) c0 (by omega)).set (d + n + 1) c1 (by rw [Array.size_set]; exact hd)
  | rem + 1 =>
    if hi : i < n then
      let t := w[d + i]'(by omega)
      let x := w[a + i]'(by omega)
      let h0 := IxMP.Word.mulWideHi x m0
      let l0 := IxMP.Word.mulWideLo x m0
      let s0 := IxMP.Word.addCarryLo l0 t 0
      let k1 := IxMP.Word.addCarryOut l0 t 0
      let r := IxMP.Word.addCarryLo s0 c0 0
      let k2 := IxMP.Word.addCarryOut s0 c0 0
      let mid := h0 + k1 + k2
      let h1 := IxMP.Word.mulWideHi x m1
      let l1 := IxMP.Word.mulWideLo x m1
      let s1 := IxMP.Word.addCarryLo l1 c1 0
      let k3 := IxMP.Word.addCarryOut l1 c1 0
      let c0' := IxMP.Word.addCarryLo s1 mid 0
      let k4 := IxMP.Word.addCarryOut s1 mid 0
      let c1' := h1 + k3 + k4
      addMul2RowWFastFuel (w.set (d + i) r (by omega)) d a n m0 m1
        (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact ha) (i + 1) c0' c1' rem
    else
      (w.set (d + n) c0 (by omega)).set (d + n + 1) c1 (by rw [Array.size_set]; exact hd)

/-- Proof-indexed fast loop of `addMul2RowW` with hoisted bounds (`d + n + 1 < w.size`,
`a + n ≤ w.size`) and single invariant loop index `i`. -/
def addMul2RowWFast (w : Array UInt64) (d a n : Nat) (m0 m1 : UInt64)
    (hd : d + n + 1 < w.size) (ha : a + n ≤ w.size) (i : Nat) (c0 c1 : UInt64) : Array UInt64 :=
  addMul2RowWFastFuel w d a n m0 m1 hd ha i c0 c1 (n - i)

/-- **`addMul2RowW w d a e m0 m1 c0 c1`**: two schoolbook rows in one pass over `w[a, e)`:
`w[d, n + 2) := w[d, n) + w[a, e) * (m0 + 2^64 * m1) + (c0 + 2^64 * c1)` (`n = e - a`),
overwriting `w[d + n]` and `w[d + n + 1]` with the two carry limbs. -/
def addMul2RowW (w : Array UInt64) (d a e : Nat) (m0 m1 c0 c1 : UInt64) : Array UInt64 :=
  let n := e - a
  if hd : d + n + 1 < w.size then
    if ha : a + n ≤ w.size then addMul2RowWFast w d a n m0 m1 hd ha 0 c0 c1
    else addMul2RowWLoop w d a e m0 m1 c0 c1
  else addMul2RowWLoop w d a e m0 m1 c0 c1

/-- Structural helper for `addRows2W` driven by `fuel` (`f - b ≤ fuel` suffices). -/
def addRows2WFuel (w : Array UInt64) (d a e b f : Nat) : Nat → Array UInt64
  | 0 => w
  | fuel + 1 =>
    if b + 1 < f then
      if hb1 : b + 1 < w.size then
        let m0 := w[b]'(by omega)
        let m1 := w[b + 1]
        addRows2WFuel (addMul2RowW w d a e m0 m1 0 0) (d + 2) a e (b + 2) f fuel
      else w
    else if b < f then
      if hb : b < w.size then
        let m := w[b]
        addMulRowW w d a e m 0
      else w
    else w

/-- Rows `b ..< f` of a schoolbook product, two rows per pass (`addMul2RowW`) with a one-row tail
(`addMulRowW`). -/
def addRows2W (w : Array UInt64) (d a e b f : Nat) : Array UInt64 :=
  addRows2WFuel w d a e b f (f - b)

/-- Loop fallback of `addMul4RowW`. -/
def addMul4RowWLoop (w : Array UInt64) (d a e : Nat) (m0 m1 m2 m3 c0 c1 c2 c3 : UInt64) :
    Array UInt64 :=
  if a < e then
    if hd : d < w.size then
      if ha : a < w.size then
        let t := w[d]
        let x := w[a]
        let h0 := IxMP.Word.mulWideHi x m0
        let l0 := IxMP.Word.mulWideLo x m0
        let s0 := IxMP.Word.addCarryLo l0 t 0
        let k0a := IxMP.Word.addCarryOut l0 t 0
        let r := IxMP.Word.addCarryLo s0 c0 0
        let k0b := IxMP.Word.addCarryOut s0 c0 0
        let mid0 := h0 + k0a + k0b
        let h1 := IxMP.Word.mulWideHi x m1
        let l1 := IxMP.Word.mulWideLo x m1
        let s1 := IxMP.Word.addCarryLo l1 c1 0
        let k1a := IxMP.Word.addCarryOut l1 c1 0
        let c0' := IxMP.Word.addCarryLo s1 mid0 0
        let k1b := IxMP.Word.addCarryOut s1 mid0 0
        let mid1 := h1 + k1a + k1b
        let h2 := IxMP.Word.mulWideHi x m2
        let l2 := IxMP.Word.mulWideLo x m2
        let s2 := IxMP.Word.addCarryLo l2 c2 0
        let k2a := IxMP.Word.addCarryOut l2 c2 0
        let c1' := IxMP.Word.addCarryLo s2 mid1 0
        let k2b := IxMP.Word.addCarryOut s2 mid1 0
        let mid2 := h2 + k2a + k2b
        let h3 := IxMP.Word.mulWideHi x m3
        let l3 := IxMP.Word.mulWideLo x m3
        let s3 := IxMP.Word.addCarryLo l3 c3 0
        let k3a := IxMP.Word.addCarryOut l3 c3 0
        let c2' := IxMP.Word.addCarryLo s3 mid2 0
        let k3b := IxMP.Word.addCarryOut s3 mid2 0
        let c3' := h3 + k3a + k3b
        addMul4RowWLoop (w.set d r hd) (d + 1) (a + 1) e m0 m1 m2 m3 c0' c1' c2' c3'
      else w
    else w
  else if hd3 : d + 3 < w.size then
    (((w.set d c0 (by omega)).set (d + 1) c1 (by rw [Array.size_set]; omega)).set (d + 2) c2
      (by rw [Array.size_set, Array.size_set]; omega)).set (d + 3) c3
      (by rw [Array.size_set, Array.size_set, Array.size_set]; exact hd3)
  else w
termination_by e - a

/-- Structural helper for `addMul4RowWFast` driven by `rem = n - i`. -/
def addMul4RowWFastFuel (w : Array UInt64) (d a n : Nat) (m0 m1 m2 m3 : UInt64)
    (hd : d + n + 3 < w.size) (ha : a + n ≤ w.size) (i : Nat) (c0 c1 c2 c3 : UInt64) :
    Nat → Array UInt64
  | 0 =>
    (((w.set (d + n) c0 (by omega)).set (d + n + 1) c1 (by rw [Array.size_set]; omega)).set
      (d + n + 2) c2 (by rw [Array.size_set, Array.size_set]; omega)).set (d + n + 3) c3
      (by rw [Array.size_set, Array.size_set, Array.size_set]; exact hd)
  | rem + 1 =>
    if hi : i < n then
      let t := w[d + i]'(by omega)
      let x := w[a + i]'(by omega)
      let h0 := IxMP.Word.mulWideHi x m0
      let l0 := IxMP.Word.mulWideLo x m0
      let s0 := IxMP.Word.addCarryLo l0 t 0
      let k0a := IxMP.Word.addCarryOut l0 t 0
      let r := IxMP.Word.addCarryLo s0 c0 0
      let k0b := IxMP.Word.addCarryOut s0 c0 0
      let mid0 := h0 + k0a + k0b
      let h1 := IxMP.Word.mulWideHi x m1
      let l1 := IxMP.Word.mulWideLo x m1
      let s1 := IxMP.Word.addCarryLo l1 c1 0
      let k1a := IxMP.Word.addCarryOut l1 c1 0
      let c0' := IxMP.Word.addCarryLo s1 mid0 0
      let k1b := IxMP.Word.addCarryOut s1 mid0 0
      let mid1 := h1 + k1a + k1b
      let h2 := IxMP.Word.mulWideHi x m2
      let l2 := IxMP.Word.mulWideLo x m2
      let s2 := IxMP.Word.addCarryLo l2 c2 0
      let k2a := IxMP.Word.addCarryOut l2 c2 0
      let c1' := IxMP.Word.addCarryLo s2 mid1 0
      let k2b := IxMP.Word.addCarryOut s2 mid1 0
      let mid2 := h2 + k2a + k2b
      let h3 := IxMP.Word.mulWideHi x m3
      let l3 := IxMP.Word.mulWideLo x m3
      let s3 := IxMP.Word.addCarryLo l3 c3 0
      let k3a := IxMP.Word.addCarryOut l3 c3 0
      let c2' := IxMP.Word.addCarryLo s3 mid2 0
      let k3b := IxMP.Word.addCarryOut s3 mid2 0
      let c3' := h3 + k3a + k3b
      addMul4RowWFastFuel (w.set (d + i) r (by omega)) d a n m0 m1 m2 m3
        (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact ha) (i + 1)
        c0' c1' c2' c3' rem
    else
      (((w.set (d + n) c0 (by omega)).set (d + n + 1) c1 (by rw [Array.size_set]; omega)).set
        (d + n + 2) c2 (by rw [Array.size_set, Array.size_set]; omega)).set (d + n + 3) c3
        (by rw [Array.size_set, Array.size_set, Array.size_set]; exact hd)

/-- Proof-indexed fast loop of `addMul4RowW`. -/
def addMul4RowWFast (w : Array UInt64) (d a n : Nat) (m0 m1 m2 m3 : UInt64)
    (hd : d + n + 3 < w.size) (ha : a + n ≤ w.size) (i : Nat) (c0 c1 c2 c3 : UInt64) :
    Array UInt64 :=
  addMul4RowWFastFuel w d a n m0 m1 m2 m3 hd ha i c0 c1 c2 c3 (n - i)

/-- **`addMul4RowW w d a e m0 m1 m2 m3 c0 c1 c2 c3`**: four schoolbook rows in one pass over
`w[a, e)`. -/
def addMul4RowW (w : Array UInt64) (d a e : Nat) (m0 m1 m2 m3 c0 c1 c2 c3 : UInt64) :
    Array UInt64 :=
  let n := e - a
  if hd : d + n + 3 < w.size then
    if ha : a + n ≤ w.size then addMul4RowWFast w d a n m0 m1 m2 m3 hd ha 0 c0 c1 c2 c3
    else addMul4RowWLoop w d a e m0 m1 m2 m3 c0 c1 c2 c3
  else addMul4RowWLoop w d a e m0 m1 m2 m3 c0 c1 c2 c3

/-- Structural helper for `addRows4W` driven by `fuel` (`f - b ≤ fuel` suffices). -/
def addRows4WFuel (w : Array UInt64) (d a e b f : Nat) : Nat → Array UInt64
  | 0 => w
  | fuel + 1 =>
    if b + 3 < f then
      if hb3 : b + 3 < w.size then
        let m0 := w[b]'(by omega)
        let m1 := w[b + 1]'(by omega)
        let m2 := w[b + 2]'(by omega)
        let m3 := w[b + 3]
        addRows4WFuel (addMul4RowW w d a e m0 m1 m2 m3 0 0 0 0) (d + 4) a e (b + 4) f fuel
      else w
    else if b + 1 < f then
      if hb1 : b + 1 < w.size then
        let m0 := w[b]'(by omega)
        let m1 := w[b + 1]
        addRows4WFuel (addMul2RowW w d a e m0 m1 0 0) (d + 2) a e (b + 2) f fuel
      else w
    else if b < f then
      if hb : b < w.size then
        let m := w[b]
        addMulRowW w d a e m 0
      else w
    else w

/-- Rows `b ..< f` of a schoolbook product, four rows per pass (`addMul4RowW`), then two-row
(`addMul2RowW`) and one-row (`addMulRowW`) tails. -/
def addRows4W (w : Array UInt64) (d a e b f : Nat) : Array UInt64 :=
  addRows4WFuel w d a e b f (f - b)

/-- **`mulBaseW w d a na b nb`**: `w[d, na + nb) := w[a, na) * w[b, nb)` (schoolbook, four rows per
pass over `b`), for `0 < nb`. -/
def mulBaseW (w : Array UInt64) (d a na b nb : Nat) : Array UInt64 :=
  if 0 < nb then
    if hb : b < w.size then
      let m := w[b]
      addRows4W (mulRowW w d a (a + na) m 0) (d + 1) a (a + na) (b + 1) (b + nb)
    else w
  else w

end IxMP.Mpn

import IxMP.Word
import IxMP.Mpn.Cmp
import IxCC.ExternCertified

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
@[extern_certified "ixmp_add_n" modern 4 0 1 0]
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
@[extern_certified "ixmp_sub_n" modern 4 0 1 0]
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

/-- Structural 4×-unrolled helper for `addInW` when `d = b ∨ d + n ≤ b ∨ b + n ≤ d`
(non-overlapping or self-doubling): hoists all 4 limb loads before the 4 `addCarry` ops so
`CarryChain` fuses them into a single 4-limb `adc` chain. -/
def addInWFast4Fuel (w : Array UInt64) (d b n f : Nat)
    (hd : d + n ≤ w.size) (hb : b + n ≤ w.size) (i : Nat) (c : UInt64) : Nat → Array UInt64
  | 0 => addInWFast w d b n f hd hb i c
  | fuel + 1 =>
    if h4 : i + 3 < n then
      let x0 := w[d + i]'(by omega)
      let y0 := w[b + i]'(by omega)
      let x1 := w[d + i + 1]'(by omega)
      let y1 := w[b + i + 1]'(by omega)
      let x2 := w[d + i + 2]'(by omega)
      let y2 := w[b + i + 2]'(by omega)
      let x3 := w[d + i + 3]'(by omega)
      let y3 := w[b + i + 3]'(by omega)
      let r0 := IxMP.Word.addCarryLo x0 y0 c
      let c1 := IxMP.Word.addCarryOut x0 y0 c
      let r1 := IxMP.Word.addCarryLo x1 y1 c1
      let c2 := IxMP.Word.addCarryOut x1 y1 c1
      let r2 := IxMP.Word.addCarryLo x2 y2 c2
      let c3 := IxMP.Word.addCarryOut x2 y2 c2
      let r3 := IxMP.Word.addCarryLo x3 y3 c3
      let c4 := IxMP.Word.addCarryOut x3 y3 c3
      let w1 := w.set (d + i) r0 (by omega)
      let w2 := w1.set (d + i + 1) r1 (by rw [Array.size_set]; omega)
      let w3 := w2.set (d + i + 2) r2 (by rw [Array.size_set, Array.size_set]; omega)
      let w4 := w3.set (d + i + 3) r3 (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)
      addInWFast4Fuel w4 d b n f
        (by rw [Array.size_set, Array.size_set, Array.size_set, Array.size_set]; exact hd)
        (by rw [Array.size_set, Array.size_set, Array.size_set, Array.size_set]; exact hb)
        (i + 4) c4 fuel
    else addInWFast w d b n f hd hb i c

/-- **`addInW w d b e f c`**: `w[d, f) := w[d, f) + w[b, e) + c` modulo `(2^64)^(f - d)`, for
`e - b ≤ f - d`; past the source the carry is run by `incW` and stops when absorbed. -/
def addInW (w : Array UInt64) (d b e f : Nat) (c : UInt64) : Array UInt64 :=
  let n := e - b
  if hd : d + n ≤ w.size then
    if hb : b + n ≤ w.size then
      if d = b || d + n ≤ b || b + n ≤ d then addInWFast4Fuel w d b n f hd hb 0 c n
      else addInWFast w d b n f hd hb 0 c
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

/-- Structural 4×-unrolled helper for `subInW` when `d = b ∨ d + n ≤ b ∨ b + n ≤ d`
(non-overlapping or self): hoists all 4 limb loads before the 4 `subBorrow` ops so `CarryChain`
fuses them into a single 4-limb `sbb` chain. -/
def subInWFast4Fuel (w : Array UInt64) (d b n f : Nat)
    (hd : d + n ≤ w.size) (hb : b + n ≤ w.size) (i : Nat) (c : UInt64) : Nat → Array UInt64
  | 0 => subInWFast w d b n f hd hb i c
  | fuel + 1 =>
    if h4 : i + 3 < n then
      let x0 := w[d + i]'(by omega)
      let y0 := w[b + i]'(by omega)
      let x1 := w[d + i + 1]'(by omega)
      let y1 := w[b + i + 1]'(by omega)
      let x2 := w[d + i + 2]'(by omega)
      let y2 := w[b + i + 2]'(by omega)
      let x3 := w[d + i + 3]'(by omega)
      let y3 := w[b + i + 3]'(by omega)
      let r0 := IxMP.Word.subBorrowLo x0 y0 c
      let c1 := IxMP.Word.subBorrowOut x0 y0 c
      let r1 := IxMP.Word.subBorrowLo x1 y1 c1
      let c2 := IxMP.Word.subBorrowOut x1 y1 c1
      let r2 := IxMP.Word.subBorrowLo x2 y2 c2
      let c3 := IxMP.Word.subBorrowOut x2 y2 c2
      let r3 := IxMP.Word.subBorrowLo x3 y3 c3
      let c4 := IxMP.Word.subBorrowOut x3 y3 c3
      let w1 := w.set (d + i) r0 (by omega)
      let w2 := w1.set (d + i + 1) r1 (by rw [Array.size_set]; omega)
      let w3 := w2.set (d + i + 2) r2 (by rw [Array.size_set, Array.size_set]; omega)
      let w4 := w3.set (d + i + 3) r3 (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)
      subInWFast4Fuel w4 d b n f
        (by rw [Array.size_set, Array.size_set, Array.size_set, Array.size_set]; exact hd)
        (by rw [Array.size_set, Array.size_set, Array.size_set, Array.size_set]; exact hb)
        (i + 4) c4 fuel
    else subInWFast w d b n f hd hb i c

/-- **`subInW w d b e f c`**: `w[d, f) := w[d, f) - w[b, e) - c` modulo `(2^64)^(f - d)`, for
`e - b ≤ f - d`; past the source the borrow is run by `decW` and stops when absorbed. -/
def subInW (w : Array UInt64) (d b e f : Nat) (c : UInt64) : Array UInt64 :=
  let n := e - b
  if hd : d + n ≤ w.size then
    if hb : b + n ≤ w.size then
      if d = b || d + n ≤ b || b + n ≤ d then subInWFast4Fuel w d b n f hd hb 0 c n
      else subInWFast w d b n f hd hb 0 c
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

private theorem work_u32_add1 {x : UInt32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1).toNat = x.toNat + 1 := by
  change (x.toNat + 1) % 2 ^ 32 = x.toNat + 1; exact Nat.mod_eq_of_lt h

private theorem work_u32_add2 {x : UInt32} (h : x.toNat + 2 < 2 ^ 32) :
    (x + 2).toNat = x.toNat + 2 := by
  change (x.toNat + 2) % 2 ^ 32 = x.toNat + 2; exact Nat.mod_eq_of_lt h

private theorem work_u32_ofNat {n : Nat} (h : n < 2 ^ 32) :
    (UInt32.ofNat n).toNat = n := by
  change n % 2 ^ 32 = n; exact Nat.mod_eq_of_lt h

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
      let c' := IxMP.Word.addCarryLo hw 0 k
      mulRowWFastFuel (w.set (d + i) r (by omega)) d a n m
        (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact ha) (i + 1) c' rem
    else w.set (d + n) c hd

/-- Proof-indexed fast loop of `mulRowW` with hoisted bounds (`d + n < w.size`, `a + n ≤ w.size`)
and single invariant loop index `i`. -/
def mulRowWFast (w : Array UInt64) (d a n : Nat) (m : UInt64)
    (hd : d + n < w.size) (ha : a + n ≤ w.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  mulRowWFastFuel w d a n m hd ha i c (n - i)

/-- Raw `UInt32`-indexed fast loop of `mulRowW` with unboxed counter `rem`:
advances `d, a : UInt32` directly (zero tagged-`Nat` arithmetic or `d + i`/`a + i` recomputation). -/
def mulRowWFastU32 (w : Array UInt64) (d a : UInt32) (m c : UInt64) :
    (rem : Nat) → d.toNat + rem < w.size → a.toNat + rem ≤ w.size →
    d.toNat + rem < 2 ^ 32 → a.toNat + rem < 2 ^ 32 → Array UInt64
  | 0, hd, _, _, _ => w.set d.toNat c (by omega)
  | rem' + 1, hd, ha, hd32, ha32 =>
    let x := w[a.toNat]'(by omega)
    let hw := IxMP.Word.mulWideHi x m
    let lw := IxMP.Word.mulWideLo x m
    let r := IxMP.Word.addCarryLo lw c 0
    let k := IxMP.Word.addCarryOut lw c 0
    let c' := IxMP.Word.addCarryLo hw 0 k
    mulRowWFastU32 (w.set d.toNat r (by omega)) (d + 1) (a + 1) m c' rem'
      (by rw [Array.size_set, work_u32_add1 (by omega)]; omega)
      (by rw [Array.size_set, work_u32_add1 (by omega)]; omega)
      (by rw [work_u32_add1 (by omega)]; omega)
      (by rw [work_u32_add1 (by omega)]; omega)

/-- **`mulRowW w d a e m c`**: `w[d, n) := w[a, e) * m + c` (`n = e - a`), the carry limb into
`w[d + n]`. Dispatches to raw `UInt32` `mulRowWFastU32` when window bounds fit in `UInt32`. -/
def mulRowW (w : Array UInt64) (d a e : Nat) (m c : UInt64) : Array UInt64 :=
  let n := e - a
  if hd : d + n < w.size then
    if ha : a + n ≤ w.size then
      if h32 : d + n < 2 ^ 32 ∧ a + n < 2 ^ 32 then
        mulRowWFastU32 w (UInt32.ofNat d) (UInt32.ofNat a) m c (UInt32.ofNat n).toNat
          (by rw [work_u32_ofNat (by omega), work_u32_ofNat (by omega)]; exact hd)
          (by rw [work_u32_ofNat (by omega), work_u32_ofNat (by omega)]; exact ha)
          (by rw [work_u32_ofNat (by omega), work_u32_ofNat (by omega)]; exact h32.1)
          (by rw [work_u32_ofNat (by omega), work_u32_ofNat (by omega)]; exact h32.2)
      else mulRowWFast w d a n m hd ha 0 c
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
      let h1 := IxMP.Word.addCarryLo hw 0 k1
      let r := IxMP.Word.addCarryLo s c 0
      let k2 := IxMP.Word.addCarryOut s c 0
      let c' := IxMP.Word.addCarryLo h1 0 k2
      addMulRowWFastFuel (w.set (d + i) r (by omega)) d a n m
        (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact ha) (i + 1) c' rem
    else w.set (d + n) c hd

/-- Proof-indexed fast loop of `addMulRowW` with hoisted bounds (`d + n < w.size`, `a + n ≤ w.size`)
and single invariant loop index `i`. -/
def addMulRowWFast (w : Array UInt64) (d a n : Nat) (m : UInt64)
    (hd : d + n < w.size) (ha : a + n ≤ w.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  addMulRowWFastFuel w d a n m hd ha i c (n - i)

/-- Raw `UInt32`-indexed fast loop of `addMulRowW` with unboxed counter `rem`:
advances `d, a : UInt32` directly (zero tagged-`Nat` arithmetic or `d + i`/`a + i` recomputation). -/
@[extern_certified "ixmp_addmul1_adx" modern 4 0 1 0]
def addMulRowWFastU32 (w : Array UInt64) (d a : UInt32) (m c : UInt64) :
    (rem : Nat) → d.toNat + rem < w.size → a.toNat + rem ≤ w.size →
    d.toNat + rem < 2 ^ 32 → a.toNat + rem < 2 ^ 32 → Array UInt64
  | 0, hd, _, _, _ => w.set d.toNat c (by omega)
  | rem' + 1, hd, ha, hd32, ha32 =>
    let t := w[d.toNat]'(by omega)
    let x := w[a.toNat]'(by omega)
    let hw := IxMP.Word.mulWideHi x m
    let lw := IxMP.Word.mulWideLo x m
    let s := IxMP.Word.addCarryLo lw t 0
    let k1 := IxMP.Word.addCarryOut lw t 0
    let h1 := IxMP.Word.addCarryLo hw 0 k1
    let r := IxMP.Word.addCarryLo s c 0
    let k2 := IxMP.Word.addCarryOut s c 0
    let c' := IxMP.Word.addCarryLo h1 0 k2
    addMulRowWFastU32 (w.set d.toNat r (by omega)) (d + 1) (a + 1) m c' rem'
      (by rw [Array.size_set, work_u32_add1 (by omega)]; omega)
      (by rw [Array.size_set, work_u32_add1 (by omega)]; omega)
      (by rw [work_u32_add1 (by omega)]; omega)
      (by rw [work_u32_add1 (by omega)]; omega)

/-- **`addMulRowW w d a e m c`**: `w[d, n) := w[d, n) + w[a, e) * m + c` (`n = e - a`), the carry
limb into `w[d + n]` (the old limb there is overwritten). -/
def addMulRowW (w : Array UInt64) (d a e : Nat) (m c : UInt64) : Array UInt64 :=
  let n := e - a
  if hd : d + n < w.size then
    if ha : a + n ≤ w.size then
      if h32 : d + n < 2 ^ 32 ∧ a + n < 2 ^ 32 then
        addMulRowWFastU32 w (UInt32.ofNat d) (UInt32.ofNat a) m c (UInt32.ofNat n).toNat
          (by rw [work_u32_ofNat (by omega), work_u32_ofNat (by omega)]; exact hd)
          (by rw [work_u32_ofNat (by omega), work_u32_ofNat (by omega)]; exact ha)
          (by rw [work_u32_ofNat (by omega), work_u32_ofNat (by omega)]; exact h32.1)
          (by rw [work_u32_ofNat (by omega), work_u32_ofNat (by omega)]; exact h32.2)
      else addMulRowWFast w d a n m hd ha 0 c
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
      let h1 := IxMP.Word.mulWideHi x m1
      let l1 := IxMP.Word.mulWideLo x m1
      let s0 := IxMP.Word.addCarryLo l0 t 0
      let k1 := IxMP.Word.addCarryOut l0 t 0
      let h0a := IxMP.Word.addCarryLo h0 0 k1
      let s1 := IxMP.Word.addCarryLo l1 c1 0
      let k3 := IxMP.Word.addCarryOut l1 c1 0
      let h1a := IxMP.Word.addCarryLo h1 0 k3
      let r := IxMP.Word.addCarryLo s0 c0 0
      let k2 := IxMP.Word.addCarryOut s0 c0 0
      let mid := IxMP.Word.addCarryLo h0a 0 k2
      let c0' := IxMP.Word.addCarryLo s1 mid 0
      let k4 := IxMP.Word.addCarryOut s1 mid 0
      let c1' := IxMP.Word.addCarryLo h1a 0 k4
      addMul2RowWFastFuel (w.set (d + i) r (by omega)) d a n m0 m1
        (by rw [Array.size_set]; exact hd) (by rw [Array.size_set]; exact ha) (i + 1) c0' c1' rem
    else
      (w.set (d + n) c0 (by omega)).set (d + n + 1) c1 (by rw [Array.size_set]; exact hd)

/-- Proof-indexed fast loop of `addMul2RowW` with hoisted bounds (`d + n + 1 < w.size`,
`a + n ≤ w.size`) and single invariant loop index `i`. -/
def addMul2RowWFast (w : Array UInt64) (d a n : Nat) (m0 m1 : UInt64)
    (hd : d + n + 1 < w.size) (ha : a + n ≤ w.size) (i : Nat) (c0 c1 : UInt64) : Array UInt64 :=
  addMul2RowWFastFuel w d a n m0 m1 hd ha i c0 c1 (n - i)

private theorem am2w_d0 {d i n sz : Nat} (h2 : i + 1 < n) (hd : d + n + 1 < sz) : d + i < sz := by omega
private theorem am2w_a0 {a i n sz : Nat} (h2 : i + 1 < n) (ha : a + n ≤ sz) : a + i < sz := by omega
private theorem am2w_d1 {d i n sz : Nat} (h2 : i + 1 < n) (hd : d + n + 1 < sz) : d + i + 1 < sz := by omega
private theorem am2w_a1 {a i n sz : Nat} (h2 : i + 1 < n) (ha : a + n ≤ sz) : a + i + 1 < sz := by omega
private theorem am2w_set_lt {w : Array UInt64} {p : Nat} {v : UInt64} {hp : p < w.size}
    {k : Nat} (hk : k < w.size) : k < (w.set p v hp).size := by
  rw [Array.size_set]; exact hk
private theorem am2w_set2_lt {w : Array UInt64} {p0 p1 : Nat} {v0 v1 : UInt64}
    {h0 : p0 < w.size} {h1 : p1 < (w.set p0 v0 h0).size}
    {k : Nat} (hk : k < w.size) : k < ((w.set p0 v0 h0).set p1 v1 h1).size := by
  rw [Array.size_set, Array.size_set]; exact hk
private theorem am2w_set2_le {w : Array UInt64} {p0 p1 : Nat} {v0 v1 : UInt64}
    {h0 : p0 < w.size} {h1 : p1 < (w.set p0 v0 h0).size}
    {k : Nat} (hk : k ≤ w.size) : k ≤ ((w.set p0 v0 h0).set p1 v1 h1).size := by
  rw [Array.size_set, Array.size_set]; exact hk

/-- 2×-unrolled proof-indexed fast loop of `addMul2RowW`: processes 2 limbs (`4 mulx`) per
iteration with immediate per-limb stores (zero extra register pressure, bit-for-bit identical to
`addMul2RowWLoop`). -/
def addMul2RowWFast2Fuel (w : Array UInt64) (d a n : Nat) (m0 m1 : UInt64)
    (hd : d + n + 1 < w.size) (ha : a + n ≤ w.size) (i : Nat) (c0 c1 : UInt64) : Nat → Array UInt64
  | 0 => addMul2RowWFast w d a n m0 m1 hd ha i c0 c1
  | fuel + 1 =>
    if h2 : i + 1 < n then
      let d0 := d + i
      let a0 := a + i
      let t0 := w[d0]'(am2w_d0 h2 hd)
      let x0 := w[a0]'(am2w_a0 h2 ha)
      let h0_0 := IxMP.Word.mulWideHi x0 m0
      let l0_0 := IxMP.Word.mulWideLo x0 m0
      let h1_0 := IxMP.Word.mulWideHi x0 m1
      let l1_0 := IxMP.Word.mulWideLo x0 m1
      let s0_0 := IxMP.Word.addCarryLo l0_0 t0 0
      let k1_0 := IxMP.Word.addCarryOut l0_0 t0 0
      let h0a_0 := IxMP.Word.addCarryLo h0_0 0 k1_0
      let s1_0 := IxMP.Word.addCarryLo l1_0 c1 0
      let k3_0 := IxMP.Word.addCarryOut l1_0 c1 0
      let h1a_0 := IxMP.Word.addCarryLo h1_0 0 k3_0
      let r0 := IxMP.Word.addCarryLo s0_0 c0 0
      let k2_0 := IxMP.Word.addCarryOut s0_0 c0 0
      let mid_0 := IxMP.Word.addCarryLo h0a_0 0 k2_0
      let c0_1 := IxMP.Word.addCarryLo s1_0 mid_0 0
      let k4_0 := IxMP.Word.addCarryOut s1_0 mid_0 0
      let c1_1 := IxMP.Word.addCarryLo h1a_0 0 k4_0
      let w1 := w.set d0 r0 (am2w_d0 h2 hd)
      let d1 := d0 + 1
      let a1 := a0 + 1
      let t1 := w1[d1]'(am2w_set_lt (am2w_d1 h2 hd))
      let x1 := w1[a1]'(am2w_set_lt (am2w_a1 h2 ha))
      let h0_1 := IxMP.Word.mulWideHi x1 m0
      let l0_1 := IxMP.Word.mulWideLo x1 m0
      let h1_1 := IxMP.Word.mulWideHi x1 m1
      let l1_1 := IxMP.Word.mulWideLo x1 m1
      let s0_1 := IxMP.Word.addCarryLo l0_1 t1 0
      let k1_1 := IxMP.Word.addCarryOut l0_1 t1 0
      let h0a_1 := IxMP.Word.addCarryLo h0_1 0 k1_1
      let s1_1 := IxMP.Word.addCarryLo l1_1 c1_1 0
      let k3_1 := IxMP.Word.addCarryOut l1_1 c1_1 0
      let h1a_1 := IxMP.Word.addCarryLo h1_1 0 k3_1
      let r1 := IxMP.Word.addCarryLo s0_1 c0_1 0
      let k2_1 := IxMP.Word.addCarryOut s0_1 c0_1 0
      let mid_1 := IxMP.Word.addCarryLo h0a_1 0 k2_1
      let c0_2 := IxMP.Word.addCarryLo s1_1 mid_1 0
      let k4_1 := IxMP.Word.addCarryOut s1_1 mid_1 0
      let c1_2 := IxMP.Word.addCarryLo h1a_1 0 k4_1
      let w2 := w1.set d1 r1 (am2w_set_lt (am2w_d1 h2 hd))
      addMul2RowWFast2Fuel w2 d a n m0 m1 (am2w_set2_lt hd) (am2w_set2_le ha) (i + 2) c0_2 c1_2 fuel
    else addMul2RowWFast w d a n m0 m1 hd ha i c0 c1

/-- 2×-unrolled raw `UInt32`-indexed fast loop of `addMul2RowW`: processes `2 * pairs` limbs
(`4 mulx` per iteration) advancing `d, a : UInt32` directly with unboxed counter `pairs`
(zero `i`, zero `n`, zero inner bounds checks, zero tagged-`Nat` arithmetic). -/
@[extern_certified "ixmp_addmul2_adx" modern 5 0 1 48]
def addMul2RowWFast2U32 (w : Array UInt64) (d a : UInt32) (m0 m1 c0 c1 : UInt64) :
    (pairs : Nat) → d.toNat + 2 * pairs + 1 < w.size → a.toNat + 2 * pairs ≤ w.size →
    d.toNat + 2 * pairs + 1 < 2 ^ 32 → a.toNat + 2 * pairs < 2 ^ 32 → Array UInt64
  | 0, hd, _, hd32, _ =>
    (w.set d.toNat c0 (by omega)).set (d + 1).toNat c1
      (by rw [Array.size_set, work_u32_add1 (by omega)]; omega)
  | pairs' + 1, hd, ha, hd32, ha32 =>
    let t0 := w[d.toNat]'(by omega)
    let x0 := w[a.toNat]'(by omega)
    let h0_0 := IxMP.Word.mulWideHi x0 m0
    let l0_0 := IxMP.Word.mulWideLo x0 m0
    let h1_0 := IxMP.Word.mulWideHi x0 m1
    let l1_0 := IxMP.Word.mulWideLo x0 m1
    let s0_0 := IxMP.Word.addCarryLo l0_0 t0 0
    let k1_0 := IxMP.Word.addCarryOut l0_0 t0 0
    let h0a_0 := IxMP.Word.addCarryLo h0_0 0 k1_0
    let s1_0 := IxMP.Word.addCarryLo l1_0 c1 0
    let k3_0 := IxMP.Word.addCarryOut l1_0 c1 0
    let h1a_0 := IxMP.Word.addCarryLo h1_0 0 k3_0
    let r0 := IxMP.Word.addCarryLo s0_0 c0 0
    let k2_0 := IxMP.Word.addCarryOut s0_0 c0 0
    let mid_0 := IxMP.Word.addCarryLo h0a_0 0 k2_0
    let c0_1 := IxMP.Word.addCarryLo s1_0 mid_0 0
    let k4_0 := IxMP.Word.addCarryOut s1_0 mid_0 0
    let c1_1 := IxMP.Word.addCarryLo h1a_0 0 k4_0
    let w1 := w.set d.toNat r0 (by omega)
    let d1 := d + 1
    let a1 := a + 1
    let t1 := w1[d1.toNat]'(by rw [Array.size_set, work_u32_add1 (by omega)]; omega)
    let x1 := w1[a1.toNat]'(by rw [Array.size_set, work_u32_add1 (by omega)]; omega)
    let h0_1 := IxMP.Word.mulWideHi x1 m0
    let l0_1 := IxMP.Word.mulWideLo x1 m0
    let h1_1 := IxMP.Word.mulWideHi x1 m1
    let l1_1 := IxMP.Word.mulWideLo x1 m1
    let s0_1 := IxMP.Word.addCarryLo l0_1 t1 0
    let k1_1 := IxMP.Word.addCarryOut l0_1 t1 0
    let h0a_1 := IxMP.Word.addCarryLo h0_1 0 k1_1
    let s1_1 := IxMP.Word.addCarryLo l1_1 c1_1 0
    let k3_1 := IxMP.Word.addCarryOut l1_1 c1_1 0
    let h1a_1 := IxMP.Word.addCarryLo h1_1 0 k3_1
    let r1 := IxMP.Word.addCarryLo s0_1 c0_1 0
    let k2_1 := IxMP.Word.addCarryOut s0_1 c0_1 0
    let mid_1 := IxMP.Word.addCarryLo h0a_1 0 k2_1
    let c0_2 := IxMP.Word.addCarryLo s1_1 mid_1 0
    let k4_1 := IxMP.Word.addCarryOut s1_1 mid_1 0
    let c1_2 := IxMP.Word.addCarryLo h1a_1 0 k4_1
    let w2 := w1.set d1.toNat r1 (by rw [Array.size_set, work_u32_add1 (by omega)]; omega)
    addMul2RowWFast2U32 w2 (d + 2) (a + 2) m0 m1 c0_2 c1_2 pairs'
      (by rw [Array.size_set, Array.size_set, work_u32_add2 (by omega)]; omega)
      (by rw [Array.size_set, Array.size_set, work_u32_add2 (by omega)]; omega)
      (by rw [work_u32_add2 (by omega)]; omega)
      (by rw [work_u32_add2 (by omega)]; omega)

/-- **`addMul2RowW w d a e m0 m1 c0 c1`**: two schoolbook rows in one pass over `w[a, e)`:
`w[d, n + 2) := w[d, n) + w[a, e) * (m0 + 2^64 * m1) + (c0 + 2^64 * c1)` (`n = e - a`),
overwriting `w[d + n]` and `w[d + n + 1]` with the two carry limbs. -/
def addMul2RowW (w : Array UInt64) (d a e : Nat) (m0 m1 c0 c1 : UInt64) : Array UInt64 :=
  let n := e - a
  if hd : d + n + 1 < w.size then
    if ha : a + n ≤ w.size then
      if h32 : d + n + 1 < 2 ^ 32 ∧ a + n < 2 ^ 32 then
        let pairs := n / 2
        if hodd : n % 2 = 1 then
          let t0 := w[d]'(by omega)
          let x0 := w[a]'(by omega)
          let h0 := IxMP.Word.mulWideHi x0 m0
          let l0 := IxMP.Word.mulWideLo x0 m0
          let h1 := IxMP.Word.mulWideHi x0 m1
          let l1 := IxMP.Word.mulWideLo x0 m1
          let s0 := IxMP.Word.addCarryLo l0 t0 0
          let k1 := IxMP.Word.addCarryOut l0 t0 0
          let h0a := IxMP.Word.addCarryLo h0 0 k1
          let s1 := IxMP.Word.addCarryLo l1 c1 0
          let k3 := IxMP.Word.addCarryOut l1 c1 0
          let h1a := IxMP.Word.addCarryLo h1 0 k3
          let r0 := IxMP.Word.addCarryLo s0 c0 0
          let k2 := IxMP.Word.addCarryOut s0 c0 0
          let mid := IxMP.Word.addCarryLo h0a 0 k2
          let c0' := IxMP.Word.addCarryLo s1 mid 0
          let k4 := IxMP.Word.addCarryOut s1 mid 0
          let c1' := IxMP.Word.addCarryLo h1a 0 k4
          let w1 := w.set d r0 (by omega)
          addMul2RowWFast2U32 w1 (UInt32.ofNat (d + 1)) (UInt32.ofNat (a + 1)) m0 m1 c0' c1'
            (UInt32.ofNat pairs).toNat
            (by rw [Array.size_set, work_u32_ofNat (by omega), work_u32_ofNat (by omega)]; omega)
            (by rw [Array.size_set, work_u32_ofNat (by omega), work_u32_ofNat (by omega)]; omega)
            (by rw [work_u32_ofNat (by omega), work_u32_ofNat (by omega)]; omega)
            (by rw [work_u32_ofNat (by omega), work_u32_ofNat (by omega)]; omega)
        else
          addMul2RowWFast2U32 w (UInt32.ofNat d) (UInt32.ofNat a) m0 m1 c0 c1
            (UInt32.ofNat pairs).toNat
            (by rw [work_u32_ofNat (by omega), work_u32_ofNat (by omega)]; omega)
            (by rw [work_u32_ofNat (by omega), work_u32_ofNat (by omega)]; omega)
            (by rw [work_u32_ofNat (by omega), work_u32_ofNat (by omega)]; omega)
            (by rw [work_u32_ofNat (by omega), work_u32_ofNat (by omega)]; omega)
      else addMul2RowWFast2Fuel w d a n m0 m1 hd ha 0 c0 c1 n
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

/-- **`mulBaseW w d a na b nb`**: `w[d, na + nb) := w[a, na) * w[b, nb)` (schoolbook, two rows per
pass over `b` using spill-free ADX `addMul2RowW`), for `0 < nb`. -/
def mulBaseW (w : Array UInt64) (d a na b nb : Nat) : Array UInt64 :=
  if 0 < nb then
    if hb : b < w.size then
      let m := w[b]
      addRows2W (mulRowW w d a (a + na) m 0) (d + 1) a (a + na) (b + 1) (b + nb)
    else w
  else w

end IxMP.Mpn

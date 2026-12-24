import IxMP.Word

/-!
# Shifts and exact division by 3 in one work buffer (`IxMP.Mpn.WorkShift`)

The kernels Toom-3's evaluation and interpolation need (`IxMP.Mpn.Toom3`), over windows of one array
`w` like `IxMP.Mpn.Work`'s. Values in `IxMP.Mpn.Proof.WorkShift`.

* `lshW w d a e s c`: `w[d, n) := w[a, e) · 2^s + c` (`n = e - a`, `s < 64`, `c < 2^s`), the bits shifted
  out into `w[d + n]`.
* `rshInW w d e s`: `w[d, e) := w[d, e) / 2^s` in place (`s < 64`).
* `divExact3InW w d e`: `w[d, e) := w[d, e) / 3` in place, for a window divisible by 3: each quotient
  limb is the limb less the borrow, times the inverse of 3 modulo `2^64`, and the next borrow is the
  high word of three times it (Jebelean's exact division; Brent and Zimmermann, *Modern Computer
  Arithmetic*, §1.4.7).

The boundary bits use the forms of lane M's `IxMP.Mpn.Shift` (`(x >>> 1) >>> (63 - s)`,
`(y <<< 1) <<< (63 - s)`: no shift count reaches 64), whose per-limb lemmas the proofs reuse. Code
shape as in `IxMP.Mpn.Work`: at most six parameters, no proof parameter, run-time bounds tests, each
loaded limb read by the next binding.
-/

set_option autoImplicit false

namespace IxMP.Mpn

/-- **`lshW w d a e s c`**: `w[d, n) := w[a, e) · 2^s + c`, the bits shifted out into `w[d + n]`. -/
def lshW (w : Array UInt64) (d a e : Nat) (s c : UInt64) : Array UInt64 :=
  if a < e then
    if hd : d < w.size then
      if ha : a < w.size then
        let x := w[a]
        let r := (x <<< s) + c
        let c' := (x >>> 1) >>> (63 - s)
        lshW (w.set d r hd) (d + 1) (a + 1) e s c'
      else w
    else w
  else if hd : d < w.size then w.set d c hd else w
termination_by e - a

/-- The loop of `rshInW` at limb `d` up to `last = e - 1`, whose old value `x` was already read. -/
def rshInLoopN (w : Array UInt64) (d last : Nat) (s x : UInt64) : Array UInt64 :=
  if d < last then
    if hd : d + 1 < w.size then
      let y := w[d + 1]
      let yt := (y <<< 1) <<< (63 - s)
      let r := (x >>> s) + yt
      rshInLoopN (w.set d r (by omega)) (d + 1) last s y
    else w
  else if hd : d < w.size then w.set d (x >>> s) hd else w
termination_by last - d

/-- The loop of `rshInW` at limb `d`, whose old value `x` was already read. -/
def rshInLoop (w : Array UInt64) (d e : Nat) (s x : UInt64) : Array UInt64 :=
  rshInLoopN w d (e - 1) s x

/-- **`rshInW w d e s`**: `w[d, e) := w[d, e) / 2^s` in place. -/
def rshInW (w : Array UInt64) (d e : Nat) (s : UInt64) : Array UInt64 :=
  if d < e then
    if hd : d < w.size then rshInLoop w d e s w[d] else w
  else w

/-- The inverse of 3 modulo `2^64` (`0xAAAAAAAAAAAAAAAB`), built without a literal at or above `2^63`. -/
@[inline] def inv3 : UInt64 := 6148914691236517205 * 2 + 1

/-- The loop of `divExact3InW` from limb `d`, with borrow `c`. -/
def divExact3Loop (w : Array UInt64) (d e : Nat) (c : UInt64) : Array UInt64 :=
  if d < e then
    if hd : d < w.size then
      let x := w[d]
      let t := x - c
      let b := IxMP.Word.subBorrowOut x c 0
      let q := inv3 * t
      let k := IxMP.Word.mulWideHi q 3
      divExact3Loop (w.set d q hd) (d + 1) e (k + b)
    else w
  else w
termination_by e - d

/-- **`divExact3InW w d e`**: `w[d, e) := w[d, e) / 3` in place, for a window divisible by 3. -/
def divExact3InW (w : Array UInt64) (d e : Nat) : Array UInt64 := divExact3Loop w d e 0

end IxMP.Mpn

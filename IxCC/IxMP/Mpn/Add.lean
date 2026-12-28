import IxMP.Word
import IxCC.ExternCertified

/-!
# Addition kernels (`IxMP.Mpn.Add`)

The limb loops of multi-precision addition over windows `(array, offset, length)` of
`Array UInt64`, least significant limb first. Their values are stated in `IxMP.Mpn.Proof.Add`
against `IxMP.Spec.natOfWindow`.

* `addN dst dOff a aOff b bOff n cin`: `dst[dOff, n) := a[aOff, n) + b[bOff, n) + cin`, and the carry
  out (0 or 1) is written into the limb `dst[dOff + n]`.
* `addNIn dst dOff b bOff n m cin` (in place): `dst[dOff, m) += b[bOff, n) + cin` modulo `(2^64)^m`, for
  `n ≤ m`; the carry runs through `dst[dOff + n, m)` and the loop stops as soon as it is absorbed.

**Code shape** (lane M's code-shape table, `notes/mpn.md`; lane S's rules R1–R4): every load is
proof-indexed; the destination is consumed and updated with `Array.set`; the carry inside a loop is a
`UInt64` 0 or 1 from `IxMP.Word.addCarryLo/Out` (limb components pinned by statement since lane W's
stage W-b: one `addCarry64`, an `adc`, on the certified route; `addHi` below is the compare form they
replaced, kept for `IxMP.Mpn.Proof.WordCarry`); no function returns a pair, and no limb array is
ever placed in a constructor field (a carry out is written into the destination instead); every
helper inside a loop returns one value. The kernels use Lean's own `UInt64` operations and
`IxMP.Word` (no limb primitive of `IxCC.Nat.LimbOps`).
-/

set_option autoImplicit false

namespace IxMP.Mpn

/-- The carry out of `x + y + c` for `c ∈ {0, 1}`: two unsigned compares. The compare form of the
loops before W-b (`IxMP.Word.addCarryOut x y c = addHi x y c` for such `c`: `IxMP.Mpn.addCarryOut_eq`);
to switch back, write it as separate `let`s (`s := x + y`, `c1`, `r := s + c`, `c2`): written as a
call of this helper, the backend materialized one compare as a `Bool` and branched on it
(27 cycles per limb against 6 on random carries; `notes/mpn.md`). -/
@[inline] def addHi (x y c : UInt64) : UInt64 :=
  (if x + y < x then 1 else 0) + (if x + y + c < x + y then 1 else 0)

/-- The loop of `addN` from limb `i`, with carry `c` (0 or 1). -/
@[extern_certified "ixmp_add_n" modern 4 0 1 0]
def addNLoop (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff : Nat) (b : Array UInt64)
    (bOff n : Nat) (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size)
    (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < n then
    let x := a[aOff + i]'(by omega)
    let y := b[bOff + i]'(by omega)
    let r := IxMP.Word.addCarryLo x y c
    let c' := IxMP.Word.addCarryOut x y c
    addNLoop (dst.set (dOff + i) r (by omega)) dOff a aOff b bOff n
      (by rw [Array.size_set]; exact hd) ha hb (i + 1) c'
  else dst.set (dOff + n) c hd
termination_by n - i

/-- **`addN`**: `dst[dOff, n) := a[aOff, n) + b[bOff, n) + cin` (low `n` limbs), and the carry out
(0 or 1) into `dst[dOff + n]`. Every other limb of `dst` is unchanged. -/
@[extern_certified "ixmp_add_n" modern 4 0 1 0]
def addN (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff : Nat) (b : Array UInt64)
    (bOff n : Nat) (cin : Bool) (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size)
    (hb : bOff + n ≤ b.size) : Array UInt64 :=
  addNLoop dst dOff a aOff b bOff n hd ha hb 0 (if cin then 1 else 0)

/-- Structural helper for `incLoop` driven by `rem = m - i`. -/
def incLoopFuel (dst : Array UInt64) (dOff m : Nat) (hd : dOff + m ≤ dst.size) (i : Nat) :
    Nat → Array UInt64
  | 0 => dst
  | rem + 1 =>
    if hi : i < m then
      let x := dst[dOff + i]'(by omega)
      if x + 1 < x then
        incLoopFuel (dst.set (dOff + i) (x + 1) (by omega)) dOff m (by rw [Array.size_set]; exact hd)
          (i + 1) rem
      else dst.set (dOff + i) (x + 1) (by omega)
    else dst

/-- Carry propagation in place: add 1 to the window `dst[dOff + i, m)`, stopping at the first limb
that does not wrap. -/
def incLoop (dst : Array UInt64) (dOff m : Nat) (hd : dOff + m ≤ dst.size) (i : Nat) :
    Array UInt64 :=
  incLoopFuel dst dOff m hd i (m - i)

/-- Structural helper for `addNInLoop` driven by `rem = n - i`. -/
def addNInLoopFuel (dst : Array UInt64) (dOff : Nat) (b : Array UInt64) (bOff n m : Nat)
    (hnm : n ≤ m) (hd : dOff + m ≤ dst.size) (hb : bOff + n ≤ b.size) (i : Nat) (c : UInt64) :
    Nat → Array UInt64
  | 0 => if c = 0 then dst else incLoop dst dOff m hd n
  | rem + 1 =>
    if hi : i < n then
      let x := dst[dOff + i]'(by omega)
      let y := b[bOff + i]'(by omega)
      let r := IxMP.Word.addCarryLo x y c
      let c' := IxMP.Word.addCarryOut x y c
      addNInLoopFuel (dst.set (dOff + i) r (by omega)) dOff b bOff n m hnm
        (by rw [Array.size_set]; exact hd) hb (i + 1) c' rem
    else if c = 0 then dst
    else incLoop dst dOff m hd n

/-- The loop of `addNIn` from limb `i < n`, with carry `c` (0 or 1); from limb `n` on, the carry is
propagated by `incLoop`. -/
def addNInLoop (dst : Array UInt64) (dOff : Nat) (b : Array UInt64) (bOff n m : Nat)
    (hnm : n ≤ m) (hd : dOff + m ≤ dst.size) (hb : bOff + n ≤ b.size) (i : Nat) (c : UInt64) :
    Array UInt64 :=
  addNInLoopFuel dst dOff b bOff n m hnm hd hb i c (n - i)

/-- **`addNIn`** (in place): `dst[dOff, m) := dst[dOff, m) + b[bOff, n) + cin` modulo `(2^64)^m`, for
`n ≤ m`. The carry out of the window is dropped (callers size the window so that it is zero). -/
def addNIn (dst : Array UInt64) (dOff : Nat) (b : Array UInt64) (bOff n m : Nat) (cin : Bool)
    (hnm : n ≤ m) (hd : dOff + m ≤ dst.size) (hb : bOff + n ≤ b.size) : Array UInt64 :=
  addNInLoop dst dOff b bOff n m hnm hd hb 0 (if cin then 1 else 0)

end IxMP.Mpn

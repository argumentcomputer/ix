import IxMP.Word
import IxCC.ExternCertified

/-!
# Subtraction kernels (`IxMP.Mpn.Sub`)

The limb loops of multi-precision subtraction, the mirror of `IxMP.Mpn.Add`. Their values are stated
in `IxMP.Mpn.Proof.Sub`.

* `subN dst dOff a aOff b bOff n bin`: `dst[dOff, n) := a[aOff, n) - b[bOff, n) - bin` modulo
  `(2^64)^n`, and the borrow out (0 or 1) is written into the limb `dst[dOff + n]`.
* `subNIn dst dOff b bOff n m bin` (in place): `dst[dOff, m) -= b[bOff, n) + bin` modulo `(2^64)^m`,
  for `n ≤ m`; the borrow runs through `dst[dOff + n, m)` and the loop stops as soon as it is absorbed.

Code shape as in `IxMP.Mpn.Add`; the borrows are `IxMP.Word.subBorrowLo/Out` (pinned since W-b: one
`subBorrow64`, an `sbb`).
-/

set_option autoImplicit false

namespace IxMP.Mpn

/-- The borrow out of `x - y - c` for `c ∈ {0, 1}`: two unsigned compares, the compare form of the
loops before W-b (`IxMP.Mpn.subBorrowOut_eq`). -/
@[inline] def subHi (x y c : UInt64) : UInt64 :=
  (if x < y then 1 else 0) + (if x - y < c then 1 else 0)

/-- The loop of `subN` from limb `i`, with borrow `c` (0 or 1). -/
@[extern_certified "ixmp_sub_n" modern 4 0 1 0]
def subNLoop (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff : Nat) (b : Array UInt64)
    (bOff n : Nat) (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size)
    (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < n then
    let x := a[aOff + i]'(by omega)
    let y := b[bOff + i]'(by omega)
    let r := IxMP.Word.subBorrowLo x y c
    let c' := IxMP.Word.subBorrowOut x y c
    subNLoop (dst.set (dOff + i) r (by omega)) dOff a aOff b bOff n
      (by rw [Array.size_set]; exact hd) ha hb (i + 1) c'
  else dst.set (dOff + n) c hd
termination_by n - i

/-- **`subN`**: `dst[dOff, n) := a[aOff, n) - b[bOff, n) - bin` modulo `(2^64)^n`, and the borrow
out (0 or 1) into `dst[dOff + n]`. Every other limb of `dst` is unchanged. -/
@[extern_certified "ixmp_sub_n" modern 4 0 1 0]
def subN (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff : Nat) (b : Array UInt64)
    (bOff n : Nat) (bin : Bool) (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size)
    (hb : bOff + n ≤ b.size) : Array UInt64 :=
  subNLoop dst dOff a aOff b bOff n hd ha hb 0 (if bin then 1 else 0)

/-- Structural helper for `decLoop` driven by `rem = m - i`. -/
def decLoopFuel (dst : Array UInt64) (dOff m : Nat) (hd : dOff + m ≤ dst.size) (i : Nat) :
    Nat → Array UInt64
  | 0 => dst
  | rem + 1 =>
    if hi : i < m then
      let x := dst[dOff + i]'(by omega)
      if x < x - 1 then
        decLoopFuel (dst.set (dOff + i) (x - 1) (by omega)) dOff m (by rw [Array.size_set]; exact hd)
          (i + 1) rem
      else dst.set (dOff + i) (x - 1) (by omega)
    else dst

/-- Borrow propagation in place: subtract 1 from the window `dst[dOff + i, m)`, stopping at the first
limb that does not wrap. -/
def decLoop (dst : Array UInt64) (dOff m : Nat) (hd : dOff + m ≤ dst.size) (i : Nat) :
    Array UInt64 :=
  decLoopFuel dst dOff m hd i (m - i)

/-- Structural helper for `subNInLoop` driven by `rem = n - i`. -/
def subNInLoopFuel (dst : Array UInt64) (dOff : Nat) (b : Array UInt64) (bOff n m : Nat)
    (hnm : n ≤ m) (hd : dOff + m ≤ dst.size) (hb : bOff + n ≤ b.size) (i : Nat) (c : UInt64) :
    Nat → Array UInt64
  | 0 => if c = 0 then dst else decLoop dst dOff m hd n
  | rem + 1 =>
    if hi : i < n then
      let x := dst[dOff + i]'(by omega)
      let y := b[bOff + i]'(by omega)
      let r := IxMP.Word.subBorrowLo x y c
      let c' := IxMP.Word.subBorrowOut x y c
      subNInLoopFuel (dst.set (dOff + i) r (by omega)) dOff b bOff n m hnm
        (by rw [Array.size_set]; exact hd) hb (i + 1) c' rem
    else if c = 0 then dst
    else decLoop dst dOff m hd n

/-- The loop of `subNIn` from limb `i < n`, with borrow `c` (0 or 1); from limb `n` on, the borrow is
propagated by `decLoop`. -/
def subNInLoop (dst : Array UInt64) (dOff : Nat) (b : Array UInt64) (bOff n m : Nat)
    (hnm : n ≤ m) (hd : dOff + m ≤ dst.size) (hb : bOff + n ≤ b.size) (i : Nat) (c : UInt64) :
    Array UInt64 :=
  subNInLoopFuel dst dOff b bOff n m hnm hd hb i c (n - i)

/-- **`subNIn`** (in place): `dst[dOff, m) := dst[dOff, m) - b[bOff, n) - bin` modulo `(2^64)^m`, for
`n ≤ m`. The borrow out of the window is dropped (callers know it is zero). -/
def subNIn (dst : Array UInt64) (dOff : Nat) (b : Array UInt64) (bOff n m : Nat) (bin : Bool)
    (hnm : n ≤ m) (hd : dOff + m ≤ dst.size) (hb : bOff + n ≤ b.size) : Array UInt64 :=
  subNInLoop dst dOff b bOff n m hnm hd hb 0 (if bin then 1 else 0)

end IxMP.Mpn

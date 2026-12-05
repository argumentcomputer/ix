import IxMP.Word
import IxCK.Source.AssertsAttr

/-!
# Multiply-by-one-limb kernels (`IxMP.Mpn.Mul`)

The rows of schoolbook multiplication, over windows `(array, offset, length)` of `Array UInt64`. Their
values are stated in `IxMP.Mpn.Proof.Mul`.

* `mul1 dst dOff a aOff n m`: `dst[dOff, n + 1) := a[aOff, n) * m` (the carry limb is `dst[dOff + n]`).
* `addMul1 dst dOff a aOff n m`: `dst[dOff, n + 1) := dst[dOff, n) + a[aOff, n) * m` (the old limb
  `dst[dOff + n]` is overwritten by the carry, as a schoolbook row needs).
* `subMul1 dst dOff a aOff n m`: `dst[dOff, n) := dst[dOff, n) - a[aOff, n) * m` modulo `(2^64)^n`, and the
  borrow limb into `dst[dOff + n]`.

**Code shape.** Each step reads its limbs, then computes, then writes (the order lane K's carry
chains need). The 64 × 64 → 128-bit product is lane P's `IxMP.Word.mulWideHi` (a single `mul` on
the certified route since lane W's stage W-a) and `IxMP.Word.mulWideLo` (`UInt64.mul`, which value
numbering takes from the same `mul`), the high word first. The carry between limbs is a full limb
(`hi + k1 + k2`, never wrapping); the one-bit carries are `IxMP.Word.addCarryLo/Out` and
`subBorrowLo/Out` with carry in `0` (limb components pinned by statement since lane W's stage W-b: one
`addCarry64`/`subBorrow64` each on the certified route, no compare or branch), each its own
`let`; the carry limb out is bound before the store, so that value numbering sees the product and
its two additions in one block and fuses them into one `mulAddCarry64` (lane L, `notes/loops.md` A2).
Proof-indexed loads, in-place `Array.set`, no pair, no limb array in a constructor field
(lane S's R1–R5). **Load order:** the destination limb is loaded first and the operand limb last,
so that the binding right after each load either reads it or is another load: otherwise
`Own.Plain.NatDemand` guards the load (`natLor d 0`), which stops with `natOverflow` on a limb at or
above `2^63` (lane M finding 8).
-/

set_option autoImplicit false

open scoped Ix.Modes

namespace IxMP.Mpn

/-- The loop of `mul1` from limb `i`, with carry limb `c`. -/
@[no_alloc, bounded_stack]
def mul1Loop (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff n : Nat) (m : UInt64)
    (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < n then
    let x := a[aOff + i]'(by omega)
    let hw := IxMP.Word.mulWideHi x m
    let lw := IxMP.Word.mulWideLo x m
    let r := IxMP.Word.addCarryLo lw c 0
    let k := IxMP.Word.addCarryOut lw c 0
    let c' := hw + k
    mul1Loop (dst.set (dOff + i) r (by omega)) dOff a aOff n m
      (by rw [Array.size_set]; exact hd) ha (i + 1) c'
  else dst.set (dOff + n) c hd
termination_by n - i

/-- **`mul1`**: `dst[dOff, n + 1) := a[aOff, n) * m`. Every other limb of `dst` is unchanged. -/
def mul1 (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff n : Nat) (m : UInt64)
    (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size) : Array UInt64 :=
  mul1Loop dst dOff a aOff n m hd ha 0 0

/-- The loop of `addMul1` from limb `i`, with carry limb `c`. -/
@[no_alloc, bounded_stack]
def addMul1Loop (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff n : Nat) (m : UInt64)
    (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < n then
    let d := dst[dOff + i]'(by omega)
    let x := a[aOff + i]'(by omega)
    let hw := IxMP.Word.mulWideHi x m
    let lw := IxMP.Word.mulWideLo x m
    let s := IxMP.Word.addCarryLo lw d 0
    let k1 := IxMP.Word.addCarryOut lw d 0
    let r := IxMP.Word.addCarryLo s c 0
    let k2 := IxMP.Word.addCarryOut s c 0
    let c' := hw + k1 + k2
    addMul1Loop (dst.set (dOff + i) r (by omega)) dOff a aOff n m
      (by rw [Array.size_set]; exact hd) ha (i + 1) c'
  else dst.set (dOff + n) c hd
termination_by n - i

/-- **`addMul1`**: `dst[dOff, n + 1) := dst[dOff, n) + a[aOff, n) * m`. Every limb outside
`dst[dOff, n + 1)` is unchanged. -/
def addMul1 (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff n : Nat) (m : UInt64)
    (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size) : Array UInt64 :=
  addMul1Loop dst dOff a aOff n m hd ha 0 0

/-- The loop of `subMul1` from limb `i`, with borrow limb `c`. -/
@[no_alloc, bounded_stack]
def subMul1Loop (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff n : Nat) (m : UInt64)
    (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < n then
    let d := dst[dOff + i]'(by omega)
    let x := a[aOff + i]'(by omega)
    let hw := IxMP.Word.mulWideHi x m
    let lw := IxMP.Word.mulWideLo x m
    let t := IxMP.Word.addCarryLo lw c 0
    let k1 := IxMP.Word.addCarryOut lw c 0
    let r := IxMP.Word.subBorrowLo d t 0
    let k2 := IxMP.Word.subBorrowOut d t 0
    let c' := hw + k1 + k2
    subMul1Loop (dst.set (dOff + i) r (by omega)) dOff a aOff n m
      (by rw [Array.size_set]; exact hd) ha (i + 1) c'
  else dst.set (dOff + n) c hd
termination_by n - i

/-- **`subMul1`**: `dst[dOff, n) := dst[dOff, n) - a[aOff, n) * m` modulo `(2^64)^n`, and the borrow
limb (how many times `(2^64)^n` was borrowed) into `dst[dOff + n]`. -/
def subMul1 (dst : Array UInt64) (dOff : Nat) (a : Array UInt64) (aOff n : Nat) (m : UInt64)
    (hd : dOff + n < dst.size) (ha : aOff + n ≤ a.size) : Array UInt64 :=
  subMul1Loop dst dOff a aOff n m hd ha 0 0

end IxMP.Mpn

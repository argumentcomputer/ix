import IxMP.Word

/-!
# Schoolbook rows (`IxMP.Mpn.Row`)

The rows of a schoolbook product, over the whole of the operand `a`:

* `mulRow dst a m`: `dst[0, a.size + 1) := a * m`;
* `addMulRow dst j a m`: `dst[j, j + a.size + 1) := dst[j, j + a.size) + a * m` (the old limb
  `dst[j + a.size]` is overwritten by the carry);
* `addMul2Row dst j a m0 m1`: two schoolbook rows in one pass over `a`:
  `dst[j, j + a.size + 2) := dst[j, j + a.size) + a * (m0 + 2^64 * m1)`.

Values in `IxMP.Mpn.Proof.Row`. Each dispatches to a proof-indexed `*Fast` loop when the hoisted
destination bound holds (`a.size < dst.size`, `j + a.size < dst.size`, `j + a.size + 1 < dst.size`),
fixing the invariant loop length `n := a.size` and eliminating per-limb `[a+8]` header reloads and
nested runtime exit branches, while keeping the `*Loop` functions as fallbacks.

Loads: destination first, operand last (finding 8). Carries: as in `IxMP.Mpn.Mul`,
`IxMP.Word.addCarryLo/Out` with carry in `0`.
-/

set_option autoImplicit false

namespace IxMP.Mpn

/-- The loop of `mulRow` from limb `i`, with carry limb `c`. -/
def mulRowLoop (dst a : Array UInt64) (m : UInt64) (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < a.size then
    if hk : i < dst.size then
      let x := a[i]
      let hw := IxMP.Word.mulWideHi x m
      let lw := IxMP.Word.mulWideLo x m
      let r := IxMP.Word.addCarryLo lw c 0
      let k := IxMP.Word.addCarryOut lw c 0
      let c' := hw + k
      mulRowLoop (dst.set i r hk) a m (i + 1) c'
    else dst
  else if h : a.size < dst.size then dst.set a.size c h else dst
termination_by a.size - i

/-- Structural helper for `mulRowFast` driven by `rem = n - i`. -/
def mulRowFastFuel (dst a : Array UInt64) (n : Nat) (m : UInt64)
    (hd : n < dst.size) (ha : n ≤ a.size) (i : Nat) (c : UInt64) : Nat → Array UInt64
  | 0 => dst.set n c hd
  | rem + 1 =>
    if hi : i < n then
      let x := a[i]'(by omega)
      let hw := IxMP.Word.mulWideHi x m
      let lw := IxMP.Word.mulWideLo x m
      let r := IxMP.Word.addCarryLo lw c 0
      let k := IxMP.Word.addCarryOut lw c 0
      let c' := hw + k
      mulRowFastFuel (dst.set i r (by omega)) a n m (by rw [Array.size_set]; exact hd) ha (i + 1) c' rem
    else dst.set n c hd

/-- Proof-indexed fast loop of `mulRow` for `n < dst.size` and `n ≤ a.size`:
single invariant loop bound `n`, direct index `i` on both arrays (matching `peelAndBceFastLoops`). -/
def mulRowFast (dst a : Array UInt64) (n : Nat) (m : UInt64)
    (hd : n < dst.size) (ha : n ≤ a.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  mulRowFastFuel dst a n m hd ha i c (n - i)

/-- **`mulRow`**: `dst[0, a.size + 1) := a * m` (when `a.size < dst.size`). -/
def mulRow (dst a : Array UInt64) (m : UInt64) : Array UInt64 :=
  if h : a.size < dst.size then mulRowFast dst a a.size m h (Nat.le_refl _) 0 0
  else mulRowLoop dst a m 0 0

/-- The loop of `addMulRow` from limb `i`, with carry limb `c`. -/
def addMulRowLoop (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m : UInt64) (i : Nat)
    (c : UInt64) : Array UInt64 :=
  if hi : i < a.size then
    if hk : j + i < dst.size then
      let d := dst[j + i]
      let x := a[i]
      let hw := IxMP.Word.mulWideHi x m
      let lw := IxMP.Word.mulWideLo x m
      let s := IxMP.Word.addCarryLo lw d 0
      let k1 := IxMP.Word.addCarryOut lw d 0
      let r := IxMP.Word.addCarryLo s c 0
      let k2 := IxMP.Word.addCarryOut s c 0
      let c' := hw + k1 + k2
      addMulRowLoop (dst.set (j + i) r hk) j a m (i + 1) c'
    else dst
  else if h : j + a.size < dst.size then dst.set (j + a.size) c h else dst
termination_by a.size - i

/-- Structural helper for `addMulRowFast` driven by `rem = n - i`. -/
def addMulRowFastFuel (dst : Array UInt64) (j : Nat) (a : Array UInt64) (n : Nat) (m : UInt64)
    (hd : j + n < dst.size) (ha : n ≤ a.size) (i : Nat) (c : UInt64) : Nat → Array UInt64
  | 0 => dst.set (j + n) c hd
  | rem + 1 =>
    if hi : i < n then
      let d := dst[j + i]'(by omega)
      let x := a[i]'(by omega)
      let hw := IxMP.Word.mulWideHi x m
      let lw := IxMP.Word.mulWideLo x m
      let s := IxMP.Word.addCarryLo lw d 0
      let k1 := IxMP.Word.addCarryOut lw d 0
      let r := IxMP.Word.addCarryLo s c 0
      let k2 := IxMP.Word.addCarryOut s c 0
      let c' := hw + k1 + k2
      addMulRowFastFuel (dst.set (j + i) r (by omega)) j a n m
        (by rw [Array.size_set]; exact hd) ha (i + 1) c' rem
    else dst.set (j + n) c hd

/-- Proof-indexed fast loop of `addMulRow` for `j + n < dst.size` and `n ≤ a.size`:
single invariant loop bound `n`, zero per-limb `[a+8]` header reload or `j + i < dst.size` exit branch. -/
def addMulRowFast (dst : Array UInt64) (j : Nat) (a : Array UInt64) (n : Nat) (m : UInt64)
    (hd : j + n < dst.size) (ha : n ≤ a.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  addMulRowFastFuel dst j a n m hd ha i c (n - i)

/-- **`addMulRow`**: `dst[j, j + a.size + 1) := dst[j, j + a.size) + a * m` (when
`j + a.size < dst.size`). -/
def addMulRow (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m : UInt64) : Array UInt64 :=
  if h : j + a.size < dst.size then addMulRowFast dst j a a.size m h (Nat.le_refl _) 0 0
  else addMulRowLoop dst j a m 0 0

/-- Two schoolbook rows in one pass over `a`: `dst[j + i, j + a.size + 2) := dst[j + i, j + a.size) +
a[i ..] * (m0 + 2^64 * m1) + (c0 + 2^64 * c1)`, writing the two carry limbs at `j + a.size` and
`j + a.size + 1`. -/
def addMul2RowLoop (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m0 m1 : UInt64) (i : Nat)
    (c0 c1 : UInt64) : Array UInt64 :=
  if hi : i < a.size then
    if hk : j + i < dst.size then
      let d := dst[j + i]
      let x := a[i]
      let h0 := IxMP.Word.mulWideHi x m0
      let l0 := IxMP.Word.mulWideLo x m0
      let s0 := IxMP.Word.addCarryLo l0 d 0
      let k1 := IxMP.Word.addCarryOut l0 d 0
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
      addMul2RowLoop (dst.set (j + i) r hk) j a m0 m1 (i + 1) c0' c1'
    else dst
  else if h1 : j + a.size + 1 < dst.size then
    (dst.set (j + a.size) c0 (by omega)).set (j + a.size + 1) c1 (by rw [Array.size_set]; exact h1)
  else dst
termination_by a.size - i

/-- Structural helper for `addMul2RowFast` driven by `rem = n - i`. -/
def addMul2RowFastFuel (dst : Array UInt64) (j : Nat) (a : Array UInt64) (n : Nat) (m0 m1 : UInt64)
    (hd : j + n + 1 < dst.size) (ha : n ≤ a.size) (i : Nat) (c0 c1 : UInt64) : Nat → Array UInt64
  | 0 =>
    (dst.set (j + n) c0 (by omega)).set (j + n + 1) c1 (by rw [Array.size_set]; exact hd)
  | rem + 1 =>
    if hi : i < n then
      let d := dst[j + i]'(by omega)
      let x := a[i]'(by omega)
      let h0 := IxMP.Word.mulWideHi x m0
      let l0 := IxMP.Word.mulWideLo x m0
      let s0 := IxMP.Word.addCarryLo l0 d 0
      let k1 := IxMP.Word.addCarryOut l0 d 0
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
      addMul2RowFastFuel (dst.set (j + i) r (by omega)) j a n m0 m1
        (by rw [Array.size_set]; exact hd) ha (i + 1) c0' c1' rem
    else
      (dst.set (j + n) c0 (by omega)).set (j + n + 1) c1 (by rw [Array.size_set]; exact hd)

/-- Proof-indexed fast loop of `addMul2Row` for `j + n + 1 < dst.size` and `n ≤ a.size`:
single invariant loop bound `n`, zero per-limb `[a+8]` header reload or `j + i < dst.size` exit branch. -/
def addMul2RowFast (dst : Array UInt64) (j : Nat) (a : Array UInt64) (n : Nat) (m0 m1 : UInt64)
    (hd : j + n + 1 < dst.size) (ha : n ≤ a.size) (i : Nat) (c0 c1 : UInt64) : Array UInt64 :=
  addMul2RowFastFuel dst j a n m0 m1 hd ha i c0 c1 (n - i)

/-- **`addMul2Row`**: `dst[j, j + a.size + 2) := dst[j, j + a.size) + a * (m0 + 2^64 * m1)`
(when `j + a.size + 1 < dst.size`). -/
def addMul2Row (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m0 m1 : UInt64) :
    Array UInt64 :=
  if h : j + a.size + 1 < dst.size then
    addMul2RowFast dst j a a.size m0 m1 h (Nat.le_refl _) 0 0 0
  else addMul2RowLoop dst j a m0 m1 0 0 0

end IxMP.Mpn

import IxMP.Word
import IxCC.ExternCertified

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

private theorem row_u32_add1 {x : UInt32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1).toNat = x.toNat + 1 := by
  change (x.toNat + 1) % 2 ^ 32 = x.toNat + 1; exact Nat.mod_eq_of_lt h

private theorem row_u32_add2 {x : UInt32} (h : x.toNat + 2 < 2 ^ 32) :
    (x + 2).toNat = x.toNat + 2 := by
  change (x.toNat + 2) % 2 ^ 32 = x.toNat + 2; exact Nat.mod_eq_of_lt h

private theorem row_u32_add3 {x : UInt32} (h : x.toNat + 3 < 2 ^ 32) :
    (x + 3).toNat = x.toNat + 3 := by
  change (x.toNat + 3) % 2 ^ 32 = x.toNat + 3; exact Nat.mod_eq_of_lt h

private theorem row_u32_ofNat {n : Nat} (h : n < 2 ^ 32) :
    (UInt32.ofNat n).toNat = n := by
  change n % 2 ^ 32 = n; exact Nat.mod_eq_of_lt h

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
      let c' := IxMP.Word.addCarryLo hw 0 k
      mulRowFastFuel (dst.set i r (by omega)) a n m (by rw [Array.size_set]; exact hd) ha (i + 1) c' rem
    else dst.set n c hd

/-- Proof-indexed fast loop of `mulRow` for `n < dst.size` and `n ≤ a.size`:
single invariant loop bound `n`, direct index `i` on both arrays (matching `peelAndBceFastLoops`). -/
def mulRowFast (dst a : Array UInt64) (n : Nat) (m : UInt64)
    (hd : n < dst.size) (ha : n ≤ a.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  mulRowFastFuel dst a n m hd ha i c (n - i)

/-- Raw `UInt32`-indexed fast loop of `mulRow` with unboxed counter `rem`. -/
def mulRowFastU32 (dst a : Array UInt64) (i : UInt32) (m c : UInt64) :
    (rem : Nat) → i.toNat + rem < dst.size → i.toNat + rem ≤ a.size →
    i.toNat + rem < 2 ^ 32 → Array UInt64
  | 0, hd, _, _ => dst.set i.toNat c (by omega)
  | rem' + 1, hd, ha, h32 =>
    let x := a[i.toNat]'(by omega)
    let hw := IxMP.Word.mulWideHi x m
    let lw := IxMP.Word.mulWideLo x m
    let r := IxMP.Word.addCarryLo lw c 0
    let k := IxMP.Word.addCarryOut lw c 0
    let c' := IxMP.Word.addCarryLo hw 0 k
    mulRowFastU32 (dst.set i.toNat r (by omega)) a (i + 1) m c' rem'
      (by rw [Array.size_set, row_u32_add1 (by omega)]; omega)
      (by rw [row_u32_add1 (by omega)]; omega)
      (by rw [row_u32_add1 (by omega)]; omega)

/-- **`mulRow`**: `dst[0, a.size + 1) := a * m` (when `a.size < dst.size`). -/
def mulRow (dst a : Array UInt64) (m : UInt64) : Array UInt64 :=
  if h : a.size < dst.size then
    if h32 : a.size < 2 ^ 32 then
      mulRowFastU32 dst a 0 m 0 (UInt32.ofNat a.size).toNat
        (by rw [row_u32_ofNat h32]; simpa using h)
        (by rw [row_u32_ofNat h32]; simp)
        (by rw [row_u32_ofNat h32]; simpa using h32)
    else mulRowFast dst a a.size m h (Nat.le_refl _) 0 0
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
      let h1 := IxMP.Word.addCarryLo hw 0 k1
      let r := IxMP.Word.addCarryLo s c 0
      let k2 := IxMP.Word.addCarryOut s c 0
      let c' := IxMP.Word.addCarryLo h1 0 k2
      addMulRowFastFuel (dst.set (j + i) r (by omega)) j a n m
        (by rw [Array.size_set]; exact hd) ha (i + 1) c' rem
    else dst.set (j + n) c hd

/-- Proof-indexed fast loop of `addMulRow` for `j + n < dst.size` and `n ≤ a.size`:
single invariant loop bound `n`, zero per-limb `[a+8]` header reload or `j + i < dst.size` exit branch. -/
def addMulRowFast (dst : Array UInt64) (j : Nat) (a : Array UInt64) (n : Nat) (m : UInt64)
    (hd : j + n < dst.size) (ha : n ≤ a.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  addMulRowFastFuel dst j a n m hd ha i c (n - i)

/-- Raw `UInt32`-indexed fast loop of `addMulRow` with unboxed counter `rem`. -/
@[extern_certified "ixmp_addmul1_adx" modern 4 0 1 0]
def addMulRowFastU32 (dst a : Array UInt64) (j i : UInt32) (m c : UInt64) :
    (rem : Nat) → j.toNat + rem < dst.size → i.toNat + rem ≤ a.size →
    j.toNat + rem < 2 ^ 32 → i.toNat + rem < 2 ^ 32 → Array UInt64
  | 0, hd, _, _, _ => dst.set j.toNat c (by omega)
  | rem' + 1, hd, ha, hj32, hi32 =>
    let d := dst[j.toNat]'(by omega)
    let x := a[i.toNat]'(by omega)
    let hw := IxMP.Word.mulWideHi x m
    let lw := IxMP.Word.mulWideLo x m
    let s := IxMP.Word.addCarryLo lw d 0
    let k1 := IxMP.Word.addCarryOut lw d 0
    let h1 := IxMP.Word.addCarryLo hw 0 k1
    let r := IxMP.Word.addCarryLo s c 0
    let k2 := IxMP.Word.addCarryOut s c 0
    let c' := IxMP.Word.addCarryLo h1 0 k2
    addMulRowFastU32 (dst.set j.toNat r (by omega)) a (j + 1) (i + 1) m c' rem'
      (by rw [Array.size_set, row_u32_add1 (by omega)]; omega)
      (by rw [row_u32_add1 (by omega)]; omega)
      (by rw [row_u32_add1 (by omega)]; omega)
      (by rw [row_u32_add1 (by omega)]; omega)

/-- **`addMulRow`**: `dst[j, j + a.size + 1) := dst[j, j + a.size) + a * m` (when
`j + a.size < dst.size`). -/
def addMulRow (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m : UInt64) : Array UInt64 :=
  if h : j + a.size < dst.size then
    if h32 : j + a.size < 2 ^ 32 then
      addMulRowFastU32 dst a (UInt32.ofNat j) 0 m 0 (UInt32.ofNat a.size).toNat
        (by rw [row_u32_ofNat (by omega), row_u32_ofNat (by omega)]; exact h)
        (by rw [row_u32_ofNat (by omega)]; simp)
        (by rw [row_u32_ofNat (by omega), row_u32_ofNat (by omega)]; exact h32)
        (by rw [row_u32_ofNat (by omega)]; change 0 + a.size < 2 ^ 32; omega)
    else addMulRowFast dst j a a.size m h (Nat.le_refl _) 0 0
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
      let h1 := IxMP.Word.mulWideHi x m1
      let l1 := IxMP.Word.mulWideLo x m1
      let s0 := IxMP.Word.addCarryLo l0 d 0
      let k1 := IxMP.Word.addCarryOut l0 d 0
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
      addMul2RowFastFuel (dst.set (j + i) r (by omega)) j a n m0 m1
        (by rw [Array.size_set]; exact hd) ha (i + 1) c0' c1' rem
    else
      (dst.set (j + n) c0 (by omega)).set (j + n + 1) c1 (by rw [Array.size_set]; exact hd)

/-- Proof-indexed fast loop of `addMul2Row` for `j + n + 1 < dst.size` and `n ≤ a.size`:
single invariant loop bound `n`, zero per-limb `[a+8]` header reload or `j + i < dst.size` exit branch. -/
def addMul2RowFast (dst : Array UInt64) (j : Nat) (a : Array UInt64) (n : Nat) (m0 m1 : UInt64)
    (hd : j + n + 1 < dst.size) (ha : n ≤ a.size) (i : Nat) (c0 c1 : UInt64) : Array UInt64 :=
  addMul2RowFastFuel dst j a n m0 m1 hd ha i c0 c1 (n - i)

/-- Raw `UInt32`-indexed fast loop of `addMul2Row` with unboxed counter `rem`. -/
@[extern_certified "ixmp_addmul2_adx" modern 5 0 1 48]
def addMul2RowFastU32 (dst a : Array UInt64) (j i : UInt32) (m0 m1 c0 c1 : UInt64) :
    (rem : Nat) → j.toNat + rem + 1 < dst.size → i.toNat + rem ≤ a.size →
    j.toNat + rem + 1 < 2 ^ 32 → i.toNat + rem < 2 ^ 32 → Array UInt64
  | 0, hd, _, hj32, _ =>
    (dst.set j.toNat c0 (by omega)).set (j + 1).toNat c1
      (by rw [Array.size_set, row_u32_add1 (by omega)]; omega)
  | rem' + 1, hd, ha, hj32, hi32 =>
    let d := dst[j.toNat]'(by omega)
    let x := a[i.toNat]'(by omega)
    let h0 := IxMP.Word.mulWideHi x m0
    let l0 := IxMP.Word.mulWideLo x m0
    let h1 := IxMP.Word.mulWideHi x m1
    let l1 := IxMP.Word.mulWideLo x m1
    let s0 := IxMP.Word.addCarryLo l0 d 0
    let k1 := IxMP.Word.addCarryOut l0 d 0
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
    addMul2RowFastU32 (dst.set j.toNat r (by omega)) a (j + 1) (i + 1) m0 m1 c0' c1' rem'
      (by rw [Array.size_set, row_u32_add1 (by omega)]; omega)
      (by rw [row_u32_add1 (by omega)]; omega)
      (by rw [row_u32_add1 (by omega)]; omega)
      (by rw [row_u32_add1 (by omega)]; omega)

/-- **`addMul2Row`**: `dst[j, j + a.size + 2) := dst[j, j + a.size) + a * (m0 + 2^64 * m1)`
(when `j + a.size + 1 < dst.size`). -/
def addMul2Row (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m0 m1 : UInt64) :
    Array UInt64 :=
  if h : j + a.size + 1 < dst.size then
    if h32 : j + a.size + 1 < 2 ^ 32 then
      addMul2RowFastU32 dst a (UInt32.ofNat j) 0 m0 m1 0 0 (UInt32.ofNat a.size).toNat
        (by rw [row_u32_ofNat (by omega), row_u32_ofNat (by omega)]; exact h)
        (by rw [row_u32_ofNat (by omega)]; simp)
        (by rw [row_u32_ofNat (by omega), row_u32_ofNat (by omega)]; exact h32)
        (by rw [row_u32_ofNat (by omega)]; change 0 + a.size < 2 ^ 32; omega)
    else addMul2RowFast dst j a a.size m0 m1 h (Nat.le_refl _) 0 0 0
  else addMul2RowLoop dst j a m0 m1 0 0 0

/-! ## Single-pass `mul1Push` and `mulLimbInPlace` (`pi-digits` / Lehmer fast path) -/

/-- Loop fallback of `mul1Push`: pushes `a[i ..] * m + c`, omitting a zero final carry. -/
def mul1PushLoop (dst a : Array UInt64) (m : UInt64) (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < a.size then
    let x := a[i]
    let hw := IxMP.Word.mulWideHi x m
    let lw := IxMP.Word.mulWideLo x m
    let r := IxMP.Word.addCarryLo lw c 0
    let k := IxMP.Word.addCarryOut lw c 0
    let c' := hw + k
    mul1PushLoop (dst.push r) a m (i + 1) c'
  else if c = 0 then dst else dst.push c
termination_by a.size - i

/-- Structural fast loop of `mul1Push` driven by `rem = n - i`. -/
def mul1PushFastFuel (dst a : Array UInt64) (n : Nat) (m : UInt64)
    (ha : n ≤ a.size) (i : Nat) (c : UInt64) : Nat → Array UInt64
  | 0 => if c = 0 then dst else dst.push c
  | rem + 1 =>
    if hi : i < n then
      let x := a[i]'(by omega)
      let hw := IxMP.Word.mulWideHi x m
      let lw := IxMP.Word.mulWideLo x m
      let r := IxMP.Word.addCarryLo lw c 0
      let k := IxMP.Word.addCarryOut lw c 0
      let c' := hw + k
      mul1PushFastFuel (dst.push r) a n m ha (i + 1) c' rem
    else if c = 0 then dst else dst.push c

/-- Single-counter tail loop for `mul1Push` (`n ≤ a.size`). -/
def mul1PushFast (dst a : Array UInt64) (n : Nat) (m : UInt64)
    (ha : n ≤ a.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < n then
    let x := a[i]'(by omega)
    let hw := IxMP.Word.mulWideHi x m
    let lw := IxMP.Word.mulWideLo x m
    let r := IxMP.Word.addCarryLo lw c 0
    let k := IxMP.Word.addCarryOut lw c 0
    let c' := hw + k
    mul1PushFast (dst.push r) a n m ha (i + 1) c'
  else if c = 0 then dst else dst.push c
termination_by n - i

private theorem row_lt0_of_add3 {i n m : Nat} (h4 : i + 3 < n) (hnm : n ≤ m) : i < m :=
  Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h4))) hnm

private theorem row_lt1_of_add3 {i n m : Nat} (h4 : i + 3 < n) (hnm : n ≤ m) : i + 1 < m :=
  Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h4)) hnm

private theorem row_lt2_of_add3 {i n m : Nat} (h4 : i + 3 < n) (hnm : n ≤ m) : i + 2 < m :=
  Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt h4) hnm

private theorem row_lt3_of_add3 {i n m : Nat} (h4 : i + 3 < n) (hnm : n ≤ m) : i + 3 < m :=
  Nat.lt_of_lt_of_le h4 hnm

private theorem row_sub_lt_of_add3 {i n : Nat} (h4 : i + 3 < n) : n - (i + 4) < n - i :=
  Nat.sub_lt_sub_left (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h4)))
    (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 3))

/-- 4×-unrolled single-counter fast loop for `mul1Push` (`n ≤ a.size`), eliminating the dual
`rem`/`i` loop counters and amortizing loop branch overhead 4× across `pi-digits` single-limb
multiplications. -/
def mul1PushFast4 (dst a : Array UInt64) (n : Nat) (m : UInt64)
    (ha : n ≤ a.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  if h4 : i + 3 < n then
    let x0 := a[i]'(row_lt0_of_add3 h4 ha)
    let x1 := a[i + 1]'(row_lt1_of_add3 h4 ha)
    let x2 := a[i + 2]'(row_lt2_of_add3 h4 ha)
    let x3 := a[i + 3]'(row_lt3_of_add3 h4 ha)
    let hw0 := IxMP.Word.mulWideHi x0 m
    let lw0 := IxMP.Word.mulWideLo x0 m
    let hw1 := IxMP.Word.mulWideHi x1 m
    let lw1 := IxMP.Word.mulWideLo x1 m
    let hw2 := IxMP.Word.mulWideHi x2 m
    let lw2 := IxMP.Word.mulWideLo x2 m
    let hw3 := IxMP.Word.mulWideHi x3 m
    let lw3 := IxMP.Word.mulWideLo x3 m
    let r0 := IxMP.Word.addCarryLo lw0 c 0
    let k0 := IxMP.Word.addCarryOut lw0 c 0
    let r1 := IxMP.Word.addCarryLo lw1 hw0 k0
    let k1 := IxMP.Word.addCarryOut lw1 hw0 k0
    let r2 := IxMP.Word.addCarryLo lw2 hw1 k1
    let k2 := IxMP.Word.addCarryOut lw2 hw1 k1
    let r3 := IxMP.Word.addCarryLo lw3 hw2 k2
    let k3 := IxMP.Word.addCarryOut lw3 hw2 k2
    let c4 := IxMP.Word.addCarryLo hw3 0 k3
    mul1PushFast4 ((((dst.push r0).push r1).push r2).push r3) a n m ha (i + 4) c4
  else mul1PushFast dst a n m ha i c
termination_by n - i
decreasing_by exact row_sub_lt_of_add3 h4

/-- **`mul1Push a m`**: single-pass `a * m` into a fresh array with zero pre-fill copy. -/
def mul1Push (a : Array UInt64) (m : UInt64) : Array UInt64 :=
  if m = 0 then Array.emptyWithCapacity 0
  else mul1PushFast4 (Array.emptyWithCapacity (a.size + 1)) a a.size m (Nat.le_refl _) 0 0

/-- In-place `dst[i ..] := dst[i ..] * m + c`, pushing a nonzero final carry limb. -/
def mulLimbInPlaceLoop (dst : Array UInt64) (m : UInt64) (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < dst.size then
    let x := dst[i]
    let hw := IxMP.Word.mulWideHi x m
    let lw := IxMP.Word.mulWideLo x m
    let r := IxMP.Word.addCarryLo lw c 0
    let k := IxMP.Word.addCarryOut lw c 0
    let c' := hw + k
    mulLimbInPlaceLoop (dst.set i r hi) m (i + 1) c'
  else if c = 0 then dst else dst.push c
termination_by dst.size - i

/-- **`mulLimbInPlace dst m`**: updates uniquely-owned `dst` in place to `dst * m`. -/
def mulLimbInPlace (dst : Array UInt64) (m : UInt64) : Array UInt64 :=
  if m = 0 then Array.emptyWithCapacity 0
  else mulLimbInPlaceLoop dst m 0 0

/-! ## Four-row fused schoolbook pass (`addMul4Row`) -/

/-- Four schoolbook rows in one pass over `a`:
`dst[j + i, j + a.size + 4) := dst[j + i, j + a.size) + a[i ..] * (m0 + B m1 + B² m2 + B³ m3)
+ (c0 + B c1 + B² c2 + B³ c3)`. Every primitive is `IxMP.Word.{mulWideHi, mulWideLo, addCarryLo,
addCarryOut}` with carry-in `0`, destination loaded before operand. -/
def addMul4RowLoop (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m0 m1 m2 m3 : UInt64)
    (i : Nat) (c0 c1 c2 c3 : UInt64) : Array UInt64 :=
  if hi : i < a.size then
    if hk : j + i < dst.size then
      let d := dst[j + i]
      let x := a[i]
      let h0 := IxMP.Word.mulWideHi x m0
      let l0 := IxMP.Word.mulWideLo x m0
      let s0 := IxMP.Word.addCarryLo l0 d 0
      let k0a := IxMP.Word.addCarryOut l0 d 0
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
      addMul4RowLoop (dst.set (j + i) r hk) j a m0 m1 m2 m3 (i + 1) c0' c1' c2' c3'
    else dst
  else if h3 : j + a.size + 3 < dst.size then
    (((dst.set (j + a.size) c0 (by omega)).set (j + a.size + 1) c1
      (by rw [Array.size_set]; omega)).set (j + a.size + 2) c2
      (by rw [Array.size_set, Array.size_set]; omega)).set (j + a.size + 3) c3
      (by rw [Array.size_set, Array.size_set, Array.size_set]; exact h3)
  else dst
termination_by a.size - i

/-- Structural helper for `addMul4RowFast` driven by `rem = n - i`. -/
def addMul4RowFastFuel (dst : Array UInt64) (j : Nat) (a : Array UInt64) (n : Nat)
    (m0 m1 m2 m3 : UInt64) (hd : j + n + 3 < dst.size) (ha : n ≤ a.size)
    (i : Nat) (c0 c1 c2 c3 : UInt64) : Nat → Array UInt64
  | 0 =>
    (((dst.set (j + n) c0 (by omega)).set (j + n + 1) c1
      (by rw [Array.size_set]; omega)).set (j + n + 2) c2
      (by rw [Array.size_set, Array.size_set]; omega)).set (j + n + 3) c3
      (by rw [Array.size_set, Array.size_set, Array.size_set]; exact hd)
  | rem + 1 =>
    if hi : i < n then
      let d := dst[j + i]'(by omega)
      let x := a[i]'(by omega)
      let h0 := IxMP.Word.mulWideHi x m0
      let l0 := IxMP.Word.mulWideLo x m0
      let s0 := IxMP.Word.addCarryLo l0 d 0
      let k0a := IxMP.Word.addCarryOut l0 d 0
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
      addMul4RowFastFuel (dst.set (j + i) r (by omega)) j a n m0 m1 m2 m3
        (by rw [Array.size_set]; exact hd) ha (i + 1) c0' c1' c2' c3' rem
    else
      (((dst.set (j + n) c0 (by omega)).set (j + n + 1) c1
        (by rw [Array.size_set]; omega)).set (j + n + 2) c2
        (by rw [Array.size_set, Array.size_set]; omega)).set (j + n + 3) c3
        (by rw [Array.size_set, Array.size_set, Array.size_set]; exact hd)

/-- Proof-indexed fast loop of `addMul4Row` for `j + n + 3 < dst.size` and `n ≤ a.size`. -/
def addMul4RowFast (dst : Array UInt64) (j : Nat) (a : Array UInt64) (n : Nat)
    (m0 m1 m2 m3 : UInt64) (hd : j + n + 3 < dst.size) (ha : n ≤ a.size)
    (i : Nat) (c0 c1 c2 c3 : UInt64) : Array UInt64 :=
  addMul4RowFastFuel dst j a n m0 m1 m2 m3 hd ha i c0 c1 c2 c3 (n - i)

/-- Raw `UInt32`-indexed fast loop of `addMul4Row` with unboxed counter `rem`:
advances `j, i : UInt32` directly (eliminating `n`, `j + i` recomputation, and all tagged-`Nat` ops). -/
def addMul4RowFastU32 (dst a : Array UInt64) (j i : UInt32) (m0 m1 m2 m3 c0 c1 c2 c3 : UInt64) :
    (rem : Nat) → j.toNat + rem + 3 < dst.size → i.toNat + rem ≤ a.size →
    j.toNat + rem + 3 < 2 ^ 32 → i.toNat + rem < 2 ^ 32 → Array UInt64
  | 0, hd, _, hj32, _ =>
    (((dst.set j.toNat c0 (by omega)).set (j + 1).toNat c1
      (by rw [Array.size_set, row_u32_add1 (by omega)]; omega)).set (j + 2).toNat c2
      (by rw [Array.size_set, Array.size_set, row_u32_add2 (by omega)]; omega)).set (j + 3).toNat c3
      (by rw [Array.size_set, Array.size_set, Array.size_set, row_u32_add3 (by omega)]; omega)
  | rem' + 1, hd, ha, hj32, hi32 =>
    let d := dst[j.toNat]'(by omega)
    let x := a[i.toNat]'(by omega)
    let h0 := IxMP.Word.mulWideHi x m0
    let l0 := IxMP.Word.mulWideLo x m0
    let s0 := IxMP.Word.addCarryLo l0 d 0
    let k0a := IxMP.Word.addCarryOut l0 d 0
    let h0a := IxMP.Word.addCarryLo h0 0 k0a
    let r := IxMP.Word.addCarryLo s0 c0 0
    let k0b := IxMP.Word.addCarryOut s0 c0 0
    let mid0 := IxMP.Word.addCarryLo h0a 0 k0b
    let h1 := IxMP.Word.mulWideHi x m1
    let l1 := IxMP.Word.mulWideLo x m1
    let s1 := IxMP.Word.addCarryLo l1 c1 0
    let k1a := IxMP.Word.addCarryOut l1 c1 0
    let h1a := IxMP.Word.addCarryLo h1 0 k1a
    let c0' := IxMP.Word.addCarryLo s1 mid0 0
    let k1b := IxMP.Word.addCarryOut s1 mid0 0
    let mid1 := IxMP.Word.addCarryLo h1a 0 k1b
    let h2 := IxMP.Word.mulWideHi x m2
    let l2 := IxMP.Word.mulWideLo x m2
    let s2 := IxMP.Word.addCarryLo l2 c2 0
    let k2a := IxMP.Word.addCarryOut l2 c2 0
    let h2a := IxMP.Word.addCarryLo h2 0 k2a
    let c1' := IxMP.Word.addCarryLo s2 mid1 0
    let k2b := IxMP.Word.addCarryOut s2 mid1 0
    let mid2 := IxMP.Word.addCarryLo h2a 0 k2b
    let h3 := IxMP.Word.mulWideHi x m3
    let l3 := IxMP.Word.mulWideLo x m3
    let s3 := IxMP.Word.addCarryLo l3 c3 0
    let k3a := IxMP.Word.addCarryOut l3 c3 0
    let h3a := IxMP.Word.addCarryLo h3 0 k3a
    let c2' := IxMP.Word.addCarryLo s3 mid2 0
    let k3b := IxMP.Word.addCarryOut s3 mid2 0
    let c3' := IxMP.Word.addCarryLo h3a 0 k3b
    addMul4RowFastU32 (dst.set j.toNat r (by omega)) a (j + 1) (i + 1) m0 m1 m2 m3 c0' c1' c2' c3' rem'
      (by rw [Array.size_set, row_u32_add1 (by omega)]; omega)
      (by rw [row_u32_add1 (by omega)]; omega)
      (by rw [row_u32_add1 (by omega)]; omega)
      (by rw [row_u32_add1 (by omega)]; omega)

/-- **`addMul4Row`**: `dst[j, j + a.size + 4) := dst[j, j + a.size) +
a * (m0 + B m1 + B² m2 + B³ m3)` (when `j + a.size + 3 < dst.size`). -/
def addMul4Row (dst : Array UInt64) (j : Nat) (a : Array UInt64) (m0 m1 m2 m3 : UInt64) :
    Array UInt64 :=
  if h : j + a.size + 3 < dst.size then
    if h32 : j + a.size + 3 < 2 ^ 32 then
      addMul4RowFastU32 dst a (UInt32.ofNat j) 0 m0 m1 m2 m3 0 0 0 0 (UInt32.ofNat a.size).toNat
        (by rw [row_u32_ofNat (by omega), row_u32_ofNat (by omega)]; exact h)
        (by rw [row_u32_ofNat (by omega)]; simp)
        (by rw [row_u32_ofNat (by omega), row_u32_ofNat (by omega)]; exact h32)
        (by rw [row_u32_ofNat (by omega)]; change 0 + a.size < 2 ^ 32; omega)
    else addMul4RowFast dst j a a.size m0 m1 m2 m3 h (Nat.le_refl _) 0 0 0 0 0
  else addMul4RowLoop dst j a m0 m1 m2 m3 0 0 0 0 0

end IxMP.Mpn

import IxMP.Mpn.Toom3

/-!
# Squaring in one work buffer (`IxMP.Mpn.Sqr`)

`sqrKW thr w d a n s`: `w[d, 2n) := w[a, n)²` in the work buffer `w` (`IxMP.Mpn.Work`), scratch
`w[s, w.size)`. Values in `IxMP.Mpn.Proof.Sqr`, for every threshold.

**Schoolbook squaring** (`sqrBaseW`; Knuth TAOCP vol. 2 §4.3.1, exercise; Menezes, van Oorschot and
Vanstone, *Handbook of Applied Cryptography*, Algorithm 14.16): each product `aᵢ aⱼ` with `i < j` is
computed once, as rows: row `i` adds `aᵢ · a[i+1, n)` at `d + 2i + 1` (row 0 initializes with
`mulRowW`, the others are `addMulRowW` through `sqrRowsW`; the last row has an empty window and writes
the zero top limb); the low limb is set to zero; the whole is doubled in place (`addInW` of the
window onto itself); and the squares `aᵢ²` are added at `d + 2i` (`addDiagW`). About `n²/2` limb
products against `n²` for the product.

**Karatsuba squaring** (`sqrKW`): `a² = z₀ + B^h (z₀ + z₂ - (a₀ - a₁)²) + B^{2h} z₂` with
`z₀ = a₀²`, `z₂ = a₁²`: one difference `|a₀ - a₁|` (`absDiffW`), three recursive squarings, and the
middle term by `karaCombine` with both operands `a` (its sign test then always says "subtract").
Below `max thr 2` limbs, or when the scratch is too short, the schoolbook squaring. The recursion
terminates on `n`.
-/

set_option autoImplicit false

namespace IxMP.Mpn

/-- Rows `a ..< e` of a schoolbook squaring: the row of `w[a]` adds `w[a] · w[a + 1, e)` at `d`, the next
row starts at `d + 2`. -/
def sqrRowsW (w : Array UInt64) (d a e : Nat) : Array UInt64 :=
  if a < e then
    if ha : a < w.size then
      let m := w[a]
      sqrRowsW (addMulRowW w d (a + 1) e m 0) (d + 2) (a + 1) e
    else w
  else w
termination_by e - a


/-- Two rows `a, a + 1` of a schoolbook squaring at a time via `addMul2RowW`, with a 1-row tail
when `e - a` is odd. Leaves `sqrRowsW` unchanged for existing callers and specs. -/
def sqrRows2W (w : Array UInt64) (d a e : Nat) : Array UInt64 :=
  if a + 1 < e then
    if ha1 : a + 1 < w.size then
      if hd : d < w.size then
        let m0 := w[a]'(by omega)
        let m1 := w[a + 1]
        let t0 := w[d]
        let lo := IxMP.Word.mulWideLo m0 m1
        let hi := IxMP.Word.mulWideHi m0 m1
        let r0 := IxMP.Word.addCarryLo t0 lo 0
        let k0 := IxMP.Word.addCarryOut t0 lo 0
        let c0 := hi + k0
        sqrRows2W (addMul2RowW (w.set d r0 hd) (d + 1) (a + 2) e m0 m1 c0 0) (d + 4) (a + 2) e
      else w
    else w
  else if a < e then
    if ha : a < w.size then
      let m := w[a]
      addMulRowW w d (a + 1) e m 0
    else w
  else w
termination_by e - a
/-- Loop fallback of `addDiagW`. -/
def addDiagWLoop (w : Array UInt64) (d a e : Nat) (c : UInt64) : Array UInt64 :=
  if a < e then
    if hd : d + 1 < w.size then
      if ha : a < w.size then
        let t0 := w[d]'(by omega)
        let t1 := w[d + 1]
        let x := w[a]
        let hi := IxMP.Word.mulWideHi x x
        let lo := IxMP.Word.mulWideLo x x
        let r0 := IxMP.Word.addCarryLo t0 lo c
        let k0 := IxMP.Word.addCarryOut t0 lo c
        let r1 := IxMP.Word.addCarryLo t1 hi k0
        let k1 := IxMP.Word.addCarryOut t1 hi k0
        addDiagWLoop ((w.set d r0 (by omega)).set (d + 1) r1 (by rw [Array.size_set]; exact hd))
          (d + 2) (a + 1) e k1
      else w
    else w
  else w
termination_by e - a

/-- Proof-indexed fast loop of `addDiagW` with hoisted bounds (`d + 2 * (i + rem) ≤ w.size`,
`a + (i + rem) ≤ w.size`), structurally recursive on `rem` so it avoids `WellFounded.fix`
`PProd`/`PSigma` universe-polymorphic packing under kernel grounding. -/
def addDiagWFast (w : Array UInt64) (d a n : Nat) (i rem : Nat) (c : UInt64)
    (hrem : i + rem = n) (hd : d + 2 * n ≤ w.size) (ha : a + n ≤ w.size) : Array UInt64 :=
  match rem with
  | 0 => w
  | rem' + 1 =>
    let t0 := w[d + 2 * i]'(by omega)
    let t1 := w[d + 2 * i + 1]'(by omega)
    let x := w[a + i]'(by omega)
    let hiW := IxMP.Word.mulWideHi x x
    let loW := IxMP.Word.mulWideLo x x
    let r0 := IxMP.Word.addCarryLo t0 loW c
    let k0 := IxMP.Word.addCarryOut t0 loW c
    let r1 := IxMP.Word.addCarryLo t1 hiW k0
    let k1 := IxMP.Word.addCarryOut t1 hiW k0
    addDiagWFast ((w.set (d + 2 * i) r0 (by omega)).set (d + 2 * i + 1) r1
        (by rw [Array.size_set]; omega))
      d a n (i + 1) rem' k1 (by omega)
      (by rw [Array.size_set, Array.size_set]; exact hd)
      (by rw [Array.size_set, Array.size_set]; exact ha)

/-- **`addDiagW w d a e c`**: `w[d, 2n) += Σᵢ w[a + i]² · B^{2i} + c` modulo `B^{2n}` (`n = e - a`);
the carry out of the window is dropped (in a squaring it is zero), and nothing outside the window is
written. Dispatches to proof-indexed `addDiagWFast` when window bounds hold. -/
def addDiagW (w : Array UInt64) (d a e : Nat) (c : UInt64) : Array UInt64 :=
  let n := e - a
  if hd : d + 2 * n ≤ w.size then
    if ha : a + n ≤ w.size then addDiagWFast w d a n 0 n c (Nat.zero_add n) hd ha
    else addDiagWLoop w d a e c
  else addDiagWLoop w d a e c

/-- **`sqrBaseW w d a n`**: `w[d, 2n) := w[a, n)²` (schoolbook squaring). -/
def sqrBaseW (w : Array UInt64) (d a n : Nat) : Array UInt64 :=
  if 0 < n then
    if ha : a < w.size then
      let m := w[a]
      let w := sqrRows2W (mulRowW w (d + 1) (a + 1) (a + n) m 0) (d + 3) (a + 1) (a + n)
      if hd : d < w.size then
        let w := w.set d 0 hd
        let w := addInW w d d (d + 2 * n) (d + 2 * n) 0
        addDiagW w d a (a + n) 0
      else w
    else w
  else w

/-- **Karatsuba squaring in a work buffer**: `w[d, 2n) := w[a, n)²`, scratch `w[s, …)`. -/
def sqrKW (thr : Nat) (w : Array UInt64) (d a n s : Nat) : Array UInt64 :=
  if n < 2 || n < thr then sqrBaseW w d a n
  else if s + 4 * ((n + 1) / 2) + 1 ≤ w.size then
    let h := (n + 1) / 2
    let w := sqrKW thr w d a h s
    let w := sqrKW thr w (d + 2 * h) (a + h) (n - h) s
    let w := absDiffW w s a h (a + h) (n - h) (ltUnW w a h (a + h) (n - h))
    let w := sqrKW thr w (s + 2 * h + 1) s h (s + 4 * h + 1)
    karaCombine w d a a n n s
  else sqrBaseW w d a n
termination_by n
decreasing_by
  all_goals
    try (have hb := ‹¬((_ || _) = true)›; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hb)
  all_goals omega

/-- **Toom-3 (with Karatsuba) squaring in a work buffer**: `w[d, 2n) := w[a, n)²`, scratch
`w[s, …)`. Above `t3` limbs (when `2 * ((n + 2) / 3) < n` and `12 * ((n + 2) / 3) + 12` scratch
limbs are available), evaluates `a` once (`toomEval`), runs five recursive squarings
(`c₀, c₄, r₁, r₂, rₕ`), and reuses `toomInterp` and `toomCombine`. Below `t3` (or with less
scratch), runs Karatsuba squaring, and `sqrBaseW` below `max t2 2`. -/
def sqrTW (t2 t3 : Nat) (w : Array UInt64) (d a n s : Nat) : Array UInt64 :=
  if n < 2 || n < t2 then sqrBaseW w d a n
  else if t3 ≤ n && 2 * ((n + 2) / 3) < n && s + 12 * ((n + 2) / 3) + 12 ≤ w.size then
    let k := (n + 2) / 3
    let K := k + 1
    let p := 2 * k + 2
    let r := s + 6 * K
    let w := sqrTW t2 t3 w d a k s
    let w := sqrTW t2 t3 w (d + 4 * k) (a + 2 * k) (n - 2 * k) s
    let w := toomEval w a k (n - 2 * k) s (s + 2 * K) (s + 4 * K) (s + 5 * K)
    let w := sqrTW t2 t3 w r s K (r + 3 * p)
    let w := sqrTW t2 t3 w (r + p) (s + 2 * K) K (r + 3 * p)
    let w := sqrTW t2 t3 w (r + 2 * p) (s + 4 * K) K (r + 3 * p)
    let w := toomInterp w d k (2 * (n - 2 * k)) r s (s + p + 1)
    toomCombine w d n n k r (s + p + 1)
  else if s + 4 * ((n + 1) / 2) + 1 ≤ w.size then
    let h := (n + 1) / 2
    let w := sqrTW t2 t3 w d a h s
    let w := sqrTW t2 t3 w (d + 2 * h) (a + h) (n - h) s
    let w := absDiffW w s a h (a + h) (n - h) (ltUnW w a h (a + h) (n - h))
    let w := sqrTW t2 t3 w (s + 2 * h + 1) s h (s + 4 * h + 1)
    karaCombine w d a a n n s
  else sqrBaseW w d a n
termination_by n
decreasing_by
  all_goals
    try (have hb := ‹¬((_ || _) = true)›; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hb)
    try (have hT := ‹(_ && _) = true›; simp only [Bool.and_eq_true, decide_eq_true_eq] at hT)
  all_goals omega

end IxMP.Mpn

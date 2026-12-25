import IxMP.Mpn.Toom3
import IxMP.Mpn.Sqr

/-!
# Toom-4 multiplication and squaring in one work buffer (`IxMP.Mpn.Toom4`)

`mulT4W t2 t3 t4 w d a b n m s`: `w[d, n + m) := w[a, n) * w[b, m)` in the work buffer `w`,
scratch `w[s, w.size)`: Toom-4 for nodes with `t4 ≤ m`, `3 * ⌈n/4⌉ < m ≤ n` and enough scratch,
falling through to Toom-3 (`mulTW`, `t3`), Karatsuba (`t2`), and schoolbook (`mulBaseW`).
`sqrT4W t2 t3 t4 w d a n s` likewise for squaring. Values proved unconditionally in
`IxMP.Mpn.Proof.Toom4` for all thresholds `t2`, `t3`, `t4`.

**Evaluation points** (Bodrato 2007): `{0, ∞, +1, -1, +2, -2, ½}` (scaled by 64 at `½`).
Writing `a = a₀ + a₁X + a₂X² + a₃X³` with `k = ⌈n/4⌉`, `X = B^k`, `K = k + 1`, `p = 2K`:
* `a(+1) = (a₀ + a₂) + (a₁ + a₃)`, `a(-1) = (a₀ + a₂) - (a₁ + a₃)` (magnitude + sign bit);
* `a(+2) = (a₀ + 4a₂) + (2a₁ + 8a₃)`, `a(-2) = (a₀ + 4a₂) - (2a₁ + 8a₃)` (magnitude + sign bit);
* `a(½) = 8a₀ + 4a₁ + 2a₂ + a₃` (non-negative).

Every interpolation intermediate (`S₁, D₁, T₂, U₂, c₄, c₂, Vₕ, W₁, W₂, c₃, c₅, c₁`) is a
non-negative combination of the product coefficients `c₀, …, c₆`, using only shifts, unsigned
add/sub, `divExact3InW`, and `divExact5InW` (no signed limbs, no pairs returned).
-/

set_option autoImplicit false

namespace IxMP.Mpn

/-- The inverse of 5 modulo `2^64` (`0xCCCCCCCCCCCCCCCD`), built without a literal at or above
`2^63`. -/
@[inline] def inv5 : UInt64 := 2951479051793528258 * 5 + 3

/-- The loop of `divExact5InW` from limb `d`, with borrow `c`. -/
def divExact5Loop (w : Array UInt64) (d e : Nat) (c : UInt64) : Array UInt64 :=
  if d < e then
    if hd : d < w.size then
      let x := w[d]
      let t := x - c
      let b := IxMP.Word.subBorrowOut x c 0
      let q := inv5 * t
      let k := IxMP.Word.mulWideHi q 5
      divExact5Loop (w.set d q hd) (d + 1) e (k + b)
    else w
  else w
termination_by e - d

/-- **`divExact5InW w d e`**: `w[d, e) := w[d, e) / 5` in place, for a window divisible by 5. -/
def divExact5InW (w : Array UInt64) (d e : Nat) : Array UInt64 := divExact5Loop w d e 0

/-- Zero `len` limbs starting at `w[d]`. -/
def zeroW (w : Array UInt64) (d : Nat) : Nat → Array UInt64
  | 0 => w
  | n + 1 =>
    if hd : d < w.size then zeroW (w.set d 0 hd) (d + 1) n else w

/-- Store a `0`/`1` sign word at `w[pos]` if in bounds. -/
@[inline] def setFlagW (w : Array UInt64) (pos : Nat) (neg : Bool) : Array UInt64 :=
  if h : pos < w.size then w.set pos (if neg then 1 else 0) h else w

/-- Evaluate one operand `x₀ = w[a, k)`, `x₁ = w[a+k, k)`, `x₂ = w[a+2k, k)`, `x₃ = w[a+3k, l)`
(`1 ≤ l ≤ k`) at `{+1, -1, +2, -2, ½}` (scaled by 8 at `½`).
Every output slot is `K = k + 1` limbs wide; `t1, t2, td` are `K + 1`-limb temporaries;
the `0`/`1` sign words for `x(-1)` and `x(-2)` are written at `flag1` and `flag2`.
No slot overflows into an adjacent slot (`absDiffW` writes its borrow limb into `td + K`). -/
def toom4Eval (w : Array UInt64) (a k l ep1 em1 ep2 em2 eh t1 t2 td flag1 flag2 : Nat) :
    Array UInt64 :=
  let K := k + 1
  -- 1. ±1: t1 := x0 + x2, t2 := x1 + x3
  let w := addW w t1 a (a + 2 * k) (a + k) 0
  let w := addW w t2 (a + k) (a + 3 * k) (a + k + l) 0
  let w := if hc : t2 + l < w.size then addCW w (t2 + l) (a + k + l) (a + 2 * k) w[t2 + l] else w
  let w := zeroW w ep1 K
  let w := addInW w ep1 t1 (t1 + K) (ep1 + K) 0
  let w := addInW w ep1 t2 (t2 + K) (ep1 + K) 0
  let neg1 := ltUnW w t1 K t2 K
  let w := absDiffW w td t1 K t2 K neg1
  let w := copyW w em1 td (td + K)
  let w := setFlagW w flag1 neg1
  -- 2. ±2: t1 := x0 + 4*x2, t2 := 2*x1 + 8*x3 (each < 10*B^k < B^K)
  let w := zeroW w t1 K
  let w := lshW w t1 (a + 2 * k) (a + 3 * k) 2 0
  let w := addInW w t1 a (a + k) (t1 + K) 0
  let w := zeroW w t2 K
  let w := lshW w t2 (a + 3 * k) (a + 3 * k + l) 3 0
  let w := zeroW w td K
  let w := lshW w td (a + k) (a + 2 * k) 1 0
  let w := addInW w t2 td (td + K) (t2 + K) 0
  let w := zeroW w ep2 K
  let w := addInW w ep2 t1 (t1 + K) (ep2 + K) 0
  let w := addInW w ep2 t2 (t2 + K) (ep2 + K) 0
  let neg2 := ltUnW w t1 K t2 K
  let w := absDiffW w td t1 K t2 K neg2
  let w := copyW w em2 td (td + K)
  let w := setFlagW w flag2 neg2
  -- 3. ½ (scaled by 8): eh := 8*x0 + 4*x1 + 2*x2 + x3 (< 15*B^k < B^K)
  let w := zeroW w eh K
  let w := lshW w eh a (a + k) 3 0
  let w := lshW w t1 (a + k) (a + 2 * k) 2 0
  let w := addInW w eh t1 (t1 + K) (eh + K) 0
  let w := lshW w t1 (a + 2 * k) (a + 3 * k) 1 0
  let w := addInW w eh t1 (t1 + K) (eh + K) 0
  addInW w eh (a + 3 * k) (a + 3 * k + l) (eh + K) 0

/-- Even/odd decomposition at `±1` and `±2`, stripping `c₀` and `c₆`, and solving `c₄, c₂`.
Inputs at `r + i*p` (`p = 2k + 2`): `p1, |m1|, p2, |m2|, rh`.
Outputs: `r := c₂`, `r + p := D₁ = c₁ + c₃ + c₅`, `r + 2p := c₄`,
`r + 3p := U₂ = c₁ + 4c₃ + 16c₅`, `r + 4p := rh`. Temporaries `t1, t2` of `p + 1` limbs. -/
def toom4InterpEven (w : Array UInt64) (d k l6 r t1 t2 : Nat) (same1 same2 : Bool) :
    Array UInt64 :=
  let p := 2 * k + 2
  let p0 := r
  let q0 := r + p
  let p2 := r + 2 * p
  let q2 := r + 3 * p
  let c6 := d + 6 * k
  -- ±1: S1 = ((p1 + m1)/2) - c0 - c6, D1 = (p1 - m1)/2
  let w := copyW w t1 p0 (p0 + p)
  let w := if same1 then
      let w := addInW w p0 q0 (q0 + p) (p0 + p) 0
      subInW w t1 q0 (q0 + p) (t1 + p) 0
    else
      let w := addInW w t1 q0 (q0 + p) (t1 + p) 0
      subInW w p0 q0 (q0 + p) (p0 + p) 0
  let w := rshInW w p0 (p0 + p) 1
  let w := subInW w p0 d (d + 2 * k) (p0 + p) 0
  let w := subInW w p0 c6 (c6 + l6) (p0 + p) 0
  let w := rshInW w t1 (t1 + p) 1
  let w := copyW w q0 t1 (t1 + p)
  -- ±2: T2 = (((p2 + m2)/2) - c0 - 64*c6)/4, U2 = ((p2 - m2)/2)/2
  let w := copyW w t1 p2 (p2 + p)
  let w := if same2 then
      let w := addInW w p2 q2 (q2 + p) (p2 + p) 0
      subInW w t1 q2 (q2 + p) (t1 + p) 0
    else
      let w := addInW w t1 q2 (q2 + p) (t1 + p) 0
      subInW w p2 q2 (q2 + p) (p2 + p) 0
  let w := rshInW w p2 (p2 + p) 1
  let w := subInW w p2 d (d + 2 * k) (p2 + p) 0
  let w := lshW w t2 c6 (c6 + l6) 6 0
  let w := subInW w p2 t2 (t2 + l6 + 1) (p2 + p) 0
  let w := rshInW w p2 (p2 + p) 2
  let w := rshInW w t1 (t1 + p) 2
  let w := copyW w q2 t1 (t1 + p)
  -- Solve c4 = (T2 - S1) / 3, c2 = S1 - c4
  let w := subInW w p2 p0 (p0 + p) (p2 + p) 0
  let w := divExact3InW w p2 (p2 + p)
  subInW w p0 p2 (p2 + p) (p0 + p) 0

/-- Strip even terms from `rₕ` and solve the 3×3 odd system for `(c₁, c₃, c₅)`.
Outputs: `r := c₂`, `r + p := c₁`, `r + 2p := c₄`, `r + 3p := c₅`, `r + 4p := c₃`. -/
def toom4InterpOdd (w : Array UInt64) (d k l6 r t1 : Nat) : Array UInt64 :=
  let p := 2 * k + 2
  let p0 := r
  let q0 := r + p
  let p2 := r + 2 * p
  let q2 := r + 3 * p
  let rh := r + 4 * p
  let c6 := d + 6 * k
  -- Vh = (rh - 64*c0 - 16*c2 - 4*c4 - c6) / 2 = 16*c1 + 4*c3 + c5
  let w := lshW w t1 d (d + 2 * k) 6 0
  let w := subInW w rh t1 (t1 + 2 * k + 1) (rh + p) 0
  let w := lshW w t1 p0 (p0 + p) 4 0
  let w := subInW w rh t1 (t1 + p) (rh + p) 0
  let w := lshW w t1 p2 (p2 + p) 2 0
  let w := subInW w rh t1 (t1 + p) (rh + p) 0
  let w := subInW w rh c6 (c6 + l6) (rh + p) 0
  let w := rshInW w rh (rh + p) 1
  -- W1 = (U2 - D1) / 3 = c3 + 5*c5; W2 = (Vh - D1) / 3 = 5*c1 + c3
  let w := subInW w q2 q0 (q0 + p) (q2 + p) 0
  let w := divExact3InW w q2 (q2 + p)
  let w := subInW w rh q0 (q0 + p) (rh + p) 0
  let w := divExact3InW w rh (rh + p)
  -- c3 = (5*D1 - W1 - W2) / 3
  let w := lshW w t1 q0 (q0 + p) 2 0
  let w := addInW w t1 q0 (q0 + p) (t1 + p + 1) 0
  let w := subInW w t1 q2 (q2 + p) (t1 + p + 1) 0
  let w := subInW w t1 rh (rh + p) (t1 + p + 1) 0
  let w := divExact3InW w t1 (t1 + p + 1)
  -- c5 = (W1 - c3) / 5; c1 = D1 - c3 - c5; rh := c3
  let w := subInW w q2 t1 (t1 + p) (q2 + p) 0
  let w := divExact5InW w q2 (q2 + p)
  let w := subInW w q0 t1 (t1 + p) (q0 + p) 0
  let w := subInW w q0 q2 (q2 + p) (q0 + p) 0
  copyW w rh t1 (t1 + p)

/-- Full Toom-4 interpolation. -/
def toom4Interp (w : Array UInt64) (d k l6 r t1 t2 : Nat) (same1 same2 : Bool) : Array UInt64 :=
  toom4InterpOdd (toom4InterpEven w d k l6 r t1 t2 same1 same2) d k l6 r t1

/-- Recombine `c₀` (in `w[d, 2k)`), `c₆` (in `w[d+6k, n+m-6k)`), and `c₂, c₁, c₄, c₅, c₃`
(in `r + {0,1,2,3,4}*p`) into `w[d, n + m)`. -/
def toom4Combine (w : Array UInt64) (d n m k r : Nat) : Array UInt64 :=
  let p := 2 * k + 2
  let e := d + n + m
  let p0 := r          -- c2
  let q0 := r + p      -- c1
  let p2 := r + 2 * p  -- c4
  let q2 := r + 3 * p  -- c5
  let rh := r + 4 * p  -- c3
  let w := copyW w (d + 2 * k) p0 (p0 + 2 * k)
  let w := copyW w (d + 4 * k) p2 (p2 + 2 * k)
  let w := addInW w (d + 4 * k) (p0 + 2 * k) (p0 + p) e 0
  let w := addInW w (d + 6 * k) (p2 + 2 * k) (p2 + p) e 0
  let w := addInW w (d + k) q0 (q0 + p) e 0
  let w := addInW w (d + 3 * k) rh (rh + p) e 0
  addInW w (d + 5 * k) q2 (q2 + min p (n + m - 5 * k)) e 0

/-- Read a `0`/`1` sign flag word from `w[pos]`. -/
@[inline] def getFlagW (w : Array UInt64) (pos : Nat) : UInt64 :=
  if h : pos < w.size then w[pos] else 0

/-- Structural helper for `mulT4W` driven by `fuel` (`n + m ≤ fuel` suffices). -/
def mulT4WFuel (t2 t3 t4 : Nat) :
    Nat → Array UInt64 → Nat → Nat → Nat → Nat → Nat → Nat → Array UInt64
  | 0, w, d, a, b, n, m, _ => mulBaseW w d a n b m
  | fuel + 1, w, d, a, b, n, m, s =>
    if n < m || m < 2 || m < t2 then mulBaseW w d a n b m
    else if t4 ≤ m && 3 * ((n + 3) / 4) < m &&
        s + 20 * ((n + 3) / 4) + 24 ≤ w.size then
      let k := (n + 3) / 4
      let K := k + 1
      let p := 2 * K
      let fA1 := s + 10 * K
      let fA2 := fA1 + 1
      let fB1 := fA1 + 2
      let fB2 := fA1 + 3
      let r := s + 10 * K + 4
      -- c0 and c6 directly into destination
      let w := mulT4WFuel t2 t3 t4 fuel w d a b k k s
      let w := mulT4WFuel t2 t3 t4 fuel w (d + 6 * k) (a + 3 * k) (b + 3 * k)
        (n - 3 * k) (m - 3 * k) s
      -- Evaluate a and b (temps `r, r+K+1, r+2K+2` of size `K + 1`; note `3K + 3 ≤ 5p = 10K`)
      let w := toom4Eval w a k (n - 3 * k) s (s + 2 * K) (s + 4 * K) (s + 6 * K) (s + 8 * K)
        r (r + K + 1) (r + 2 * K + 2) fA1 fA2
      let w := toom4Eval w b k (m - 3 * k) (s + K) (s + 3 * K) (s + 5 * K) (s + 7 * K) (s + 9 * K)
        r (r + K + 1) (r + 2 * K + 2) fB1 fB2
      -- Five recursive K × K products into r + 0..4 * p
      let subS := r + 5 * p
      let w := mulT4WFuel t2 t3 t4 fuel w r s (s + K) K K subS
      let w := mulT4WFuel t2 t3 t4 fuel w (r + p) (s + 2 * K) (s + 3 * K) K K subS
      let w := mulT4WFuel t2 t3 t4 fuel w (r + 2 * p) (s + 4 * K) (s + 5 * K) K K subS
      let w := mulT4WFuel t2 t3 t4 fuel w (r + 3 * p) (s + 6 * K) (s + 7 * K) K K subS
      let w := mulT4WFuel t2 t3 t4 fuel w (r + 4 * p) (s + 8 * K) (s + 9 * K) K K subS
      -- Read saved sign words (via `toNat` to avoid `instLinearOrderPackageUInt64` dead `let`s
      -- under kernel grounding) and interpolate + combine
      let same1 := (getFlagW w fA1).toNat == (getFlagW w fB1).toNat
      let same2 := (getFlagW w fA2).toNat == (getFlagW w fB2).toNat
      let w := toom4Interp w d k (n - 3 * k + (m - 3 * k)) r s (s + p + 1) same1 same2
      toom4Combine w d n m k r
    else mulTWFuel t2 t3 fuel w d a b n m s

/-- **Toom-4 (with Toom-3, Karatsuba, schoolbook) product in a work buffer**:
`w[d, n + m) := w[a, n) * w[b, m)`, scratch `w[s, …)`. -/
def mulT4W (t2 t3 t4 : Nat) (w : Array UInt64) (d a b n m s : Nat) : Array UInt64 :=
  mulT4WFuel t2 t3 t4 (n + m) w d a b n m s

/-- **Toom-4 (with Toom-3 and Karatsuba) squaring in a work buffer**:
`w[d, 2n) := w[a, n)²`, scratch `w[s, …)`. -/
def sqrT4W (t2 t3 t4 : Nat) (w : Array UInt64) (d a n s : Nat) : Array UInt64 :=
  if n < 2 || n < t2 then sqrBaseW w d a n
  else if t4 ≤ n && 3 * ((n + 3) / 4) < n && s + 15 * ((n + 3) / 4) + 15 ≤ w.size then
    let k := (n + 3) / 4
    let K := k + 1
    let p := 2 * K
    let r := s + 5 * K
    let subS := r + 5 * p
    let w := sqrT4W t2 t3 t4 w d a k s
    let w := sqrT4W t2 t3 t4 w (d + 6 * k) (a + 3 * k) (n - 3 * k) s
    let w := toom4Eval w a k (n - 3 * k) s (s + K) (s + 2 * K) (s + 3 * K) (s + 4 * K)
      r (r + K + 1) (r + 2 * K + 2) (r + 3 * K + 3) (r + 3 * K + 4)
    let w := sqrT4W t2 t3 t4 w r s K subS
    let w := sqrT4W t2 t3 t4 w (r + p) (s + K) K subS
    let w := sqrT4W t2 t3 t4 w (r + 2 * p) (s + 2 * K) K subS
    let w := sqrT4W t2 t3 t4 w (r + 3 * p) (s + 3 * K) K subS
    let w := sqrT4W t2 t3 t4 w (r + 4 * p) (s + 4 * K) K subS
    let w := toom4Interp w d k (2 * (n - 3 * k)) r s (s + p + 1) true true
    toom4Combine w d n n k r
  else sqrTW t2 t3 w d a n s
termination_by n
decreasing_by
  all_goals
    try (have hb := ‹¬((_ || _) = true)›; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hb)
    try (have hT := ‹(_ && _) = true›; simp only [Bool.and_eq_true, decide_eq_true_eq] at hT)
  all_goals omega

end IxMP.Mpn

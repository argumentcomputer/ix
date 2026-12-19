import IxMP.Mpn.Karatsuba
import IxMP.Mpn.WorkShift

/-!
# Toom-3 multiplication in one work buffer (`IxMP.Mpn.Toom3`)

`mulTW t2 t3 w d a b n m s`: `w[d, n + m) := w[a, n) * w[b, m)` in the work buffer `w`, scratch
`w[s, w.size)`: Toom-3 for nodes from `t3` limbs that split into three non-empty parts, Karatsuba
(`karaDiffs`, `karaCombine`) or the unbalanced split (`blockCombine`) otherwise, from `t2` limbs, and
the schoolbook product below. Every sub-product recurses into `mulTW`. Values in
`IxMP.Mpn.Proof.Toom3`, for all `t2`, `t3`.

**The Toom-3 node** (Toom 1963, Cook 1966; Knuth TAOCP vol. 2 §4.3.3; Bodrato and Zanoni 2007 for the
choice of points). With `k = ⌈n/3⌉`, `2k < m ≤ n`, `X = B^k`, `a = a₀ + a₁X + a₂X²`, `b = b₀ + b₁X + b₂X²`
(`a₂` of `n - 2k`, `b₂` of `m - 2k` limbs), the product is `c₀ + c₁X + c₂X² + c₃X³ + c₄X⁴` with
`c₀ = a₀b₀`, `c₄ = a₂b₂` and
`r₁ = (a₀+a₁+a₂)(b₀+b₁+b₂) = Σ cᵢ`, `r₂ = (a₀+2a₁+4a₂)(b₀+2b₁+4b₂) = Σ 2ⁱcᵢ`,
`rₕ = (4a₀+2a₁+a₂)(4b₀+2b₁+b₂) = Σ 2⁴⁻ⁱcᵢ` (the points `0, 1, 2, ∞` and `½` scaled by 4). The
interpolation keeps every value a non-negative combination of the `cᵢ`:
`s₁ = r₁ - c₀ - c₄ = c₁+c₂+c₃`, `s₂ = r₂ - c₀ - 16c₄ = 2c₁+4c₂+8c₃`, `sₕ = rₕ - 16c₀ - c₄ = 8c₁+4c₂+2c₃`,
`u = (s₂ - 2s₁)/2 = c₂+3c₃`, `v = (8s₁ - sₕ)/2 = 2c₂+3c₃`, `c₂ = v - u`, `c₃ = (u - c₂)/3`,
`c₁ = s₁ - c₂ - c₃`. So no signed value is ever formed; the divisions are a shift by one bit and
the exact division by 3 (`divExact3InW`).

**Layout.** `c₀` to `w[d, 2k)`, `c₄` to `w[d + 4k, …)`; in the scratch, with `K = k + 1`, `P = 2k + 2`: the
six evaluations at `s, s + K, …, s + 5K`, a temporary at `s + 6K`, `r₁, r₂, rₕ` at `s + 7K + iP`, the
sub-products' scratch from `s + 7K + 3P`; during the interpolation two temporaries of `P + 1` limbs at
`s` and `s + P + 1`. Node scratch `13k + 13`; a node that finds less takes the Karatsuba path.
-/

set_option autoImplicit false

namespace IxMP.Mpn

/-- **The three Toom-3 evaluations of one operand** `x₀ = w[a, k)`, `x₁ = w[a + k, k)`,
`x₂ = w[a + 2k, l)`: `w[e1, k + 1) := x₀ + x₁ + x₂`, `w[e2, k + 1) := x₀ + 2x₁ + 4x₂`,
`w[eh, k + 1) := 4x₀ + 2x₁ + x₂`, with `w[t, k + 1)` as a temporary. -/
def toomEval (w : Array UInt64) (a k l e1 e2 eh t : Nat) : Array UInt64 :=
  let w := addW w e1 a (a + k) (a + k) 0
  let w := addInW w e1 (a + 2 * k) (a + 2 * k + l) (e1 + k + 1) 0
  let w := lshW w e2 (a + k) (a + 2 * k) 1 0
  let w := lshW w t (a + 2 * k) (a + 2 * k + l) 2 0
  let w := addInW w e2 t (t + l + 1) (e2 + k + 1) 0
  let w := addInW w e2 a (a + k) (e2 + k + 1) 0
  let w := lshW w eh a (a + k) 2 0
  let w := lshW w t (a + k) (a + 2 * k) 1 0
  let w := addInW w eh t (t + k + 1) (eh + k + 1) 0
  addInW w eh (a + 2 * k) (a + 2 * k + l) (eh + k + 1) 0

/-- First half of Toom-3 interpolation: strip the `c₀` and `c₄` contributions from `r₁, r₂, rₕ`,
leaving `s₁ = c₁ + c₂ + c₃`, `s₂ = 2 c₁ + 4 c₂ + 8 c₃`, and `sₕ = 8 c₁ + 4 c₂ + 2 c₃`. -/
def toomInterpStrip (w : Array UInt64) (d k l4 r t1 : Nat) : Array UInt64 :=
  let p := 2 * k + 2
  let r2 := r + p
  let rh := r + 2 * p
  let c4 := d + 4 * k
  let w := subInW w r d (d + 2 * k) (r + p) 0
  let w := subInW w r c4 (c4 + l4) (r + p) 0
  let w := lshW w t1 c4 (c4 + l4) 4 0
  let w := subInW w r2 d (d + 2 * k) (r2 + p) 0
  let w := subInW w r2 t1 (t1 + l4 + 1) (r2 + p) 0
  let w := lshW w t1 d (d + 2 * k) 4 0
  let w := subInW w rh t1 (t1 + 2 * k + 1) (rh + p) 0
  subInW w rh c4 (c4 + l4) (rh + p) 0

/-- Second half of Toom-3 interpolation: solve the 3×3 system for `c₁, c₃, c₂` from `s₁, s₂, sₕ`. -/
def toomInterpSolve (w : Array UInt64) (k r t1 t2 : Nat) : Array UInt64 :=
  let p := 2 * k + 2
  let r2 := r + p
  let rh := r + 2 * p
  let w := lshW w t1 r (r + p) 1 0
  let w := subInW w r2 t1 (t1 + p) (r2 + p) 0
  let w := rshInW w r2 (r2 + p) 1
  let w := lshW w t2 r (r + p) 3 0
  let w := subInW w t2 rh (rh + p) (t2 + p) 0
  let w := rshInW w t2 (t2 + p) 1
  let w := subInW w t2 r2 (r2 + p) (t2 + p) 0
  let w := subInW w r2 t2 (t2 + p) (r2 + p) 0
  let w := divExact3InW w r2 (r2 + p)
  let w := subInW w r t2 (t2 + p) (r + p) 0
  subInW w r r2 (r2 + p) (r + p) 0

/-- **The Toom-3 interpolation**, with `c₀` in `w[d, 2k)`, `c₄` in `w[d + 4k, l4)` and `r₁, r₂, rₕ` in
`w[r, p)`, `w[r + p, p)`, `w[r + 2p, p)` (`p = 2k + 2`): leaves `c₁` in `w[r, p)`, `c₃` in `w[r + p, p)` and
`c₂` in `w[t2, p)`, with `w[t1, p + 1)`, `w[t2, p + 1)` as temporaries. -/
def toomInterp (w : Array UInt64) (d k l4 r t1 t2 : Nat) : Array UInt64 :=
  toomInterpSolve (toomInterpStrip w d k l4 r t1) k r t1 t2

/-- **The Toom-3 recombination**: with `c₀` in `w[d, 2k)`, `c₄` in `w[d + 4k, n + m - 4k)`, `c₁` in
`w[r, p)`, `c₃` in `w[r + p, p)` and `c₂` in `w[t2, p)`, leaves `c₀ + c₁X + c₂X² + c₃X³ + c₄X⁴` in
`w[d, n + m)`. -/
def toomCombine (w : Array UInt64) (d n m k r t2 : Nat) : Array UInt64 :=
  let p := 2 * k + 2
  let e := d + n + m
  let w := copyW w (d + 2 * k) t2 (t2 + 2 * k)
  let w := addInW w (d + 4 * k) (t2 + 2 * k) (t2 + 2 * k + 1) e 0
  let w := addInW w (d + k) r (r + p) e 0
  addInW w (d + 3 * k) (r + p) (r + p + min p (n + m - 3 * k)) e 0

/-- Structural helper for `mulTW` driven by `fuel` (`n + m ≤ fuel` suffices; falls back to
`mulBaseW` at `fuel = 0`). -/
def mulTWFuel (t2 t3 : Nat) : Nat → Array UInt64 → Nat → Nat → Nat → Nat → Nat → Nat → Array UInt64
  | 0, w, d, a, b, n, m, _ => mulBaseW w d a n b m
  | fuel + 1, w, d, a, b, n, m, s =>
    if n < m || m < 2 || m < t2 then mulBaseW w d a n b m
    else if t3 ≤ m && 2 * ((n + 2) / 3) < m && s + 13 * ((n + 2) / 3) + 13 ≤ w.size then
      let k := (n + 2) / 3
      let K := k + 1
      let p := 2 * k + 2
      let r := s + 7 * K
      let w := mulTWFuel t2 t3 fuel w d a b k k s
      let w := mulTWFuel t2 t3 fuel w (d + 4 * k) (a + 2 * k) (b + 2 * k) (n - 2 * k) (m - 2 * k) s
      let w := toomEval w a k (n - 2 * k) s (s + 2 * K) (s + 4 * K) (s + 6 * K)
      let w := toomEval w b k (m - 2 * k) (s + K) (s + 3 * K) (s + 5 * K) (s + 6 * K)
      let w := mulTWFuel t2 t3 fuel w r s (s + K) K K (r + 3 * p)
      let w := mulTWFuel t2 t3 fuel w (r + p) (s + 2 * K) (s + 3 * K) K K (r + 3 * p)
      let w := mulTWFuel t2 t3 fuel w (r + 2 * p) (s + 4 * K) (s + 5 * K) K K (r + 3 * p)
      let w := toomInterp w d k (n - 2 * k + (m - 2 * k)) r s (s + p + 1)
      toomCombine w d n m k r (s + p + 1)
    else if (n + 1) / 2 < m then
      if s + 4 * ((n + 1) / 2) + 1 ≤ w.size then
        let h := (n + 1) / 2
        let w := mulTWFuel t2 t3 fuel w d a b h h s
        let w := mulTWFuel t2 t3 fuel w (d + 2 * h) (a + h) (b + h) (n - h) (m - h) s
        let w := karaDiffs w a b h (n - h) (m - h) s
        let w := mulTWFuel t2 t3 fuel w (s + 2 * h + 1) s (s + h) h h (s + 4 * h + 1)
        karaCombine w d a b n m s
      else mulBaseW w d a n b m
    else
      if s + 2 * m ≤ w.size then
        let w := if m ≤ n - m then mulTWFuel t2 t3 fuel w (d + m) (a + m) b (n - m) m s
          else mulTWFuel t2 t3 fuel w (d + m) b (a + m) m (n - m) s
        let w := mulTWFuel t2 t3 fuel w s a b m m (s + 2 * m)
        blockCombine w d n m s
      else mulBaseW w d a n b m

/-- **Toom-3 (and Karatsuba) product in a work buffer**: `w[d, n + m) := w[a, n) * w[b, m)`, scratch
`w[s, …)`. -/
def mulTW (t2 t3 : Nat) (w : Array UInt64) (d a b n m s : Nat) : Array UInt64 :=
  mulTWFuel t2 t3 (n + m) w d a b n m s

end IxMP.Mpn

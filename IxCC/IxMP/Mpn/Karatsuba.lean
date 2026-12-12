import IxMP.Mpn.Work

/-!
# Karatsuba multiplication in one work buffer (`IxMP.Mpn.Karatsuba`)

`mulKW thr w d a b n m s`: `w[d, n + m) := w[a, n) * w[b, m)`, in place in the work buffer `w`
(`IxMP.Mpn.Work`), with `w[s, w.size)` as scratch. Value in `IxMP.Mpn.Proof.Karatsuba`, for every
threshold `thr`.

**The algorithm** (subtractive Karatsuba, Knuth TAOCP vol. 2 §4.3.3; Brent and Zimmermann, *Modern
Computer Arithmetic*, §1.3.2). With `h = ⌈n/2⌉ < m ≤ n`, `a = a₀ + B^h a₁`, `b = b₀ + B^h b₁`
(`B = 2^64`; `a₀`, `b₀` of `h` limbs, `a₁` of `n - h`, `b₁` of `m - h`):

  `a b = z₀ + B^h (a₀ b₁ + a₁ b₀) + B^{2h} z₂`, `z₀ = a₀ b₀`, `z₂ = a₁ b₁`,
  `a₀ b₁ + a₁ b₀ = z₀ + z₂ ∓ |a₀ - a₁| |b₀ - b₁|` (`-` when `a₀ - a₁` and `b₀ - b₁` have one sign).

`z₀` goes to `w[d, 2h)`, `z₂` to `w[d + 2h, n + m - 2h)`; the differences to `w[s, h)`, `w[s + h, h)`
(`karaDiffs`); their product `M` to `w[s + 2h + 1, 2h)`; `t = z₀ + z₂ ∓ M` to `w[s, 2h + 1)`, then
the low `n + 1` limbs of `t` are added at `w[d + h, …)` (`karaCombine`). The signs are tested
(`ltUnW`) before the subtractions, so no signed value is ever stored. The node needs `4h + 1` limbs
of scratch, plus its sub-products'.

**Unbalanced operands** (`m ≤ ⌈n/2⌉`): split the longer operand at `m`, `a = a_lo + B^m a_hi`;
`a_hi b` (recursively, the longer operand first) straight into `w[d + m, n)`, then `a_lo b`
(`m × m`) into scratch, its low half copied and its high half added in place (`blockCombine`). So
every `n × m` product is covered.

**Thresholds and termination.** Below `max thr 2` limbs in the shorter operand, or when `n < m`,
the schoolbook product (`mulBaseW`). The recursion terminates on `n + m`, which does not mention
`thr`; every value of `thr` is correct (`thr = 0` runs Karatsuba down to two limbs). When the scratch
left in `w` is too short for a node, the node falls back to the schoolbook product, which needs
none, so the value theorem has no hypothesis on the scratch size.
-/

set_option autoImplicit false

namespace IxMP.Mpn

/-- The differences of a Karatsuba node: `w[s, h) := |a₀ - a₁|`, `w[s + h, h) := |b₀ - b₁|`, for
`a₀ = w[a, h)`, `a₁ = w[a + h, la)`, `b₀ = w[b, h)`, `b₁ = w[b + h, lb)`. -/
def karaDiffs (w : Array UInt64) (a b h la lb s : Nat) : Array UInt64 :=
  let w := absDiffW w s a h (a + h) la (ltUnW w a h (a + h) la)
  absDiffW w (s + h) b h (b + h) lb (ltUnW w b h (b + h) lb)

/-- The middle term of a Karatsuba node, with `z₀` in `w[d, 2h)`, `z₂` in `w[d + 2h, la + lb)` and
`M` in `w[s + 2h + 1, 2h)`: `t := z₀ + z₂` into `w[s, 2h + 1)` (`addW` on the low `la + lb` limbs,
`addCW` on the rest), `t := t ∓ M` (the sign from the operands again), then `w[d + h, n + m - h) += t`
(its low `n + 1` limbs). -/
def karaCombine (w : Array UInt64) (d a b n m s : Nat) : Array UInt64 :=
  let h := (n + 1) / 2
  let l := n - h + (m - h)
  let w := addW w s d (d + 2 * h) (d + l) 0
  let w := if hc : s + l < w.size then addCW w (s + l) (d + l) (d + 2 * h) w[s + l] else w
  let w := if ltUnW w a h (a + h) (n - h) == ltUnW w b h (b + h) (m - h) then
      subInW w s (s + 2 * h + 1) (s + 4 * h + 1) (s + 2 * h + 1) 0
    else addInW w s (s + 2 * h + 1) (s + 4 * h + 1) (s + 2 * h + 1) 0
  addInW w (d + h) s (s + n + 1) (d + n + m) 0

/-- The end of an unbalanced split, with `a_hi b` in `w[d + m, n)` and `a_lo b` in `w[s, 2m)`:
`w[d, m) := w[s, m)`, `w[d + m, n) += w[s + m, m)`. -/
def blockCombine (w : Array UInt64) (d n m s : Nat) : Array UInt64 :=
  addInW (copyW w d s (s + m)) (d + m) (s + m) (s + 2 * m) (d + n + m) 0

/-- **Karatsuba product in a work buffer**: `w[d, n + m) := w[a, n) * w[b, m)`, scratch `w[s, …)`. -/
def mulKW (thr : Nat) (w : Array UInt64) (d a b n m s : Nat) : Array UInt64 :=
  if n < m || m < 2 || m < thr then mulBaseW w d a n b m
  else if (n + 1) / 2 < m then
    if s + 4 * ((n + 1) / 2) + 1 ≤ w.size then
      let h := (n + 1) / 2
      let w := mulKW thr w d a b h h s
      let w := mulKW thr w (d + 2 * h) (a + h) (b + h) (n - h) (m - h) s
      let w := karaDiffs w a b h (n - h) (m - h) s
      let w := mulKW thr w (s + 2 * h + 1) s (s + h) h h (s + 4 * h + 1)
      karaCombine w d a b n m s
    else mulBaseW w d a n b m
  else
    if s + 2 * m ≤ w.size then
      let w := if m ≤ n - m then mulKW thr w (d + m) (a + m) b (n - m) m s
        else mulKW thr w (d + m) b (a + m) m (n - m) s
      let w := mulKW thr w s a b m m (s + 2 * m)
      blockCombine w d n m s
    else mulBaseW w d a n b m
termination_by n + m
decreasing_by
  all_goals
    try (have hb := ‹¬((_ || _) = true)›; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hb)
  all_goals omega

end IxMP.Mpn

/-!
# Comparison kernel (`IxMP.Mpn.Cmp`)

`cmpN a aOff b bOff n` compares two windows of `n` limbs from the most significant limb down and stops
at the first limb that differs. Its value is stated in `IxMP.Mpn.Proof.Cmp`:
`cmpN … = compare (natOfWindow a aOff n) (natOfWindow b bOff n)`.

Code shape as in `IxMP.Mpn.Add` (proof-indexed loads, unsigned compares on the loaded limbs). `cmpN`
peels the top limb (so unequal operands exit after one limb) and then scans equal prefixes four limbs
at a time via XOR-OR (`cmpNLoop4`), falling back to `cmpNLoop` on the first differing block or tail.
-/

set_option autoImplicit false

namespace IxMP.Mpn

/-- Compare limbs `k - 1` down to `0` of the windows `a[aOff, n)` and `b[bOff, n)`. -/
def cmpNLoop (a : Array UInt64) (aOff : Nat) (b : Array UInt64) (bOff n : Nat)
    (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size) : (k : Nat) → k ≤ n → Ordering
  | 0, _ => .eq
  | k + 1, hk =>
    let x := a[aOff + k]'(by omega)
    let y := b[bOff + k]'(by omega)
    if x = y then cmpNLoop a aOff b bOff n ha hb k (by omega)
    else if x < y then .lt
    else .gt

/-- Compare limbs `k - 1` down to `0` four limbs at a time while equal (via XOR-OR), falling back
to `cmpNLoop` on the first differing 4-limb block or the `< 4` tail. -/
def cmpNLoop4 (a : Array UInt64) (aOff : Nat) (b : Array UInt64) (bOff n : Nat)
    (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size) (k : Nat) (hk : k ≤ n) : Ordering :=
  if h4 : 4 ≤ k then
    let x3 := a[aOff + (k - 1)]'(by omega)
    let y3 := b[bOff + (k - 1)]'(by omega)
    let d3 := x3 ^^^ y3
    let x2 := a[aOff + (k - 2)]'(by omega)
    let y2 := b[bOff + (k - 2)]'(by omega)
    let d2 := d3 ||| (x2 ^^^ y2)
    let x1 := a[aOff + (k - 3)]'(by omega)
    let y1 := b[bOff + (k - 3)]'(by omega)
    let d1 := d2 ||| (x1 ^^^ y1)
    let x0 := a[aOff + (k - 4)]'(by omega)
    let y0 := b[bOff + (k - 4)]'(by omega)
    let d0 := d1 ||| (x0 ^^^ y0)
    if d0 = 0 then cmpNLoop4 a aOff b bOff n ha hb (k - 4) (by omega)
    else cmpNLoop a aOff b bOff n ha hb k hk
  else cmpNLoop a aOff b bOff n ha hb k hk
termination_by k

/-- **`cmpN`**: compare the windows `a[aOff, n)` and `b[bOff, n)` as numbers. -/
def cmpN (a : Array UInt64) (aOff : Nat) (b : Array UInt64) (bOff n : Nat)
    (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size) : Ordering :=
  match n, ha, hb with
  | 0, _, _ => .eq
  | k + 1, ha, hb =>
    let x := a[aOff + k]'(by omega)
    let y := b[bOff + k]'(by omega)
    if x = y then cmpNLoop4 a aOff b bOff (k + 1) ha hb k (by omega)
    else if x < y then .lt
    else .gt

end IxMP.Mpn

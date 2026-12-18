import IxMP.Nat.Basic
import IxMP.Nat.Add
import IxMP.Nat.Div
import IxMP.Nat.MulFast
import IxMP.Mpn.Proof.Div

/-!
# Decimal printing (`IxMP.Nat.Decimal`)

`toDecimal x`: the decimal digits of `x`, most significant first, as `Nat.repr` prints them
(`IxMP.Natural.toDecimal_eq_repr`, in `IxMP.Nat.Proof.Decimal`). Up to `decTopBase` limbs (and at the
leaves of the divide-and-conquer below), the value is cut into base-`10^19` chunks by repeated in-place
division of a copy of the limbs by `10^19` (`IxMP.Mpn.divRem1NLoop` with a single precomputed
reciprocal `v = Mpn.recip chunk`: `10^19` is normalized, `2^63 ≤ 10^19 < 2^64`); each chunk below the
top one prints as exactly 19 digits (`padDigitsFast`), the top one without leading zeros
(`wordDigitsFast`). Above `decTopBase`, `toDecimalChars` builds a single flat `Array UInt64` power
table (`buildPowTable`: `P_k = 10^(19·2^k)` packed into `2^k` limbs at offset `2^k - 1`, zero
constructors holding limb arrays, rule R2) once and splits top-down (`decTopT`, `decPadT`). The
digits are built as a list from the least significant end, so each chunk is prepended once.

`decLoop` runs at most `2 len + 2` steps (`decLoopF`, well-founded on that bound: no correctness theorem
in the termination argument, rule R15); `decLoop_decreasing` (each division lowers the window's value) is
kept as a lemma.
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

/-- `10^19`, the largest power of ten in a limb; normalized (`2^63 ≤ 10^19`). -/
def chunk : UInt64 := 10000000000000000000

theorem chunk_toNat : chunk.toNat = 10 ^ 19 := rfl

/-- The length of `a[0, len)` without its most significant zero limbs. -/
def trimLen (a : Array UInt64) : Nat → Nat
  | 0 => 0
  | len + 1 =>
    if h : len < a.size then
      if a[len] = 0 then trimLen a len else len + 1
    else trimLen a len

/-- `trimLen` keeps the value and leaves a non-zero top limb. -/
theorem trimLen_spec (a : Array UInt64) : ∀ len : Nat,
    trimLen a len ≤ len ∧ natOfWindow a 0 (trimLen a len) = natOfWindow a 0 len ∧
    (trimLen a len = 0 ∨ limbAt a (trimLen a len - 1) ≠ 0)
  | 0 => ⟨Nat.le_refl 0, rfl, Or.inl rfl⟩
  | len + 1 => by
    obtain ⟨ih1, ih2, ih3⟩ := trimLen_spec a len
    have hv := natOfWindow_succ_high a 0 len
    rw [Nat.zero_add] at hv
    by_cases h : len < a.size
    · by_cases h0 : a[len] = 0
      · have hz : limbAt a len = 0 := by rw [limbAt_of_lt h]; exact h0
        rw [trimLen, dite_eq_left h, ite_eq_left h0]
        refine ⟨by omega, ?_, ih3⟩
        rw [ih2, hv, hz, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]
      · rw [trimLen, dite_eq_left h, ite_eq_right h0]
        refine ⟨Nat.le_refl _, rfl, Or.inr ?_⟩
        rw [Nat.add_sub_cancel, limbAt_of_lt h]
        exact h0
    · have hz : limbAt a len = 0 := limbAt_of_le (by omega)
      rw [trimLen, dite_eq_right h]
      refine ⟨by omega, ?_, ih3⟩
      rw [ih2, hv, hz, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]

/-- A window of `n ≥ 2` limbs with a non-zero top limb is at least `2^64`. -/
theorem base_le_natOfWindow (a : Array UInt64) (n : Nat) (h1 : 2 ≤ n)
    (htop : limbAt a (n - 1) ≠ 0) : 2 ^ 64 ≤ natOfWindow a 0 n := by
  have hv := natOfWindow_succ_high a 0 (n - 1)
  rw [Nat.zero_add, Nat.sub_add_cancel (by omega : 1 ≤ n)] at hv
  have hl : 1 ≤ (limbAt a (n - 1)).toNat := by
    have : (limbAt a (n - 1)).toNat ≠ 0 := fun h => htop (UInt64.toNat_inj.mp (by rw [h]; rfl))
    omega
  have hp : 2 ^ 64 ≤ (2 ^ 64) ^ (n - 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 ^ 64 by decide) (show 1 ≤ n - 1 by omega)
    rwa [Nat.pow_one] at this
  have hm := Nat.mul_le_mul hp hl
  omega

/-- Each division by `10^19` lowers the value of the trimmed window. -/
theorem decLoop_decreasing (buf : Array UInt64) (len : Nat) (h1 : ¬ trimLen buf len ≤ 1)
    (hs : trimLen buf len < buf.size) :
    natOfWindow (Mpn.divRem1N buf (trimLen buf len) chunk) 0 (trimLen buf len) <
      natOfWindow buf 0 len := by
  obtain ⟨-, ht2, ht3⟩ := trimLen_spec buf len
  have htop : limbAt buf (trimLen buf len - 1) ≠ 0 := by
    rcases ht3 with h | h
    · omega
    · exact h
  have hV := base_le_natOfWindow buf (trimLen buf len) (by omega) htop
  obtain ⟨-, -, hq, -⟩ := Mpn.divRem1N_spec buf (trimLen buf len) chunk
    (by rw [chunk_toNat]; decide) hs
  rw [chunk_toNat] at hq
  rw [← ht2]
  generalize natOfWindow (Mpn.divRem1N buf (trimLen buf len) chunk) 0 (trimLen buf len) = q at hq ⊢
  generalize natOfWindow buf 0 (trimLen buf len) = V at hq hV ⊢
  omega

/-- The decimal digits of the word `w` (no leading zero; `0` prints as `0`), prepended to `acc`. -/
def wordDigits (w : UInt64) (acc : List Char) : List Char :=
  if h : w < 10 then Nat.digitChar w.toNat :: acc
  else wordDigits (w / 10) (Nat.digitChar (w % 10).toNat :: acc)
termination_by w.toNat
decreasing_by
  have h' : ¬ w.toNat < 10 := fun h2 => h (UInt64.lt_iff_toNat_lt.mpr h2)
  rw [UInt64.toNat_div]
  show w.toNat / 10 < w.toNat
  omega

/-- The `k` low decimal digits of `x`, with leading zeros, prepended to `acc`. -/
def padDigits : Nat → UInt64 → List Char → List Char
  | 0, _, acc => acc
  | k + 1, x, acc => padDigits k (x / 10) (Nat.digitChar (x % 10).toNat :: acc)

/-- Magic multiplier `⌈2^67 / 10⌉ = 0xCCCCCCCCCCCCCCCD`, built from 32-bit halves so no `Nat`
literal is at or above `2^63`. -/
@[inline] def div10Magic : UInt64 :=
  ((3435973836 : UInt64) <<< 32) ||| 3435973837

/-- Exact `x / 10` on any `UInt64` using `div10Magic` (one `mul` + `shr`, zero hardware `DIV`). -/
@[inline] def div10 (x : UInt64) : UInt64 :=
  (IxMP.Word.mulWideHi x div10Magic) >>> 3

/-- Branchless ASCII decimal digit `'0' + (d &&& 15)` (valid for every `d`, equals
`Nat.digitChar d.toNat` for `d < 10`; replaces the 16-way `Nat.digitChar` branch tree). -/
@[inline] def decChar (d : UInt64) : Char :=
  ⟨48 + (d.toUInt32 &&& 15), by
    have h : (d.toUInt32 &&& 15).toNat < 16 := by
      rw [UInt32.toNat_and]
      have h15 : (15 : UInt32).toNat = 2 ^ 4 - 1 := rfl
      rw [h15, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have h48 : (48 + (d.toUInt32 &&& 15)).toNat < 0xd800 := by
      rw [UInt32.toNat_add]
      have : (48 : UInt32).toNat = 48 := rfl
      omega
    exact Or.inl h48⟩

/-- Fast `k` low decimal digits of `x` with leading zeros: uses `div10` (zero hardware `DIV`s) and
branchless `decChar`. -/
def padDigitsFast : Nat → UInt64 → List Char → List Char
  | 0, _, acc => acc
  | k + 1, x, acc =>
    let q := div10 x
    let rem := x - q * 10
    padDigitsFast k q (decChar rem :: acc)

/-- Fast decimal digits of a word `w` (no leading zero) using `div10` and `decChar`; fuel `20`
covers every `UInt64` (`2^64 < 10^20`). -/
def wordDigitsFast : Nat → UInt64 → List Char → List Char
  | 0, w, acc => decChar w :: acc
  | k + 1, w, acc =>
    if w < 10 then decChar w :: acc
    else
      let q := div10 w
      let rem := w - q * 10
      wordDigitsFast k q (decChar rem :: acc)

/-- Prepend `k` zero characters `'0'` onto `acc`. -/
def padZeros : Nat → List Char → List Char
  | 0, acc => acc
  | k + 1, acc => padZeros k ('0' :: acc)

/-- `decLoopV`: `decLoopF` using a precomputed reciprocal `v = Mpn.recip chunk` so `recip` is
computed once rather than per chunk. No `UInt64` crosses a join (rule R1). -/
def decLoopV (fuel : Nat) (buf : Array UInt64) (len : Nat) (v : UInt64) (acc : List Char) :
    List Char :=
  if hf : fuel = 0 then wordDigitsFast 20 0 acc
  else
    let n := trimLen buf len
    if h1 : n ≤ 1 then
      if h0 : 0 < n then
        if hb : 0 < buf.size then wordDigitsFast 20 buf[0] acc
        else wordDigitsFast 20 0 acc
      else wordDigitsFast 20 0 acc
    else if hs : n < buf.size then
      let q := Mpn.divRem1NLoop buf chunk v n 0
      if h : 0 < q.size then
        let r := q[q.size - 1]
        decLoopV (fuel - 1) q n v (padDigitsFast 19 r acc)
      else decLoopV (fuel - 1) q n v (padDigitsFast 19 0 acc)
    else acc
termination_by fuel

/-- `decLoop` with a bound `fuel` on its steps (well-founded on `fuel`), so its termination refers to no
correctness theorem (rule R15). `decLoop` passes `2 len + 2`, which `decLoop_eq` proves enough (each step
divides the value by `10^19 > 2^63`); the case `0` (`wordDigits 0`) is never reached. -/
def decLoopF (fuel : Nat) (buf : Array UInt64) (len : Nat) (acc : List Char) : List Char :=
  decLoopV fuel buf len (Mpn.recip chunk) acc

/-- The decimal digits of `buf[0, len)`, prepended to `acc`, for `len < buf.size` (the last limb of
`buf` is scratch for the remainders). -/
def decLoop (buf : Array UInt64) (len : Nat) (acc : List Char) : List Char :=
  decLoopF (2 * len + 2) buf len acc

/-! ## Divide and conquer

Above `decTopBase` limbs the value is split by `P_k = 10^(19·2^k)` (`buildPowTable` computes each
`P_k` once by squaring `10^19` and packs them into a single flat `Array UInt64` — zero constructors
holding a limb array, rule R2): `x = q P_k + r` by one division (`divModFast`), the digits of `q`
(no leading zeros, `decTopT`) before the `19·2^k` digits of `r` (with leading zeros, `decPadT`),
each half split again by `P_(k-1)`. At `decPadBase` and below, `padLoopV` prints a fixed number of
chunks by repeated trimmed division with the precomputed reciprocal `v = Mpn.recip chunk`. -/

/-- `2^k`, by doubling. -/
def chunkCount : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * chunkCount k

/-- `10^(19·2^k)`: `10^19` squared `k` times. -/
def chunkPow : Nat → Natural
  | 0 => ofLimbs ((Array.emptyWithCapacity 1).push chunk)
  | k + 1 => sqrFast (chunkPow k)

/-- Pack `m` consecutive powers `P_j, …, P_{j+m-1}` into a flat `Array UInt64`, each `P_i`
occupying `w = 2^i` limbs at offset `2^i - 1` (zero-padded via `zeroPush` with computed zero,
rule R5). Zero constructors hold a limb array (rule R2). -/
def buildPowTableLoop : Nat → Nat → Natural → Array UInt64 → Array UInt64
  | 0, _, _, acc => acc
  | m + 1, w, cur, acc =>
    let z : UInt64 := UInt64.ofNat w - UInt64.ofNat w
    let acc := appendFrom acc cur.limbs 0
    let acc := zeroPush acc z (w - cur.limbs.size)
    if m = 0 then acc else buildPowTableLoop m (2 * w) (sqrFast cur) acc

/-- Build the flat `Array UInt64` power table holding `P_0, …, P_{lv - 1}` in `2^lv - 1` limbs
using `lv - 1` calls to `sqrFast`. -/
def buildPowTable (lv : Nat) : Array UInt64 :=
  let cap := chunkCount lv - 1
  let p0 := ofLimbs ((Array.emptyWithCapacity 1).push chunk)
  buildPowTableLoop lv 1 p0 (Array.emptyWithCapacity cap)

/-- Read power `P_k = 10^(19·2^k)` from the flat power table `tab` (`2^k` limbs at offset `2^k - 1`). -/
def getPow (tab : Array UInt64) (k : Nat) : Natural :=
  let w := chunkCount k
  let off := w - 1
  ofLimbs (takeLimbsLoop (Array.emptyWithCapacity w) tab off (off + w))

/-- `padLoopV`: print `19 c` decimal digits of `buf[0, len)` with leading zeros using precomputed
reciprocal `v = Mpn.recip chunk`, trimming `len` at each step and short-circuiting once zero. -/
def padLoopV (buf : Array UInt64) (len c : Nat) (v : UInt64) (acc : List Char) : List Char :=
  if hc : c = 0 then acc
  else
    let n := trimLen buf len
    if h0 : n = 0 then padZeros (19 * c) acc
    else if hs : n < buf.size then
      let q := Mpn.divRem1NLoop buf chunk v n 0
      if h : 0 < q.size then
        let r := q[q.size - 1]
        padLoopV q n (c - 1) v (padDigitsFast 19 r acc)
      else padLoopV q n (c - 1) v (padDigitsFast 19 0 acc)
    else acc
termination_by c

/-- The `19 c` decimal digits of `buf[0, len)` with leading zeros (the value taken modulo `10^(19 c)`),
prepended to `acc`, for `len < buf.size` (the last limb of `buf` is scratch for the remainders). -/
def padLoop (buf : Array UInt64) (len : Nat) (c : Nat) (acc : List Char) : List Char :=
  padLoopV buf len c (Mpn.recip chunk) acc

/-- The level at and below which `decPad` prints by `padLoop` (`2^3` chunks). -/
def decPadBase : Nat := 3

/-- The size (in limbs) at and below which `decTop` prints by `decLoop`. -/
def decTopBase : Nat := 16

/-- The `19·2^k` decimal digits of `x` with leading zeros (`x` modulo `10^(19·2^k)`), prepended to
`acc`, using the flat precomputed power table `tab` and reciprocal `v`. -/
def decPadT (k : Nat) (tab : Array UInt64) (v : UInt64) (x : Natural) (acc : List Char) :
    List Char :=
  if hk : k = 0 then padLoopV (x.limbs.push 0) x.limbs.size 1 v acc
  else if k ≤ decPadBase then padLoopV (x.limbs.push 0) x.limbs.size (chunkCount k) v acc
  else
    let qr := divModFast x (getPow tab (k - 1))
    decPadT (k - 1) tab v qr.q (decPadT (k - 1) tab v qr.r acc)
termination_by k

/-- The decimal digits of `x` (no leading zeros), prepended to `acc`, using the flat precomputed
power table `tab` and reciprocal `v`. -/
def decTopT (k : Nat) (tab : Array UInt64) (v : UInt64) (x : Natural) (acc : List Char) :
    List Char :=
  if hk : k = 0 then decLoopV (2 * x.limbs.size + 2) (x.limbs.push 0) x.limbs.size v acc
  else if x.limbs.size ≤ decTopBase then
    decLoopV (2 * x.limbs.size + 2) (x.limbs.push 0) x.limbs.size v acc
  else
    let qr := divModFast x (getPow tab (k - 1))
    if qr.q.limbs.size = 0 then decTopT (k - 1) tab v qr.r acc
    else decTopT (k - 1) tab v qr.q (decPadT (k - 1) tab v qr.r acc)
termination_by k

/-- The `19·2^k` decimal digits of `x` with leading zeros (`x` modulo `10^(19·2^k)`), prepended to
`acc`. -/
def decPad (k : Nat) (x : Natural) (acc : List Char) : List Char :=
  if hk : k = 0 then padLoop (x.limbs.push 0) x.limbs.size 1 acc
  else if k ≤ decPadBase then padLoop (x.limbs.push 0) x.limbs.size (chunkCount k) acc
  else
    let p := divMod x (chunkPow (k - 1))
    decPad (k - 1) p.1 (decPad (k - 1) p.2 acc)
termination_by k

/-- The decimal digits of `x` (no leading zeros), prepended to `acc`; `k` is the split level (every
`k` is correct; the work is least when `x < P_k^2`). -/
def decTop (k : Nat) (x : Natural) (acc : List Char) : List Char :=
  if hk : k = 0 then decLoop (x.limbs.push 0) x.limbs.size acc
  else if x.limbs.size ≤ decTopBase then decLoop (x.limbs.push 0) x.limbs.size acc
  else
    let p := divMod x (chunkPow (k - 1))
    if p.1.limbs.size = 0 then decTop (k - 1) p.2 acc
    else decTop (k - 1) p.1 (decPad (k - 1) p.2 acc)
termination_by k

/-- The first split level for `n` limbs: the least `k ≤ f` with `n + c / 32 ≤ 2 c`, `c = 2^k` (so that
`x < P_k^2`, `P_k` having about `0.987 · 2^k` limbs). -/
def decLevel (n : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, c => if n + c / 32 ≤ 2 * c then 0 else decLevel n f (2 * c) + 1

/-- **The decimal digits** of `x`, most significant first (`Nat.toDigits 10 x.toNat`). -/
def toDecimalChars (x : Natural) : List Char :=
  if h1 : x.limbs.size ≤ 1 then
    if h0 : 0 < x.limbs.size then wordDigitsFast 20 x.limbs[0] []
    else wordDigitsFast 20 0 []
  else
    let v := Mpn.recip chunk
    if x.limbs.size ≤ decTopBase then
      decLoopV (2 * x.limbs.size + 2) (x.limbs.push 0) x.limbs.size v []
    else
      let lv := decLevel x.limbs.size 64 1 + 1
      let tab := buildPowTable lv
      decTopT lv tab v x []

/-! ## Direct-`ByteArray` decimal formatting (`10^9`-split `div100` + zero-copy window splits)

Formats right-to-left in place into a single pre-sized `ByteArray` initialized with ASCII `'0'`
(`48 : UInt8`), eliminating `List Char` heap-cons allocation and `String.ofList`. Each 19-digit
chunk is split by `10^9` (`div1e9`) into two independent 9-digit halves formatted in parallel via
32-bit `div100Small` pairs, and D&C splits below `bzThreshold` read directly from the flat power
table slice (`divModPow`) without allocating a temporary `getPow` copy. -/

/-- Magic multiplier `⌈2^84 / 5^9⌉ = 9903520314283042200`, built from 32-bit halves so no `Nat`
literal is at or above `2^63`. -/
@[inline] def div1e9Magic : UInt64 :=
  ((2305843009 : UInt64) <<< 32) ||| 917808536

/-- Exact `x / 10^9` on any `UInt64` (`(x >>> 9) / 5^9`), zero hardware `DIV`. -/
@[inline] def div1e9 (x : UInt64) : UInt64 :=
  (IxMP.Word.mulWideHi (x >>> 9) div1e9Magic) >>> 20

/-- Exact `x / 100` for `x < 10^9` using a single 64-bit multiply by `⌈2^37 / 100⌉` and shift. -/
@[inline] def div100Small (x : UInt64) : UInt64 :=
  (x * 1374389535) >>> 37

/-- Exact `x / 10` for `x < 100` using a single multiply by `⌈2^11 / 10⌉` and shift. -/
@[inline] def div10Small (x : UInt64) : UInt64 :=
  (x * 205) >>> 11

/-- Branchless ASCII decimal digit byte `'0' + (d &&& 15)` (always in `[48, 63] ⊂ [0, 128)`). -/
@[inline] def decByte (d : UInt64) : UInt8 :=
  (48 + (d &&& 15)).toUInt8

theorem ba_size_set (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) :
    (b.set i v h).size = b.size := by
  cases b; exact Array.size_set ..

/-- Write a 2-digit value `p < 100` as two ASCII bytes at `out[i]` and `out[i + 1]`. -/
@[inline] def writePairB (out : ByteArray) (i : Nat) (h : i + 1 < out.size) (p : UInt64) :
    ByteArray :=
  let t := div10Small p
  let u := p - t * 10
  let out := out.set i (decByte t) (by omega)
  out.set (i + 1) (decByte u) (by rw [ba_size_set]; exact h)

theorem size_writePairB (out : ByteArray) (i : Nat) (h : i + 1 < out.size) (p : UInt64) :
    (writePairB out i h p).size = out.size := by
  unfold writePairB
  rw [ba_size_set, ba_size_set]

/-- Write the 19 decimal digits of `r < 10^19` into `out[pos - 19 ..< pos)` by splitting at `10^9`
and extracting the two 9-digit halves in parallel via `div100Small` pairs. -/
def writeChunk19B (out : ByteArray) (pos : Nat) (r : UInt64)
    (hlo : 19 ≤ pos) (hhi : pos ≤ out.size) : ByteArray :=
  let hi := div1e9 r
  let lo0 := r - hi * 1000000000
  let d18 := div1e9 hi
  let mid0 := hi - d18 * 1000000000
  let lo1 := div100Small lo0
  let mid1 := div100Small mid0
  let pLo0 := lo0 - lo1 * 100
  let pMid0 := mid0 - mid1 * 100
  let lo2 := div100Small lo1
  let mid2 := div100Small mid1
  let pLo1 := lo1 - lo2 * 100
  let pMid1 := mid1 - mid2 * 100
  let lo3 := div100Small lo2
  let mid3 := div100Small mid2
  let pLo2 := lo2 - lo3 * 100
  let pMid2 := mid2 - mid3 * 100
  let lo4 := div100Small lo3
  let mid4 := div100Small mid3
  let pLo3 := lo3 - lo4 * 100
  let pMid3 := mid3 - mid4 * 100
  let out := out.set (pos - 19) (decByte d18) (by omega)
  let out := out.set (pos - 18) (decByte mid4) (by rw [ba_size_set]; omega)
  let out := writePairB out (pos - 17) (by rw [ba_size_set, ba_size_set]; omega) pMid3
  let out := writePairB out (pos - 15) (by rw [size_writePairB, ba_size_set, ba_size_set]; omega) pMid2
  let out := writePairB out (pos - 13) (by rw [size_writePairB, size_writePairB, ba_size_set, ba_size_set]; omega) pMid1
  let out := writePairB out (pos - 11) (by rw [size_writePairB, size_writePairB, size_writePairB, ba_size_set, ba_size_set]; omega) pMid0
  let out := out.set (pos - 9) (decByte lo4) (by rw [size_writePairB, size_writePairB, size_writePairB, size_writePairB, ba_size_set, ba_size_set]; omega)
  let out := writePairB out (pos - 8) (by rw [ba_size_set, size_writePairB, size_writePairB, size_writePairB, size_writePairB, ba_size_set, ba_size_set]; omega) pLo3
  let out := writePairB out (pos - 6) (by rw [size_writePairB, ba_size_set, size_writePairB, size_writePairB, size_writePairB, size_writePairB, ba_size_set, ba_size_set]; omega) pLo2
  let out := writePairB out (pos - 4) (by rw [size_writePairB, size_writePairB, ba_size_set, size_writePairB, size_writePairB, size_writePairB, size_writePairB, ba_size_set, ba_size_set]; omega) pLo1
  writePairB out (pos - 2) (by rw [size_writePairB, size_writePairB, size_writePairB, ba_size_set, size_writePairB, size_writePairB, size_writePairB, size_writePairB, ba_size_set, ba_size_set]; omega) pLo0

theorem size_writeChunk19B (out : ByteArray) (pos : Nat) (r : UInt64)
    (hlo : 19 ≤ pos) (hhi : pos ≤ out.size) :
    (writeChunk19B out pos r hlo hhi).size = out.size := by
  unfold writeChunk19B
  simp only [size_writePairB, ba_size_set]

/-- Write the 20 decimal digits of any `UInt64` `w` (`w < 2^64 < 2 · 10^19`) into
`out[pos - 20 ..< pos)`. -/
def writeWordB (out : ByteArray) (pos : Nat) (w : UInt64)
    (hlo : 20 ≤ pos) (hhi : pos ≤ out.size) : ByteArray :=
  if chunk ≤ w then
    let out := out.set (pos - 20) (decByte 1) (by omega)
    writeChunk19B out pos (w - chunk) (by omega) (by rw [ba_size_set]; exact hhi)
  else
    let out := out.set (pos - 20) (decByte 0) (by omega)
    writeChunk19B out pos w (by omega) (by rw [ba_size_set]; exact hhi)

theorem size_writeWordB (out : ByteArray) (pos : Nat) (w : UInt64)
    (hlo : 20 ≤ pos) (hhi : pos ≤ out.size) :
    (writeWordB out pos w hlo hhi).size = out.size := by
  unfold writeWordB
  split <;> rw [size_writeChunk19B, ba_size_set]

/-- Append `n` ASCII `'0'` (`48 : UInt8`) bytes onto `out`. -/
def fillAsciiZero : Nat → ByteArray → ByteArray
  | 0, out => out
  | n + 1, out => fillAsciiZero n (out.push 48)

theorem size_fillAsciiZero : ∀ (n : Nat) (out : ByteArray),
    (fillAsciiZero n out).size = out.size + n
  | 0, out => by rw [fillAsciiZero, Nat.add_zero]
  | n + 1, out => by rw [fillAsciiZero, size_fillAsciiZero n, ByteArray.size_push]; omega

/-- Index of the first non-`'0'` byte in `b[i ..< b.size)`, or `b.size - 1` if all bytes are `'0'`. -/
def skipZeros (b : ByteArray) (i : Nat) : Nat :=
  if h : i + 1 < b.size then
    if b[i] = 48 then skipZeros b (i + 1) else i
  else i
termination_by b.size - i

/-- Trimmed length of a power-table window `tab[off ..< off + len)`. -/
def trimWindowLen (tab : Array UInt64) (off : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 =>
    if h : off + len < tab.size then
      if tab[off + len] = 0 then trimWindowLen tab off len else len + 1
    else trimWindowLen tab off len

/-- Left-shift `tab[off + i ..< off + len)` by `s < 64` bits (`sh = 63 - s`) directly into `dst`,
reading the power table in place without allocating an intermediate `getPow` copy. -/
def lshiftWindowLoop (dst tab : Array UInt64) (off len : Nat) (s sh : UInt64)
    (h : off + len ≤ tab.size) (i : Nat) (c : UInt64) : Array UInt64 :=
  if hi : i < len then
    let x := tab[off + i]'(by omega)
    let r := (x <<< s) + c
    let c' := (x >>> 1) >>> sh
    lshiftWindowLoop (dst.push r) tab off len s sh h (i + 1) c'
  else dst.push c
termination_by len - i

/-- Schoolbook long division of `a` by the slice `tab[off ..< off + len)` (`2 ≤ len`), avoiding
copying `tab[off ..< off + len)` before shifting. -/
def divModCoreWindow (a tab : Array UInt64) (off len : Nat)
    (hlen : 2 ≤ len) (h : off + len ≤ tab.size) : Array UInt64 :=
  let t := tab[off + len - 1]'(by omega)
  let s := IxMP.Word.clz t
  let sh := 63 - s
  let t2 := tab[off + len - 2]'(by omega)
  let lo := (t2 >>> 1) >>> sh
  let v := (t <<< s) + lo
  let bn := (lshiftWindowLoop (Array.emptyWithCapacity (len + 1)) tab off len s sh h 0 0).pop
  Mpn.divLoop (Mpn.lshiftPush a s) bn (Mpn.recip v) (a.size + 1 - len)

/-- Divide `x` by power `P_k` stored in `tab` at `[2^k - 1, 2^(k+1) - 1)`:
- O(1) zero-copy short-circuit when `x.limbs.size < len`;
- zero-`getPow`-copy windowed schoolbook division when `2 ≤ len < bzThreshold`;
- Burnikel-Ziegler `divModFast` when `bzThreshold ≤ len`. -/
def divModPow (x : Natural) (tab : Array UInt64) (k : Nat) : QR :=
  let w := chunkCount k
  let off := w - 1
  let len := trimWindowLen tab off w
  if x.limbs.size < len then
    ⟨ofLimbs (appendFrom (Array.emptyWithCapacity 0) x.limbs x.limbs.size), x⟩
  else if len < bzThreshold then
    if h2 : 2 ≤ len then
      if hsz : off + len ≤ tab.size then
        if x.limbs.size = 2 then
          let y := getPow tab k
          ⟨div22 x y, mod22 x y⟩
        else
          let wm := divModCoreWindow x.limbs tab off len h2 hsz
          let q := appendFrom (Array.emptyWithCapacity (x.limbs.size + 1 - len)) wm len
          let t := tab[off + len - 1]'(by omega)
          let s := IxMP.Word.clz t
          let r := Mpn.rshiftPush (popTo wm len) s
          ⟨ofLimbs q, ofLimbs r⟩
      else divModFast x (getPow tab k)
    else divModFast x (getPow tab k)
  else divModFast x (getPow tab k)

/-- Write `19 * c` decimal digits of `buf[0, len)` right-to-left into `out[pos - 19 * c ..< pos)`,
using `Mpn.divRem1NFast` and `writeChunk19B`. Leading zero chunks are a no-op because `out` is
pre-filled with `'0'`. -/
def padLoopB (buf : Array UInt64) (len c : Nat) (v : UInt64) (out : ByteArray) (pos : Nat) :
    ByteArray :=
  if hc : c = 0 then out
  else
    let n := trimLen buf len
    if h0 : n = 0 then out
    else if hs : n < buf.size then
      let q := Mpn.divRem1NFast buf chunk v n hs 0
      let r := if h : 0 < q.size then q[q.size - 1] else 0
      if hp1 : 19 ≤ pos then
        if hp2 : pos ≤ out.size then
          let out := writeChunk19B out pos r hp1 hp2
          padLoopB q n (c - 1) v out (pos - 19)
        else out
      else out
    else out
termination_by c

/-- Write the decimal digits of `buf[0, len)` right-aligned ending at `pos` in `out`, leaving
leading bytes as `'0'`. -/
def decLoopB (fuel : Nat) (buf : Array UInt64) (len : Nat) (v : UInt64) (out : ByteArray)
    (pos : Nat) : ByteArray :=
  if hf : fuel = 0 then out
  else
    let n := trimLen buf len
    if h1 : n ≤ 1 then
      if h0 : 0 < n then
        if hb : 0 < buf.size then
          if hp1 : 20 ≤ pos then
            if hp2 : pos ≤ out.size then writeWordB out pos buf[0] hp1 hp2
            else out
          else out
        else out
      else out
    else if hs : n < buf.size then
      let q := Mpn.divRem1NFast buf chunk v n hs 0
      let r := if h : 0 < q.size then q[q.size - 1] else 0
      if hp1 : 19 ≤ pos then
        if hp2 : pos ≤ out.size then
          let out := writeChunk19B out pos r hp1 hp2
          decLoopB (fuel - 1) q n v out (pos - 19)
        else out
      else out
    else out
termination_by fuel

/-- D&C fixed-width `19 · 2^k` digits of `x` written right-to-left into
`out[pos - 19 · 2^k ..< pos)`. Linearly threads `out` with no pair return (rule R2). -/
def decPadB (k : Nat) (tab : Array UInt64) (v : UInt64) (x : Natural) (out : ByteArray)
    (pos : Nat) : ByteArray :=
  if k = 0 then padLoopB (x.limbs.push 0) x.limbs.size 1 v out pos
  else if k ≤ decPadBase then padLoopB (x.limbs.push 0) x.limbs.size (chunkCount k) v out pos
  else
    let qr := divModPow x tab (k - 1)
    let half := 19 * chunkCount (k - 1)
    let out := decPadB (k - 1) tab v qr.r out pos
    if qr.q.limbs.size = 0 then out
    else decPadB (k - 1) tab v qr.q out (pos - half)
termination_by k

/-- D&C top-level decimal digits of `x` written right-aligned ending at `pos` in `out`. -/
def decTopB (k : Nat) (tab : Array UInt64) (v : UInt64) (x : Natural) (out : ByteArray)
    (pos : Nat) : ByteArray :=
  if k = 0 then decLoopB (2 * x.limbs.size + 2) (x.limbs.push 0) x.limbs.size v out pos
  else if x.limbs.size ≤ decTopBase then
    decLoopB (2 * x.limbs.size + 2) (x.limbs.push 0) x.limbs.size v out pos
  else
    let qr := divModPow x tab (k - 1)
    if qr.q.limbs.size = 0 then decTopB (k - 1) tab v qr.r out pos
    else
      let half := 19 * chunkCount (k - 1)
      let out := decPadB (k - 1) tab v qr.r out pos
      decTopB (k - 1) tab v qr.q out (pos - half)
termination_by k

/-- Direct-`ByteArray` decimal ASCII bytes of `x`, most significant first, with no leading zeros. -/
def toDecimalBytes (x : Natural) : ByteArray :=
  if h1 : x.limbs.size ≤ 1 then
    if h0 : 0 < x.limbs.size then
      let out := fillAsciiZero 20 (ByteArray.emptyWithCapacity 20)
      let out := writeWordB out 20 x.limbs[0] (by decide) (by rw [size_fillAsciiZero]; omega)
      out.extract (skipZeros out 0) out.size
    else (ByteArray.emptyWithCapacity 1).push 48
  else
    let cap := 20 * x.limbs.size + 20
    let out := fillAsciiZero cap (ByteArray.emptyWithCapacity cap)
    let v := Mpn.recip chunk
    let out :=
      if x.limbs.size ≤ decTopBase then
        decLoopB (2 * x.limbs.size + 2) (x.limbs.push 0) x.limbs.size v out cap
      else
        let lv := decLevel x.limbs.size 64 1 + 1
        let tab := buildPowTable lv
        decTopB lv tab v x out cap
    out.extract (skipZeros out 0) out.size

/-! ### 7-bit ASCII UTF-8 validity for `toDecimalBytes` -/

/-- Every byte in `b` is 7-bit ASCII (`< 128`). -/
def AllAscii (b : ByteArray) : Prop :=
  ∀ i (h : i < b.size), b[i].toNat < 128

private theorem decByte_lt_128 (d : UInt64) : (decByte d).toNat < 128 := by
  unfold decByte
  have h1 : (d &&& 15).toNat < 16 := by
    rw [UInt64.toNat_and]
    have h15 : (15 : UInt64).toNat = 2 ^ 4 - 1 := rfl
    rw [h15, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  rw [UInt64.toNat_toUInt8, UInt64.toNat_add]
  have h48 : (48 : UInt64).toNat = 48 := rfl
  rw [h48]
  omega

private theorem allAscii_set {b : ByteArray} {i : Nat} {v : UInt8} (h : i < b.size)
    (hb : AllAscii b) (hv : v.toNat < 128) : AllAscii (b.set i v h) := by
  intro j hj
  cases b with | mk data =>
  have hj' : j < (data.set i v h).size := hj
  show ((data.set i v h)[j]'hj').toNat < 128
  rw [Array.getElem_set]
  split
  · exact hv
  · exact hb j (by rw [Array.size_set] at hj'; exact hj')

private theorem allAscii_writePairB {out : ByteArray} {i : Nat} (h : i + 1 < out.size) (p : UInt64)
    (ho : AllAscii out) : AllAscii (writePairB out i h p) := by
  unfold writePairB
  exact allAscii_set _ (allAscii_set (by omega) ho (decByte_lt_128 _)) (decByte_lt_128 _)

private theorem allAscii_writeChunk19B {out : ByteArray} {pos : Nat} (r : UInt64)
    (hlo : 19 ≤ pos) (hhi : pos ≤ out.size) (ho : AllAscii out) :
    AllAscii (writeChunk19B out pos r hlo hhi) := by
  unfold writeChunk19B
  apply allAscii_writePairB
  apply allAscii_writePairB
  apply allAscii_writePairB
  apply allAscii_writePairB
  apply allAscii_set _ _ (decByte_lt_128 _)
  apply allAscii_writePairB
  apply allAscii_writePairB
  apply allAscii_writePairB
  apply allAscii_writePairB
  apply allAscii_set _ _ (decByte_lt_128 _)
  apply allAscii_set _ ho (decByte_lt_128 _)

private theorem allAscii_writeWordB {out : ByteArray} {pos : Nat} (w : UInt64)
    (hlo : 20 ≤ pos) (hhi : pos ≤ out.size) (ho : AllAscii out) :
    AllAscii (writeWordB out pos w hlo hhi) := by
  unfold writeWordB
  split <;> exact allAscii_writeChunk19B _ _ _ (allAscii_set _ ho (decByte_lt_128 _))

private theorem allAscii_push {b : ByteArray} {v : UInt8} (hb : AllAscii b) (hv : v.toNat < 128) :
    AllAscii (b.push v) := by
  intro j hj
  cases b with | mk data =>
  change (data.push v)[j].toNat < 128
  rw [Array.getElem_push]
  split
  · exact hb j ‹_›
  · exact hv

private theorem allAscii_fillAsciiZero : ∀ (n : Nat) (out : ByteArray),
    AllAscii out → AllAscii (fillAsciiZero n out)
  | 0, out, ho => ho
  | n + 1, out, ho => allAscii_fillAsciiZero n (out.push 48) (allAscii_push ho (by decide))

private theorem allAscii_extract {b : ByteArray} (start stop : Nat) (hb : AllAscii b) :
    AllAscii (b.extract start stop) := by
  intro i hi
  rw [ByteArray.getElem_extract]
  exact hb (start + i) (by have := ByteArray.size_extract (a := b) (b := start) (e := stop); omega)

private theorem allAscii_padLoopB (c : Nat) : ∀ (buf : Array UInt64) (len : Nat) (v : UInt64)
    (out : ByteArray) (pos : Nat), AllAscii out → AllAscii (padLoopB buf len c v out pos) := by
  induction c with
  | zero => intro _ _ _ out _ ho; rw [padLoopB, dite_eq_left rfl]; exact ho
  | succ c ih =>
    intro buf len v out pos ho
    rw [padLoopB, dite_eq_right (Nat.succ_ne_zero c)]
    dsimp only
    split
    · exact ho
    · split
      · split
        · split
          · exact ih _ _ v _ _ (allAscii_writeChunk19B _ _ _ ho)
          · exact ho
        · exact ho
      · exact ho

private theorem allAscii_decLoopB (fuel : Nat) : ∀ (buf : Array UInt64) (len : Nat) (v : UInt64)
    (out : ByteArray) (pos : Nat), AllAscii out → AllAscii (decLoopB fuel buf len v out pos) := by
  induction fuel with
  | zero => intro _ _ _ out _ ho; rw [decLoopB, dite_eq_left rfl]; exact ho
  | succ fuel ih =>
    intro buf len v out pos ho
    rw [decLoopB, dite_eq_right (Nat.succ_ne_zero fuel)]
    dsimp only
    split
    · split
      · split
        · split
          · split
            · exact allAscii_writeWordB _ _ _ ho
            · exact ho
          · exact ho
        · exact ho
      · exact ho
    · split
      · split
        · split
          · exact ih _ _ v _ _ (allAscii_writeChunk19B _ _ _ ho)
          · exact ho
        · exact ho
      · exact ho

private theorem allAscii_decPadB (k : Nat) : ∀ (tab : Array UInt64) (v : UInt64) (x : Natural)
    (out : ByteArray) (pos : Nat), AllAscii out → AllAscii (decPadB k tab v x out pos) := by
  induction k with
  | zero =>
    intro tab v x out pos ho
    rw [decPadB, ite_eq_left rfl]
    exact allAscii_padLoopB 1 _ _ v out pos ho
  | succ k ih =>
    intro tab v x out pos ho
    rw [decPadB, ite_eq_right (Nat.succ_ne_zero k)]
    split
    · exact allAscii_padLoopB _ _ _ v out pos ho
    · dsimp only
      simp only [Nat.add_sub_cancel]
      have ho1 := ih tab v (divModPow x tab k).r out pos ho
      split
      · exact ho1
      · exact ih tab v (divModPow x tab k).q _ _ ho1

private theorem allAscii_decTopB (k : Nat) : ∀ (tab : Array UInt64) (v : UInt64) (x : Natural)
    (out : ByteArray) (pos : Nat), AllAscii out → AllAscii (decTopB k tab v x out pos) := by
  induction k with
  | zero =>
    intro tab v x out pos ho
    rw [decTopB, ite_eq_left rfl]
    exact allAscii_decLoopB _ _ _ v out pos ho
  | succ k ih =>
    intro tab v x out pos ho
    rw [decTopB, ite_eq_right (Nat.succ_ne_zero k)]
    split
    · exact allAscii_decLoopB _ _ _ v out pos ho
    · dsimp only
      simp only [Nat.add_sub_cancel]
      split
      · exact ih tab v (divModPow x tab k).r out pos ho
      · exact ih tab v (divModPow x tab k).q _ _ (allAscii_decPadB k tab v (divModPow x tab k).r out pos ho)

theorem toDecimalBytes_allAscii (x : Natural) : AllAscii (toDecimalBytes x) := by
  unfold toDecimalBytes
  have hEmpty : AllAscii (ByteArray.emptyWithCapacity 1) := fun i hi => by
    have : (ByteArray.emptyWithCapacity 1).size = 0 := rfl; omega
  have hEmpty20 : AllAscii (ByteArray.emptyWithCapacity 20) := fun i hi => by
    have : (ByteArray.emptyWithCapacity 20).size = 0 := rfl; omega
  have hEmptyCap : ∀ c, AllAscii (ByteArray.emptyWithCapacity c) := fun c i hi => by
    have : (ByteArray.emptyWithCapacity c).size = 0 := rfl; omega
  split
  · split
    · exact allAscii_extract _ _ (allAscii_writeWordB _ _ _ (allAscii_fillAsciiZero 20 _ hEmpty20))
    · exact allAscii_push hEmpty (by decide)
  · dsimp only
    apply allAscii_extract
    split
    · exact allAscii_decLoopB _ _ _ _ _ _ (allAscii_fillAsciiZero _ _ (hEmptyCap _))
    · exact allAscii_decTopB _ _ _ _ _ _ (allAscii_fillAsciiZero _ _ (hEmptyCap _))

private theorem byteArray_valid_of_push_ascii : ∀ (ls : List UInt8) (acc : ByteArray),
    acc.IsValidUTF8 → (∀ u ∈ ls, u.toNat < 128) →
    (ls.foldl ByteArray.push acc).IsValidUTF8
  | [], acc, hacc, _ => hacc
  | u :: us, acc, hacc, hall => by
    have hu : u.toNat < 128 := hall u (List.mem_cons_self)
    let c : Char := ⟨u.toUInt32, Or.inl (by rw [UInt8.toNat_toUInt32]; omega)⟩
    have hc1 : c.utf8Size = 1 := by
      simp only [Char.utf8Size, c]
      split
      · rfl
      · exfalso
        rename_i hgt
        apply hgt
        rw [UInt32.le_iff_toNat_le, UInt8.toNat_toUInt32]
        show u.toNat ≤ 127
        omega
    have hcu : c.val.toUInt8 = u := by
      apply UInt8.toNat_inj.mp
      rw [UInt32.toNat_toUInt8, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]
    have hpush : (acc.push u).IsValidUTF8 := by
      rw [← hcu]; exact ByteArray.IsValidUTF8.push hacc hc1
    exact byteArray_valid_of_push_ascii us (acc.push u) hpush
      (fun v hv => hall v (List.mem_cons_of_mem u hv))

private theorem foldl_push_eq : ∀ (ls : List UInt8) (acc : ByteArray),
    ls.foldl ByteArray.push acc = ⟨(acc.data.toList ++ ls).toArray⟩
  | [], acc => by cases acc; simp
  | u :: us, acc => by
    rw [List.foldl_cons, foldl_push_eq us (acc.push u)]
    cases acc with | mk data =>
    simp [ByteArray.push, List.append_assoc]

theorem allAscii_isValidUTF8 (b : ByteArray) (h : AllAscii b) : b.IsValidUTF8 := by
  have hall : ∀ u ∈ b.data.toList, u.toNat < 128 := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have hi' : i < b.size := by cases b; exact hi
    have hget : b.data.toList[i]'hi = b[i]'hi' := by
      cases b; rfl
    rw [hget]
    exact h i hi'
  have hv := byteArray_valid_of_push_ascii b.data.toList ByteArray.empty ByteArray.isValidUTF8_empty hall
  rw [foldl_push_eq] at hv
  have heq : (⟨(ByteArray.empty.data.toList ++ b.data.toList).toArray⟩ : ByteArray) = b := by
    cases b with | mk data =>
    congr 1
  rwa [heq] at hv

theorem toDecimalBytes_valid (x : Natural) : (toDecimalBytes x).IsValidUTF8 :=
  allAscii_isValidUTF8 (toDecimalBytes x) (toDecimalBytes_allAscii x)

/-- **Decimal printing**: `toDecimal x = Nat.repr x.toNat` (`toDecimal_eq_repr`). Formats directly
into a single pre-sized `ByteArray` without `List Char` heap allocation. -/
def toDecimal (x : Natural) : String :=
  String.ofByteArray (toDecimalBytes x) (toDecimalBytes_valid x)

/-- Chunked 19-digit ASCII decimal parser accumulating `UInt64` blocks before multiplying and adding. -/
def ofDecimalLoop (cs : List Char) (chunkVal chunkPow : UInt64) (cnt : Nat)
    (acc : Natural) : Option Natural :=
  match cs with
  | [] =>
    if cnt = 0 then some acc
    else
      let p := ofLimbs ((Array.emptyWithCapacity 1).push chunkPow)
      let v := ofLimbs ((Array.emptyWithCapacity 1).push chunkVal)
      some (add (mul acc p) v)
  | c :: rest =>
    let n := c.toNat
    if 48 ≤ n && n ≤ 57 then
      let v := chunkVal * 10 + UInt64.ofNat (n - 48)
      let p := chunkPow * 10
      if cnt + 1 = 19 then
        let pn := ofLimbs ((Array.emptyWithCapacity 1).push p)
        let vn := ofLimbs ((Array.emptyWithCapacity 1).push v)
        ofDecimalLoop rest 0 1 0 (add (mul acc pn) vn)
      else
        ofDecimalLoop rest v p (cnt + 1) acc
    else none

/-- **Decimal parsing**: parse a non-empty string of ASCII digits `'0'..'9'` in 19-digit chunks;
`none` on empty input or any non-digit. -/
def ofDecimal (s : String) : Option Natural :=
  match s.toList with
  | [] => none
  | cs => ofDecimalLoop cs 0 1 0 zero

end IxMP.Natural

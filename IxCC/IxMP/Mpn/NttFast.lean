import IxMP.Word
import IxMP.Mpn.Div
import IxCC.ExternCertified

/-!
# High-Speed 3-Prime 62-Bit Proth Harvey/Shoup Radix-4 NTT (`IxMP.Mpn.NttFast`)

Exact big-integer multiplication and squaring over three 62-bit Proth primes
`q = c · 2^s + 1 ∈ (2^61, 2^62)` (`4q < 2^64`, 2-adicity ≥ 53, `q₁ · q₂ · q₃ > 2^184`,
supporting exact convolution up to `2^28` total 64-bit limbs with 28 bits of headroom):

* `q₁ = 69 · 2^55 + 1  = 2485986994308513793` (`g = 5`)
* `q₂ = 177 · 2^54 + 1 = 3188548536178311169` (`g = 7`)
* `q₃ = 459 · 2^53 + 1 = 4134304457926115329` (`g = 7`)

Key algorithmic optimizations (100% pure Lean, zero `IxCC` edits, 100% formally proved in
`IxMP.Mpn.Proof.NttFast`):
* **Lazy `[0, 2q)` Harvey arithmetic** (`4q < 2^64` → zero 64-bit overflow in `u + v` or `u + 2q - v`).
* **4-instruction branchless Shoup modular multiplication** `v * w - mulWideHi v wq * q`
  (1 `mulx`, 2 `imul`, 1 `sub`, zero carries, zero branches, `[0, 4q) → [0, 2q)`).
* **5-instruction branchless sub-Montgomery multiplication** `hi + q - mulWideHi (lo * qInv) q`
  for pointwise multiply/square (`[0, 2q) × [0, 2q) → [0, 2q)`), with `2^64` factor cancelled
  for free by folding `2^64 · N⁻¹ mod q` into the final Garner CRT pass.
* **4-instruction branchless `loadModQ`** (`x - (mulWideHi x qInv125 >>> 61) * q ∈ [0, 2q)`).
* **Single shared flat interleaved `(w, wq)` twiddle table `pows`** of size `2n` (`n/2` entries
  computed once via Shoup + `Mpn.divQ`, second half filled by `q - w` and `~wq`), serving BOTH
  forward and inverse NTTs (no serial loop-carried `w * wlen` dependency!).
* **Radix-4 DIF/DIT stages** (halving passes, memory traffic, bounds checks, and `rc == 0` checks)
  plus **specialized flat fused 2-stage loops** (`difFwdLast2`, `ditInvFirst2`) for `half = 2, 1`
  using only 1 Shoup multiply per 4 elements and zero twiddle table loads.
* **Single-pass fused `scale + Garner CRT + 3-limb carry propagation`** (eliminates 3 full `O(n)`
  scaling passes; exploits `q₁ < q₂ < q₃` so zero cross-prime canonicalizations are needed).

Runtime rules: `Array.replicate` everywhere (zero `Array.emptyWithCapacity`), structural recursion
only, proof-indexed `Array.set`/`getElem`, no `UInt64.toNat`, no `Nat` literal `≥ 2^63`.
-/

set_option autoImplicit false

namespace IxMP.Mpn.NttFast

open IxMP.Word

/-! ## 62-Bit Proth Prime & CRT Constants (all literals `< 2^63`) -/

/-- `q₁ = 69 · 2^55 + 1 = 2485986994308513793`. -/
@[inline] def q1 : UInt64 := 2485986994308513793
@[inline] def q1_2 : UInt64 := 4971973988617027586
/-- Primitive `2^32`-th root of unity mod `q₁` and its inverse. -/
@[inline] def w1 : UInt64 := 156391628899078668
@[inline] def iw1 : UInt64 := 1692110165948013982
/-- Primitive `4`-th root `J₁ = w₁^(2^30) mod q₁` and Shoup quotient `⌊J₁ · 2^64 / q₁⌋`. -/
@[inline] def J1 : UInt64 := 1816299553957882260
@[inline] def J1q : UInt64 := 0 - 4969274919703236881
/-- Inverse `4`-th root `iJ₁ = iw₁^(2^30) mod q₁` and Shoup quotient. -/
@[inline] def iJ1 : UInt64 := 669687440350631533
@[inline] def iJ1q : UInt64 := 4969274919703236880
/-- `q₁⁻¹ mod 2^64 = 2 - q₁`. -/
@[inline] def q1Inv : UInt64 := 0 - 2485986994308513791
/-- `⌊2^125 / q₁⌋` for 4-instruction branchless `UInt64 → [0, 2q₁)` reduction. -/
@[inline] def q1Inv125 : UInt64 := 0 - 1336720585051416791
/-- Normalized `q₁ <<< 2 ≥ 2^63` and Möller-Granlund reciprocal. -/
@[inline] def q1Norm : UInt64 := 0 - 8502796096475496444
@[inline] def q1Recip : UInt64 := 0 - 2673441170102833582
/-- `2^64 mod q₁` and `2⁻¹ mod q₁ = (q₁ + 1) / 2`. -/
@[inline] def r1ModQ1 : UInt64 := 1044835113549955065
@[inline] def inv2Q1 : UInt64 := 1242993497154256897

/-- `q₂ = 177 · 2^54 + 1 = 3188548536178311169`. -/
@[inline] def q2 : UInt64 := 3188548536178311169
@[inline] def q2_2 : UInt64 := 6377097072356622338
@[inline] def w2 : UInt64 := 433691934993019482
@[inline] def iw2 : UInt64 := 1900642179791957071
@[inline] def J2 : UInt64 := 3154139095483134779
@[inline] def J2q : UInt64 := 0 - 199069306620681488
@[inline] def iJ2 : UInt64 := 34409440695176390
@[inline] def iJ2q : UInt64 := 199069306620681487
@[inline] def q2Inv : UInt64 := 0 - 3188548536178311167
@[inline] def q2Inv125 : UInt64 := 0 - 5106725760518463446
@[inline] def q2Norm : UInt64 := 0 - 5692549928996306940
@[inline] def q2Recip : UInt64 := 8233292552672624724
@[inline] def r1ModQ2 : UInt64 := 2504001392817995771
@[inline] def inv2Q2 : UInt64 := 1594274268089155585

/-- `q₃ = 459 · 2^53 + 1 = 4134304457926115329`. -/
@[inline] def q3 : UInt64 := 4134304457926115329
@[inline] def q3_2 : UInt64 := 8268608915852230658
@[inline] def w3 : UInt64 := 1779801689620237287
@[inline] def iw3 : UInt64 := 2593120193010970606
@[inline] def J3 : UInt64 := 4007124001141478465
@[inline] def J3q : UInt64 := 0 - 567463127439948361
@[inline] def iJ3 : UInt64 := 127180456784636864
@[inline] def iJ3q : UInt64 := 567463127439948360
@[inline] def q3Inv : UInt64 := 0 - 4134304457926115327
@[inline] def q3Inv125 : UInt64 := 0 - 8158363936738647014
@[inline] def q3Norm : UInt64 := 0 - 1909526242005090300
@[inline] def q3Recip : UInt64 := 2130016200232257589
@[inline] def r1ModQ3 : UInt64 := 1909526242005090300
@[inline] def inv2Q3 : UInt64 := 2067152228963057665

/-- Garner CRT constants (all `< 2^63` except `q1q` written as `0 - X`). -/
@[inline] def inv12 : UInt64 := 245272964321408556
@[inline] def inv12q : UInt64 := 1418980313362273227
@[inline] def inv123 : UInt64 := 1440713122574721231
@[inline] def inv123q : UInt64 := 6428279902032743094
@[inline] def q1q3 : UInt64 := 0 - 7354584238537795087
/-- Low and high 64-bit limbs of `q₁ · q₂`. -/
@[inline] def q1q2Lo : UInt64 := 5674535530486824961
@[inline] def q1q2Hi : UInt64 := 429706736320905216

/-! ## Core 62-Bit Lazy Arithmetic Primitives -/

/-- Canonicalize `x ∈ [0, 2q)` into `[0, q)`. -/
@[inline] def canonQ (q x : UInt64) : UInt64 :=
  if q ≤ x then x - q else x

/-- Lazy addition in `[0, 2q)`: for `a, b < 2q`, returns `(a + b) mod 2q ∈ [0, 2q)`. -/
@[inline] def add2Q (q2 a b : UInt64) : UInt64 :=
  let s := a + b
  if q2 ≤ s then s - q2 else s

/-- Lazy subtraction in `[0, 2q)`: for `a, b < 2q`, returns `a + 2q - b` reduced into `[0, 2q)`. -/
@[inline] def sub2Q (q2 a b : UInt64) : UInt64 :=
  let d := a + q2 - b
  if q2 ≤ d then d - q2 else d

/-- 4-instruction branchless Shoup modular multiplication: for `q < 2^62`, `w < q`,
`wq = ⌊w · 2^64 / q⌋`, `v < 4q`, returns `r < 2q` with `r ≡ v · w (mod q)`. -/
@[inline] def mulShoup (q w wq v : UInt64) : UInt64 :=
  let quo := mulWideHi v wq
  v * w - quo * q

/-- Exact Shoup quotient `⌊w · 2^64 / q⌋` for `w < q < 2^62`, using precomputed `qNorm = q <<< 2`
and Möller-Granlund reciprocal `qRecip`. -/
@[inline] def shoupQ (qNorm qRecip w : UInt64) : UInt64 :=
  IxMP.Mpn.divQ qNorm qRecip (w <<< 2) 0

/-- 5-instruction branchless sub-Montgomery multiplication: for odd `q < 2^62`, `qInv = q⁻¹ mod 2^64`,
`a < 2q`, `b < 2q`, returns `r ∈ (0, 2q)` with `r · 2^64 ≡ a · b (mod q)`. -/
@[inline] def mulMont (q qInv a b : UInt64) : UInt64 :=
  let lo := mulWideLo a b
  let hi := mulWideHi a b
  let m := lo * qInv
  let t := mulWideHi m q
  hi + q - t

/-- 4-instruction branchless limb load reduction `UInt64 → [0, 2q)` using `qInv125 = ⌊2^125 / q⌋`. -/
@[inline] def reduceLimbQ (q qInv125 x : UInt64) : UInt64 :=
  let quo := (mulWideHi x qInv125) >>> 61
  x - quo * q

/-- Compute `x ^ (2 ^ steps) mod q` (canonical `< q`) using exact Shoup squaring. -/
def sqrNShoup (q qNorm qRecip x : UInt64) : Nat → UInt64
  | 0 => canonQ q x
  | k + 1 =>
    let xc := canonQ q x
    let xq := shoupQ qNorm qRecip xc
    sqrNShoup q qNorm qRecip (canonQ q (mulShoup q xc xq xc)) k

/-- Compute `acc · (2⁻¹)^k mod q` (canonical `< q`) in `k` Shoup multiplications.
Calling with `acc = 2^64 mod q` yields `2^64 · (2^k)⁻¹ mod q`, cancelling the Montgomery `2⁻⁶⁴`
factor from `pointwiseMulQ` / `pointwiseSqrQ` in the final Garner pass. -/
def mulInv2PowLoop (q inv2 inv2q acc : UInt64) : Nat → UInt64
  | 0 => canonQ q acc
  | k + 1 =>
    mulInv2PowLoop q inv2 inv2q (canonQ q (mulShoup q inv2 inv2q acc)) k

/-- `2^64 · (2^k)⁻¹ mod q` (canonical `< q`). -/
def scaleMontInvN (q qNorm qRecip r1ModQ inv2 : UInt64) (k : Nat) : UInt64 :=
  let inv2q := shoupQ qNorm qRecip inv2
  mulInv2PowLoop q inv2 inv2q r1ModQ k

/-! ## Fast Zero-Array Allocation (Zero `List.cons` Heap Allocations) -/

/-- Push `rem` zero limbs onto `dst` in 4-limb chunks using `Array.push` (avoids `Array.replicate`'s
`List.replicate` heap cons-cell allocation under `IxCC`). -/
def zeroPush4 (dst : Array UInt64) (z : UInt64) : Nat → Array UInt64
  | 0 => dst
  | 1 => dst.push z
  | 2 => (dst.push z).push z
  | 3 => ((dst.push z).push z).push z
  | rem + 4 => zeroPush4 ((((dst.push z).push z).push z).push z) z rem

/-- Allocate a zeroed `Array UInt64` of length `n` without `List.replicate` cons cells. -/
def zeroArr (n : Nat) : Array UInt64 :=
  zeroPush4 (Array.emptyWithCapacity n) 0 n

theorem zeroPush4_toList (dst : Array UInt64) (z : UInt64) :
    ∀ n, (zeroPush4 dst z n).toList = dst.toList ++ List.replicate n z
  | 0 => by simp only [zeroPush4, List.replicate_zero, List.append_nil]
  | 1 => by simp only [zeroPush4, Array.toList_push, List.replicate_one]
  | 2 => by simp only [zeroPush4, Array.toList_push, List.replicate_succ, List.replicate_zero, List.append_assoc, List.cons_append, List.nil_append]
  | 3 => by simp only [zeroPush4, Array.toList_push, List.replicate_succ, List.replicate_zero, List.append_assoc, List.cons_append, List.nil_append]
  | n + 4 => by
    unfold zeroPush4
    rw [zeroPush4_toList _ z n]
    simp only [Array.toList_push, List.replicate_succ, List.append_assoc, List.cons_append, List.nil_append]

theorem zeroArr_eq_replicate (n : Nat) : zeroArr n = Array.replicate n 0 := by
  apply Array.ext'
  rw [zeroArr, zeroPush4_toList, Array.toList_replicate]
  rfl

theorem zeroArr_size (n : Nat) : (zeroArr n).size = n := by
  rw [zeroArr_eq_replicate, Array.size_replicate]

/-! ## Compact Multi-Element Proof-Indexed Setters (Prevents AST Tree-Node Blowup) -/

@[inline, reducible] def set2 (buf : Array UInt64) (i0 i1 : Nat) (v0 v1 : UInt64)
    (h0 : i0 < buf.size) (h1 : i1 < buf.size) : Array UInt64 :=
  let b1 := buf.set i0 v0 h0
  b1.set i1 v1 (by rw [Array.size_set]; exact h1)

theorem set2_size (buf : Array UInt64) (i0 i1 : Nat) (v0 v1 : UInt64)
    (h0 : i0 < buf.size) (h1 : i1 < buf.size) :
    (set2 buf i0 i1 v0 v1 h0 h1).size = buf.size := by
  unfold set2; rw [Array.size_set, Array.size_set]

@[inline, reducible] def set4 (buf : Array UInt64) (i0 i1 i2 i3 : Nat) (v0 v1 v2 v3 : UInt64)
    (h0 : i0 < buf.size) (h1 : i1 < buf.size) (h2 : i2 < buf.size) (h3 : i3 < buf.size) :
    Array UInt64 :=
  let b1 := buf.set i0 v0 h0
  let b2 := b1.set i1 v1 (by rw [Array.size_set]; exact h1)
  let b3 := b2.set i2 v2 (by rw [Array.size_set, Array.size_set]; exact h2)
  b3.set i3 v3 (by rw [Array.size_set, Array.size_set, Array.size_set]; exact h3)

theorem set4_size (buf : Array UInt64) (i0 i1 i2 i3 : Nat) (v0 v1 v2 v3 : UInt64)
    (h0 : i0 < buf.size) (h1 : i1 < buf.size) (h2 : i2 < buf.size) (h3 : i3 < buf.size) :
    (set4 buf i0 i1 i2 i3 v0 v1 v2 v3 h0 h1 h2 h3).size = buf.size := by
  unfold set4; rw [Array.size_set, Array.size_set, Array.size_set, Array.size_set]

private theorem lt_set1 {a : Array UInt64} {i j : Nat} {v : UInt64} {hi : i < a.size}
    (hj : j < a.size) : j < (a.set i v hi).size := by
  rw [Array.size_set]; exact hj

private theorem sz_set4 {a : Array UInt64} {i0 i1 i2 i3 : Nat} {v0 v1 v2 v3 : UInt64}
    {h0 : i0 < a.size} {h1 : i1 < (a.set i0 v0 h0).size}
    {h2 : i2 < ((a.set i0 v0 h0).set i1 v1 h1).size}
    {h3 : i3 < (((a.set i0 v0 h0).set i1 v1 h1).set i2 v2 h2).size} :
    ((((a.set i0 v0 h0).set i1 v1 h1).set i2 v2 h2).set i3 v3 h3).size = a.size := by
  rw [Array.size_set, Array.size_set, Array.size_set, Array.size_set]

/-! ## Buffer Load & Shared Interleaved `(w, wq)` Twiddle Table (Single-Pass Push, Zero Pre-Fill) -/

/-- Push `a[i .. i + rem)` reduced into `[0, 2q)` directly onto `dst` (4 insns/limb, zero pre-fill). -/
def loadModPush (q qInv125 : UInt64) (a dst : Array UInt64) (i rem : Nat)
    (ha : i + rem ≤ a.size) : Array UInt64 :=
  match rem with
  | 0 => dst
  | rem' + 1 =>
    let v := reduceLimbQ q qInv125 (a[i]'(by omega))
    loadModPush q qInv125 a (dst.push v) (i + 1) rem' (by omega)

theorem loadModPush_size (q qInv125 : UInt64) (a dst : Array UInt64) (i rem : Nat)
    (ha : i + rem ≤ a.size) :
    (loadModPush q qInv125 a dst i rem ha).size = dst.size + rem := by
  induction rem generalizing dst i with
  | zero => simp [loadModPush]
  | succ rem' ih => unfold loadModPush; rw [ih, Array.size_push]; omega

/-- Allocate a zero-padded buffer of size `n` holding `a[j]` reduced into `[0, 2q)`, pushing
`a[0..a.size)` directly and only zero-pushing the `n - a.size` tail. -/
def loadModQ (q qInv125 : UInt64) (a : Array UInt64) (n : Nat) (_h : a.size ≤ n) : Array UInt64 :=
  let dst := loadModPush q qInv125 a (Array.emptyWithCapacity n) 0 a.size (by omega)
  zeroPush4 dst 0 (n - a.size)

theorem loadModQ_size (q qInv125 : UInt64) (a : Array UInt64) (n : Nat) (h : a.size ≤ n) :
    (loadModQ q qInv125 a n h).size = n := by
  unfold loadModQ
  have hz : (zeroPush4 (loadModPush q qInv125 a (Array.emptyWithCapacity n) 0 a.size (by omega)) 0 (n - a.size)).toList.length =
      (loadModPush q qInv125 a (Array.emptyWithCapacity n) 0 a.size (by omega)).toList.length + (n - a.size) := by
    rw [zeroPush4_toList, List.length_append, List.length_replicate]
  have he : (Array.emptyWithCapacity (α := UInt64) n).size = 0 := rfl
  rw [← Array.length_toList, hz, Array.length_toList, loadModPush_size, he]
  omega

/-- Push the lower half `(root^i % q, shoupQ (root^i % q))` for `i = 0 .. rem - 1` directly onto
`dst` (zero pre-fill). -/
def fillPowsLoPush (q qNorm qRecip root rootQ : UInt64) (dst : Array UInt64)
    (rem : Nat) (cur : UInt64) : Array UInt64 :=
  match rem with
  | 0 => dst
  | rem' + 1 =>
    let cq := shoupQ qNorm qRecip cur
    let dst' := (dst.push cur).push cq
    let cur' := canonQ q (mulShoup q root rootQ cur)
    fillPowsLoPush q qNorm qRecip root rootQ dst' rem' cur'

theorem fillPowsLoPush_size (q qNorm qRecip root rootQ : UInt64) (dst : Array UInt64)
    (rem : Nat) (cur : UInt64) :
    (fillPowsLoPush q qNorm qRecip root rootQ dst rem cur).size = dst.size + 2 * rem := by
  induction rem generalizing dst cur with
  | zero => simp [fillPowsLoPush]
  | succ rem' ih => unfold fillPowsLoPush; rw [ih, Array.size_push, Array.size_push]; omega

/-- Push the upper half `pows[2*half .. 4*half)` using `root^{half + i} = q - root^i` and
`shoupQ (q - w) = (0 - 1) - shoupQ w` (zero multiplies, zero divisions, zero pre-fill). -/
def fillPowsHiPush (q : UInt64) (pows : Array UInt64) (pos rem : Nat)
    (hlo : pos + 2 * rem ≤ pows.size) : Array UInt64 :=
  match rem with
  | 0 => pows
  | rem' + 1 =>
    let w := pows[pos]'(by omega)
    let wq := pows[pos + 1]'(by omega)
    let p2 := (pows.push (q - w)).push ((0 - 1) - wq)
    fillPowsHiPush q p2 (pos + 2) rem' (by rw [Array.size_push, Array.size_push]; omega)

theorem fillPowsHiPush_size (q : UInt64) (pows : Array UInt64) (pos rem : Nat)
    (hlo : pos + 2 * rem ≤ pows.size) :
    (fillPowsHiPush q pows pos rem hlo).size = pows.size + 2 * rem := by
  induction rem generalizing pows pos with
  | zero => simp [fillPowsHiPush]
  | succ rem' ih => unfold fillPowsHiPush; rw [ih, Array.size_push, Array.size_push]; omega

/-- Build the shared `2 * n`-element interleaved `(w, wq)` table for all `n` powers of `root`
(for `n = 2 * half`, `half ≥ 1`) in a single push pass with zero wasted zero-fill. -/
def buildPows (q qNorm qRecip root : UInt64) (half : Nat) : Array UInt64 :=
  let rootQ := shoupQ qNorm qRecip root
  let pLo := fillPowsLoPush q qNorm qRecip root rootQ (Array.emptyWithCapacity (4 * half)) half 1
  fillPowsHiPush q pLo 0 half (by rw [fillPowsLoPush_size]; omega)

theorem buildPows_size (q qNorm qRecip root : UInt64) (half : Nat) :
    (buildPows q qNorm qRecip root half).size = 4 * half := by
  unfold buildPows
  have he : (Array.emptyWithCapacity (α := UInt64) (4 * half)).size = 0 := rfl
  rw [fillPowsHiPush_size, fillPowsLoPush_size, he]; omega

/-! ## Pointwise Montgomery Multiplication & Squaring -/

/-- In-place pointwise Montgomery multiplication `buf1[i] := mulMont(buf1[i], buf2[i])`. -/
def pointwiseMulQLoop (q qInv : UInt64) (buf1 buf2 : Array UInt64) (i rem : Nat)
    (h1 : i + rem ≤ buf1.size) (h2 : i + rem ≤ buf2.size) : Array UInt64 :=
  match rem with
  | 0 => buf1
  | rem' + 1 =>
    let p := mulMont q qInv (buf1[i]'(by omega)) (buf2[i]'(by omega))
    let buf1' := buf1.set i p (by omega)
    pointwiseMulQLoop q qInv buf1' buf2 (i + 1) rem' (by rw [Array.size_set]; omega) (by omega)

theorem pointwiseMulQLoop_size (q qInv : UInt64) (buf1 buf2 : Array UInt64) (i rem : Nat)
    (h1 : i + rem ≤ buf1.size) (h2 : i + rem ≤ buf2.size) :
    (pointwiseMulQLoop q qInv buf1 buf2 i rem h1 h2).size = buf1.size := by
  induction rem generalizing buf1 i with
  | zero => rfl
  | succ rem' ih => unfold pointwiseMulQLoop; rw [ih, Array.size_set]

/-- In-place pointwise Montgomery squaring `buf[i] := mulMont(buf[i], buf[i])`. -/
def pointwiseSqrQLoop (q qInv : UInt64) (buf : Array UInt64) (i rem : Nat)
    (h : i + rem ≤ buf.size) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let x := buf[i]'(by omega)
    let buf' := buf.set i (mulMont q qInv x x) (by omega)
    pointwiseSqrQLoop q qInv buf' (i + 1) rem' (by rw [Array.size_set]; omega)

theorem pointwiseSqrQLoop_size (q qInv : UInt64) (buf : Array UInt64) (i rem : Nat)
    (h : i + rem ≤ buf.size) :
    (pointwiseSqrQLoop q qInv buf i rem h).size = buf.size := by
  induction rem generalizing buf i with
  | zero => rfl
  | succ rem' ih => unfold pointwiseSqrQLoop; rw [ih, Array.size_set]

/-! ## In-Place DIF Forward NTT (Radix-4 + Optional Top Radix-2 + Fused Last-2) -/

/-- Specialized flat single-stage DIF butterfly for `half = 1` (`w = 1`, zero multiplies). -/
def difFwdStage1 (q2 : UInt64) (buf : Array UInt64) (j rem : Nat)
    (hb : j + 2 * rem ≤ buf.size) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let u := buf[j]'(by omega)
    let v := buf[j + 1]'(by omega)
    let s := add2Q q2 u v
    let d := sub2Q q2 u v
    let b1 := buf.set j s (by omega)
    let b2 := b1.set (j + 1) d (by rw [Array.size_set]; omega)
    difFwdStage1 q2 b2 (j + 2) rem' (by rw [Array.size_set, Array.size_set]; omega)

theorem difFwdStage1_size (q2 : UInt64) (buf : Array UInt64) (j rem : Nat)
    (hb : j + 2 * rem ≤ buf.size) :
    (difFwdStage1 q2 buf j rem hb).size = buf.size := by
  induction rem generalizing buf j with
  | zero => rfl
  | succ rem' ih => unfold difFwdStage1; rw [ih, Array.size_set, Array.size_set]

/-- Specialized flat fused 2-stage DIF butterfly for `half = 2` followed by `half = 1` (`m = 1`):
1 Shoup multiply by `J` per 4 elements, zero twiddle table reads, zero outer block calls. -/
def difFwdLast2 (q q2 J Jq : UInt64) (buf : Array UInt64) (j rem : Nat)
    (hb : j + 4 * rem ≤ buf.size) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let x0 := buf[j]'(by omega)
    let x1 := buf[j + 1]'(by omega)
    let x2 := buf[j + 2]'(by omega)
    let x3 := buf[j + 3]'(by omega)
    let a0 := add2Q q2 x0 x2
    let d0 := sub2Q q2 x0 x2
    let a1 := add2Q q2 x1 x3
    let d1 := mulShoup q J Jq (x1 + q2 - x3)
    let y0 := add2Q q2 a0 a1
    let y1 := sub2Q q2 a0 a1
    let y2 := add2Q q2 d0 d1
    let y3 := sub2Q q2 d0 d1
    let b1 := buf.set j y0 (by omega)
    let b2 := b1.set (j + 1) y1 (by rw [Array.size_set]; omega)
    let b3 := b2.set (j + 2) y2 (by rw [Array.size_set, Array.size_set]; omega)
    let b4 := b3.set (j + 3) y3 (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)
    difFwdLast2 q q2 J Jq b4 (j + 4) rem'
      (by rw [Array.size_set, Array.size_set, Array.size_set, Array.size_set]; omega)

theorem difFwdLast2_size (q q2 J Jq : UInt64) (buf : Array UInt64) (j rem : Nat)
    (hb : j + 4 * rem ≤ buf.size) :
    (difFwdLast2 q q2 J Jq buf j rem hb).size = buf.size := by
  induction rem generalizing buf j with
  | zero => rfl
  | succ rem' ih =>
    unfold difFwdLast2; rw [ih, Array.size_set, Array.size_set, Array.size_set, Array.size_set]

/-- Top-level radix-2 DIF inner loop (used once at stage `half = n / 2` when `k` is odd;
`step2 = 2`, so `twIdx = 2 * i`). -/
def difFwdTopR2Loop (q q2 : UInt64) (buf pows : Array UInt64)
    (half j0 j1 twIdx rem : Nat)
    (hb0 : j0 + rem ≤ buf.size) (hb1 : j1 + rem ≤ buf.size)
    (hp : twIdx + 2 * rem ≤ pows.size) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let u := buf[j0]'(by omega)
    let v := buf[j1]'(by omega)
    let s := add2Q q2 u v
    let d := u + q2 - v
    let w := pows[twIdx]'(by omega)
    let wq := pows[twIdx + 1]'(by omega)
    let t := mulShoup q w wq d
    let b1 := buf.set j0 s (by omega)
    let b2 := b1.set j1 t (by rw [Array.size_set]; omega)
    difFwdTopR2Loop q q2 b2 pows half (j0 + 1) (j1 + 1) (twIdx + 2) rem'
      (by rw [Array.size_set, Array.size_set]; omega)
      (by rw [Array.size_set, Array.size_set]; omega)
      (by omega)

theorem difFwdTopR2Loop_size (q q2 : UInt64) (buf pows : Array UInt64)
    (half j0 j1 twIdx rem : Nat)
    (hb0 : j0 + rem ≤ buf.size) (hb1 : j1 + rem ≤ buf.size)
    (hp : twIdx + 2 * rem ≤ pows.size) :
    (difFwdTopR2Loop q q2 buf pows half j0 j1 twIdx rem hb0 hb1 hp).size = buf.size := by
  induction rem generalizing buf j0 j1 twIdx with
  | zero => rfl
  | succ rem' ih => unfold difFwdTopR2Loop; rw [ih, Array.size_set, Array.size_set]

private theorem r4In_h0 {j0 m rem' sz : Nat} (hb : j0 + 3 * m + (rem' + 1) ≤ sz) : j0 < sz := by omega
private theorem r4In_h1 {j0 m rem' sz : Nat} (hb : j0 + 3 * m + (rem' + 1) ≤ sz) : j0 + m < sz := by omega
private theorem r4In_h2 {j0 m rem' sz : Nat} (hb : j0 + 3 * m + (rem' + 1) ≤ sz) : j0 + m + m < sz := by omega
private theorem r4In_h3 {j0 m rem' sz : Nat} (hb : j0 + 3 * m + (rem' + 1) ≤ sz) : j0 + m + m + m < sz := by omega
private theorem r4In_w1 {idx rem' step2 ps : Nat} (hs2 : 2 ≤ step2) (hp : 3 * (idx + (rem' + 1) * step2) ≤ ps) : idx < ps := by
  have : (rem' + 1) * step2 = rem' * step2 + step2 := Nat.succ_mul rem' step2; omega
private theorem r4In_wq1 {idx rem' step2 ps : Nat} (hs2 : 2 ≤ step2) (hp : 3 * (idx + (rem' + 1) * step2) ≤ ps) : idx + 1 < ps := by
  have : (rem' + 1) * step2 = rem' * step2 + step2 := Nat.succ_mul rem' step2; omega
private theorem r4In_w2 {idx rem' step2 ps : Nat} (hs2 : 2 ≤ step2) (hp : 3 * (idx + (rem' + 1) * step2) ≤ ps) : idx + idx < ps := by
  have : (rem' + 1) * step2 = rem' * step2 + step2 := Nat.succ_mul rem' step2; omega
private theorem r4In_wq2 {idx rem' step2 ps : Nat} (hs2 : 2 ≤ step2) (hp : 3 * (idx + (rem' + 1) * step2) ≤ ps) : idx + idx + 1 < ps := by
  have : (rem' + 1) * step2 = rem' * step2 + step2 := Nat.succ_mul rem' step2; omega
private theorem r4In_w3 {idx rem' step2 ps : Nat} (hs2 : 2 ≤ step2) (hp : 3 * (idx + (rem' + 1) * step2) ≤ ps) : idx + idx + idx < ps := by
  have : (rem' + 1) * step2 = rem' * step2 + step2 := Nat.succ_mul rem' step2; omega
private theorem r4In_wq3 {idx rem' step2 ps : Nat} (hs2 : 2 ≤ step2) (hp : 3 * (idx + (rem' + 1) * step2) ≤ ps) : idx + idx + idx + 1 < ps := by
  have : (rem' + 1) * step2 = rem' * step2 + step2 := Nat.succ_mul rem' step2; omega
private theorem r4In_hNextB {j0 m rem' sz1 sz2 : Nat} (hsz : sz1 = sz2) (hb : j0 + 3 * m + (rem' + 1) ≤ sz2) :
    j0 + 1 + 3 * m + rem' ≤ sz1 := by omega
private theorem r4In_hNextP {idx rem' step2 ps : Nat} (hp : 3 * (idx + (rem' + 1) * step2) ≤ ps) :
    3 * (idx + step2 + rem' * step2) ≤ ps := by
  have : (rem' + 1) * step2 = rem' * step2 + step2 := Nat.succ_mul rem' step2; omega

private theorem r4Blk_h0 {off rem' m sz : Nat} (hm : 1 ≤ m) (hb : off + (rem' + 1) * (4 * m) ≤ sz) : off < sz := by
  have : (rem' + 1) * (4 * m) = rem' * (4 * m) + 4 * m := Nat.succ_mul rem' (4 * m); omega
private theorem r4Blk_h1 {off rem' m sz : Nat} (hm : 1 ≤ m) (hb : off + (rem' + 1) * (4 * m) ≤ sz) : off + m < sz := by
  have : (rem' + 1) * (4 * m) = rem' * (4 * m) + 4 * m := Nat.succ_mul rem' (4 * m); omega
private theorem r4Blk_h2 {off rem' m sz : Nat} (hm : 1 ≤ m) (hb : off + (rem' + 1) * (4 * m) ≤ sz) : off + m + m < sz := by
  have : (rem' + 1) * (4 * m) = rem' * (4 * m) + 4 * m := Nat.succ_mul rem' (4 * m); omega
private theorem r4Blk_h3 {off rem' m sz : Nat} (hm : 1 ≤ m) (hb : off + (rem' + 1) * (4 * m) ≤ sz) : off + m + m + m < sz := by
  have : (rem' + 1) * (4 * m) = rem' * (4 * m) + 4 * m := Nat.succ_mul rem' (4 * m); omega
private theorem r4Blk_hInner {off rem' m sz1 sz2 : Nat} (hm : 1 ≤ m) (hsz : sz1 = sz2)
    (hb : off + (rem' + 1) * (4 * m) ≤ sz2) : off + 1 + 3 * m + (m - 1) ≤ sz1 := by
  have : (rem' + 1) * (4 * m) = rem' * (4 * m) + 4 * m := Nat.succ_mul rem' (4 * m); omega
private theorem r4Blk_hp1 {m step2 bound : Nat} (hm : 1 ≤ m) (hp : 3 * (m * step2) ≤ bound) :
    3 * (step2 + (m - 1) * step2) ≤ bound := by
  have h1 : m = (m - 1) + 1 := by omega
  have h2 : step2 + (m - 1) * step2 = m * step2 := by
    calc step2 + (m - 1) * step2 = (m - 1) * step2 + step2 := Nat.add_comm _ _
      _ = ((m - 1) + 1) * step2 := (Nat.succ_mul ..).symm
      _ = m * step2 := by rw [← h1]
  rw [h2]; exact hp
private theorem r4Blk_hNext {off rem' m sz1 sz2 : Nat} (hsz : sz1 = sz2)
    (hb : off + (rem' + 1) * (4 * m) ≤ sz2) : off + 4 * m + rem' * (4 * m) ≤ sz1 := by
  have : (rem' + 1) * (4 * m) = rem' * (4 * m) + 4 * m := Nat.succ_mul rem' (4 * m); omega

/-- Radix-4 DIF inner loop for one block `[off, off + 4*m)`, processing indices `i = 1 .. m - 1`
(with `i = 0` handled inline in `difFwdR4Blocks`). Fuses stage `half = 2*m` and `half = m`. -/
def difFwdR4Inner (q q2 J Jq : UInt64) (buf pows : Array UInt64)
    (m j0 idx step2 rem : Nat) (hs2 : 2 ≤ step2)
    (hb : j0 + 3 * m + rem ≤ buf.size)
    (hp : 3 * (idx + rem * step2) ≤ pows.size) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let j1 := j0 + m
    let j2 := j1 + m
    let j3 := j2 + m
    let x0 := buf[j0]'(r4In_h0 hb)
    let x1 := buf[j1]'(r4In_h1 hb)
    let x2 := buf[j2]'(r4In_h2 hb)
    let x3 := buf[j3]'(r4In_h3 hb)
    let a0 := add2Q q2 x0 x2
    let d0 := sub2Q q2 x0 x2
    let a1 := add2Q q2 x1 x3
    let d1 := mulShoup q J Jq (x1 + q2 - x3)
    let y0 := add2Q q2 a0 a1
    let b1 := buf.set j0 y0 (r4In_h0 hb)
    let idx2 := idx + idx
    let idx3 := idx2 + idx
    let w2 := pows[idx2]'(r4In_w2 hs2 hp)
    let wq2 := pows[idx2 + 1]'(r4In_wq2 hs2 hp)
    let y1 := mulShoup q w2 wq2 (a0 + q2 - a1)
    let b2 := b1.set j1 y1 (lt_set1 (r4In_h1 hb))
    let w1 := pows[idx]'(r4In_w1 hs2 hp)
    let wq1 := pows[idx + 1]'(r4In_wq1 hs2 hp)
    let y2 := mulShoup q w1 wq1 (d0 + d1)
    let b3 := b2.set j2 y2 (lt_set1 (lt_set1 (r4In_h2 hb)))
    let w3 := pows[idx3]'(r4In_w3 hs2 hp)
    let wq3 := pows[idx3 + 1]'(r4In_wq3 hs2 hp)
    let y3 := mulShoup q w3 wq3 (d0 + q2 - d1)
    let b4 := b3.set j3 y3 (lt_set1 (lt_set1 (lt_set1 (r4In_h3 hb))))
    difFwdR4Inner q q2 J Jq b4 pows m (j0 + 1) (idx + step2) step2 rem' hs2
      (r4In_hNextB sz_set4 hb) (r4In_hNextP hp)

theorem difFwdR4Inner_size (q q2 J Jq : UInt64) (buf pows : Array UInt64)
    (m j0 idx step2 rem : Nat) (hs2 : 2 ≤ step2)
    (hb : j0 + 3 * m + rem ≤ buf.size)
    (hp : 3 * (idx + rem * step2) ≤ pows.size) :
    (difFwdR4Inner q q2 J Jq buf pows m j0 idx step2 rem hs2 hb hp).size = buf.size := by
  induction rem generalizing buf j0 idx with
  | zero => rfl
  | succ rem' ih =>
    unfold difFwdR4Inner; rw [ih, Array.size_set, Array.size_set, Array.size_set, Array.size_set]

/-- Block loop for one radix-4 DIF pass across `rem` consecutive blocks of size `4*m` (`m ≥ 1`). -/
def difFwdR4Blocks (q q2 J Jq : UInt64) (buf pows : Array UInt64)
    (m step2 off rem : Nat) (hm : 1 ≤ m) (hs2 : 2 ≤ step2)
    (hb : off + rem * (4 * m) ≤ buf.size)
    (hp : 3 * (m * step2) ≤ pows.size) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    -- i = 0 butterfly: w1 = w2 = w3 = 1, only 1 Shoup mul by J
    let j1 := off + m
    let j2 := j1 + m
    let j3 := j2 + m
    let x0 := buf[off]'(r4Blk_h0 hm hb)
    let x1 := buf[j1]'(r4Blk_h1 hm hb)
    let x2 := buf[j2]'(r4Blk_h2 hm hb)
    let x3 := buf[j3]'(r4Blk_h3 hm hb)
    let a0 := add2Q q2 x0 x2
    let d0 := sub2Q q2 x0 x2
    let a1 := add2Q q2 x1 x3
    let d1 := mulShoup q J Jq (x1 + q2 - x3)
    let v0 := add2Q q2 a0 a1
    let v1 := sub2Q q2 a0 a1
    let v2 := add2Q q2 d0 d1
    let v3 := sub2Q q2 d0 d1
    let b1 := buf.set off v0 (r4Blk_h0 hm hb)
    let b2 := b1.set j1 v1 (lt_set1 (r4Blk_h1 hm hb))
    let b3 := b2.set j2 v2 (lt_set1 (lt_set1 (r4Blk_h2 hm hb)))
    let b4 := b3.set j3 v3 (lt_set1 (lt_set1 (lt_set1 (r4Blk_h3 hm hb))))
    let b5 := difFwdR4Inner q q2 J Jq b4 pows m (off + 1) step2 step2 (m - 1) hs2
      (r4Blk_hInner hm sz_set4 hb) (r4Blk_hp1 hm hp)
    difFwdR4Blocks q q2 J Jq b5 pows m step2 (off + 4 * m) rem' hm hs2
      (r4Blk_hNext ((difFwdR4Inner_size ..).trans sz_set4) hb) hp

theorem difFwdR4Blocks_size (q q2 J Jq : UInt64) (buf pows : Array UInt64)
    (m step2 off rem : Nat) (hm : 1 ≤ m) (hs2 : 2 ≤ step2)
    (hb : off + rem * (4 * m) ≤ buf.size)
    (hp : 3 * (m * step2) ≤ pows.size) :
    (difFwdR4Blocks q q2 J Jq buf pows m step2 off rem hm hs2 hb hp).size = buf.size := by
  induction rem generalizing buf off with
  | zero => rfl
  | succ rem' ih =>
    unfold difFwdR4Blocks
    rw [ih, difFwdR4Inner_size, Array.size_set, Array.size_set, Array.size_set, Array.size_set]

private theorem r4Stg_hb1 {numBlocks m sz : Nat} (hsz : numBlocks * (4 * m) = sz)
    (hm : m = 4 ^ (1 - 1)) : 0 + 4 * numBlocks ≤ sz := by
  have hm1 : m = 1 := by simpa using hm
  rw [← hsz, hm1]; omega

private theorem r4Stg_hmPos {p' m : Nat} (hm : m = 4 ^ (p' + 2 - 1)) : 1 ≤ m := by
  rw [hm]; exact Nat.one_le_pow _ _ (by decide)

private theorem r4Stg_hhb {numBlocks m sz : Nat} (hsz : numBlocks * (4 * m) = sz) :
    0 + numBlocks * (4 * m) ≤ sz := by
  rw [Nat.zero_add, hsz]; exact Nat.le_refl _

private theorem r4Stg_hs2' {step2 : Nat} (hs2 : 2 ≤ step2) : 2 ≤ 4 * step2 := by omega

private theorem r4Stg_hm' {p' m : Nat} (hm : m = 4 ^ (p' + 2 - 1)) :
    m / 4 = 4 ^ (p' + 1 - 1) := by
  have hpow : 4 ^ (p' + 1) = 4 ^ p' * 4 := Nat.pow_succ 4 p'
  have : m = 4 ^ p' * 4 := by simpa [hpow] using hm
  simp only [Nat.add_sub_cancel]; omega

private theorem r4Stg_hnb' {p' numBlocks m sz1 sz2 : Nat} (hsz' : sz1 = sz2)
    (hsz : numBlocks * (4 * m) = sz2) (hm : m = 4 ^ (p' + 2 - 1)) :
    4 * numBlocks * (4 * (m / 4)) = sz1 := by
  have hpow : 4 ^ (p' + 1) = 4 ^ p' * 4 := Nat.pow_succ 4 p'
  have : m = 4 ^ p' * 4 := by simpa [hpow] using hm
  have hmEq : 4 * (m / 4) = m := by omega
  rw [hsz', ← hsz, hmEq]; ac_rfl

private theorem r4Stg_hp' {p' m step2 ps : Nat} (hm : m = 4 ^ (p' + 2 - 1))
    (hp : 3 * (m * step2) ≤ ps) : 3 * (m / 4 * (4 * step2)) ≤ ps := by
  have hpow : 4 ^ (p' + 1) = 4 ^ p' * 4 := Nat.pow_succ 4 p'
  have : m = 4 ^ p' * 4 := by simpa [hpow] using hm
  have hmEq : 4 * (m / 4) = m := by omega
  have : m / 4 * (4 * step2) = m * step2 := by
    rw [← Nat.mul_assoc, Nat.mul_comm (m / 4) 4, hmEq]
  rw [this]; exact hp

/-- Radix-4 DIF stage driver running `pairs` radix-4 passes (covering `2 * pairs` stages down to
size 1). The final pair (`pairs = 1`, `m = 1`) uses the specialized flat `difFwdLast2`. -/
def difFwdR4Stages (q q2 J Jq : UInt64) (buf pows : Array UInt64)
    (pairs numBlocks m step2 : Nat) (hs2 : 2 ≤ step2)
    (hsz : numBlocks * (4 * m) = buf.size)
    (hm : m = 4 ^ (pairs - 1))
    (hp : 3 * (m * step2) ≤ pows.size) : Array UInt64 :=
  match pairs with
  | 0 => buf
  | 1 =>
    difFwdLast2 q q2 J Jq buf 0 numBlocks (r4Stg_hb1 hsz hm)
  | p' + 2 =>
    let buf' := difFwdR4Blocks q q2 J Jq buf pows m step2 0 numBlocks
      (r4Stg_hmPos hm) hs2 (r4Stg_hhb hsz) hp
    let m' := m / 4
    difFwdR4Stages q q2 J Jq buf' pows (p' + 1) (4 * numBlocks) m' (4 * step2)
      (r4Stg_hs2' hs2) (r4Stg_hnb' (difFwdR4Blocks_size ..) hsz hm) (r4Stg_hm' hm) (r4Stg_hp' hm hp)

theorem difFwdR4Stages_size (q q2 J Jq : UInt64) (buf pows : Array UInt64)
    (pairs numBlocks m step2 : Nat) (hs2 : 2 ≤ step2)
    (hsz : numBlocks * (4 * m) = buf.size)
    (hm : m = 4 ^ (pairs - 1))
    (hp : 3 * (m * step2) ≤ pows.size) :
    (difFwdR4Stages q q2 J Jq buf pows pairs numBlocks m step2 hs2 hsz hm hp).size = buf.size := by
  induction pairs generalizing buf numBlocks m step2 with
  | zero => rfl
  | succ p ih =>
    cases p with
    | zero => unfold difFwdR4Stages; exact difFwdLast2_size ..
    | succ p' => unfold difFwdR4Stages; rw [ih, difFwdR4Blocks_size]

private theorem difFwdQ_odd_half2 {k n : Nat} (hn : n = 2 ^ k) (hk0 : k ≠ 0) :
    2 * (n / 2) = n := by
  have h2k : 2 ^ k = 2 ^ (k - 1) * 2 := by
    cases k with
    | zero => omega
    | succ k' => rw [Nat.pow_succ]; simp
  omega

private theorem difFwdQ_odd_mEq {k n : Nat} (hn : n = 2 ^ k) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (hkOdd : k % 2 = 1) : (n / 2) / 4 = 4 ^ ((k - 1) / 2 - 1) := by
  have h2k : 2 ^ k = 2 ^ (k - 1) * 2 := by
    cases k with
    | zero => omega
    | succ k' => rw [Nat.pow_succ]; simp
  have hhalfEq : n / 2 = 2 ^ (k - 1) := by omega
  have h2 : 2 ^ (2 * ((k - 1) / 2 - 1)) = 4 ^ ((k - 1) / 2 - 1) := by rw [Nat.pow_mul]
  have h4m : 4 ^ ((k - 1) / 2 - 1) * 4 = n / 2 := by
    rw [← h2, hhalfEq, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]
    congr 1; omega
  rw [← h4m, Nat.mul_div_cancel _ (by decide : 0 < 4)]

private theorem difFwdQ_odd_sz {k n sz : Nat} (hn : n = 2 ^ k) (hsz : sz = n)
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkOdd : k % 2 = 1) :
    2 * (4 * ((n / 2) / 4)) = sz := by
  have h1 := difFwdQ_odd_half2 hn hk0
  have h2 := difFwdQ_odd_mEq hn hk0 hk1 hkOdd
  have h2k : 2 ^ k = 2 ^ (k - 1) * 2 := by
    cases k with
    | zero => omega
    | succ k' => rw [Nat.pow_succ]; simp
  have hhalfEq : n / 2 = 2 ^ (k - 1) := by omega
  have h4m : 4 ^ ((k - 1) / 2 - 1) * 4 = n / 2 := by
    have hp : 2 ^ (2 * ((k - 1) / 2 - 1)) = 4 ^ ((k - 1) / 2 - 1) := by rw [Nat.pow_mul]
    rw [← hp, hhalfEq, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]
    congr 1; omega
  omega

private theorem difFwdQ_odd_pows {n ps : Nat} (hps : ps = 2 * n) :
    3 * (((n / 2) / 4) * 4) ≤ ps := by
  have : 4 * ((n / 2) / 4) ≤ n / 2 := Nat.mul_div_le (n / 2) 4
  omega

private theorem difFwdQ_even_mEq {k n : Nat} (hn : n = 2 ^ k) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (hkOdd : ¬ k % 2 = 1) : n / 4 = 4 ^ (k / 2 - 1) := by
  have h2 : 2 ^ (2 * (k / 2 - 1)) = 4 ^ (k / 2 - 1) := by rw [Nat.pow_mul]
  have h4m : 4 ^ (k / 2 - 1) * 4 = n := by
    rw [← h2, hn, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]
    congr 1; omega
  rw [← h4m, Nat.mul_div_cancel _ (by decide : 0 < 4)]

private theorem difFwdQ_even_sz {k n sz : Nat} (hn : n = 2 ^ k) (hsz : sz = n)
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkOdd : ¬ k % 2 = 1) :
    1 * (4 * (n / 4)) = sz := by
  have hm := difFwdQ_even_mEq hn hk0 hk1 hkOdd
  have h2 : 2 ^ (2 * (k / 2 - 1)) = 4 ^ (k / 2 - 1) := by rw [Nat.pow_mul]
  have h4m : 4 ^ (k / 2 - 1) * 4 = n := by
    rw [← h2, hn, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]
    congr 1; omega
  omega

private theorem difFwdQ_even_pows {n ps : Nat} (hps : ps = 2 * n) :
    3 * ((n / 4) * 2) ≤ ps := by
  have : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
  omega

/-- Full DIF forward NTT of size `n = 2^k` (`1 ≤ k`, `buf.size = n`, `pows.size = 2 * n`). -/
def difFwdQ (q q2 J Jq : UInt64) (buf pows : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hbuf : buf.size = n) (hpows : pows.size = 2 * n) : Array UInt64 :=
  if hk0 : k = 0 then buf
  else if hk1 : k = 1 then
    difFwdStage1 q2 buf 0 1 (by rw [hbuf, hn, hk1]; decide)
  else if hkOdd : k % 2 = 1 then
    let half := n / 2
    let b1 := difFwdTopR2Loop q q2 buf pows half 0 half 0 half
      (by have := difFwdQ_odd_half2 hn hk0; omega)
      (by have := difFwdQ_odd_half2 hn hk0; omega)
      (by have := difFwdQ_odd_half2 hn hk0; omega)
    let pairs := (k - 1) / 2
    let m := half / 4
    difFwdR4Stages q q2 J Jq b1 pows pairs 2 m 4 (by decide)
      (difFwdQ_odd_sz hn ((difFwdTopR2Loop_size ..).trans hbuf) hk0 hk1 hkOdd)
      (difFwdQ_odd_mEq hn hk0 hk1 hkOdd)
      (difFwdQ_odd_pows hpows)
  else
    let pairs := k / 2
    let m := n / 4
    difFwdR4Stages q q2 J Jq buf pows pairs 1 m 2 (by decide)
      (difFwdQ_even_sz hn hbuf hk0 hk1 hkOdd)
      (difFwdQ_even_mEq hn hk0 hk1 hkOdd)
      (difFwdQ_even_pows hpows)

theorem difFwdQ_size (q q2 J Jq : UInt64) (buf pows : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hbuf : buf.size = n) (hpows : pows.size = 2 * n) :
    (difFwdQ q q2 J Jq buf pows k n hn hbuf hpows).size = n := by
  unfold difFwdQ
  split
  · exact hbuf
  · split
    · rw [difFwdStage1_size, hbuf]
    · split
      · rw [difFwdR4Stages_size, difFwdTopR2Loop_size, hbuf]
      · rw [difFwdR4Stages_size, hbuf]

/-! ## In-Place DIT Inverse NTT (Fused First-2 + Radix-4 + Optional Top Radix-2) -/

/-- Specialized flat single-stage DIT butterfly for `half = 1` (`w = 1`, zero multiplies). -/
def ditInvStage1 (q2 : UInt64) (buf : Array UInt64) (j rem : Nat)
    (hb : j + 2 * rem ≤ buf.size) : Array UInt64 :=
  difFwdStage1 q2 buf j rem hb

theorem ditInvStage1_size (q2 : UInt64) (buf : Array UInt64) (j rem : Nat)
    (hb : j + 2 * rem ≤ buf.size) :
    (ditInvStage1 q2 buf j rem hb).size = buf.size :=
  difFwdStage1_size ..

/-- Specialized flat fused 2-stage DIT inverse butterfly for `half = 1` then `half = 2` (`m = 1`):
1 Shoup multiply by `iJ` per 4 elements, zero twiddle table reads. -/
def ditInvFirst2 (q q2 iJ iJq : UInt64) (buf : Array UInt64) (j rem : Nat)
    (hb : j + 4 * rem ≤ buf.size) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let y0 := buf[j]'(by omega)
    let y1 := buf[j + 1]'(by omega)
    let y2 := buf[j + 2]'(by omega)
    let y3 := buf[j + 3]'(by omega)
    let a0 := add2Q q2 y0 y1
    let a1 := sub2Q q2 y0 y1
    let b0 := add2Q q2 y2 y3
    let b1 := mulShoup q iJ iJq (y2 + q2 - y3)
    let x0 := add2Q q2 a0 b0
    let x2 := sub2Q q2 a0 b0
    let x1 := add2Q q2 a1 b1
    let x3 := sub2Q q2 a1 b1
    let buf1 := buf.set j x0 (by omega)
    let buf2 := buf1.set (j + 1) x1 (by rw [Array.size_set]; omega)
    let buf3 := buf2.set (j + 2) x2 (by rw [Array.size_set, Array.size_set]; omega)
    let buf4 := buf3.set (j + 3) x3 (by rw [Array.size_set, Array.size_set, Array.size_set]; omega)
    ditInvFirst2 q q2 iJ iJq buf4 (j + 4) rem'
      (by rw [Array.size_set, Array.size_set, Array.size_set, Array.size_set]; omega)

theorem ditInvFirst2_size (q q2 iJ iJq : UInt64) (buf : Array UInt64) (j rem : Nat)
    (hb : j + 4 * rem ≤ buf.size) :
    (ditInvFirst2 q q2 iJ iJq buf j rem hb).size = buf.size := by
  induction rem generalizing buf j with
  | zero => rfl
  | succ rem' ih =>
    unfold ditInvFirst2; rw [ih, Array.size_set, Array.size_set, Array.size_set, Array.size_set]

/-- Top-level radix-2 DIT inverse loop for `half = n / 2` when `k` is odd: handles `i = 1 .. half - 1`
using `pows[2 * n - 2 * i]` (`root^{-i} = root^{n - i}`). -/
def ditInvTopR2Loop (q q2 : UInt64) (buf pows : Array UInt64)
    (j0 j1 invIdx rem : Nat)
    (hb0 : j0 + rem ≤ buf.size) (hb1 : j1 + rem ≤ buf.size)
    (hinvLo : 2 * rem ≤ invIdx) (hinvHi : invIdx + 2 ≤ pows.size) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let u := buf[j0]'(by omega)
    let v := buf[j1]'(by omega)
    let w := pows[invIdx]'(by omega)
    let wq := pows[invIdx + 1]'(by omega)
    let t := mulShoup q w wq v
    let s := add2Q q2 u t
    let d := sub2Q q2 u t
    let b1 := buf.set j0 s (by omega)
    let b2 := b1.set j1 d (by rw [Array.size_set]; omega)
    ditInvTopR2Loop q q2 b2 pows (j0 + 1) (j1 + 1) (invIdx - 2) rem'
      (by rw [Array.size_set, Array.size_set]; omega)
      (by rw [Array.size_set, Array.size_set]; omega)
      (by omega) (by omega)

theorem ditInvTopR2Loop_size (q q2 : UInt64) (buf pows : Array UInt64)
    (j0 j1 invIdx rem : Nat)
    (hb0 : j0 + rem ≤ buf.size) (hb1 : j1 + rem ≤ buf.size)
    (hinvLo : 2 * rem ≤ invIdx) (hinvHi : invIdx + 2 ≤ pows.size) :
    (ditInvTopR2Loop q q2 buf pows j0 j1 invIdx rem hb0 hb1 hinvLo hinvHi).size = buf.size := by
  induction rem generalizing buf j0 j1 invIdx with
  | zero => rfl
  | succ rem' ih => unfold ditInvTopR2Loop; rw [ih, Array.size_set, Array.size_set]

private theorem ir4In_p1 {twoN idx rem' step2 ps : Nat}
    (hpHi : twoN ≤ ps) (hpLo : 3 * (idx + (rem' + 1) * step2) ≤ twoN) (hidxPos : 2 ≤ idx) :
    twoN - idx < ps := by have : (rem' + 1) * step2 = rem' * step2 + step2 := Nat.succ_mul rem' step2; omega
private theorem ir4In_p1s {twoN idx rem' step2 ps : Nat}
    (hpHi : twoN ≤ ps) (hpLo : 3 * (idx + (rem' + 1) * step2) ≤ twoN) (hidxPos : 2 ≤ idx) :
    twoN - idx + 1 < ps := by have : (rem' + 1) * step2 = rem' * step2 + step2 := Nat.succ_mul rem' step2; omega
private theorem ir4In_p2 {twoN idx rem' step2 ps : Nat}
    (hpHi : twoN ≤ ps) (hpLo : 3 * (idx + (rem' + 1) * step2) ≤ twoN) (hidxPos : 2 ≤ idx) :
    twoN - (idx + idx) < ps := by have : (rem' + 1) * step2 = rem' * step2 + step2 := Nat.succ_mul rem' step2; omega
private theorem ir4In_p2s {twoN idx rem' step2 ps : Nat}
    (hpHi : twoN ≤ ps) (hpLo : 3 * (idx + (rem' + 1) * step2) ≤ twoN) (hidxPos : 2 ≤ idx) :
    twoN - (idx + idx) + 1 < ps := by have : (rem' + 1) * step2 = rem' * step2 + step2 := Nat.succ_mul rem' step2; omega
private theorem ir4In_p3 {twoN idx rem' step2 ps : Nat}
    (hpHi : twoN ≤ ps) (hpLo : 3 * (idx + (rem' + 1) * step2) ≤ twoN) (hidxPos : 2 ≤ idx) :
    twoN - (idx + idx + idx) < ps := by have : (rem' + 1) * step2 = rem' * step2 + step2 := Nat.succ_mul rem' step2; omega
private theorem ir4In_p3s {twoN idx rem' step2 ps : Nat}
    (hpHi : twoN ≤ ps) (hpLo : 3 * (idx + (rem' + 1) * step2) ≤ twoN) (hidxPos : 2 ≤ idx) :
    twoN - (idx + idx + idx) + 1 < ps := by have : (rem' + 1) * step2 = rem' * step2 + step2 := Nat.succ_mul rem' step2; omega
private theorem ir4In_hNextIdx {idx step2 : Nat} (hidxPos : 2 ≤ idx) : 2 ≤ idx + step2 := by omega

/-- Radix-4 DIT inverse inner loop for one block `[off, off + 4*m)`, processing `i = 1 .. m - 1`
(with `i = 0` handled inline in `ditInvR4Blocks`). Uses shared `pows` via `2*n - {1,2,3}*idx`. -/
def ditInvR4Inner (q q2 iJ iJq : UInt64) (buf pows : Array UInt64)
    (twoN m j0 idx step2 rem : Nat)
    (hb : j0 + 3 * m + rem ≤ buf.size)
    (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (idx + rem * step2) ≤ twoN)
    (hidxPos : 2 ≤ idx) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let j1 := j0 + m
    let j2 := j1 + m
    let j3 := j2 + m
    let y0 := buf[j0]'(r4In_h0 hb)
    let y1 := buf[j1]'(r4In_h1 hb)
    let y2 := buf[j2]'(r4In_h2 hb)
    let y3 := buf[j3]'(r4In_h3 hb)
    let idx2 := idx + idx
    let idx3 := idx2 + idx
    let p1 := twoN - idx
    let p2 := twoN - idx2
    let p3 := twoN - idx3
    let w2 := pows[p2]'(ir4In_p2 hpHi hpLo hidxPos)
    let wq2 := pows[p2 + 1]'(ir4In_p2s hpHi hpLo hidxPos)
    let t1 := mulShoup q w2 wq2 y1
    let w1 := pows[p1]'(ir4In_p1 hpHi hpLo hidxPos)
    let wq1 := pows[p1 + 1]'(ir4In_p1s hpHi hpLo hidxPos)
    let t2 := mulShoup q w1 wq1 y2
    let w3 := pows[p3]'(ir4In_p3 hpHi hpLo hidxPos)
    let wq3 := pows[p3 + 1]'(ir4In_p3s hpHi hpLo hidxPos)
    let t3 := mulShoup q w3 wq3 y3
    let a0 := add2Q q2 y0 t1
    let a1 := sub2Q q2 y0 t1
    let b0 := add2Q q2 t2 t3
    let b1 := mulShoup q iJ iJq (t2 + q2 - t3)
    let v0 := add2Q q2 a0 b0
    let v1 := add2Q q2 a1 b1
    let v2 := sub2Q q2 a0 b0
    let v3 := sub2Q q2 a1 b1
    let buf1 := buf.set j0 v0 (r4In_h0 hb)
    let buf2 := buf1.set j1 v1 (lt_set1 (r4In_h1 hb))
    let buf3 := buf2.set j2 v2 (lt_set1 (lt_set1 (r4In_h2 hb)))
    let buf4 := buf3.set j3 v3 (lt_set1 (lt_set1 (lt_set1 (r4In_h3 hb))))
    ditInvR4Inner q q2 iJ iJq buf4 pows twoN m (j0 + 1) (idx + step2) step2 rem'
      (r4In_hNextB sz_set4 hb) hpHi (r4In_hNextP hpLo) (ir4In_hNextIdx hidxPos)

theorem ditInvR4Inner_size (q q2 iJ iJq : UInt64) (buf pows : Array UInt64)
    (twoN m j0 idx step2 rem : Nat)
    (hb : j0 + 3 * m + rem ≤ buf.size)
    (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (idx + rem * step2) ≤ twoN)
    (hidxPos : 2 ≤ idx) :
    (ditInvR4Inner q q2 iJ iJq buf pows twoN m j0 idx step2 rem hb hpHi hpLo hidxPos).size = buf.size := by
  induction rem generalizing buf j0 idx with
  | zero => rfl
  | succ rem' ih =>
    unfold ditInvR4Inner; rw [ih, Array.size_set, Array.size_set, Array.size_set, Array.size_set]

/-- Block loop for one radix-4 DIT inverse pass across `rem` consecutive blocks of size `4*m`. -/
def ditInvR4Blocks (q q2 iJ iJq : UInt64) (buf pows : Array UInt64)
    (twoN m step2 off rem : Nat) (hm : 1 ≤ m) (hs2 : 2 ≤ step2)
    (hb : off + rem * (4 * m) ≤ buf.size)
    (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (m * step2) ≤ twoN) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    -- i = 0 butterfly: w1 = w2 = w3 = 1, only 1 Shoup mul by iJ
    let j1 := off + m
    let j2 := j1 + m
    let j3 := j2 + m
    let y0 := buf[off]'(r4Blk_h0 hm hb)
    let y1 := buf[j1]'(r4Blk_h1 hm hb)
    let y2 := buf[j2]'(r4Blk_h2 hm hb)
    let y3 := buf[j3]'(r4Blk_h3 hm hb)
    let a0 := add2Q q2 y0 y1
    let a1 := sub2Q q2 y0 y1
    let b0 := add2Q q2 y2 y3
    let b1 := mulShoup q iJ iJq (y2 + q2 - y3)
    let v0 := add2Q q2 a0 b0
    let v1 := add2Q q2 a1 b1
    let v2 := sub2Q q2 a0 b0
    let v3 := sub2Q q2 a1 b1
    let buf1 := buf.set off v0 (r4Blk_h0 hm hb)
    let buf2 := buf1.set j1 v1 (lt_set1 (r4Blk_h1 hm hb))
    let buf3 := buf2.set j2 v2 (lt_set1 (lt_set1 (r4Blk_h2 hm hb)))
    let buf4 := buf3.set j3 v3 (lt_set1 (lt_set1 (lt_set1 (r4Blk_h3 hm hb))))
    let buf5 := ditInvR4Inner q q2 iJ iJq buf4 pows twoN m (off + 1) step2 step2 (m - 1)
      (r4Blk_hInner hm sz_set4 hb) hpHi (r4Blk_hp1 hm hpLo) hs2
    ditInvR4Blocks q q2 iJ iJq buf5 pows twoN m step2 (off + 4 * m) rem' hm hs2
      (r4Blk_hNext ((ditInvR4Inner_size ..).trans sz_set4) hb) hpHi hpLo

theorem ditInvR4Blocks_size (q q2 iJ iJq : UInt64) (buf pows : Array UInt64)
    (twoN m step2 off rem : Nat) (hm : 1 ≤ m) (hs2 : 2 ≤ step2)
    (hb : off + rem * (4 * m) ≤ buf.size)
    (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (m * step2) ≤ twoN) :
    (ditInvR4Blocks q q2 iJ iJq buf pows twoN m step2 off rem hm hs2 hb hpHi hpLo).size = buf.size := by
  induction rem generalizing buf off with
  | zero => rfl
  | succ rem' ih =>
    unfold ditInvR4Blocks
    rw [ih, ditInvR4Inner_size, Array.size_set, Array.size_set, Array.size_set, Array.size_set]

/-- Radix-4 DIT inverse stage driver running `rem` passes bottom-up (`m` multiplies by 4 each pass,
`numBlocks = baseNb * 4 ^ rem'`, `step2 = baseStep * 4 ^ rem'`). -/
def ditInvR4Stages (q q2 iJ iJq : UInt64) (buf pows : Array UInt64)
    (twoN baseNb baseStep rem numBlocks m step2 : Nat)
    (hm : 1 ≤ m) (hbs : 2 ≤ baseStep)
    (hsz : numBlocks * (4 * m) = buf.size)
    (hnbEq : rem = 0 ∨ numBlocks = baseNb * 4 ^ (rem - 1))
    (hstEq : rem = 0 ∨ step2 = baseStep * 4 ^ (rem - 1))
    (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (m * step2) ≤ twoN) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    have hs2 : 2 ≤ step2 := by
      rcases hstEq with h0 | heq
      · cases h0
      · simp only [Nat.add_sub_cancel] at heq
        have hp1 : 1 ≤ 4 ^ rem' := Nat.one_le_pow _ _ (by decide)
        have hle : baseStep ≤ baseStep * 4 ^ rem' := Nat.le_mul_of_pos_right _ hp1
        omega
    have hhb : 0 + numBlocks * (4 * m) ≤ buf.size := by rw [Nat.zero_add, hsz]; exact Nat.le_refl _
    let buf' := ditInvR4Blocks q q2 iJ iJq buf pows twoN m step2 0 numBlocks hm hs2 hhb hpHi hpLo
    have hsz' : buf'.size = buf.size := ditInvR4Blocks_size ..
    match rem' with
    | 0 => buf'
    | rem'' + 1 =>
      have hnb1 : numBlocks = baseNb * 4 ^ (rem'' + 1) := by
        rcases hnbEq with h0 | heq
        · cases h0
        · simpa using heq
      have hst1 : step2 = baseStep * 4 ^ (rem'' + 1) := by
        rcases hstEq with h0 | heq
        · cases h0
        · simpa using heq
      have hnbDiv : numBlocks / 4 = baseNb * 4 ^ rem'' := by
        rw [hnb1, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 4)]
      have hstDiv : step2 / 4 = baseStep * 4 ^ rem'' := by
        rw [hst1, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 4)]
      have hnb4 : 4 * (numBlocks / 4) = numBlocks := by
        rw [hnbDiv, hnb1, Nat.pow_succ]; ac_rfl
      have hst4 : 4 * (step2 / 4) = step2 := by
        rw [hstDiv, hst1, Nat.pow_succ]; ac_rfl
      have hszNext : (numBlocks / 4) * (4 * (4 * m)) = buf'.size := by
        rw [hsz', ← hsz]
        calc (numBlocks / 4) * (4 * (4 * m))
            = (numBlocks / 4 * 4) * (4 * m) := (Nat.mul_assoc ..).symm
          _ = (4 * (numBlocks / 4)) * (4 * m) := by rw [Nat.mul_comm (numBlocks / 4) 4]
          _ = numBlocks * (4 * m) := by rw [hnb4]
      have hpNext : 3 * ((4 * m) * (step2 / 4)) ≤ twoN := by
        have : (4 * m) * (step2 / 4) = m * step2 := by
          calc (4 * m) * (step2 / 4)
              = m * (4 * (step2 / 4)) := by rw [Nat.mul_comm 4 m, Nat.mul_assoc]
            _ = m * step2 := by rw [hst4]
        rw [this]; exact hpLo
      ditInvR4Stages q q2 iJ iJq buf' pows twoN baseNb baseStep (rem'' + 1)
        (numBlocks / 4) (4 * m) (step2 / 4) (by omega) hbs hszNext
        (Or.inr (by simpa using hnbDiv)) (Or.inr (by simpa using hstDiv)) hpHi hpNext

theorem ditInvR4Stages_size (q q2 iJ iJq : UInt64) (buf pows : Array UInt64)
    (twoN baseNb baseStep rem numBlocks m step2 : Nat)
    (hm : 1 ≤ m) (hbs : 2 ≤ baseStep)
    (hsz : numBlocks * (4 * m) = buf.size)
    (hnbEq : rem = 0 ∨ numBlocks = baseNb * 4 ^ (rem - 1))
    (hstEq : rem = 0 ∨ step2 = baseStep * 4 ^ (rem - 1))
    (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (m * step2) ≤ twoN) :
    (ditInvR4Stages q q2 iJ iJq buf pows twoN baseNb baseStep rem numBlocks m step2
      hm hbs hsz hnbEq hstEq hpHi hpLo).size = buf.size := by
  induction rem generalizing buf numBlocks m step2 with
  | zero => rfl
  | succ rem' ih =>
    unfold ditInvR4Stages
    cases rem' with
    | zero => exact ditInvR4Blocks_size ..
    | succ rem'' => dsimp only; rw [ih, ditInvR4Blocks_size]

private theorem ditInvQ_nb0 {k n : Nat} (hn : n = 2 ^ k) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    4 * (n / 4) = n := by
  have h2k : 2 ^ k = 2 ^ (k - 2) * 4 := by
    have hk : k = (k - 2) + 2 := by omega
    rw [hk, Nat.pow_add]; rfl
  omega

private theorem ditInvQ_odd_nPow {k n : Nat} (hn : n = 2 ^ k) (hkOdd : k % 2 = 1)
    (hp2 : 2 ≤ (k - 1) / 2) :
    n = 2 * 4 ^ ((k - 1) / 2 - 1 - 1) * 16 := by
  have h2 : 2 ^ (2 * ((k - 1) / 2 - 1 - 1)) = 4 ^ ((k - 1) / 2 - 1 - 1) := by rw [Nat.pow_mul]
  have hsum : k = 1 + 2 * ((k - 1) / 2 - 1 - 1) + 4 := by omega
  calc n = 2 ^ k := hn
    _ = 2 ^ (1 + 2 * ((k - 1) / 2 - 1 - 1) + 4) := congrArg (2 ^ ·) hsum
    _ = 2 ^ 1 * 2 ^ (2 * ((k - 1) / 2 - 1 - 1)) * 2 ^ 4 := by rw [Nat.pow_add, Nat.pow_add]
    _ = 2 * 4 ^ ((k - 1) / 2 - 1 - 1) * 16 := by rw [h2]

private theorem ditInvQ_odd_nbPow {k n : Nat} (hn : n = 2 ^ k) (hkOdd : k % 2 = 1)
    (hp2 : 2 ≤ (k - 1) / 2) :
    (n / 4) / 4 = 2 * 4 ^ ((k - 1) / 2 - 1 - 1) := by
  have hnPow := ditInvQ_odd_nPow hn hkOdd hp2
  omega

private theorem ditInvQ_odd_sz {k n sz : Nat} (hn : n = 2 ^ k) (hsz : sz = n)
    (hkOdd : k % 2 = 1) (hp2 : 2 ≤ (k - 1) / 2) :
    ((n / 4) / 4) * (4 * 4) = sz := by
  have hnb := ditInvQ_odd_nbPow hn hkOdd hp2
  have hnPow := ditInvQ_odd_nPow hn hkOdd hp2
  rw [hsz, hnb, hnPow]

private theorem ditInvQ_odd_pLo {k n : Nat} (hn : n = 2 ^ k) (hkOdd : k % 2 = 1)
    (hp2 : 2 ≤ (k - 1) / 2) :
    3 * (4 * (4 * 4 ^ ((k - 1) / 2 - 1 - 1))) ≤ 2 * n := by
  have hnPow := ditInvQ_odd_nPow hn hkOdd hp2
  omega

private theorem ditInvQ_halfPos {k n : Nat} (hn : n = 2 ^ k) (hk0 : k ≠ 0) :
    1 ≤ n / 2 ∧ 2 * (n / 2) = n := by
  have h2k : 2 ^ k = 2 ^ (k - 1) * 2 := by
    cases k with
    | zero => omega
    | succ k' => rw [Nat.pow_succ]; simp
  have hpos := Nat.two_pow_pos (k - 1)
  omega

private theorem ditInvQ_even_nPow {k n : Nat} (hn : n = 2 ^ k) (hkOdd : ¬ k % 2 = 1)
    (hp2 : 2 ≤ k / 2) :
    n = 4 ^ (k / 2 - 1 - 1) * 16 := by
  have h2 : 2 ^ (2 * (k / 2 - 1 - 1)) = 4 ^ (k / 2 - 1 - 1) := by rw [Nat.pow_mul]
  have hsum : k = 2 * (k / 2 - 1 - 1) + 4 := by omega
  calc n = 2 ^ k := hn
    _ = 2 ^ (2 * (k / 2 - 1 - 1) + 4) := congrArg (2 ^ ·) hsum
    _ = 2 ^ (2 * (k / 2 - 1 - 1)) * 2 ^ 4 := by rw [Nat.pow_add]
    _ = 4 ^ (k / 2 - 1 - 1) * 16 := by rw [h2]

private theorem ditInvQ_even_nbPow {k n : Nat} (hn : n = 2 ^ k) (hkOdd : ¬ k % 2 = 1)
    (hp2 : 2 ≤ k / 2) :
    (n / 4) / 4 = 1 * 4 ^ (k / 2 - 1 - 1) := by
  have hnPow := ditInvQ_even_nPow hn hkOdd hp2
  omega

private theorem ditInvQ_even_sz {k n sz : Nat} (hn : n = 2 ^ k) (hsz : sz = n)
    (hkOdd : ¬ k % 2 = 1) (hp2 : 2 ≤ k / 2) :
    ((n / 4) / 4) * (4 * 4) = sz := by
  have hnb := ditInvQ_even_nbPow hn hkOdd hp2
  have hnPow := ditInvQ_even_nPow hn hkOdd hp2
  rw [hsz, hnb, Nat.one_mul, hnPow]

private theorem ditInvQ_even_pLo {k n : Nat} (hn : n = 2 ^ k) (hkOdd : ¬ k % 2 = 1)
    (hp2 : 2 ≤ k / 2) :
    3 * (4 * (2 * 4 ^ (k / 2 - 1 - 1))) ≤ 2 * n := by
  have hnPow := ditInvQ_even_nPow hn hkOdd hp2
  omega

private theorem ditInvQ_top_h0 {k n sz : Nat} (hn : n = 2 ^ k) (hk0 : k ≠ 0) (hb2 : sz = n) :
    0 < sz := by have := ditInvQ_halfPos hn hk0; omega
private theorem ditInvQ_top_hh {k n sz : Nat} (hn : n = 2 ^ k) (hk0 : k ≠ 0) (hb2 : sz = n) :
    n / 2 < sz := by have := ditInvQ_halfPos hn hk0; omega
private theorem ditInvQ_top_r1 {k n sz : Nat} (hn : n = 2 ^ k) (hk0 : k ≠ 0) (hb3 : sz = n) :
    1 + (n / 2 - 1) ≤ sz := by have := ditInvQ_halfPos hn hk0; omega
private theorem ditInvQ_top_r2 {k n sz : Nat} (hn : n = 2 ^ k) (hk0 : k ≠ 0) (hb3 : sz = n) :
    n / 2 + 1 + (n / 2 - 1) ≤ sz := by have := ditInvQ_halfPos hn hk0; omega
private theorem ditInvQ_top_r3 {k n : Nat} (hn : n = 2 ^ k) (hk0 : k ≠ 0) :
    2 * (n / 2 - 1) ≤ 2 * n - 2 := by have := ditInvQ_halfPos hn hk0; omega
private theorem ditInvQ_top_r4 {k n ps : Nat} (hn : n = 2 ^ k) (hk0 : k ≠ 0) (hpows : ps = 2 * n) :
    2 * n - 2 + 2 ≤ ps := by have := ditInvQ_halfPos hn hk0; omega
private theorem ditInvQ_pows_le {n ps : Nat} (hpows : ps = 2 * n) : 2 * n ≤ ps := by omega
private theorem ditInvQ_odd_stPow {k n : Nat} (hn : n = 2 ^ k) (hkOdd : k % 2 = 1)
    (hp2 : 2 ≤ (k - 1) / 2) :
    2 * ((n / 4) / 4) = 4 * 4 ^ ((k - 1) / 2 - 1 - 1) := by
  rw [ditInvQ_odd_nbPow hn hkOdd hp2]; omega
private theorem ditInvQ_odd_pLo2 {k n : Nat} (hn : n = 2 ^ k) (hkOdd : k % 2 = 1)
    (hp2 : 2 ≤ (k - 1) / 2) :
    3 * (4 * (2 * ((n / 4) / 4))) ≤ 2 * n := by
  rw [ditInvQ_odd_nbPow hn hkOdd hp2]; have := ditInvQ_odd_pLo hn hkOdd hp2; omega
private theorem ditInvQ_even_stPow {k n : Nat} (hn : n = 2 ^ k) (hkOdd : ¬ k % 2 = 1)
    (hp2 : 2 ≤ k / 2) :
    2 * ((n / 4) / 4) = 2 * 4 ^ (k / 2 - 1 - 1) := by
  rw [ditInvQ_even_nbPow hn hkOdd hp2]; omega
private theorem ditInvQ_even_pLo2 {k n : Nat} (hn : n = 2 ^ k) (hkOdd : ¬ k % 2 = 1)
    (hp2 : 2 ≤ k / 2) :
    3 * (4 * (2 * ((n / 4) / 4))) ≤ 2 * n := by
  rw [ditInvQ_even_nbPow hn hkOdd hp2]; have := ditInvQ_even_pLo hn hkOdd hp2; omega
private theorem ditInvQ_nb0_hb {k n sz : Nat} (hn : n = 2 ^ k) (hbuf : sz = n)
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) : 0 + 4 * (n / 4) ≤ sz := by
  have := ditInvQ_nb0 hn hk0 hk1; omega

/-- Top radix-2 pass of odd-`k` DIT inverse NTT (`b2.size = n`). -/
def ditInvQ_oddTop (q q2 : UInt64) (b2 pows : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hk0 : k ≠ 0) (hb2 : b2.size = n) (hpows : pows.size = 2 * n) : Array UInt64 :=
  let half := n / 2
  let u0 := b2[0]'(ditInvQ_top_h0 hn hk0 hb2)
  let v0 := b2[half]'(ditInvQ_top_hh hn hk0 hb2)
  let b3 := set2 b2 0 half (add2Q q2 u0 v0) (sub2Q q2 u0 v0)
    (ditInvQ_top_h0 hn hk0 hb2) (ditInvQ_top_hh hn hk0 hb2)
  ditInvTopR2Loop q q2 b3 pows 1 (half + 1) (2 * n - 2) (half - 1)
    (ditInvQ_top_r1 hn hk0 ((set2_size ..).trans hb2))
    (ditInvQ_top_r2 hn hk0 ((set2_size ..).trans hb2))
    (ditInvQ_top_r3 hn hk0)
    (ditInvQ_top_r4 hn hk0 hpows)

theorem ditInvQ_oddTop_size (q q2 : UInt64) (b2 pows : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hk0 : k ≠ 0) (hb2 : b2.size = n) (hpows : pows.size = 2 * n) :
    (ditInvQ_oddTop q q2 b2 pows k n hn hk0 hb2 hpows).size = n := by
  unfold ditInvQ_oddTop; rw [ditInvTopR2Loop_size, set2_size, hb2]

/-- Full DIT inverse NTT of size `n = 2^k` (`buf.size = n`, `pows.size = 2 * n`), reusing the
forward twiddle table `pows`. -/
def ditInvQ (q q2 iJ iJq : UInt64) (buf pows : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hbuf : buf.size = n) (hpows : pows.size = 2 * n) : Array UInt64 :=
  if hk0 : k = 0 then buf
  else if hk1 : k = 1 then
    ditInvStage1 q2 buf 0 1 (by rw [hbuf, hn, hk1]; decide)
  else if hkOdd : k % 2 = 1 then
    let pairs := (k - 1) / 2
    let nb0 := n / 4
    let b1 := ditInvFirst2 q q2 iJ iJq buf 0 nb0 (ditInvQ_nb0_hb hn hbuf hk0 hk1)
    if hp2 : 2 ≤ pairs then
      let rem := pairs - 1
      let nb := nb0 / 4
      let step2 := 2 * nb
      let b2 := ditInvR4Stages q q2 iJ iJq b1 pows (2 * n) 2 4 rem nb 4 step2
        (by decide) (by decide)
        (ditInvQ_odd_sz hn ((ditInvFirst2_size ..).trans hbuf) hkOdd hp2)
        (Or.inr (ditInvQ_odd_nbPow hn hkOdd hp2))
        (Or.inr (ditInvQ_odd_stPow hn hkOdd hp2))
        (ditInvQ_pows_le hpows)
        (ditInvQ_odd_pLo2 hn hkOdd hp2)
      ditInvQ_oddTop q q2 b2 pows k n hn hk0
        ((ditInvR4Stages_size ..).trans ((ditInvFirst2_size ..).trans hbuf)) hpows
    else
      ditInvQ_oddTop q q2 b1 pows k n hn hk0 ((ditInvFirst2_size ..).trans hbuf) hpows
  else
    let pairs := k / 2
    let nb0 := n / 4
    let b1 := ditInvFirst2 q q2 iJ iJq buf 0 nb0 (ditInvQ_nb0_hb hn hbuf hk0 hk1)
    if hp2 : 2 ≤ pairs then
      let rem := pairs - 1
      let nb := nb0 / 4
      let step2 := 2 * nb
      ditInvR4Stages q q2 iJ iJq b1 pows (2 * n) 1 2 rem nb 4 step2
        (by decide) (by decide)
        (ditInvQ_even_sz hn ((ditInvFirst2_size ..).trans hbuf) hkOdd hp2)
        (Or.inr (ditInvQ_even_nbPow hn hkOdd hp2))
        (Or.inr (ditInvQ_even_stPow hn hkOdd hp2))
        (ditInvQ_pows_le hpows)
        (ditInvQ_even_pLo2 hn hkOdd hp2)
    else b1

theorem ditInvQ_size (q q2 iJ iJq : UInt64) (buf pows : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hbuf : buf.size = n) (hpows : pows.size = 2 * n) :
    (ditInvQ q q2 iJ iJq buf pows k n hn hbuf hpows).size = n := by
  unfold ditInvQ
  split
  · exact hbuf
  · split
    · rw [ditInvStage1_size, hbuf]
    · split
      · dsimp only
        split
        · exact ditInvQ_oddTop_size ..
        · exact ditInvQ_oddTop_size ..
      · dsimp only
        split
        · rw [ditInvR4Stages_size, ditInvFirst2_size, hbuf]
        · rw [ditInvFirst2_size, hbuf]

/-! ## Raw UInt32-Indexed Runtime Kernels (Zero Tagged-Nat Index Arithmetic) -/

private theorem u32_add {a b : UInt32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

private theorem u32_sub {a b : UInt32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr h)]

private theorem u32_ofNat {n : Nat} (h : n < 2 ^ 32) :
    (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem u32_0 : (0 : UInt32).toNat = 0 := rfl
private theorem u32_1 : (1 : UInt32).toNat = 1 := rfl
private theorem u32_2 : (2 : UInt32).toNat = 2 := rfl
private theorem u32_3 : (3 : UInt32).toNat = 3 := rfl
private theorem u32_4 : (4 : UInt32).toNat = 4 := rfl
private theorem u32_0_le {a b : Nat} (h : a ≤ b) : (0 : UInt32).toNat + a ≤ b := by rw [u32_0]; omega
private theorem u32_0_lt {a : Nat} (h : a < 2 ^ 32) : (0 : UInt32).toNat + a < 2 ^ 32 := by rw [u32_0]; omega

private theorem u32_inc_lt {i : UInt32} {rem' sz : Nat} (h : i.toNat + (rem' + 1) ≤ sz) :
    i.toNat < sz := by omega
private theorem u32_inc_next {i : UInt32} {rem' sz : Nat}
    (h : i.toNat + (rem' + 1) ≤ sz) (h32 : i.toNat + (rem' + 1) < 2 ^ 32) :
    (i + 1).toNat + rem' ≤ sz := by rw [u32_add (by rw [u32_1]; omega), u32_1]; omega
private theorem u32_inc_next32 {i : UInt32} {rem' : Nat}
    (h32 : i.toNat + (rem' + 1) < 2 ^ 32) :
    (i + 1).toNat + rem' < 2 ^ 32 := by rw [u32_add (by rw [u32_1]; omega), u32_1]; omega
private theorem u32_inc_next_sz {i : UInt32} {rem' sz1 sz2 : Nat} (hsz : sz1 = sz2)
    (h : i.toNat + (rem' + 1) ≤ sz2) (h32 : i.toNat + (rem' + 1) < 2 ^ 32) :
    (i + 1).toNat + rem' ≤ sz1 := by rw [hsz, u32_add (by rw [u32_1]; omega), u32_1]; omega

/-- Raw `UInt32`-indexed `loadModPush`. -/
def loadModPushU32 (q qInv125 : UInt64) (a dst : Array UInt64) (i : UInt32) (rem : Nat)
    (ha : i.toNat + rem ≤ a.size) (h32 : i.toNat + rem < 2 ^ 32) : Array UInt64 :=
  match rem with
  | 0 => dst
  | rem' + 1 =>
    let v := reduceLimbQ q qInv125 (a[i.toNat]'(u32_inc_lt ha))
    loadModPushU32 q qInv125 a (dst.push v) (i + 1) rem'
      (u32_inc_next ha h32) (u32_inc_next32 h32)

theorem loadModPushU32_size (q qInv125 : UInt64) (a dst : Array UInt64) (i : UInt32) (rem : Nat)
    (ha : i.toNat + rem ≤ a.size) (h32 : i.toNat + rem < 2 ^ 32) :
    (loadModPushU32 q qInv125 a dst i rem ha h32).size = dst.size + rem := by
  induction rem generalizing dst i with
  | zero => simp [loadModPushU32]
  | succ rem' ih => unfold loadModPushU32; rw [ih, Array.size_push]; omega

/-- Raw `UInt32`-indexed `loadModQ` (when `n < 2 ^ 32`). -/
def loadModQU32 (q qInv125 : UInt64) (a : Array UInt64) (n : Nat)
    (ha : a.size ≤ n) (h32 : n < 2 ^ 32) : Array UInt64 :=
  let dst := loadModPushU32 q qInv125 a (Array.emptyWithCapacity n) 0 a.size
    (u32_0_le (Nat.le_refl _)) (u32_0_lt (by omega))
  zeroPush4 dst 0 (n - a.size)

theorem loadModQU32_size (q qInv125 : UInt64) (a : Array UInt64) (n : Nat)
    (ha : a.size ≤ n) (h32 : n < 2 ^ 32) :
    (loadModQU32 q qInv125 a n ha h32).size = n := by
  unfold loadModQU32
  have he : (Array.emptyWithCapacity (α := UInt64) n).size = 0 := rfl
  rw [← Array.length_toList, zeroPush4_toList, List.length_append, List.length_replicate,
    Array.length_toList, loadModPushU32_size, he]; omega

private theorem u32_hi_p0 {pos : UInt32} {rem' sz : Nat} (h : pos.toNat + 2 * (rem' + 1) ≤ sz) :
    pos.toNat < sz := by omega
private theorem u32_hi_p1 {pos : UInt32} {rem' sz : Nat}
    (h : pos.toNat + 2 * (rem' + 1) ≤ sz) (h32 : pos.toNat + 2 * (rem' + 1) < 2 ^ 32) :
    (pos + 1).toNat < sz := by rw [u32_add (by rw [u32_1]; omega), u32_1]; omega
private theorem u32_hi_next {pos : UInt32} {rem' sz : Nat}
    (h : pos.toNat + 2 * (rem' + 1) ≤ sz) (h32 : pos.toNat + 2 * (rem' + 1) < 2 ^ 32) :
    (pos + 2).toNat + 2 * rem' ≤ sz + 1 + 1 := by rw [u32_add (by rw [u32_2]; omega), u32_2]; omega
private theorem u32_hi_next32 {pos : UInt32} {rem' : Nat}
    (h32 : pos.toNat + 2 * (rem' + 1) < 2 ^ 32) :
    (pos + 2).toNat + 2 * rem' < 2 ^ 32 := by rw [u32_add (by rw [u32_2]; omega), u32_2]; omega

/-- Raw `UInt32`-indexed `fillPowsHiPush`. -/
def fillPowsHiPushU32 (q : UInt64) (pows : Array UInt64) (pos : UInt32) (rem : Nat)
    (hlo : pos.toNat + 2 * rem ≤ pows.size) (h32 : pos.toNat + 2 * rem < 2 ^ 32) : Array UInt64 :=
  match rem with
  | 0 => pows
  | rem' + 1 =>
    let w := pows[pos.toNat]'(u32_hi_p0 hlo)
    let wq := pows[(pos + 1).toNat]'(u32_hi_p1 hlo h32)
    let p2 := (pows.push (q - w)).push ((0 - 1) - wq)
    fillPowsHiPushU32 q p2 (pos + 2) rem'
      (by rw [Array.size_push, Array.size_push]; exact u32_hi_next hlo h32) (u32_hi_next32 h32)

theorem fillPowsHiPushU32_size (q : UInt64) (pows : Array UInt64) (pos : UInt32) (rem : Nat)
    (hlo : pos.toNat + 2 * rem ≤ pows.size) (h32 : pos.toNat + 2 * rem < 2 ^ 32) :
    (fillPowsHiPushU32 q pows pos rem hlo h32).size = pows.size + 2 * rem := by
  induction rem generalizing pows pos with
  | zero => simp [fillPowsHiPushU32]
  | succ rem' ih => unfold fillPowsHiPushU32; rw [ih, Array.size_push, Array.size_push]; omega

/-- Raw `UInt32`-indexed `buildPows` (when `4 * half < 2 ^ 32`). -/
def buildPowsU32 (q qNorm qRecip root : UInt64) (half : Nat) (h32 : 4 * half < 2 ^ 32) : Array UInt64 :=
  let rootQ := shoupQ qNorm qRecip root
  let pLo := fillPowsLoPush q qNorm qRecip root rootQ (Array.emptyWithCapacity (4 * half)) half 1
  fillPowsHiPushU32 q pLo 0 half (u32_0_le (by rw [fillPowsLoPush_size]; omega)) (u32_0_lt (by omega))

theorem buildPowsU32_size (q qNorm qRecip root : UInt64) (half : Nat) (h32 : 4 * half < 2 ^ 32) :
    (buildPowsU32 q qNorm qRecip root half h32).size = 4 * half := by
  unfold buildPowsU32
  have he : (Array.emptyWithCapacity (α := UInt64) (4 * half)).size = 0 := rfl
  rw [fillPowsHiPushU32_size, fillPowsLoPush_size, he]; omega

/-- Raw `UInt32`-indexed in-place `pointwiseMulQLoop`. -/
@[extern_certified "ixmp_ntt_pointwise_mul_scalar" modern 5 0 0 0,
  extern_certified "ixmp_ntt_pointwise_mul_avx512" avx512 5 0 0 0]
def pointwiseMulQLoopU32 (q qInv : UInt64) (buf1 buf2 : Array UInt64) (i : UInt32) (rem : Nat)
    (h1 : i.toNat + rem ≤ buf1.size) (h2 : i.toNat + rem ≤ buf2.size)
    (h32 : i.toNat + rem < 2 ^ 32) : Array UInt64 :=
  match rem with
  | 0 => buf1
  | rem' + 1 =>
    let p := mulMont q qInv (buf1[i.toNat]'(u32_inc_lt h1)) (buf2[i.toNat]'(u32_inc_lt h2))
    let buf1' := buf1.set i.toNat p (u32_inc_lt h1)
    pointwiseMulQLoopU32 q qInv buf1' buf2 (i + 1) rem'
      (u32_inc_next_sz (Array.size_set ..) h1 h32) (u32_inc_next h2 h32) (u32_inc_next32 h32)

theorem pointwiseMulQLoopU32_size (q qInv : UInt64) (buf1 buf2 : Array UInt64) (i : UInt32) (rem : Nat)
    (h1 : i.toNat + rem ≤ buf1.size) (h2 : i.toNat + rem ≤ buf2.size)
    (h32 : i.toNat + rem < 2 ^ 32) :
    (pointwiseMulQLoopU32 q qInv buf1 buf2 i rem h1 h2 h32).size = buf1.size := by
  induction rem generalizing buf1 i with
  | zero => rfl
  | succ rem' ih => unfold pointwiseMulQLoopU32; rw [ih, Array.size_set]

/-- Raw `UInt32`-indexed in-place `pointwiseSqrQLoop`. -/
@[extern_certified "ixmp_ntt_pointwise_sqr_scalar" modern 4 0 0 0,
  extern_certified "ixmp_ntt_pointwise_sqr_avx512" avx512 4 0 0 0]
def pointwiseSqrQLoopU32 (q qInv : UInt64) (buf : Array UInt64) (i : UInt32) (rem : Nat)
    (h : i.toNat + rem ≤ buf.size) (h32 : i.toNat + rem < 2 ^ 32) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let x := buf[i.toNat]'(u32_inc_lt h)
    let buf' := buf.set i.toNat (mulMont q qInv x x) (u32_inc_lt h)
    pointwiseSqrQLoopU32 q qInv buf' (i + 1) rem'
      (u32_inc_next_sz (Array.size_set ..) h h32) (u32_inc_next32 h32)

theorem pointwiseSqrQLoopU32_size (q qInv : UInt64) (buf : Array UInt64) (i : UInt32) (rem : Nat)
    (h : i.toNat + rem ≤ buf.size) (h32 : i.toNat + rem < 2 ^ 32) :
    (pointwiseSqrQLoopU32 q qInv buf i rem h h32).size = buf.size := by
  induction rem generalizing buf i with
  | zero => rfl
  | succ rem' ih => unfold pointwiseSqrQLoopU32; rw [ih, Array.size_set]

/-- Raw `UInt32`-indexed non-mutating `pointwiseMulPushQ`. -/
def pointwiseMulPushQU32 (q qInv : UInt64) (f1 f2 dst : Array UInt64) (i : UInt32) (rem : Nat)
    (h1 : i.toNat + rem ≤ f1.size) (h2 : i.toNat + rem ≤ f2.size)
    (h32 : i.toNat + rem < 2 ^ 32) : Array UInt64 :=
  match rem with
  | 0 => dst
  | rem' + 1 =>
    let p := mulMont q qInv (f1[i.toNat]'(u32_inc_lt h1)) (f2[i.toNat]'(u32_inc_lt h2))
    pointwiseMulPushQU32 q qInv f1 f2 (dst.push p) (i + 1) rem'
      (u32_inc_next h1 h32) (u32_inc_next h2 h32) (u32_inc_next32 h32)

theorem pointwiseMulPushQU32_size (q qInv : UInt64) (f1 f2 dst : Array UInt64) (i : UInt32) (rem : Nat)
    (h1 : i.toNat + rem ≤ f1.size) (h2 : i.toNat + rem ≤ f2.size)
    (h32 : i.toNat + rem < 2 ^ 32) :
    (pointwiseMulPushQU32 q qInv f1 f2 dst i rem h1 h2 h32).size = dst.size + rem := by
  induction rem generalizing dst i with
  | zero => simp [pointwiseMulPushQU32]
  | succ rem' ih => unfold pointwiseMulPushQU32; rw [ih, Array.size_push]; omega

private theorem u32_l2_0 {j : UInt32} {rem' sz : Nat} (hb : j.toNat + 4 * (rem' + 1) ≤ sz) :
    j.toNat < sz := by omega
private theorem u32_l2_1 {j : UInt32} {rem' sz : Nat}
    (hb : j.toNat + 4 * (rem' + 1) ≤ sz) (h32 : j.toNat + 4 * (rem' + 1) < 2 ^ 32) :
    (j + 1).toNat < sz := by rw [u32_add (by rw [u32_1]; omega), u32_1]; omega
private theorem u32_l2_2 {j : UInt32} {rem' sz : Nat}
    (hb : j.toNat + 4 * (rem' + 1) ≤ sz) (h32 : j.toNat + 4 * (rem' + 1) < 2 ^ 32) :
    (j + 2).toNat < sz := by rw [u32_add (by rw [u32_2]; omega), u32_2]; omega
private theorem u32_l2_3 {j : UInt32} {rem' sz : Nat}
    (hb : j.toNat + 4 * (rem' + 1) ≤ sz) (h32 : j.toNat + 4 * (rem' + 1) < 2 ^ 32) :
    (j + 3).toNat < sz := by rw [u32_add (by rw [u32_3]; omega), u32_3]; omega
private theorem u32_l2_next {j : UInt32} {rem' sz1 sz2 : Nat} (hsz : sz1 = sz2)
    (hb : j.toNat + 4 * (rem' + 1) ≤ sz2) (h32 : j.toNat + 4 * (rem' + 1) < 2 ^ 32) :
    (j + 4).toNat + 4 * rem' ≤ sz1 := by rw [hsz, u32_add (by rw [u32_4]; omega), u32_4]; omega
private theorem u32_l2_next32 {j : UInt32} {rem' : Nat}
    (h32 : j.toNat + 4 * (rem' + 1) < 2 ^ 32) :
    (j + 4).toNat + 4 * rem' < 2 ^ 32 := by rw [u32_add (by rw [u32_4]; omega), u32_4]; omega

/-- Raw `UInt32`-indexed `difFwdLast2`. -/
@[extern_certified "ixmp_ntt_dif_last2_scalar" modern 6 0 0 48,
  extern_certified "ixmp_ntt_dif_last2_avx512" avx512 6 0 0 48]
def difFwdLast2U32 (q q2 J Jq : UInt64) (buf : Array UInt64) (j : UInt32) (rem : Nat)
    (hb : j.toNat + 4 * rem ≤ buf.size) (h32 : j.toNat + 4 * rem < 2 ^ 32) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let j1 := j + 1
    let j2 := j + 2
    let j3 := j + 3
    let x0 := buf[j.toNat]'(u32_l2_0 hb)
    let x1 := buf[j1.toNat]'(u32_l2_1 hb h32)
    let x2 := buf[j2.toNat]'(u32_l2_2 hb h32)
    let x3 := buf[j3.toNat]'(u32_l2_3 hb h32)
    let a0 := add2Q q2 x0 x2
    let d0 := sub2Q q2 x0 x2
    let a1 := add2Q q2 x1 x3
    let d1 := mulShoup q J Jq (x1 + q2 - x3)
    let b1 := buf.set j.toNat (add2Q q2 a0 a1) (u32_l2_0 hb)
    let b2 := b1.set j1.toNat (sub2Q q2 a0 a1) (lt_set1 (u32_l2_1 hb h32))
    let b3 := b2.set j2.toNat (add2Q q2 d0 d1) (lt_set1 (lt_set1 (u32_l2_2 hb h32)))
    let b4 := b3.set j3.toNat (sub2Q q2 d0 d1) (lt_set1 (lt_set1 (lt_set1 (u32_l2_3 hb h32))))
    difFwdLast2U32 q q2 J Jq b4 (j + 4) rem' (u32_l2_next sz_set4 hb h32) (u32_l2_next32 h32)

theorem difFwdLast2U32_size (q q2 J Jq : UInt64) (buf : Array UInt64) (j : UInt32) (rem : Nat)
    (hb : j.toNat + 4 * rem ≤ buf.size) (h32 : j.toNat + 4 * rem < 2 ^ 32) :
    (difFwdLast2U32 q q2 J Jq buf j rem hb h32).size = buf.size := by
  induction rem generalizing buf j with
  | zero => rfl
  | succ rem' ih =>
    unfold difFwdLast2U32; rw [ih, Array.size_set, Array.size_set, Array.size_set, Array.size_set]

/-- Raw `UInt32`-indexed `ditInvFirst2`. -/
@[extern_certified "ixmp_ntt_dit_first2_scalar" modern 6 0 0 48,
  extern_certified "ixmp_ntt_dit_first2_avx512" avx512 6 0 0 48]
def ditInvFirst2U32 (q q2 iJ iJq : UInt64) (buf : Array UInt64) (j : UInt32) (rem : Nat)
    (hb : j.toNat + 4 * rem ≤ buf.size) (h32 : j.toNat + 4 * rem < 2 ^ 32) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let j1 := j + 1
    let j2 := j + 2
    let j3 := j + 3
    let y0 := buf[j.toNat]'(u32_l2_0 hb)
    let y1 := buf[j1.toNat]'(u32_l2_1 hb h32)
    let y2 := buf[j2.toNat]'(u32_l2_2 hb h32)
    let y3 := buf[j3.toNat]'(u32_l2_3 hb h32)
    let a0 := add2Q q2 y0 y1
    let a1 := sub2Q q2 y0 y1
    let b0 := add2Q q2 y2 y3
    let b1 := mulShoup q iJ iJq (y2 + q2 - y3)
    let buf1 := buf.set j.toNat (add2Q q2 a0 b0) (u32_l2_0 hb)
    let buf2 := buf1.set j1.toNat (add2Q q2 a1 b1) (lt_set1 (u32_l2_1 hb h32))
    let buf3 := buf2.set j2.toNat (sub2Q q2 a0 b0) (lt_set1 (lt_set1 (u32_l2_2 hb h32)))
    let buf4 := buf3.set j3.toNat (sub2Q q2 a1 b1) (lt_set1 (lt_set1 (lt_set1 (u32_l2_3 hb h32))))
    ditInvFirst2U32 q q2 iJ iJq buf4 (j + 4) rem' (u32_l2_next sz_set4 hb h32) (u32_l2_next32 h32)

theorem ditInvFirst2U32_size (q q2 iJ iJq : UInt64) (buf : Array UInt64) (j : UInt32) (rem : Nat)
    (hb : j.toNat + 4 * rem ≤ buf.size) (h32 : j.toNat + 4 * rem < 2 ^ 32) :
    (ditInvFirst2U32 q q2 iJ iJq buf j rem hb h32).size = buf.size := by
  induction rem generalizing buf j with
  | zero => rfl
  | succ rem' ih =>
    unfold ditInvFirst2U32; rw [ih, Array.size_set, Array.size_set, Array.size_set, Array.size_set]

private theorem u32_top_twNext {tw : UInt32} {rem' ps : Nat}
    (hp : tw.toNat + 2 * (rem' + 1) ≤ ps) (h32 : tw.toNat + 2 * (rem' + 1) < 2 ^ 32) :
    (tw + 2).toNat + 2 * rem' ≤ ps := by rw [u32_add (by rw [u32_2]; omega), u32_2]; omega
private theorem u32_top_invP1 {inv : UInt32} {ps : Nat}
    (hHi : inv.toNat + 2 ≤ ps) (h32 : inv.toNat + 2 < 2 ^ 32) :
    (inv + 1).toNat < ps := by rw [u32_add (by rw [u32_1]; omega), u32_1]; omega
private theorem u32_top_invLo {inv : UInt32} {rem' : Nat}
    (hLo : 2 * (rem' + 1) ≤ inv.toNat) :
    2 * rem' ≤ (inv - 2).toNat := by rw [u32_sub (by rw [u32_2]; omega), u32_2]; omega
private theorem u32_top_invHi {inv : UInt32} {rem' ps : Nat}
    (hLo : 2 * (rem' + 1) ≤ inv.toNat) (hHi : inv.toNat + 2 ≤ ps) :
    (inv - 2).toNat + 2 ≤ ps := by rw [u32_sub (by rw [u32_2]; omega), u32_2]; omega
private theorem u32_top_inv32 {inv : UInt32} {rem' : Nat}
    (hLo : 2 * (rem' + 1) ≤ inv.toNat) (h32 : inv.toNat + 2 < 2 ^ 32) :
    (inv - 2).toNat + 2 < 2 ^ 32 := by rw [u32_sub (by rw [u32_2]; omega), u32_2]; omega
private theorem sz_set2 {a : Array UInt64} {i0 i1 : Nat} {v0 v1 : UInt64}
    {h0 : i0 < a.size} {h1 : i1 < (a.set i0 v0 h0).size} :
    ((a.set i0 v0 h0).set i1 v1 h1).size = a.size := by
  rw [Array.size_set, Array.size_set]

/-- Raw `UInt32`-indexed `difFwdTopR2Loop`. -/
def difFwdTopR2LoopU32 (q q2 : UInt64) (buf pows : Array UInt64)
    (j0 j1 twIdx : UInt32) (rem : Nat)
    (hb0 : j0.toNat + rem ≤ buf.size) (hb1 : j1.toNat + rem ≤ buf.size)
    (hp : twIdx.toNat + 2 * rem ≤ pows.size)
    (h032 : j0.toNat + rem < 2 ^ 32) (h132 : j1.toNat + rem < 2 ^ 32)
    (hp32 : twIdx.toNat + 2 * rem < 2 ^ 32) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let u := buf[j0.toNat]'(u32_inc_lt hb0)
    let v := buf[j1.toNat]'(u32_inc_lt hb1)
    let s := add2Q q2 u v
    let d := u + q2 - v
    let w := pows[twIdx.toNat]'(u32_hi_p0 hp)
    let wq := pows[(twIdx + 1).toNat]'(u32_hi_p1 hp hp32)
    let t := mulShoup q w wq d
    let b1 := buf.set j0.toNat s (u32_inc_lt hb0)
    let b2 := b1.set j1.toNat t (lt_set1 (u32_inc_lt hb1))
    difFwdTopR2LoopU32 q q2 b2 pows (j0 + 1) (j1 + 1) (twIdx + 2) rem'
      (u32_inc_next_sz sz_set2 hb0 h032) (u32_inc_next_sz sz_set2 hb1 h132)
      (u32_top_twNext hp hp32) (u32_inc_next32 h032) (u32_inc_next32 h132) (u32_hi_next32 hp32)

theorem difFwdTopR2LoopU32_size (q q2 : UInt64) (buf pows : Array UInt64)
    (j0 j1 twIdx : UInt32) (rem : Nat)
    (hb0 : j0.toNat + rem ≤ buf.size) (hb1 : j1.toNat + rem ≤ buf.size)
    (hp : twIdx.toNat + 2 * rem ≤ pows.size)
    (h032 : j0.toNat + rem < 2 ^ 32) (h132 : j1.toNat + rem < 2 ^ 32)
    (hp32 : twIdx.toNat + 2 * rem < 2 ^ 32) :
    (difFwdTopR2LoopU32 q q2 buf pows j0 j1 twIdx rem hb0 hb1 hp h032 h132 hp32).size = buf.size := by
  induction rem generalizing buf j0 j1 twIdx with
  | zero => rfl
  | succ rem' ih => unfold difFwdTopR2LoopU32; rw [ih, Array.size_set, Array.size_set]

/-- Raw `UInt32`-indexed `ditInvTopR2Loop`. -/
def ditInvTopR2LoopU32 (q q2 : UInt64) (buf pows : Array UInt64)
    (j0 j1 invIdx : UInt32) (rem : Nat)
    (hb0 : j0.toNat + rem ≤ buf.size) (hb1 : j1.toNat + rem ≤ buf.size)
    (hinvLo : 2 * rem ≤ invIdx.toNat) (hinvHi : invIdx.toNat + 2 ≤ pows.size)
    (h032 : j0.toNat + rem < 2 ^ 32) (h132 : j1.toNat + rem < 2 ^ 32)
    (hinv32 : invIdx.toNat + 2 < 2 ^ 32) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let u := buf[j0.toNat]'(u32_inc_lt hb0)
    let v := buf[j1.toNat]'(u32_inc_lt hb1)
    let w := pows[invIdx.toNat]'(by omega)
    let wq := pows[(invIdx + 1).toNat]'(u32_top_invP1 hinvHi hinv32)
    let t := mulShoup q w wq v
    let s := add2Q q2 u t
    let d := sub2Q q2 u t
    let b1 := buf.set j0.toNat s (u32_inc_lt hb0)
    let b2 := b1.set j1.toNat d (lt_set1 (u32_inc_lt hb1))
    ditInvTopR2LoopU32 q q2 b2 pows (j0 + 1) (j1 + 1) (invIdx - 2) rem'
      (u32_inc_next_sz sz_set2 hb0 h032) (u32_inc_next_sz sz_set2 hb1 h132)
      (u32_top_invLo hinvLo) (u32_top_invHi hinvLo hinvHi)
      (u32_inc_next32 h032) (u32_inc_next32 h132) (u32_top_inv32 hinvLo hinv32)

theorem ditInvTopR2LoopU32_size (q q2 : UInt64) (buf pows : Array UInt64)
    (j0 j1 invIdx : UInt32) (rem : Nat)
    (hb0 : j0.toNat + rem ≤ buf.size) (hb1 : j1.toNat + rem ≤ buf.size)
    (hinvLo : 2 * rem ≤ invIdx.toNat) (hinvHi : invIdx.toNat + 2 ≤ pows.size)
    (h032 : j0.toNat + rem < 2 ^ 32) (h132 : j1.toNat + rem < 2 ^ 32)
    (hinv32 : invIdx.toNat + 2 < 2 ^ 32) :
    (ditInvTopR2LoopU32 q q2 buf pows j0 j1 invIdx rem hb0 hb1 hinvLo hinvHi h032 h132 hinv32).size = buf.size := by
  induction rem generalizing buf j0 j1 invIdx with
  | zero => rfl
  | succ rem' ih => unfold ditInvTopR2LoopU32; rw [ih, Array.size_set, Array.size_set]

-- UInt32 radix-4 inner/block helpers (zero inline `have`s in runtime defs)
private theorem u32_r4_h0 {j0 m : UInt32} {rem' sz : Nat}
    (hb : j0.toNat + 3 * m.toNat + (rem' + 1) ≤ sz) : j0.toNat < sz := by omega
private theorem u32_r4_h1 {j0 m : UInt32} {rem' sz : Nat}
    (hb : j0.toNat + 3 * m.toNat + (rem' + 1) ≤ sz)
    (h32 : j0.toNat + 3 * m.toNat + (rem' + 1) < 2 ^ 32) :
    (j0 + m).toNat < sz := by rw [u32_add (by omega)]; omega
private theorem u32_r4_h2 {j0 m : UInt32} {rem' sz : Nat}
    (hb : j0.toNat + 3 * m.toNat + (rem' + 1) ≤ sz)
    (h32 : j0.toNat + 3 * m.toNat + (rem' + 1) < 2 ^ 32) :
    (j0 + m + m).toNat < sz := by rw [u32_add, u32_add]; omega; omega; rw [u32_add (by omega)]; omega
private theorem u32_r4_h3 {j0 m : UInt32} {rem' sz : Nat}
    (hb : j0.toNat + 3 * m.toNat + (rem' + 1) ≤ sz)
    (h32 : j0.toNat + 3 * m.toNat + (rem' + 1) < 2 ^ 32) :
    (j0 + m + m + m).toNat < sz := by
  have h1 : (j0 + m).toNat = j0.toNat + m.toNat := u32_add (by omega)
  have h2 : (j0 + m + m).toNat = j0.toNat + 2 * m.toNat := by rw [u32_add (by omega), h1]; omega
  rw [u32_add (by omega), h2]; omega
private theorem u32_r4_w1 {idx step2 : UInt32} {rem' ps : Nat} (hs2 : 2 ≤ step2.toNat)
    (hp : 3 * (idx.toNat + (rem' + 1) * step2.toNat) ≤ ps) : idx.toNat < ps := by
  have : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..; omega
private theorem u32_r4_wq1 {idx step2 : UInt32} {rem' ps : Nat} (hs2 : 2 ≤ step2.toNat)
    (hp : 3 * (idx.toNat + (rem' + 1) * step2.toNat) ≤ ps)
    (h32 : 3 * (idx.toNat + (rem' + 1) * step2.toNat) < 2 ^ 32) : (idx + 1).toNat < ps := by
  have : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
  rw [u32_add (by rw [u32_1]; omega), u32_1]; omega
private theorem u32_r4_w2 {idx step2 : UInt32} {rem' ps : Nat} (hs2 : 2 ≤ step2.toNat)
    (hp : 3 * (idx.toNat + (rem' + 1) * step2.toNat) ≤ ps)
    (h32 : 3 * (idx.toNat + (rem' + 1) * step2.toNat) < 2 ^ 32) : (idx + idx).toNat < ps := by
  have : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
  rw [u32_add (by omega)]; omega
private theorem u32_r4_wq2 {idx step2 : UInt32} {rem' ps : Nat} (hs2 : 2 ≤ step2.toNat)
    (hp : 3 * (idx.toNat + (rem' + 1) * step2.toNat) ≤ ps)
    (h32 : 3 * (idx.toNat + (rem' + 1) * step2.toNat) < 2 ^ 32) : (idx + idx + 1).toNat < ps := by
  have : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
  have h2 : (idx + idx).toNat = 2 * idx.toNat := by rw [u32_add (by omega)]; omega
  rw [u32_add (by rw [u32_1]; omega), h2, u32_1]; omega
private theorem u32_r4_w3 {idx step2 : UInt32} {rem' ps : Nat} (hs2 : 2 ≤ step2.toNat)
    (hp : 3 * (idx.toNat + (rem' + 1) * step2.toNat) ≤ ps)
    (h32 : 3 * (idx.toNat + (rem' + 1) * step2.toNat) < 2 ^ 32) : (idx + idx + idx).toNat < ps := by
  have : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
  have h2 : (idx + idx).toNat = 2 * idx.toNat := by rw [u32_add (by omega)]; omega
  rw [u32_add (by omega), h2]; omega
private theorem u32_r4_wq3 {idx step2 : UInt32} {rem' ps : Nat} (hs2 : 2 ≤ step2.toNat)
    (hp : 3 * (idx.toNat + (rem' + 1) * step2.toNat) ≤ ps)
    (h32 : 3 * (idx.toNat + (rem' + 1) * step2.toNat) < 2 ^ 32) : (idx + idx + idx + 1).toNat < ps := by
  have : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
  have h2 : (idx + idx).toNat = 2 * idx.toNat := by rw [u32_add (by omega)]; omega
  have h3 : (idx + idx + idx).toNat = 3 * idx.toNat := by rw [u32_add (by omega), h2]; omega
  rw [u32_add (by rw [u32_1]; omega), h3, u32_1]; omega
private theorem u32_r4_nextB {j0 m : UInt32} {rem' sz1 sz2 : Nat} (hsz : sz1 = sz2)
    (hb : j0.toNat + 3 * m.toNat + (rem' + 1) ≤ sz2)
    (h32 : j0.toNat + 3 * m.toNat + (rem' + 1) < 2 ^ 32) :
    (j0 + 1).toNat + 3 * m.toNat + rem' ≤ sz1 := by
  rw [hsz, u32_add (by rw [u32_1]; omega), u32_1]; omega
private theorem u32_r4_nextB32 {j0 m : UInt32} {rem' : Nat}
    (h32 : j0.toNat + 3 * m.toNat + (rem' + 1) < 2 ^ 32) :
    (j0 + 1).toNat + 3 * m.toNat + rem' < 2 ^ 32 := by
  rw [u32_add (by rw [u32_1]; omega), u32_1]; omega
private theorem u32_r4_nextP {idx step2 : UInt32} {rem' ps : Nat}
    (hp : 3 * (idx.toNat + (rem' + 1) * step2.toNat) ≤ ps)
    (h32 : 3 * (idx.toNat + (rem' + 1) * step2.toNat) < 2 ^ 32) :
    3 * ((idx + step2).toNat + rem' * step2.toNat) ≤ ps := by
  have : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
  rw [u32_add (by omega)]; omega
private theorem u32_r4_nextP32 {idx step2 : UInt32} {rem' : Nat}
    (h32 : 3 * (idx.toNat + (rem' + 1) * step2.toNat) < 2 ^ 32) :
    3 * ((idx + step2).toNat + rem' * step2.toNat) < 2 ^ 32 := by
  have : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
  rw [u32_add (by omega)]; omega

/-- Raw `UInt32`-indexed radix-4 DIF inner loop (`i = 1 .. m - 1`). Zero tagged `Nat` arithmetic! -/
@[extern_certified "ixmp_ntt_dif_r4_scalar" modern 6 5 0 48,
  extern_certified "ixmp_ntt_dif_r4_avx512" avx512 6 5 0 48]
def difFwdR4InnerU32 (q q2 J Jq : UInt64) (buf pows : Array UInt64)
    (m j0 idx step2 : UInt32) (rem : Nat)
    (hs2 : 2 ≤ step2.toNat)
    (hb : j0.toNat + 3 * m.toNat + rem ≤ buf.size)
    (hb32 : j0.toNat + 3 * m.toNat + rem < 2 ^ 32)
    (hp : 3 * (idx.toNat + rem * step2.toNat) ≤ pows.size)
    (hp32 : 3 * (idx.toNat + rem * step2.toNat) < 2 ^ 32) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let j1 := j0 + m
    let j2 := j1 + m
    let j3 := j2 + m
    let x0 := buf[j0.toNat]'(u32_r4_h0 hb)
    let x1 := buf[j1.toNat]'(u32_r4_h1 hb hb32)
    let x2 := buf[j2.toNat]'(u32_r4_h2 hb hb32)
    let x3 := buf[j3.toNat]'(u32_r4_h3 hb hb32)
    let a0 := add2Q q2 x0 x2
    let d0 := sub2Q q2 x0 x2
    let a1 := add2Q q2 x1 x3
    let d1 := mulShoup q J Jq (x1 + q2 - x3)
    let y0 := add2Q q2 a0 a1
    let b1 := buf.set j0.toNat y0 (u32_r4_h0 hb)
    let idx2 := idx + idx
    let idx3 := idx2 + idx
    let w2 := pows[idx2.toNat]'(u32_r4_w2 hs2 hp hp32)
    let wq2 := pows[(idx2 + 1).toNat]'(u32_r4_wq2 hs2 hp hp32)
    let y1 := mulShoup q w2 wq2 (a0 + q2 - a1)
    let b2 := b1.set j1.toNat y1 (lt_set1 (u32_r4_h1 hb hb32))
    let w1 := pows[idx.toNat]'(u32_r4_w1 hs2 hp)
    let wq1 := pows[(idx + 1).toNat]'(u32_r4_wq1 hs2 hp hp32)
    let y2 := mulShoup q w1 wq1 (d0 + d1)
    let b3 := b2.set j2.toNat y2 (lt_set1 (lt_set1 (u32_r4_h2 hb hb32)))
    let w3 := pows[idx3.toNat]'(u32_r4_w3 hs2 hp hp32)
    let wq3 := pows[(idx3 + 1).toNat]'(u32_r4_wq3 hs2 hp hp32)
    let y3 := mulShoup q w3 wq3 (d0 + q2 - d1)
    let b4 := b3.set j3.toNat y3 (lt_set1 (lt_set1 (lt_set1 (u32_r4_h3 hb hb32))))
    difFwdR4InnerU32 q q2 J Jq b4 pows m (j0 + 1) (idx + step2) step2 rem' hs2
      (u32_r4_nextB sz_set4 hb hb32) (u32_r4_nextB32 hb32)
      (u32_r4_nextP hp hp32) (u32_r4_nextP32 hp32)

theorem difFwdR4InnerU32_size (q q2 J Jq : UInt64) (buf pows : Array UInt64)
    (m j0 idx step2 : UInt32) (rem : Nat)
    (hs2 : 2 ≤ step2.toNat)
    (hb : j0.toNat + 3 * m.toNat + rem ≤ buf.size)
    (hb32 : j0.toNat + 3 * m.toNat + rem < 2 ^ 32)
    (hp : 3 * (idx.toNat + rem * step2.toNat) ≤ pows.size)
    (hp32 : 3 * (idx.toNat + rem * step2.toNat) < 2 ^ 32) :
    (difFwdR4InnerU32 q q2 J Jq buf pows m j0 idx step2 rem hs2 hb hb32 hp hp32).size = buf.size := by
  induction rem generalizing buf j0 idx with
  | zero => rfl
  | succ rem' ih =>
    unfold difFwdR4InnerU32; rw [ih, Array.size_set, Array.size_set, Array.size_set, Array.size_set]

private theorem u32_blk_h0 {off m : UInt32} {rem' sz : Nat} (hm : 1 ≤ m.toNat)
    (hb : off.toNat + (rem' + 1) * (4 * m.toNat) ≤ sz) : off.toNat < sz := by
  have : (rem' + 1) * (4 * m.toNat) = rem' * (4 * m.toNat) + 4 * m.toNat := Nat.succ_mul ..; omega
private theorem u32_blk_h1 {off m : UInt32} {rem' sz : Nat} (hm : 1 ≤ m.toNat)
    (hb : off.toNat + (rem' + 1) * (4 * m.toNat) ≤ sz)
    (h32 : off.toNat + (rem' + 1) * (4 * m.toNat) < 2 ^ 32) : (off + m).toNat < sz := by
  have : (rem' + 1) * (4 * m.toNat) = rem' * (4 * m.toNat) + 4 * m.toNat := Nat.succ_mul ..
  rw [u32_add (by omega)]; omega
private theorem u32_blk_h2 {off m : UInt32} {rem' sz : Nat} (hm : 1 ≤ m.toNat)
    (hb : off.toNat + (rem' + 1) * (4 * m.toNat) ≤ sz)
    (h32 : off.toNat + (rem' + 1) * (4 * m.toNat) < 2 ^ 32) : (off + m + m).toNat < sz := by
  have : (rem' + 1) * (4 * m.toNat) = rem' * (4 * m.toNat) + 4 * m.toNat := Nat.succ_mul ..
  have h1 : (off + m).toNat = off.toNat + m.toNat := u32_add (by omega)
  rw [u32_add (by omega), h1]; omega
private theorem u32_blk_h3 {off m : UInt32} {rem' sz : Nat} (hm : 1 ≤ m.toNat)
    (hb : off.toNat + (rem' + 1) * (4 * m.toNat) ≤ sz)
    (h32 : off.toNat + (rem' + 1) * (4 * m.toNat) < 2 ^ 32) : (off + m + m + m).toNat < sz := by
  have : (rem' + 1) * (4 * m.toNat) = rem' * (4 * m.toNat) + 4 * m.toNat := Nat.succ_mul ..
  have h1 : (off + m).toNat = off.toNat + m.toNat := u32_add (by omega)
  have h2 : (off + m + m).toNat = off.toNat + 2 * m.toNat := by rw [u32_add (by omega), h1]; omega
  rw [u32_add (by omega), h2]; omega
private theorem u32_blk_inB {off m : UInt32} {rem' sz1 sz2 : Nat} (hm : 1 ≤ m.toNat) (hsz : sz1 = sz2)
    (hb : off.toNat + (rem' + 1) * (4 * m.toNat) ≤ sz2)
    (h32 : off.toNat + (rem' + 1) * (4 * m.toNat) < 2 ^ 32) :
    (off + 1).toNat + 3 * m.toNat + (m.toNat - 1) ≤ sz1 := by
  have : (rem' + 1) * (4 * m.toNat) = rem' * (4 * m.toNat) + 4 * m.toNat := Nat.succ_mul ..
  rw [hsz, u32_add (by rw [u32_1]; omega), u32_1]; omega
private theorem u32_blk_inB32 {off m : UInt32} {rem' : Nat} (hm : 1 ≤ m.toNat)
    (h32 : off.toNat + (rem' + 1) * (4 * m.toNat) < 2 ^ 32) :
    (off + 1).toNat + 3 * m.toNat + (m.toNat - 1) < 2 ^ 32 := by
  have : (rem' + 1) * (4 * m.toNat) = rem' * (4 * m.toNat) + 4 * m.toNat := Nat.succ_mul ..
  rw [u32_add (by rw [u32_1]; omega), u32_1]; omega
private theorem u32_blk_inP32 {m step2 : UInt32} (hm : 1 ≤ m.toNat)
    (hp32 : 3 * (m.toNat * step2.toNat) < 2 ^ 32) :
    3 * (step2.toNat + (m.toNat - 1) * step2.toNat) < 2 ^ 32 := by
  have h1 : m.toNat = (m.toNat - 1) + 1 := by omega
  have h2 : step2.toNat + (m.toNat - 1) * step2.toNat = m.toNat * step2.toNat := by
    calc step2.toNat + (m.toNat - 1) * step2.toNat = (m.toNat - 1) * step2.toNat + step2.toNat := Nat.add_comm ..
      _ = ((m.toNat - 1) + 1) * step2.toNat := (Nat.succ_mul ..).symm
      _ = m.toNat * step2.toNat := by rw [← h1]
  rw [h2]; exact hp32
private theorem u32_blk_next {off m : UInt32} {rem' sz1 sz2 : Nat} (hsz : sz1 = sz2)
    (hb : off.toNat + (rem' + 1) * (4 * m.toNat) ≤ sz2)
    (h32 : off.toNat + (rem' + 1) * (4 * m.toNat) < 2 ^ 32) :
    (off + ((m + m) + (m + m))).toNat + rem' * (4 * m.toNat) ≤ sz1 := by
  have : (rem' + 1) * (4 * m.toNat) = rem' * (4 * m.toNat) + 4 * m.toNat := Nat.succ_mul ..
  have hm2 : (m + m).toNat = 2 * m.toNat := by rw [u32_add (by omega)]; omega
  have hm4 : ((m + m) + (m + m)).toNat = 4 * m.toNat := by rw [u32_add (by omega), hm2]; omega
  rw [hsz, u32_add (by omega), hm4]; omega
private theorem u32_blk_next32 {off m : UInt32} {rem' : Nat}
    (h32 : off.toNat + (rem' + 1) * (4 * m.toNat) < 2 ^ 32) :
    (off + ((m + m) + (m + m))).toNat + rem' * (4 * m.toNat) < 2 ^ 32 := by
  have : (rem' + 1) * (4 * m.toNat) = rem' * (4 * m.toNat) + 4 * m.toNat := Nat.succ_mul ..
  have hm2 : (m + m).toNat = 2 * m.toNat := by rw [u32_add (by omega)]; omega
  have hm4 : ((m + m) + (m + m)).toNat = 4 * m.toNat := by rw [u32_add (by omega), hm2]; omega
  rw [u32_add (by omega), hm4]; omega

/-- Raw `UInt32`-indexed radix-4 DIF block loop across `rem` blocks of size `4*m`. -/
def difFwdR4BlocksU32 (q q2 J Jq : UInt64) (buf pows : Array UInt64)
    (m step2 off : UInt32) (rem : Nat)
    (hm : 1 ≤ m.toNat) (hs2 : 2 ≤ step2.toNat)
    (hb : off.toNat + rem * (4 * m.toNat) ≤ buf.size)
    (hb32 : off.toNat + rem * (4 * m.toNat) < 2 ^ 32)
    (hp : 3 * (m.toNat * step2.toNat) ≤ pows.size)
    (hp32 : 3 * (m.toNat * step2.toNat) < 2 ^ 32) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let j1 := off + m
    let j2 := j1 + m
    let j3 := j2 + m
    let x0 := buf[off.toNat]'(u32_blk_h0 hm hb)
    let x1 := buf[j1.toNat]'(u32_blk_h1 hm hb hb32)
    let x2 := buf[j2.toNat]'(u32_blk_h2 hm hb hb32)
    let x3 := buf[j3.toNat]'(u32_blk_h3 hm hb hb32)
    let a0 := add2Q q2 x0 x2
    let d0 := sub2Q q2 x0 x2
    let a1 := add2Q q2 x1 x3
    let d1 := mulShoup q J Jq (x1 + q2 - x3)
    let b1 := buf.set off.toNat (add2Q q2 a0 a1) (u32_blk_h0 hm hb)
    let b2 := b1.set j1.toNat (sub2Q q2 a0 a1) (lt_set1 (u32_blk_h1 hm hb hb32))
    let b3 := b2.set j2.toNat (add2Q q2 d0 d1) (lt_set1 (lt_set1 (u32_blk_h2 hm hb hb32)))
    let b4 := b3.set j3.toNat (sub2Q q2 d0 d1) (lt_set1 (lt_set1 (lt_set1 (u32_blk_h3 hm hb hb32))))
    let b5 := difFwdR4InnerU32 q q2 J Jq b4 pows m (off + 1) step2 step2 (m.toNat - 1) hs2
      (u32_blk_inB hm sz_set4 hb hb32) (u32_blk_inB32 hm hb32)
      (r4Blk_hp1 hm hp) (u32_blk_inP32 hm hp32)
    let m2 := m + m
    difFwdR4BlocksU32 q q2 J Jq b5 pows m step2 (off + (m2 + m2)) rem' hm hs2
      (u32_blk_next ((difFwdR4InnerU32_size ..).trans sz_set4) hb hb32) (u32_blk_next32 hb32) hp hp32

theorem difFwdR4BlocksU32_size (q q2 J Jq : UInt64) (buf pows : Array UInt64)
    (m step2 off : UInt32) (rem : Nat)
    (hm : 1 ≤ m.toNat) (hs2 : 2 ≤ step2.toNat)
    (hb : off.toNat + rem * (4 * m.toNat) ≤ buf.size)
    (hb32 : off.toNat + rem * (4 * m.toNat) < 2 ^ 32)
    (hp : 3 * (m.toNat * step2.toNat) ≤ pows.size)
    (hp32 : 3 * (m.toNat * step2.toNat) < 2 ^ 32) :
    (difFwdR4BlocksU32 q q2 J Jq buf pows m step2 off rem hm hs2 hb hb32 hp hp32).size = buf.size := by
  induction rem generalizing buf off with
  | zero => rfl
  | succ rem' ih =>
    unfold difFwdR4BlocksU32
    rw [ih, difFwdR4InnerU32_size, Array.size_set, Array.size_set, Array.size_set, Array.size_set]

private theorem u32_stg_hb1 {p1 numBlocks m sz : Nat} (hp1 : p1 = 0)
    (hsz : numBlocks * (4 * m) = sz) (hm : m = 4 ^ (p1 + 1 - 1)) :
    (0 : UInt32).toNat + 4 * numBlocks ≤ sz := by
  rw [u32_0]; subst hp1; exact r4Stg_hb1 hsz hm
private theorem u32_stg_hb1_32 {p1 numBlocks m sz : Nat} (hp1 : p1 = 0)
    (hsz : numBlocks * (4 * m) = sz) (hm : m = 4 ^ (p1 + 1 - 1)) (h32 : sz < 2 ^ 32) :
    (0 : UInt32).toNat + 4 * numBlocks < 2 ^ 32 := by
  have := u32_stg_hb1 hp1 hsz hm; omega
private theorem u32_stg_hm_p1 {p1 m : Nat} (hp1 : p1 ≠ 0) (hm : m = 4 ^ (p1 + 1 - 1)) :
    m = 4 ^ ((p1 - 1) + 2 - 1) := by rwa [show (p1 - 1) + 2 - 1 = p1 + 1 - 1 by omega]
private theorem u32_stg_mPos {p1 m : Nat} (hp1 : p1 ≠ 0) (hm : m = 4 ^ (p1 + 1 - 1))
    (hm32 : m < 2 ^ 32) : 1 ≤ (UInt32.ofNat m).toNat := by
  rw [u32_ofNat hm32]; exact r4Stg_hmPos (u32_stg_hm_p1 hp1 hm)
private theorem u32_stg_hs2 {step2 : Nat} (hs2 : 2 ≤ step2) (hs32 : step2 < 2 ^ 32) :
    2 ≤ (UInt32.ofNat step2).toNat := by rw [u32_ofNat hs32]; exact hs2
private theorem u32_stg_hb {numBlocks m sz : Nat} (hsz : numBlocks * (4 * m) = sz)
    (hm32 : m < 2 ^ 32) : (0 : UInt32).toNat + numBlocks * (4 * (UInt32.ofNat m).toNat) ≤ sz := by
  rw [u32_0, u32_ofNat hm32]; exact r4Stg_hhb hsz
private theorem u32_stg_hb32 {numBlocks m sz : Nat} (hsz : numBlocks * (4 * m) = sz)
    (hm32 : m < 2 ^ 32) (hsz32 : sz < 2 ^ 32) :
    (0 : UInt32).toNat + numBlocks * (4 * (UInt32.ofNat m).toNat) < 2 ^ 32 := by
  have := u32_stg_hb hsz hm32; omega
private theorem u32_stg_hp {m step2 ps : Nat} (hp : 3 * (m * step2) ≤ ps)
    (hm32 : m < 2 ^ 32) (hs32 : step2 < 2 ^ 32) :
    3 * ((UInt32.ofNat m).toNat * (UInt32.ofNat step2).toNat) ≤ ps := by
  rw [u32_ofNat hm32, u32_ofNat hs32]; exact hp
private theorem u32_stg_hp32 {m step2 ps : Nat} (hp : 3 * (m * step2) ≤ ps)
    (hm32 : m < 2 ^ 32) (hs32 : step2 < 2 ^ 32) (hps32 : ps < 2 ^ 32) :
    3 * ((UInt32.ofNat m).toNat * (UInt32.ofNat step2).toNat) < 2 ^ 32 := by
  have := u32_stg_hp hp hm32 hs32; omega
private theorem u32_stg_mLt {p1 m step2 ps : Nat} (_hp1 : p1 ≠ 0) (hs2 : 2 ≤ step2)
    (_hm : m = 4 ^ (p1 + 1 - 1)) (hp : 3 * (m * step2) ≤ ps) (hps32 : ps < 2 ^ 32) : m < 2 ^ 32 := by
  have : m ≤ m * step2 := Nat.le_mul_of_pos_right m (by omega); omega
private theorem u32_stg_sLt {p1 m step2 ps : Nat} (hp1 : p1 ≠ 0)
    (hm : m = 4 ^ (p1 + 1 - 1)) (hp : 3 * (m * step2) ≤ ps) (hps32 : ps < 2 ^ 32) : step2 < 2 ^ 32 := by
  have hmPos := r4Stg_hmPos (u32_stg_hm_p1 hp1 hm)
  have : step2 ≤ m * step2 := Nat.le_mul_of_pos_left step2 hmPos; omega
private theorem u32_stg_hmNext {p1 m : Nat} (hp1 : p1 ≠ 0) (hm : m = 4 ^ (p1 + 1 - 1)) :
    m / 4 = 4 ^ (p1 - 1) := by
  have h := r4Stg_hm' (u32_stg_hm_p1 hp1 hm)
  rwa [show (p1 - 1) + 1 - 1 = p1 - 1 by omega] at h

private theorem u32_stg_hb1_u32 {p1 numBlocks m sz : Nat} (hp1 : p1 = 0)
    (hsz : numBlocks * (4 * m) = sz) (hm : m = 4 ^ (p1 + 1 - 1)) (hsz32 : sz < 2 ^ 32) :
    (0 : UInt32).toNat + 4 * (UInt32.ofNat numBlocks).toNat ≤ sz := by
  have hm1 : m = 1 := by simpa [hp1] using hm
  rw [hm1] at hsz
  rw [u32_0, u32_ofNat (by omega)]
  omega
private theorem u32_stg_hb1_u32_32 {p1 numBlocks m sz : Nat} (hp1 : p1 = 0)
    (hsz : numBlocks * (4 * m) = sz) (hm : m = 4 ^ (p1 + 1 - 1)) (hsz32 : sz < 2 ^ 32) :
    (0 : UInt32).toNat + 4 * (UInt32.ofNat numBlocks).toNat < 2 ^ 32 := by
  have := u32_stg_hb1_u32 hp1 hsz hm hsz32; omega

/-- Single-peel `UInt32`-indexed radix-4 DIF stage driver (`pairs = p1 + 1 -> p1`). -/
def difFwdR4StagesU32 (q q2 J Jq : UInt64) (buf pows : Array UInt64)
    (pairs numBlocks m step2 : Nat) (hs2 : 2 ≤ step2)
    (hsz : numBlocks * (4 * m) = buf.size)
    (hm : m = 4 ^ (pairs - 1))
    (hp : 3 * (m * step2) ≤ pows.size)
    (hsz32 : buf.size < 2 ^ 32) (hps32 : pows.size < 2 ^ 32) : Array UInt64 :=
  match pairs with
  | 0 => buf
  | p1 + 1 =>
    if hp1 : p1 = 0 then
      difFwdLast2U32 q q2 J Jq buf 0 (UInt32.ofNat numBlocks).toNat
        (u32_stg_hb1_u32 hp1 hsz hm hsz32) (u32_stg_hb1_u32_32 hp1 hsz hm hsz32)
    else
      let buf' := difFwdR4BlocksU32 q q2 J Jq buf pows (UInt32.ofNat m) (UInt32.ofNat step2) 0 numBlocks
        (u32_stg_mPos hp1 hm (u32_stg_mLt hp1 hs2 hm hp hps32))
        (u32_stg_hs2 hs2 (u32_stg_sLt hp1 hm hp hps32))
        (u32_stg_hb hsz (u32_stg_mLt hp1 hs2 hm hp hps32))
        (u32_stg_hb32 hsz (u32_stg_mLt hp1 hs2 hm hp hps32) hsz32)
        (u32_stg_hp hp (u32_stg_mLt hp1 hs2 hm hp hps32) (u32_stg_sLt hp1 hm hp hps32))
        (u32_stg_hp32 hp (u32_stg_mLt hp1 hs2 hm hp hps32) (u32_stg_sLt hp1 hm hp hps32) hps32)
      let m' := m / 4
      difFwdR4StagesU32 q q2 J Jq buf' pows p1 (4 * numBlocks) m' (4 * step2)
        (r4Stg_hs2' hs2)
        (r4Stg_hnb' (difFwdR4BlocksU32_size ..) hsz (u32_stg_hm_p1 hp1 hm))
        (u32_stg_hmNext hp1 hm)
        (r4Stg_hp' (u32_stg_hm_p1 hp1 hm) hp)
        (by rw [difFwdR4BlocksU32_size]; exact hsz32) hps32

theorem difFwdR4StagesU32_size (q q2 J Jq : UInt64) (buf pows : Array UInt64)
    (pairs numBlocks m step2 : Nat) (hs2 : 2 ≤ step2)
    (hsz : numBlocks * (4 * m) = buf.size)
    (hm : m = 4 ^ (pairs - 1))
    (hp : 3 * (m * step2) ≤ pows.size)
    (hsz32 : buf.size < 2 ^ 32) (hps32 : pows.size < 2 ^ 32) :
    (difFwdR4StagesU32 q q2 J Jq buf pows pairs numBlocks m step2 hs2 hsz hm hp hsz32 hps32).size = buf.size := by
  induction pairs generalizing buf numBlocks m step2 with
  | zero => rfl
  | succ p ih =>
    unfold difFwdR4StagesU32
    split
    · exact difFwdLast2U32_size ..
    · dsimp only; rw [ih, difFwdR4BlocksU32_size]

/-- Full `UInt32`-indexed DIF forward NTT (`2 * n < 2 ^ 32`). -/
def difFwdQU32 (q q2 J Jq : UInt64) (buf pows : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hbuf : buf.size = n) (hpows : pows.size = 2 * n)
    (h32 : 2 * n < 2 ^ 32) : Array UInt64 :=
  if hk0 : k = 0 then buf
  else if hk1 : k = 1 then
    difFwdStage1 q2 buf 0 1 (by rw [hbuf, hn, hk1]; decide)
  else if hkOdd : k % 2 = 1 then
    let half := n / 2
    let b1 := difFwdTopR2LoopU32 q q2 buf pows 0 (UInt32.ofNat half) 0 (UInt32.ofNat half).toNat
      (by have := difFwdQ_odd_half2 hn hk0; rw [u32_0, u32_ofNat (by omega)]; omega)
      (by have := difFwdQ_odd_half2 hn hk0; rw [u32_ofNat (by omega)]; omega)
      (by have := difFwdQ_odd_half2 hn hk0; rw [u32_0, u32_ofNat (by omega)]; omega)
      (by rw [u32_0, u32_ofNat (by omega)]; omega) (by rw [u32_ofNat (by omega)]; omega)
      (by rw [u32_0, u32_ofNat (by omega)]; omega)
    let pairs := (k - 1) / 2
    let m := half / 4
    difFwdR4StagesU32 q q2 J Jq b1 pows pairs 2 m 4 (by decide)
      (difFwdQ_odd_sz hn ((difFwdTopR2LoopU32_size ..).trans hbuf) hk0 hk1 hkOdd)
      (difFwdQ_odd_mEq hn hk0 hk1 hkOdd)
      (difFwdQ_odd_pows hpows)
      (by rw [difFwdTopR2LoopU32_size, hbuf]; omega) (by omega)
  else
    let pairs := k / 2
    let m := n / 4
    difFwdR4StagesU32 q q2 J Jq buf pows pairs 1 m 2 (by decide)
      (difFwdQ_even_sz hn hbuf hk0 hk1 hkOdd)
      (difFwdQ_even_mEq hn hk0 hk1 hkOdd)
      (difFwdQ_even_pows hpows)
      (by omega) (by omega)

theorem difFwdQU32_size (q q2 J Jq : UInt64) (buf pows : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hbuf : buf.size = n) (hpows : pows.size = 2 * n)
    (h32 : 2 * n < 2 ^ 32) :
    (difFwdQU32 q q2 J Jq buf pows k n hn hbuf hpows h32).size = n := by
  unfold difFwdQU32
  split
  · exact hbuf
  · split
    · rw [difFwdStage1_size, hbuf]
    · split
      · rw [difFwdR4StagesU32_size, difFwdTopR2LoopU32_size, hbuf]
      · rw [difFwdR4StagesU32_size, hbuf]

-- UInt32 radix-4 DIT inverse helpers
private theorem u32_ir4_p1 {twoN idx step2 : UInt32} {rem' ps : Nat}
    (hpHi : twoN.toNat ≤ ps) (hpLo : 3 * (idx.toNat + (rem' + 1) * step2.toNat) ≤ twoN.toNat)
    (hidx : 2 ≤ idx.toNat) : (twoN - idx).toNat < ps := by
  have : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
  rw [u32_sub (by omega)]; omega
private theorem u32_ir4_p1s {twoN idx step2 : UInt32} {rem' ps : Nat}
    (hpHi : twoN.toNat ≤ ps) (hpLo : 3 * (idx.toNat + (rem' + 1) * step2.toNat) ≤ twoN.toNat)
    (hidx : 2 ≤ idx.toNat) (ht32 : twoN.toNat < 2 ^ 32) : (twoN - idx + 1).toNat < ps := by
  have : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
  have h1 : (twoN - idx).toNat = twoN.toNat - idx.toNat := u32_sub (by omega)
  rw [u32_add (by rw [u32_1]; omega), h1, u32_1]; omega
private theorem u32_ir4_p2 {twoN idx step2 : UInt32} {rem' ps : Nat}
    (hpHi : twoN.toNat ≤ ps) (hpLo : 3 * (idx.toNat + (rem' + 1) * step2.toNat) ≤ twoN.toNat)
    (hidx : 2 ≤ idx.toNat) (ht32 : twoN.toNat < 2 ^ 32) : (twoN - (idx + idx)).toNat < ps := by
  have : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
  have h2 : (idx + idx).toNat = 2 * idx.toNat := by rw [u32_add (by omega)]; omega
  rw [u32_sub (by omega), h2]; omega
private theorem u32_ir4_p2s {twoN idx step2 : UInt32} {rem' ps : Nat}
    (hpHi : twoN.toNat ≤ ps) (hpLo : 3 * (idx.toNat + (rem' + 1) * step2.toNat) ≤ twoN.toNat)
    (hidx : 2 ≤ idx.toNat) (ht32 : twoN.toNat < 2 ^ 32) : (twoN - (idx + idx) + 1).toNat < ps := by
  have : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
  have h2 : (idx + idx).toNat = 2 * idx.toNat := by rw [u32_add (by omega)]; omega
  have hs : (twoN - (idx + idx)).toNat = twoN.toNat - 2 * idx.toNat := by rw [u32_sub (by omega), h2]
  rw [u32_add (by rw [u32_1]; omega), hs, u32_1]; omega
private theorem u32_ir4_p3 {twoN idx step2 : UInt32} {rem' ps : Nat}
    (hpHi : twoN.toNat ≤ ps) (hpLo : 3 * (idx.toNat + (rem' + 1) * step2.toNat) ≤ twoN.toNat)
    (hidx : 2 ≤ idx.toNat) (ht32 : twoN.toNat < 2 ^ 32) : (twoN - (idx + idx + idx)).toNat < ps := by
  have : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
  have h2 : (idx + idx).toNat = 2 * idx.toNat := by rw [u32_add (by omega)]; omega
  have h3 : (idx + idx + idx).toNat = 3 * idx.toNat := by rw [u32_add (by omega), h2]; omega
  rw [u32_sub (by omega), h3]; omega
private theorem u32_ir4_p3s {twoN idx step2 : UInt32} {rem' ps : Nat}
    (hpHi : twoN.toNat ≤ ps) (hpLo : 3 * (idx.toNat + (rem' + 1) * step2.toNat) ≤ twoN.toNat)
    (hidx : 2 ≤ idx.toNat) (ht32 : twoN.toNat < 2 ^ 32) : (twoN - (idx + idx + idx) + 1).toNat < ps := by
  have : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
  have h2 : (idx + idx).toNat = 2 * idx.toNat := by rw [u32_add (by omega)]; omega
  have h3 : (idx + idx + idx).toNat = 3 * idx.toNat := by rw [u32_add (by omega), h2]; omega
  have hs : (twoN - (idx + idx + idx)).toNat = twoN.toNat - 3 * idx.toNat := by rw [u32_sub (by omega), h3]
  rw [u32_add (by rw [u32_1]; omega), hs, u32_1]; omega
private theorem u32_ir4_nextIdx {twoN idx step2 : UInt32} {rem' : Nat}
    (hpLo : 3 * (idx.toNat + (rem' + 1) * step2.toNat) ≤ twoN.toNat)
    (hidx : 2 ≤ idx.toNat) (ht32 : twoN.toNat < 2 ^ 32) : 2 ≤ (idx + step2).toNat := by
  have : (rem' + 1) * step2.toNat = rem' * step2.toNat + step2.toNat := Nat.succ_mul ..
  rw [u32_add (by omega)]; omega

/-- Raw `UInt32`-indexed radix-4 DIT inverse inner loop (`i = 1 .. m - 1`). Zero tagged `Nat` arithmetic! -/
@[extern_certified "ixmp_ntt_dit_r4_scalar" modern 6 6 0 48,
  extern_certified "ixmp_ntt_dit_r4_avx512" avx512 6 6 0 48]
def ditInvR4InnerU32 (q q2 iJ iJq : UInt64) (buf pows : Array UInt64)
    (twoN m j0 idx step2 : UInt32) (rem : Nat)
    (hb : j0.toNat + 3 * m.toNat + rem ≤ buf.size)
    (hb32 : j0.toNat + 3 * m.toNat + rem < 2 ^ 32)
    (hpHi : twoN.toNat ≤ pows.size)
    (hpLo : 3 * (idx.toNat + rem * step2.toNat) ≤ twoN.toNat)
    (hidxPos : 2 ≤ idx.toNat)
    (ht32 : twoN.toNat < 2 ^ 32) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let j1 := j0 + m
    let j2 := j1 + m
    let j3 := j2 + m
    let y0 := buf[j0.toNat]'(u32_r4_h0 hb)
    let y1 := buf[j1.toNat]'(u32_r4_h1 hb hb32)
    let y2 := buf[j2.toNat]'(u32_r4_h2 hb hb32)
    let y3 := buf[j3.toNat]'(u32_r4_h3 hb hb32)
    let idx2 := idx + idx
    let idx3 := idx2 + idx
    let p1 := twoN - idx
    let p2 := twoN - idx2
    let p3 := twoN - idx3
    let w2 := pows[p2.toNat]'(u32_ir4_p2 hpHi hpLo hidxPos ht32)
    let wq2 := pows[(p2 + 1).toNat]'(u32_ir4_p2s hpHi hpLo hidxPos ht32)
    let t1 := mulShoup q w2 wq2 y1
    let w1 := pows[p1.toNat]'(u32_ir4_p1 hpHi hpLo hidxPos)
    let wq1 := pows[(p1 + 1).toNat]'(u32_ir4_p1s hpHi hpLo hidxPos ht32)
    let t2 := mulShoup q w1 wq1 y2
    let w3 := pows[p3.toNat]'(u32_ir4_p3 hpHi hpLo hidxPos ht32)
    let wq3 := pows[(p3 + 1).toNat]'(u32_ir4_p3s hpHi hpLo hidxPos ht32)
    let t3 := mulShoup q w3 wq3 y3
    let a0 := add2Q q2 y0 t1
    let a1 := sub2Q q2 y0 t1
    let b0 := add2Q q2 t2 t3
    let b1 := mulShoup q iJ iJq (t2 + q2 - t3)
    let buf1 := buf.set j0.toNat (add2Q q2 a0 b0) (u32_r4_h0 hb)
    let buf2 := buf1.set j1.toNat (add2Q q2 a1 b1) (lt_set1 (u32_r4_h1 hb hb32))
    let buf3 := buf2.set j2.toNat (sub2Q q2 a0 b0) (lt_set1 (lt_set1 (u32_r4_h2 hb hb32)))
    let buf4 := buf3.set j3.toNat (sub2Q q2 a1 b1) (lt_set1 (lt_set1 (lt_set1 (u32_r4_h3 hb hb32))))
    ditInvR4InnerU32 q q2 iJ iJq buf4 pows twoN m (j0 + 1) (idx + step2) step2 rem'
      (u32_r4_nextB sz_set4 hb hb32) (u32_r4_nextB32 hb32)
      hpHi (u32_r4_nextP hpLo (by omega)) (u32_ir4_nextIdx hpLo hidxPos ht32) ht32

theorem ditInvR4InnerU32_size (q q2 iJ iJq : UInt64) (buf pows : Array UInt64)
    (twoN m j0 idx step2 : UInt32) (rem : Nat)
    (hb : j0.toNat + 3 * m.toNat + rem ≤ buf.size)
    (hb32 : j0.toNat + 3 * m.toNat + rem < 2 ^ 32)
    (hpHi : twoN.toNat ≤ pows.size)
    (hpLo : 3 * (idx.toNat + rem * step2.toNat) ≤ twoN.toNat)
    (hidxPos : 2 ≤ idx.toNat)
    (ht32 : twoN.toNat < 2 ^ 32) :
    (ditInvR4InnerU32 q q2 iJ iJq buf pows twoN m j0 idx step2 rem hb hb32 hpHi hpLo hidxPos ht32).size = buf.size := by
  induction rem generalizing buf j0 idx with
  | zero => rfl
  | succ rem' ih =>
    unfold ditInvR4InnerU32; rw [ih, Array.size_set, Array.size_set, Array.size_set, Array.size_set]

/-- Raw `UInt32`-indexed radix-4 DIT inverse block loop across `rem` blocks of size `4*m`. -/
def ditInvR4BlocksU32 (q q2 iJ iJq : UInt64) (buf pows : Array UInt64)
    (twoN m step2 off : UInt32) (rem : Nat)
    (hm : 1 ≤ m.toNat) (hs2 : 2 ≤ step2.toNat)
    (hb : off.toNat + rem * (4 * m.toNat) ≤ buf.size)
    (hb32 : off.toNat + rem * (4 * m.toNat) < 2 ^ 32)
    (hpHi : twoN.toNat ≤ pows.size)
    (hpLo : 3 * (m.toNat * step2.toNat) ≤ twoN.toNat)
    (ht32 : twoN.toNat < 2 ^ 32) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let j1 := off + m
    let j2 := j1 + m
    let j3 := j2 + m
    let y0 := buf[off.toNat]'(u32_blk_h0 hm hb)
    let y1 := buf[j1.toNat]'(u32_blk_h1 hm hb hb32)
    let y2 := buf[j2.toNat]'(u32_blk_h2 hm hb hb32)
    let y3 := buf[j3.toNat]'(u32_blk_h3 hm hb hb32)
    let a0 := add2Q q2 y0 y1
    let a1 := sub2Q q2 y0 y1
    let b0 := add2Q q2 y2 y3
    let b1 := mulShoup q iJ iJq (y2 + q2 - y3)
    let buf1 := buf.set off.toNat (add2Q q2 a0 b0) (u32_blk_h0 hm hb)
    let buf2 := buf1.set j1.toNat (add2Q q2 a1 b1) (lt_set1 (u32_blk_h1 hm hb hb32))
    let buf3 := buf2.set j2.toNat (sub2Q q2 a0 b0) (lt_set1 (lt_set1 (u32_blk_h2 hm hb hb32)))
    let buf4 := buf3.set j3.toNat (sub2Q q2 a1 b1) (lt_set1 (lt_set1 (lt_set1 (u32_blk_h3 hm hb hb32))))
    let buf5 := ditInvR4InnerU32 q q2 iJ iJq buf4 pows twoN m (off + 1) step2 step2 (m.toNat - 1)
      (u32_blk_inB hm sz_set4 hb hb32) (u32_blk_inB32 hm hb32) hpHi (r4Blk_hp1 hm hpLo) hs2 ht32
    let m2 := m + m
    ditInvR4BlocksU32 q q2 iJ iJq buf5 pows twoN m step2 (off + (m2 + m2)) rem' hm hs2
      (u32_blk_next ((ditInvR4InnerU32_size ..).trans sz_set4) hb hb32) (u32_blk_next32 hb32)
      hpHi hpLo ht32

theorem ditInvR4BlocksU32_size (q q2 iJ iJq : UInt64) (buf pows : Array UInt64)
    (twoN m step2 off : UInt32) (rem : Nat)
    (hm : 1 ≤ m.toNat) (hs2 : 2 ≤ step2.toNat)
    (hb : off.toNat + rem * (4 * m.toNat) ≤ buf.size)
    (hb32 : off.toNat + rem * (4 * m.toNat) < 2 ^ 32)
    (hpHi : twoN.toNat ≤ pows.size)
    (hpLo : 3 * (m.toNat * step2.toNat) ≤ twoN.toNat)
    (ht32 : twoN.toNat < 2 ^ 32) :
    (ditInvR4BlocksU32 q q2 iJ iJq buf pows twoN m step2 off rem hm hs2 hb hb32 hpHi hpLo ht32).size = buf.size := by
  induction rem generalizing buf off with
  | zero => rfl
  | succ rem' ih =>
    unfold ditInvR4BlocksU32
    rw [ih, ditInvR4InnerU32_size, Array.size_set, Array.size_set, Array.size_set, Array.size_set]

private theorem u32_istg_hs2 {baseStep rem' step2 : Nat} (hbs : 2 ≤ baseStep)
    (hst : rem' + 1 = 0 ∨ step2 = baseStep * 4 ^ (rem' + 1 - 1)) : 2 ≤ step2 := by
  rcases hst with h0 | heq
  · cases h0
  · simp only [Nat.add_sub_cancel] at heq
    have := Nat.le_mul_of_pos_right baseStep (Nat.one_le_pow rem' 4 (by decide)); omega
private theorem u32_istg_mLt {m step2 twoN : Nat} (hs2 : 2 ≤ step2)
    (hpLo : 3 * (m * step2) ≤ twoN) (ht32 : twoN < 2 ^ 32) : m < 2 ^ 32 := by
  have : m ≤ m * step2 := Nat.le_mul_of_pos_right m (by omega); omega
private theorem u32_istg_sLt {m step2 twoN : Nat} (hm : 1 ≤ m)
    (hpLo : 3 * (m * step2) ≤ twoN) (ht32 : twoN < 2 ^ 32) : step2 < 2 ^ 32 := by
  have : step2 ≤ m * step2 := Nat.le_mul_of_pos_left step2 hm; omega
private theorem u32_istg_nbDiv {baseNb rem' numBlocks : Nat} (hr : rem' ≠ 0)
    (hnb : rem' + 1 = 0 ∨ numBlocks = baseNb * 4 ^ (rem' + 1 - 1)) :
    numBlocks / 4 = baseNb * 4 ^ (rem' - 1) := by
  rcases hnb with h0 | heq
  · cases h0
  · have h1 : numBlocks = baseNb * 4 ^ ((rem' - 1) + 1) := by
      simpa [show (rem' - 1) + 1 = rem' by omega] using heq
    rw [h1, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 4)]
private theorem u32_istg_stDiv {baseStep rem' step2 : Nat} (hr : rem' ≠ 0)
    (hst : rem' + 1 = 0 ∨ step2 = baseStep * 4 ^ (rem' + 1 - 1)) :
    step2 / 4 = baseStep * 4 ^ (rem' - 1) :=
  u32_istg_nbDiv hr hst
private theorem u32_istg_szNext {baseNb rem' numBlocks m sz1 sz2 : Nat} (hr : rem' ≠ 0)
    (hsz' : sz1 = sz2) (hsz : numBlocks * (4 * m) = sz2)
    (hnb : rem' + 1 = 0 ∨ numBlocks = baseNb * 4 ^ (rem' + 1 - 1)) :
    (numBlocks / 4) * (4 * (4 * m)) = sz1 := by
  have hd := u32_istg_nbDiv hr hnb
  have h1 : numBlocks = baseNb * 4 ^ ((rem' - 1) + 1) := by
    rcases hnb with h0 | heq
    · cases h0
    · simpa [show (rem' - 1) + 1 = rem' by omega] using heq
  have h4 : 4 * (numBlocks / 4) = numBlocks := by rw [hd, h1, Nat.pow_succ]; ac_rfl
  rw [hsz', ← hsz]
  calc (numBlocks / 4) * (4 * (4 * m)) = (numBlocks / 4 * 4) * (4 * m) := (Nat.mul_assoc ..).symm
    _ = (4 * (numBlocks / 4)) * (4 * m) := by rw [Nat.mul_comm (numBlocks / 4) 4]
    _ = numBlocks * (4 * m) := by rw [h4]
private theorem u32_istg_hpNext {baseStep rem' m step2 twoN : Nat} (hr : rem' ≠ 0)
    (hst : rem' + 1 = 0 ∨ step2 = baseStep * 4 ^ (rem' + 1 - 1))
    (hpLo : 3 * (m * step2) ≤ twoN) :
    3 * ((4 * m) * (step2 / 4)) ≤ twoN := by
  have hd := u32_istg_stDiv hr hst
  have h1 : step2 = baseStep * 4 ^ ((rem' - 1) + 1) := by
    rcases hst with h0 | heq
    · cases h0
    · simpa [show (rem' - 1) + 1 = rem' by omega] using heq
  have h4 : 4 * (step2 / 4) = step2 := by rw [hd, h1, Nat.pow_succ]; ac_rfl
  have : (4 * m) * (step2 / 4) = m * step2 := by
    calc (4 * m) * (step2 / 4) = m * (4 * (step2 / 4)) := by rw [Nat.mul_comm 4 m, Nat.mul_assoc]
      _ = m * step2 := by rw [h4]
  rw [this]; exact hpLo

/-- Single-peel `UInt32`-indexed radix-4 DIT inverse stage driver (`rem = rem' + 1 -> rem'`). -/
def ditInvR4StagesU32 (q q2 iJ iJq : UInt64) (buf pows : Array UInt64)
    (twoN baseNb baseStep rem numBlocks m step2 : Nat)
    (hm : 1 ≤ m) (hbs : 2 ≤ baseStep)
    (hsz : numBlocks * (4 * m) = buf.size)
    (hnbEq : rem = 0 ∨ numBlocks = baseNb * 4 ^ (rem - 1))
    (hstEq : rem = 0 ∨ step2 = baseStep * 4 ^ (rem - 1))
    (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (m * step2) ≤ twoN)
    (hsz32 : buf.size < 2 ^ 32) (ht32 : twoN < 2 ^ 32) : Array UInt64 :=
  match rem with
  | 0 => buf
  | rem' + 1 =>
    let buf' := ditInvR4BlocksU32 q q2 iJ iJq buf pows
      (UInt32.ofNat twoN) (UInt32.ofNat m) (UInt32.ofNat step2) 0 numBlocks
      (by rw [u32_ofNat (u32_istg_mLt (u32_istg_hs2 hbs hstEq) hpLo ht32)]; exact hm)
      (by rw [u32_ofNat (u32_istg_sLt hm hpLo ht32)]; exact u32_istg_hs2 hbs hstEq)
      (u32_stg_hb hsz (u32_istg_mLt (u32_istg_hs2 hbs hstEq) hpLo ht32))
      (u32_stg_hb32 hsz (u32_istg_mLt (u32_istg_hs2 hbs hstEq) hpLo ht32) hsz32)
      (by rw [u32_ofNat ht32]; exact hpHi)
      (by rw [u32_ofNat ht32, u32_ofNat (u32_istg_mLt (u32_istg_hs2 hbs hstEq) hpLo ht32),
            u32_ofNat (u32_istg_sLt hm hpLo ht32)]; exact hpLo)
      (by rw [u32_ofNat ht32]; exact ht32)
    if hr : rem' = 0 then buf'
    else
      ditInvR4StagesU32 q q2 iJ iJq buf' pows twoN baseNb baseStep rem'
        (numBlocks / 4) (4 * m) (step2 / 4) (by omega) hbs
        (u32_istg_szNext hr (ditInvR4BlocksU32_size ..) hsz hnbEq)
        (Or.inr (u32_istg_nbDiv hr hnbEq))
        (Or.inr (u32_istg_stDiv hr hstEq))
        hpHi (u32_istg_hpNext hr hstEq hpLo)
        (by rw [ditInvR4BlocksU32_size]; exact hsz32) ht32

theorem ditInvR4StagesU32_size (q q2 iJ iJq : UInt64) (buf pows : Array UInt64)
    (twoN baseNb baseStep rem numBlocks m step2 : Nat)
    (hm : 1 ≤ m) (hbs : 2 ≤ baseStep)
    (hsz : numBlocks * (4 * m) = buf.size)
    (hnbEq : rem = 0 ∨ numBlocks = baseNb * 4 ^ (rem - 1))
    (hstEq : rem = 0 ∨ step2 = baseStep * 4 ^ (rem - 1))
    (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (m * step2) ≤ twoN)
    (hsz32 : buf.size < 2 ^ 32) (ht32 : twoN < 2 ^ 32) :
    (ditInvR4StagesU32 q q2 iJ iJq buf pows twoN baseNb baseStep rem numBlocks m step2
      hm hbs hsz hnbEq hstEq hpHi hpLo hsz32 ht32).size = buf.size := by
  induction rem generalizing buf numBlocks m step2 with
  | zero => rfl
  | succ rem' ih =>
    unfold ditInvR4StagesU32
    dsimp only
    split
    · exact ditInvR4BlocksU32_size ..
    · rw [ih, ditInvR4BlocksU32_size]

/-- Raw `UInt32`-indexed top radix-2 pass of odd-`k` DIT inverse NTT. -/
def ditInvQ_oddTopU32 (q q2 : UInt64) (b2 pows : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hk0 : k ≠ 0) (hb2 : b2.size = n) (hpows : pows.size = 2 * n)
    (h32 : 2 * n < 2 ^ 32) : Array UInt64 :=
  let half := n / 2
  let u0 := b2[0]'(ditInvQ_top_h0 hn hk0 hb2)
  let v0 := b2[half]'(ditInvQ_top_hh hn hk0 hb2)
  let b3 := set2 b2 0 half (add2Q q2 u0 v0) (sub2Q q2 u0 v0)
    (ditInvQ_top_h0 hn hk0 hb2) (ditInvQ_top_hh hn hk0 hb2)
  ditInvTopR2LoopU32 q q2 b3 pows 1 (UInt32.ofNat (half + 1)) (UInt32.ofNat (2 * n - 2)) (UInt32.ofNat (half - 1)).toNat
    (by rw [u32_1, u32_ofNat (by omega)]; exact ditInvQ_top_r1 hn hk0 ((set2_size ..).trans hb2))
    (by rw [u32_ofNat (by omega), u32_ofNat (by omega)]; exact ditInvQ_top_r2 hn hk0 ((set2_size ..).trans hb2))
    (by rw [u32_ofNat (by omega), u32_ofNat (by omega)]; exact ditInvQ_top_r3 hn hk0)
    (by rw [u32_ofNat (by omega)]; exact ditInvQ_top_r4 hn hk0 hpows)
    (by rw [u32_1, u32_ofNat (by omega)]; omega) (by rw [u32_ofNat (by omega), u32_ofNat (by omega)]; omega)
    (by have := ditInvQ_halfPos hn hk0; rw [u32_ofNat (by omega)]; omega)

theorem ditInvQ_oddTopU32_size (q q2 : UInt64) (b2 pows : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hk0 : k ≠ 0) (hb2 : b2.size = n) (hpows : pows.size = 2 * n)
    (h32 : 2 * n < 2 ^ 32) :
    (ditInvQ_oddTopU32 q q2 b2 pows k n hn hk0 hb2 hpows h32).size = n := by
  unfold ditInvQ_oddTopU32; rw [ditInvTopR2LoopU32_size, set2_size, hb2]

/-- Full `UInt32`-indexed DIT inverse NTT (`2 * n < 2 ^ 32`). -/
def ditInvQU32 (q q2 iJ iJq : UInt64) (buf pows : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hbuf : buf.size = n) (hpows : pows.size = 2 * n)
    (h32 : 2 * n < 2 ^ 32) : Array UInt64 :=
  if hk0 : k = 0 then buf
  else if hk1 : k = 1 then
    ditInvStage1 q2 buf 0 1 (by rw [hbuf, hn, hk1]; decide)
  else if hkOdd : k % 2 = 1 then
    let pairs := (k - 1) / 2
    let nb0 := n / 4
    let b1 := ditInvFirst2U32 q q2 iJ iJq buf 0 (UInt32.ofNat nb0).toNat
      (by rw [u32_0, u32_ofNat (by omega)]; exact ditInvQ_nb0_hb hn hbuf hk0 hk1)
      (by have := ditInvQ_nb0_hb hn hbuf hk0 hk1; rw [u32_0, u32_ofNat (by omega)]; omega)
    if hp2 : 2 ≤ pairs then
      let rem := pairs - 1
      let nb := nb0 / 4
      let step2 := 2 * nb
      let b2 := ditInvR4StagesU32 q q2 iJ iJq b1 pows (2 * n) 2 4 rem nb 4 step2
        (by decide) (by decide)
        (ditInvQ_odd_sz hn ((ditInvFirst2U32_size ..).trans hbuf) hkOdd hp2)
        (Or.inr (ditInvQ_odd_nbPow hn hkOdd hp2))
        (Or.inr (ditInvQ_odd_stPow hn hkOdd hp2))
        (ditInvQ_pows_le hpows)
        (ditInvQ_odd_pLo2 hn hkOdd hp2)
        (by rw [ditInvFirst2U32_size, hbuf]; omega) h32
      ditInvQ_oddTopU32 q q2 b2 pows k n hn hk0
        ((ditInvR4StagesU32_size ..).trans ((ditInvFirst2U32_size ..).trans hbuf)) hpows h32
    else
      ditInvQ_oddTopU32 q q2 b1 pows k n hn hk0 ((ditInvFirst2U32_size ..).trans hbuf) hpows h32
  else
    let pairs := k / 2
    let nb0 := n / 4
    let b1 := ditInvFirst2U32 q q2 iJ iJq buf 0 (UInt32.ofNat nb0).toNat
      (by rw [u32_0, u32_ofNat (by omega)]; exact ditInvQ_nb0_hb hn hbuf hk0 hk1)
      (by have := ditInvQ_nb0_hb hn hbuf hk0 hk1; rw [u32_0, u32_ofNat (by omega)]; omega)
    if hp2 : 2 ≤ pairs then
      let rem := pairs - 1
      let nb := nb0 / 4
      let step2 := 2 * nb
      ditInvR4StagesU32 q q2 iJ iJq b1 pows (2 * n) 1 2 rem nb 4 step2
        (by decide) (by decide)
        (ditInvQ_even_sz hn ((ditInvFirst2U32_size ..).trans hbuf) hkOdd hp2)
        (Or.inr (ditInvQ_even_nbPow hn hkOdd hp2))
        (Or.inr (ditInvQ_even_stPow hn hkOdd hp2))
        (ditInvQ_pows_le hpows)
        (ditInvQ_even_pLo2 hn hkOdd hp2)
        (by rw [ditInvFirst2U32_size, hbuf]; omega) h32
    else b1

theorem ditInvQU32_size (q q2 iJ iJq : UInt64) (buf pows : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hbuf : buf.size = n) (hpows : pows.size = 2 * n)
    (h32 : 2 * n < 2 ^ 32) :
    (ditInvQU32 q q2 iJ iJq buf pows k n hn hbuf hpows h32).size = n := by
  unfold ditInvQU32
  split
  · exact hbuf
  · split
    · rw [ditInvStage1_size, hbuf]
    · split
      · dsimp only
        split
        · exact ditInvQ_oddTopU32_size ..
        · exact ditInvQ_oddTopU32_size ..
      · dsimp only
        split
        · rw [ditInvR4StagesU32_size, ditInvFirst2U32_size, hbuf]
        · rw [ditInvFirst2U32_size, hbuf]

/-! ## Single-Prime Convolution & Squaring (Unscaled Montgomery Output) -/

private theorem convolve_pows_size {q qNorm qRecip root : UInt64} {k n : Nat}
    (hn : n = 2 ^ k) (hk1 : 1 ≤ k) :
    (buildPows q qNorm qRecip root (n / 2)).size = 2 * n := by
  have := difFwdQ_odd_half2 hn (by omega)
  rw [buildPows_size]; omega

private theorem convolve_powsU32_size {q qNorm qRecip root : UInt64} {k n : Nat}
    (hn : n = 2 ^ k) (hk1 : 1 ≤ k) (h32 : 4 * (n / 2) < 2 ^ 32) :
    (buildPowsU32 q qNorm qRecip root (n / 2) h32).size = 2 * n := by
  have := difFwdQ_odd_half2 hn (by omega)
  rw [buildPowsU32_size]; omega

/-- Compute unscaled `N · R⁻¹ · linConv(a, b) mod q` (entries `< 2q`) using raw `UInt32`-indexed
radix-4 DIF/DIT kernels whenever `2 * n < 2 ^ 32` (`k ≤ 30`). -/
def convolvePrimeQ (q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 : UInt64)
    (a b : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hk1 : 1 ≤ k) (ha : a.size ≤ n) (hb : b.size ≤ n) : Array UInt64 :=
  let root := sqrNShoup q qNorm qRecip w32 (32 - k)
  let half := n / 2
  if h32 : 2 * n < 2 ^ 32 then
    let pows := buildPowsU32 q qNorm qRecip root half (by omega)
    let buf1 := loadModQU32 q qInv125 a n ha (by omega)
    let buf2 := loadModQU32 q qInv125 b n hb (by omega)
    let f1 := difFwdQU32 q q2 J Jq buf1 pows k n hn (loadModQU32_size ..) (convolve_powsU32_size hn hk1 _) h32
    let f2 := difFwdQU32 q q2 J Jq buf2 pows k n hn (loadModQU32_size ..) (convolve_powsU32_size hn hk1 _) h32
    let prod := pointwiseMulQLoopU32 q qInv f1 f2 0 (UInt32.ofNat n).toNat
      (u32_0_le (by rw [difFwdQU32_size, u32_ofNat (by omega)]; exact Nat.le_refl n))
      (u32_0_le (by rw [difFwdQU32_size, u32_ofNat (by omega)]; exact Nat.le_refl n))
      (u32_0_lt (by rw [u32_ofNat (by omega)]; omega))
    ditInvQU32 q q2 iJ iJq prod pows k n hn
      (by rw [pointwiseMulQLoopU32_size, difFwdQU32_size]) (convolve_powsU32_size hn hk1 _) h32
  else
    let pows := buildPows q qNorm qRecip root half
    let buf1 := loadModQ q qInv125 a n ha
    let buf2 := loadModQ q qInv125 b n hb
    let f1 := difFwdQ q q2 J Jq buf1 pows k n hn (loadModQ_size ..) (convolve_pows_size hn hk1)
    let f2 := difFwdQ q q2 J Jq buf2 pows k n hn (loadModQ_size ..) (convolve_pows_size hn hk1)
    let prod := pointwiseMulQLoop q qInv f1 f2 0 n
      (by rw [difFwdQ_size]; omega) (by rw [difFwdQ_size]; omega)
    ditInvQ q q2 iJ iJq prod pows k n hn
      (by rw [pointwiseMulQLoop_size, difFwdQ_size]) (convolve_pows_size hn hk1)

theorem convolvePrimeQ_size (q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 : UInt64)
    (a b : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hk1 : 1 ≤ k) (ha : a.size ≤ n) (hb : b.size ≤ n) :
    (convolvePrimeQ q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 a b k n hn hk1 ha hb).size = n := by
  unfold convolvePrimeQ
  dsimp only
  split
  · exact ditInvQU32_size ..
  · exact ditInvQ_size ..

/-- Compute unscaled `N · R⁻¹ · linConv(a, a) mod q` (entries `< 2q`) using raw `UInt32`-indexed
radix-4 DIF/DIT kernels whenever `2 * n < 2 ^ 32`. -/
def squarePrimeQ (q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 : UInt64)
    (a : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hk1 : 1 ≤ k) (ha : a.size ≤ n) : Array UInt64 :=
  let root := sqrNShoup q qNorm qRecip w32 (32 - k)
  let half := n / 2
  if h32 : 2 * n < 2 ^ 32 then
    let pows := buildPowsU32 q qNorm qRecip root half (by omega)
    let buf := loadModQU32 q qInv125 a n ha (by omega)
    let f := difFwdQU32 q q2 J Jq buf pows k n hn (loadModQU32_size ..) (convolve_powsU32_size hn hk1 _) h32
    let sq := pointwiseSqrQLoopU32 q qInv f 0 (UInt32.ofNat n).toNat
      (u32_0_le (by rw [difFwdQU32_size, u32_ofNat (by omega)]; exact Nat.le_refl n))
      (u32_0_lt (by rw [u32_ofNat (by omega)]; omega))
    ditInvQU32 q q2 iJ iJq sq pows k n hn
      (by rw [pointwiseSqrQLoopU32_size, difFwdQU32_size]) (convolve_powsU32_size hn hk1 _) h32
  else
    let pows := buildPows q qNorm qRecip root half
    let buf := loadModQ q qInv125 a n ha
    let f := difFwdQ q q2 J Jq buf pows k n hn (loadModQ_size ..) (convolve_pows_size hn hk1)
    let sq := pointwiseSqrQLoop q qInv f 0 n (by rw [difFwdQ_size]; omega)
    ditInvQ q q2 iJ iJq sq pows k n hn
      (by rw [pointwiseSqrQLoop_size, difFwdQ_size]) (convolve_pows_size hn hk1)

theorem squarePrimeQ_size (q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 : UInt64)
    (a : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (hk1 : 1 ≤ k) (ha : a.size ≤ n) :
    (squarePrimeQ q q2 J Jq iJ iJq qInv qInv125 qNorm qRecip w32 a k n hn hk1 ha).size = n := by
  unfold squarePrimeQ
  dsimp only
  split
  · exact ditInvQU32_size ..
  · exact ditInvQ_size ..

/-! ## Fused Scale + Garner CRT + 3-Limb Carry Propagation -/

/-- Compute Garner mixed-radix digits `(x2, x3)` from canonical `(r1 < q1, r2 < q2, r3 < q3)`.
Since `q1 < q2 < q3`, zero cross-prime reductions are needed. -/
def garnerDigitsQ (r1 r2 r3 : UInt64) : UInt64 × UInt64 :=
  let d12 := r2 + q2 - r1
  let x2 := canonQ q2 (mulShoup q2 inv12 inv12q d12)
  let p1x2 := mulShoup q3 q1 q1q3 x2
  let t12 := add2Q q3_2 r1 p1x2
  let d123 := r3 + q3_2 - t12
  let x3 := canonQ q3 (mulShoup q3 inv123 inv123q d123)
  (x2, x3)

/-- Compute `r1 + q1 * x2 + (q1 * q2) * x3` as three 64-bit limbs `(u0, u1, u2)`. -/
def garnerSum3Q (r1 x2 x3 : UInt64) : UInt64 × UInt64 × UInt64 :=
  let p1x2Lo := mulWideLo q1 x2
  let p1x2Hi := mulWideHi q1 x2
  let s0 := addCarryLo p1x2Lo r1 0
  let s1 := addCarryLo p1x2Hi (addCarryOut p1x2Lo r1 0) 0
  let aLo := mulWideLo q1q2Lo x3
  let aHi := mulWideHi q1q2Lo x3
  let bLo := mulWideLo q1q2Hi x3
  let bHi := mulWideHi q1q2Hi x3
  let t1 := addCarryLo aHi bLo 0
  let t2 := bHi + addCarryOut aHi bLo 0
  let u0 := addCarryLo s0 aLo 0
  let uc0 := addCarryOut s0 aLo 0
  let u1 := addCarryLo s1 t1 uc0
  let u2 := addCarryLo t2 (addCarryOut s1 t1 uc0) 0
  (u0, u1, u2)

/-- Carry limb `d1` of `(u0, u1, u2) + (cy0, cy1)`. -/
@[inline] def garnerCarryD1 (u0 u1 cy0 cy1 : UInt64) : UInt64 :=
  addCarryLo u1 cy1 (addCarryOut u0 cy0 0)

/-- Carry limb `d2` of `(u0, u1, u2) + (cy0, cy1)`. -/
@[inline] def garnerCarryD2 (u0 u1 u2 cy0 cy1 : UInt64) : UInt64 :=
  addCarryLo u2 (addCarryOut u1 cy1 (addCarryOut u0 cy0 0)) 0

/-- Packed 3-prime Garner scaling constants `(s1, s1q, s2, s2q, s3, s3q)` (reduces loop-carried
register pressure in `garnerScaleLoopQ`). -/
structure GarnerScales where
  s1 : UInt64
  s1q : UInt64
  s2 : UInt64
  s2q : UInt64
  s3 : UInt64
  s3q : UInt64

/-- Monomorphic output of carry-returning Garner CRT for cyclic `mulmod_bnm1` (`out` of length `n`
plus final carry words `cy0 + cy1 * 2^64`). -/
structure GarnerOut where
  out : Array UInt64
  cy0 : UInt64
  cy1 : UInt64

/-- Reference `Nat`-indexed fused Garner CRT loop. -/
def garnerScaleLoopQ (gs : GarnerScales)
    (b1 b2 b3 out : Array UInt64) (i rem : Nat) (cy0 cy1 : UInt64)
    (h1 : i + rem ≤ b1.size) (h2 : i + rem ≤ b2.size) (h3 : i + rem ≤ b3.size) : Array UInt64 :=
  match rem with
  | 0 => out
  | rem' + 1 =>
    let r1 := canonQ q1 (mulShoup q1 gs.s1 gs.s1q (b1[i]'(by omega)))
    let r2 := canonQ q2 (mulShoup q2 gs.s2 gs.s2q (b2[i]'(by omega)))
    let r3 := canonQ q3 (mulShoup q3 gs.s3 gs.s3q (b3[i]'(by omega)))
    let (x2, x3) := garnerDigitsQ r1 r2 r3
    let (u0, u1, u2) := garnerSum3Q r1 x2 x3
    let d0 := addCarryLo u0 cy0 0
    let c0 := addCarryOut u0 cy0 0
    let d1 := addCarryLo u1 cy1 c0
    let c1 := addCarryOut u1 cy1 c0
    let d2 := u2 + c1
    let out' := out.push d0
    garnerScaleLoopQ gs b1 b2 b3 out' (i + 1) rem' d1 d2
      (by omega) (by omega) (by omega)

theorem garnerScaleLoopQ_size (gs : GarnerScales)
    (b1 b2 b3 out : Array UInt64) (i rem : Nat) (cy0 cy1 : UInt64)
    (h1 : i + rem ≤ b1.size) (h2 : i + rem ≤ b2.size) (h3 : i + rem ≤ b3.size) :
    (garnerScaleLoopQ gs b1 b2 b3 out i rem cy0 cy1 h1 h2 h3).size = out.size + rem := by
  induction rem generalizing out i cy0 cy1 with
  | zero => simp [garnerScaleLoopQ]
  | succ rem' ih => unfold garnerScaleLoopQ; rw [ih, Array.size_push]; omega

/-- Raw `UInt32`-indexed fused Garner CRT loop with unpacked scalar scales and fully inlined
`garnerDigitsQ`/`garnerSum3Q` (zero boxed `GarnerScales` loads, zero `Prod` allocations, zero
out-of-line calls per limb). -/
def garnerScaleLoopQU32 (s1 s1q s2 s2q s3 s3q : UInt64)
    (b1 b2 b3 out : Array UInt64) (i : UInt32) (rem : Nat) (cy0 cy1 : UInt64)
    (h1 : i.toNat + rem ≤ b1.size) (h2 : i.toNat + rem ≤ b2.size) (h3 : i.toNat + rem ≤ b3.size)
    (h32 : i.toNat + rem < 2 ^ 32) : Array UInt64 :=
  match rem with
  | 0 => out
  | rem' + 1 =>
    let r1 := canonQ q1 (mulShoup q1 s1 s1q (b1[i.toNat]'(u32_inc_lt h1)))
    let r2 := canonQ q2 (mulShoup q2 s2 s2q (b2[i.toNat]'(u32_inc_lt h2)))
    let r3 := canonQ q3 (mulShoup q3 s3 s3q (b3[i.toNat]'(u32_inc_lt h3)))
    let d12 := r2 + q2 - r1
    let x2 := canonQ q2 (mulShoup q2 inv12 inv12q d12)
    let p1x2 := mulShoup q3 q1 q1q3 x2
    let t12 := add2Q q3_2 r1 p1x2
    let d123 := r3 + q3_2 - t12
    let x3 := canonQ q3 (mulShoup q3 inv123 inv123q d123)
    let p1x2Lo := mulWideLo q1 x2
    let p1x2Hi := mulWideHi q1 x2
    let s0 := addCarryLo p1x2Lo r1 0
    let s1w := addCarryLo p1x2Hi (addCarryOut p1x2Lo r1 0) 0
    let aLo := mulWideLo q1q2Lo x3
    let aHi := mulWideHi q1q2Lo x3
    let bLo := mulWideLo q1q2Hi x3
    let bHi := mulWideHi q1q2Hi x3
    let t1 := addCarryLo aHi bLo 0
    let t2 := bHi + addCarryOut aHi bLo 0
    let u0 := addCarryLo s0 aLo 0
    let uc0 := addCarryOut s0 aLo 0
    let u1 := addCarryLo s1w t1 uc0
    let u2 := addCarryLo t2 (addCarryOut s1w t1 uc0) 0
    let d0 := addCarryLo u0 cy0 0
    let c0 := addCarryOut u0 cy0 0
    let d1 := addCarryLo u1 cy1 c0
    let c1 := addCarryOut u1 cy1 c0
    let d2 := u2 + c1
    garnerScaleLoopQU32 s1 s1q s2 s2q s3 s3q b1 b2 b3 (out.push d0) (i + 1) rem' d1 d2
      (u32_inc_next h1 h32) (u32_inc_next h2 h32) (u32_inc_next h3 h32) (u32_inc_next32 h32)

theorem garnerScaleLoopQU32_size (s1 s1q s2 s2q s3 s3q : UInt64)
    (b1 b2 b3 out : Array UInt64) (i : UInt32) (rem : Nat) (cy0 cy1 : UInt64)
    (h1 : i.toNat + rem ≤ b1.size) (h2 : i.toNat + rem ≤ b2.size) (h3 : i.toNat + rem ≤ b3.size)
    (h32 : i.toNat + rem < 2 ^ 32) :
    (garnerScaleLoopQU32 s1 s1q s2 s2q s3 s3q b1 b2 b3 out i rem cy0 cy1 h1 h2 h3 h32).size =
      out.size + rem := by
  induction rem generalizing out i cy0 cy1 with
  | zero => simp [garnerScaleLoopQU32]
  | succ rem' ih => unfold garnerScaleLoopQU32; rw [ih, Array.size_push]; omega

/-- Raw `UInt32`-indexed **in-place** fused Garner CRT loop writing outputs directly into `b1`
(`b1.set i.toNat d0` — zero output array allocation, zero push realloc copies!) and returning
`⟨b1_out, cy0, cy1⟩`. Checks `i.toNat < b1.size` locally so `b1'` never enters any dependent
proof term (keeping kernel typechecking `O(1)` in `let` depth). -/
def garnerScaleLoopQCarryU32 (s1 s1q s2 s2q s3 s3q : UInt64)
    (b1 b2 b3 : Array UInt64) (i : UInt32) (rem : Nat) (cy0 cy1 : UInt64)
    (h2 : i.toNat + rem ≤ b2.size) (h3 : i.toNat + rem ≤ b3.size)
    (h32 : i.toNat + rem < 2 ^ 32) : GarnerOut :=
  match rem with
  | 0 => ⟨b1, cy0, cy1⟩
  | rem' + 1 =>
    if hi1 : i.toNat < b1.size then
      let r1 := canonQ q1 (mulShoup q1 s1 s1q (b1[i.toNat]'hi1))
      let r2 := canonQ q2 (mulShoup q2 s2 s2q (b2[i.toNat]'(u32_inc_lt h2)))
      let r3 := canonQ q3 (mulShoup q3 s3 s3q (b3[i.toNat]'(u32_inc_lt h3)))
      let d12 := r2 + q2 - r1
      let x2 := canonQ q2 (mulShoup q2 inv12 inv12q d12)
      let p1x2 := mulShoup q3 q1 q1q3 x2
      let t12 := add2Q q3_2 r1 p1x2
      let d123 := r3 + q3_2 - t12
      let x3 := canonQ q3 (mulShoup q3 inv123 inv123q d123)
      let p1x2Lo := mulWideLo q1 x2
      let p1x2Hi := mulWideHi q1 x2
      let s0 := addCarryLo p1x2Lo r1 0
      let s1w := addCarryLo p1x2Hi (addCarryOut p1x2Lo r1 0) 0
      let aLo := mulWideLo q1q2Lo x3
      let aHi := mulWideHi q1q2Lo x3
      let bLo := mulWideLo q1q2Hi x3
      let bHi := mulWideHi q1q2Hi x3
      let t1 := addCarryLo aHi bLo 0
      let t2 := bHi + addCarryOut aHi bLo 0
      let u0 := addCarryLo s0 aLo 0
      let uc0 := addCarryOut s0 aLo 0
      let u1 := addCarryLo s1w t1 uc0
      let u2 := addCarryLo t2 (addCarryOut s1w t1 uc0) 0
      let d0 := addCarryLo u0 cy0 0
      let c0 := addCarryOut u0 cy0 0
      let d1 := addCarryLo u1 cy1 c0
      let c1 := addCarryOut u1 cy1 c0
      let d2 := u2 + c1
      let b1' := b1.set i.toNat d0 hi1
      garnerScaleLoopQCarryU32 s1 s1q s2 s2q s3 s3q b1' b2 b3 (i + 1) rem' d1 d2
        (u32_inc_next h2 h32) (u32_inc_next h3 h32) (u32_inc_next32 h32)
    else ⟨b1, cy0, cy1⟩

theorem garnerScaleLoopQCarryU32_size (s1 s1q s2 s2q s3 s3q : UInt64)
    (b1 b2 b3 : Array UInt64) (i : UInt32) (rem : Nat) (cy0 cy1 : UInt64)
    (h2 : i.toNat + rem ≤ b2.size) (h3 : i.toNat + rem ≤ b3.size)
    (h32 : i.toNat + rem < 2 ^ 32) :
    (garnerScaleLoopQCarryU32 s1 s1q s2 s2q s3 s3q b1 b2 b3 i rem cy0 cy1 h2 h3 h32).out.size =
      b1.size := by
  induction rem generalizing b1 i cy0 cy1 with
  | zero => simp [garnerScaleLoopQCarryU32]
  | succ rem' ih =>
    unfold garnerScaleLoopQCarryU32
    split
    · rw [ih, Array.size_set]
    · rfl

/-! ## Power-of-Two Sizing & Top-Level Entry Points -/

/-- Find the smallest `k ≤ 28` such that `target ≤ 2 ^ k`. -/
def nextLog2Loop (target : Nat) : Nat → Nat → Nat → Nat
  | 0, k, _ => k
  | fuel + 1, k, pow =>
    if target ≤ pow then k else nextLog2Loop target fuel (k + 1) (pow + pow)

def nextLog2 (target : Nat) : Nat :=
  nextLog2Loop target 28 0 1

theorem nextLog2_spec (target : Nat) (h : target ≤ 2 ^ 28) :
    nextLog2 target ≤ 28 ∧ target ≤ 2 ^ nextLog2 target := by
  suffices aux : ∀ (fuel k : Nat),
      target ≤ 2 ^ (k + fuel) →
      nextLog2Loop target fuel k (2 ^ k) ≤ k + fuel ∧
      target ≤ 2 ^ nextLog2Loop target fuel k (2 ^ k) by
    simpa [nextLog2] using aux 28 0 (by simpa using h)
  intro fuel
  induction fuel with
  | zero => intro k hk; exact ⟨Nat.le_refl _, hk⟩
  | succ fuel' ih =>
    intro k hk
    unfold nextLog2Loop
    by_cases hle : target ≤ 2 ^ k
    · rw [ite_eq_left hle]; exact ⟨by omega, hle⟩
    · rw [ite_eq_right hle]
      have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      rw [hpow]
      have ⟨h1, h2⟩ := ih (k + 1) (by rw [show k + 1 + fuel' = k + (fuel' + 1) by omega]; exact hk)
      exact ⟨by omega, h2⟩

/-- Compute `2 ^ k` by repeated doubling (avoids `Nat.shiftLeft` / `Nat.pow` runtime primitives). -/
def pow2Nat : Nat → Nat
  | 0 => 1
  | k + 1 => let p := pow2Nat k; p + p

theorem pow2Nat_eq (k : Nat) : pow2Nat k = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => unfold pow2Nat; dsimp only; rw [ih, Nat.pow_succ]; omega

private theorem nttFast_hge {outLen : Nat} (hcap : outLen ≤ 268435456) :
    outLen ≤ pow2Nat (nextLog2 outLen) := by
  rw [pow2Nat_eq]
  have hcap' : outLen ≤ 2 ^ 28 := by
    have : (268435456 : Nat) = 2 ^ 28 := by decide
    omega
  exact (nextLog2_spec outLen hcap').2

private theorem nttFast_hk1 {outLen : Nat} (hpos : 2 ≤ outLen)
    (hcap : outLen ≤ 268435456) : 1 ≤ nextLog2 outLen := by
  have hge := nttFast_hge hcap
  rw [pow2Nat_eq] at hge
  by_cases h0 : nextLog2 outLen = 0
  · rw [h0, Nat.pow_zero] at hge; omega
  · omega

private theorem nttFast_ha {na nb : Nat} (hcap : na + nb ≤ 268435456) :
    na ≤ pow2Nat (nextLog2 (na + nb)) := by
  have := nttFast_hge hcap; omega

private theorem nttFast_hb {na nb : Nat} (hcap : na + nb ≤ 268435456) :
    nb ≤ pow2Nat (nextLog2 (na + nb)) := by
  have := nttFast_hge hcap; omega

/-- Exact product limbs of `a * b` using 3-prime 62-bit Proth Harvey/Shoup radix-4 NTT and
fused `UInt32`-indexed Garner CRT. -/
def nttFastMulLimbs (a b : Array UInt64) : Array UInt64 :=
  let outLen := a.size + b.size
  if ha0 : a.size = 0 || b.size = 0 then
    zeroArr outLen
  else if hcap : outLen ≤ 268435456 then
    let k := nextLog2 outLen
    let n := pow2Nat k
    let b1 := convolvePrimeQ q1 q1_2 J1 J1q iJ1 iJ1q q1Inv q1Inv125 q1Norm q1Recip w1 a b k n
      (pow2Nat_eq k) (nttFast_hk1 (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at ha0; omega) hcap)
      (nttFast_ha hcap) (nttFast_hb hcap)
    let b2 := convolvePrimeQ q2 q2_2 J2 J2q iJ2 iJ2q q2Inv q2Inv125 q2Norm q2Recip w2 a b k n
      (pow2Nat_eq k) (nttFast_hk1 (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at ha0; omega) hcap)
      (nttFast_ha hcap) (nttFast_hb hcap)
    let b3 := convolvePrimeQ q3 q3_2 J3 J3q iJ3 iJ3q q3Inv q3Inv125 q3Norm q3Recip w3 a b k n
      (pow2Nat_eq k) (nttFast_hk1 (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at ha0; omega) hcap)
      (nttFast_ha hcap) (nttFast_hb hcap)
    let s1 := scaleMontInvN q1 q1Norm q1Recip r1ModQ1 inv2Q1 k
    let s1q := shoupQ q1Norm q1Recip s1
    let s2 := scaleMontInvN q2 q2Norm q2Recip r1ModQ2 inv2Q2 k
    let s2q := shoupQ q2Norm q2Recip s2
    let s3 := scaleMontInvN q3 q3Norm q3Recip r1ModQ3 inv2Q3 k
    let s3q := shoupQ q3Norm q3Recip s3
    if houtEq : outLen = n then
      (garnerScaleLoopQCarryU32 s1 s1q s2 s2q s3 s3q b1 b2 b3 0 (UInt32.ofNat n).toNat 0 0
        (u32_0_le (by rw [convolvePrimeQ_size, u32_ofNat (by omega)]; exact Nat.le_refl n))
        (u32_0_le (by rw [convolvePrimeQ_size, u32_ofNat (by omega)]; exact Nat.le_refl n))
        (u32_0_lt (by rw [u32_ofNat (by omega)]; omega))).out
    else
      let out := Array.emptyWithCapacity outLen
      garnerScaleLoopQU32 s1 s1q s2 s2q s3 s3q b1 b2 b3 out 0 (UInt32.ofNat outLen).toNat 0 0
        (u32_0_le (by rw [convolvePrimeQ_size, u32_ofNat (by omega)]; exact nttFast_hge hcap))
        (u32_0_le (by rw [convolvePrimeQ_size, u32_ofNat (by omega)]; exact nttFast_hge hcap))
        (u32_0_le (by rw [convolvePrimeQ_size, u32_ofNat (by omega)]; exact nttFast_hge hcap))
        (u32_0_lt (by rw [u32_ofNat (by omega)]; omega))
  else
    #[]

/-- Exact square limbs of `a * a` using 3-prime 62-bit Proth Harvey/Shoup radix-4 NTT and
fused `UInt32`-indexed Garner CRT (3 forward + 3 inverse NTTs). -/
def nttFastSqrLimbs (a : Array UInt64) : Array UInt64 :=
  let outLen := a.size + a.size
  if ha0 : a.size = 0 then
    #[]
  else if hcap : outLen ≤ 268435456 then
    let k := nextLog2 outLen
    let n := pow2Nat k
    let b1 := squarePrimeQ q1 q1_2 J1 J1q iJ1 iJ1q q1Inv q1Inv125 q1Norm q1Recip w1 a k n
      (pow2Nat_eq k) (nttFast_hk1 (by omega) hcap) (nttFast_ha hcap)
    let b2 := squarePrimeQ q2 q2_2 J2 J2q iJ2 iJ2q q2Inv q2Inv125 q2Norm q2Recip w2 a k n
      (pow2Nat_eq k) (nttFast_hk1 (by omega) hcap) (nttFast_ha hcap)
    let b3 := squarePrimeQ q3 q3_2 J3 J3q iJ3 iJ3q q3Inv q3Inv125 q3Norm q3Recip w3 a k n
      (pow2Nat_eq k) (nttFast_hk1 (by omega) hcap) (nttFast_ha hcap)
    let s1 := scaleMontInvN q1 q1Norm q1Recip r1ModQ1 inv2Q1 k
    let s1q := shoupQ q1Norm q1Recip s1
    let s2 := scaleMontInvN q2 q2Norm q2Recip r1ModQ2 inv2Q2 k
    let s2q := shoupQ q2Norm q2Recip s2
    let s3 := scaleMontInvN q3 q3Norm q3Recip r1ModQ3 inv2Q3 k
    let s3q := shoupQ q3Norm q3Recip s3
    if houtEq : outLen = n then
      (garnerScaleLoopQCarryU32 s1 s1q s2 s2q s3 s3q b1 b2 b3 0 (UInt32.ofNat n).toNat 0 0
        (u32_0_le (by rw [squarePrimeQ_size, u32_ofNat (by omega)]; exact Nat.le_refl n))
        (u32_0_le (by rw [squarePrimeQ_size, u32_ofNat (by omega)]; exact Nat.le_refl n))
        (u32_0_lt (by rw [u32_ofNat (by omega)]; omega))).out
    else
      let out := Array.emptyWithCapacity outLen
      garnerScaleLoopQU32 s1 s1q s2 s2q s3 s3q b1 b2 b3 out 0 (UInt32.ofNat outLen).toNat 0 0
        (u32_0_le (by rw [squarePrimeQ_size, u32_ofNat (by omega)]; exact nttFast_hge hcap))
        (u32_0_le (by rw [squarePrimeQ_size, u32_ofNat (by omega)]; exact nttFast_hge hcap))
        (u32_0_le (by rw [squarePrimeQ_size, u32_ofNat (by omega)]; exact nttFast_hge hcap))
        (u32_0_lt (by rw [u32_ofNat (by omega)]; omega))
  else
    #[]

/-- Reference non-mutating pointwise Montgomery multiplication pushing `mulMont(f1[i], f2[i])`. -/
def pointwiseMulPushQ (q qInv : UInt64) (f1 f2 dst : Array UInt64) (i rem : Nat)
    (h1 : i + rem ≤ f1.size) (h2 : i + rem ≤ f2.size) : Array UInt64 :=
  match rem with
  | 0 => dst
  | rem' + 1 =>
    let p := mulMont q qInv (f1[i]'(by omega)) (f2[i]'(by omega))
    pointwiseMulPushQ q qInv f1 f2 (dst.push p) (i + 1) rem' (by omega) (by omega)

theorem pointwiseMulPushQ_size (q qInv : UInt64) (f1 f2 dst : Array UInt64) (i rem : Nat)
    (h1 : i + rem ≤ f1.size) (h2 : i + rem ≤ f2.size) :
    (pointwiseMulPushQ q qInv f1 f2 dst i rem h1 h2).size = dst.size + rem := by
  induction rem generalizing dst i with
  | zero => simp [pointwiseMulPushQ]
  | succ rem' ih => unfold pointwiseMulPushQ; rw [ih, Array.size_push]; omega

/-- Precomputed 3-prime NTT twiddle tables and Garner scaling factors for transform size
`n = 2 ^ k` (`1 ≤ k ≤ 28`). Lean 6-field layout (zero extra packed twiddle tables). -/
structure NttCtx where
  k : Nat
  n : Nat
  pows1 : Array UInt64
  pows2 : Array UInt64
  pows3 : Array UInt64
  gs : GarnerScales

/-- Precomputed 3-prime forward NTT evaluation of a limb array of length `len` at size `n`. -/
structure NttFwd where
  len : Nat
  f1 : Array UInt64
  f2 : Array UInt64
  f3 : Array UInt64

private theorem makeCtx_h32 {k : Nat} (hk : (1 ≤ k && k ≤ 28) = true) :
    4 * (pow2Nat k / 2) < 2 ^ 32 := by
  have hk28 : k ≤ 28 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.2
  rw [pow2Nat_eq]
  have : 2 ^ k ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hk28
  omega

/-- Build a reusable 3-prime NTT context for transform size `n = 2 ^ k` (`1 ≤ k ≤ 28`). -/
def makeNttCtx (k : Nat) : NttCtx :=
  if hk : 1 ≤ k && k ≤ 28 then
    let n := pow2Nat k
    let half := n / 2
    let r1 := sqrNShoup q1 q1Norm q1Recip w1 (32 - k)
    let r2 := sqrNShoup q2 q2Norm q2Recip w2 (32 - k)
    let r3 := sqrNShoup q3 q3Norm q3Recip w3 (32 - k)
    let pows1 := buildPowsU32 q1 q1Norm q1Recip r1 half (makeCtx_h32 hk)
    let pows2 := buildPowsU32 q2 q2Norm q2Recip r2 half (makeCtx_h32 hk)
    let pows3 := buildPowsU32 q3 q3Norm q3Recip r3 half (makeCtx_h32 hk)
    let s1 := scaleMontInvN q1 q1Norm q1Recip r1ModQ1 inv2Q1 k
    let s1q := shoupQ q1Norm q1Recip s1
    let s2 := scaleMontInvN q2 q2Norm q2Recip r1ModQ2 inv2Q2 k
    let s2q := shoupQ q2Norm q2Recip s2
    let s3 := scaleMontInvN q3 q3Norm q3Recip r1ModQ3 inv2Q3 k
    let s3q := shoupQ q3Norm q3Recip s3
    ⟨k, n, pows1, pows2, pows3, ⟨s1, s1q, s2, s2q, s3, s3q⟩⟩
  else
    ⟨0, 0, #[], #[], #[], ⟨0, 0, 0, 0, 0, 0⟩⟩

private theorem ctx_hn {k n : Nat} (h : n = pow2Nat k) : n = 2 ^ k := h.trans (pow2Nat_eq k)
private theorem ctx_pmU32_sz {q qInv : UInt64} {f1 f2 : Array UInt64} {n : Nat}
    (hn32 : n < 2 ^ 32)
    {h1 : (0 : UInt32).toNat + (UInt32.ofNat n).toNat ≤ f1.size}
    {h2 : (0 : UInt32).toNat + (UInt32.ofNat n).toNat ≤ f2.size}
    {h32 : (0 : UInt32).toNat + (UInt32.ofNat n).toNat < 2 ^ 32} :
    (pointwiseMulPushQU32 q qInv f1 f2 (Array.emptyWithCapacity n) 0 (UInt32.ofNat n).toNat h1 h2 h32).size = n := by
  have he : (Array.emptyWithCapacity (α := UInt64) n).size = 0 := rfl
  rw [pointwiseMulPushQU32_size, he, Nat.zero_add, u32_ofNat hn32]
private theorem ctx_pmInU32_sz {q qInv : UInt64} {f1 f2 : Array UInt64} {n : Nat}
    (ha : f1.size = n)
    {h1 : (0 : UInt32).toNat + (UInt32.ofNat n).toNat ≤ f1.size}
    {h2 : (0 : UInt32).toNat + (UInt32.ofNat n).toNat ≤ f2.size}
    {h32 : (0 : UInt32).toNat + (UInt32.ofNat n).toNat < 2 ^ 32} :
    (pointwiseMulQLoopU32 q qInv f1 f2 0 (UInt32.ofNat n).toNat h1 h2 h32).size = n := by
  rw [pointwiseMulQLoopU32_size, ha]
private theorem ctx_le0_u32 {a b : Nat} (h : a = b) (hb32 : b < 2 ^ 32) :
    (0 : UInt32).toNat + (UInt32.ofNat b).toNat ≤ a := by rw [u32_0, u32_ofNat hb32]; omega
private theorem ctx_lt0_u32 {b : Nat} (hb32 : b < 2 ^ 32) :
    (0 : UInt32).toNat + (UInt32.ofNat b).toNat < 2 ^ 32 := by rw [u32_0, u32_ofNat hb32]; omega
private theorem ctx_inv_b0_u32 {b : Array UInt64} {n count : Nat}
    (hb : b.size = n) (h : count ≤ n) (hc32 : count < 2 ^ 32) :
    (0 : UInt32).toNat + (UInt32.ofNat count).toNat ≤ b.size := by rw [u32_0, u32_ofNat hc32]; omega
private theorem ctx_inv_bs_u32 {b : Array UInt64} {n start count : Nat}
    (hb : b.size = n) (h : start + count ≤ n) (h32 : start + count < 2 ^ 32) :
    (UInt32.ofNat start).toNat + (UInt32.ofNat count).toNat ≤ b.size := by
  rw [u32_ofNat (by omega), u32_ofNat (by omega)]; omega
private theorem ctx_inv_bs32_u32 {start count : Nat} (h32 : start + count < 2 ^ 32) :
    (UInt32.ofNat start).toNat + (UInt32.ofNat count).toNat < 2 ^ 32 := by
  rw [u32_ofNat (by omega), u32_ofNat (by omega)]; omega

/-- Compute the 3-prime forward NTT evaluation of `a` using a precomputed `NttCtx` (`UInt32`-indexed). -/
def nttFwdWithCtx (ctx : NttCtx) (a : Array UInt64) : NttFwd :=
  if hn : ctx.n = pow2Nat ctx.k then
    if h32 : 2 * ctx.n < 2 ^ 32 then
      if ha : a.size ≤ ctx.n then
        if hp1 : ctx.pows1.size = 2 * ctx.n then
          if hp2 : ctx.pows2.size = 2 * ctx.n then
            if hp3 : ctx.pows3.size = 2 * ctx.n then
              let b1 := loadModQU32 q1 q1Inv125 a ctx.n ha (by omega)
              let b2 := loadModQU32 q2 q2Inv125 a ctx.n ha (by omega)
              let b3 := loadModQU32 q3 q3Inv125 a ctx.n ha (by omega)
              let f1 := difFwdQU32 q1 q1_2 J1 J1q b1 ctx.pows1 ctx.k ctx.n (ctx_hn hn) (loadModQU32_size ..) hp1 h32
              let f2 := difFwdQU32 q2 q2_2 J2 J2q b2 ctx.pows2 ctx.k ctx.n (ctx_hn hn) (loadModQU32_size ..) hp2 h32
              let f3 := difFwdQU32 q3 q3_2 J3 J3q b3 ctx.pows3 ctx.k ctx.n (ctx_hn hn) (loadModQU32_size ..) hp3 h32
              ⟨a.size, f1, f2, f3⟩
            else ⟨0, #[], #[], #[]⟩
          else ⟨0, #[], #[], #[]⟩
        else ⟨0, #[], #[], #[]⟩
      else ⟨0, #[], #[], #[]⟩
    else ⟨0, #[], #[], #[]⟩
  else ⟨0, #[], #[], #[]⟩

/-- Non-mutating multiply of two precomputed forward NTT evaluations (`fa`, `fb`), preserving both
for reuse (`UInt32`-indexed). -/
def nttMulFwdWithCtx (ctx : NttCtx) (fa fb : NttFwd) : Array UInt64 :=
  let outLen := fa.len + fb.len
  if hn : ctx.n = pow2Nat ctx.k then
    if h32 : 2 * ctx.n < 2 ^ 32 then
      if hout : outLen ≤ ctx.n then
        if ha1 : fa.f1.size = ctx.n then
          if hb1 : fb.f1.size = ctx.n then
            if ha2 : fa.f2.size = ctx.n then
              if hb2 : fb.f2.size = ctx.n then
                if ha3 : fa.f3.size = ctx.n then
                  if hb3 : fb.f3.size = ctx.n then
                    if hp1 : ctx.pows1.size = 2 * ctx.n then
                      if hp2 : ctx.pows2.size = 2 * ctx.n then
                        if hp3 : ctx.pows3.size = 2 * ctx.n then
                          let n32 := (UInt32.ofNat ctx.n).toNat
                          let p1 := pointwiseMulPushQU32 q1 q1Inv fa.f1 fb.f1 (Array.emptyWithCapacity ctx.n) 0 n32
                            (ctx_le0_u32 ha1 (by omega)) (ctx_le0_u32 hb1 (by omega)) (ctx_lt0_u32 (by omega))
                          let p2 := pointwiseMulPushQU32 q2 q2Inv fa.f2 fb.f2 (Array.emptyWithCapacity ctx.n) 0 n32
                            (ctx_le0_u32 ha2 (by omega)) (ctx_le0_u32 hb2 (by omega)) (ctx_lt0_u32 (by omega))
                          let p3 := pointwiseMulPushQU32 q3 q3Inv fa.f3 fb.f3 (Array.emptyWithCapacity ctx.n) 0 n32
                            (ctx_le0_u32 ha3 (by omega)) (ctx_le0_u32 hb3 (by omega)) (ctx_lt0_u32 (by omega))
                          let b1 := ditInvQU32 q1 q1_2 iJ1 iJ1q p1 ctx.pows1 ctx.k ctx.n (ctx_hn hn) (ctx_pmU32_sz (by omega)) hp1 h32
                          let b2 := ditInvQU32 q2 q2_2 iJ2 iJ2q p2 ctx.pows2 ctx.k ctx.n (ctx_hn hn) (ctx_pmU32_sz (by omega)) hp2 h32
                          let b3 := ditInvQU32 q3 q3_2 iJ3 iJ3q p3 ctx.pows3 ctx.k ctx.n (ctx_hn hn) (ctx_pmU32_sz (by omega)) hp3 h32
                          let gs := ctx.gs
                          if houtEq : outLen = ctx.n then
                            (garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3
                              0 n32 0 0
                              (ctx_inv_b0_u32 (ditInvQU32_size ..) (Nat.le_refl _) (by omega))
                              (ctx_inv_b0_u32 (ditInvQU32_size ..) (Nat.le_refl _) (by omega))
                              (ctx_lt0_u32 (by omega))).out
                          else
                            garnerScaleLoopQU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3
                              (Array.emptyWithCapacity outLen) 0 (UInt32.ofNat outLen).toNat 0 0
                              (ctx_inv_b0_u32 (ditInvQU32_size ..) hout (by omega))
                              (ctx_inv_b0_u32 (ditInvQU32_size ..) hout (by omega))
                              (ctx_inv_b0_u32 (ditInvQU32_size ..) hout (by omega))
                              (ctx_lt0_u32 (by omega))
                        else #[]
                      else #[]
                    else #[]
                  else #[]
                else #[]
              else #[]
            else #[]
          else #[]
        else #[]
      else #[]
    else #[]
  else #[]

/-- In-place consuming multiply of two precomputed forward NTT evaluations (`fa`, `fb`), mutating
uniquely-owned `fa` via `pointwiseMulQLoopU32` (zero intermediate allocations) while preserving
shared `fb`. -/
def nttMulFwdConsumeWithCtx (ctx : NttCtx) (fa fb : NttFwd) : Array UInt64 :=
  let outLen := fa.len + fb.len
  if hn : ctx.n = pow2Nat ctx.k then
    if h32 : 2 * ctx.n < 2 ^ 32 then
      if hout : outLen ≤ ctx.n then
        if ha1 : fa.f1.size = ctx.n then
          if hb1 : fb.f1.size = ctx.n then
            if ha2 : fa.f2.size = ctx.n then
              if hb2 : fb.f2.size = ctx.n then
                if ha3 : fa.f3.size = ctx.n then
                  if hb3 : fb.f3.size = ctx.n then
                    if hp1 : ctx.pows1.size = 2 * ctx.n then
                      if hp2 : ctx.pows2.size = 2 * ctx.n then
                        if hp3 : ctx.pows3.size = 2 * ctx.n then
                          let n32 := (UInt32.ofNat ctx.n).toNat
                          let p1 := pointwiseMulQLoopU32 q1 q1Inv fa.f1 fb.f1 0 n32
                            (ctx_le0_u32 ha1 (by omega)) (ctx_le0_u32 hb1 (by omega)) (ctx_lt0_u32 (by omega))
                          let p2 := pointwiseMulQLoopU32 q2 q2Inv fa.f2 fb.f2 0 n32
                            (ctx_le0_u32 ha2 (by omega)) (ctx_le0_u32 hb2 (by omega)) (ctx_lt0_u32 (by omega))
                          let p3 := pointwiseMulQLoopU32 q3 q3Inv fa.f3 fb.f3 0 n32
                            (ctx_le0_u32 ha3 (by omega)) (ctx_le0_u32 hb3 (by omega)) (ctx_lt0_u32 (by omega))
                          let b1 := ditInvQU32 q1 q1_2 iJ1 iJ1q p1 ctx.pows1 ctx.k ctx.n (ctx_hn hn) (ctx_pmInU32_sz ha1) hp1 h32
                          let b2 := ditInvQU32 q2 q2_2 iJ2 iJ2q p2 ctx.pows2 ctx.k ctx.n (ctx_hn hn) (ctx_pmInU32_sz ha2) hp2 h32
                          let b3 := ditInvQU32 q3 q3_2 iJ3 iJ3q p3 ctx.pows3 ctx.k ctx.n (ctx_hn hn) (ctx_pmInU32_sz ha3) hp3 h32
                          let gs := ctx.gs
                          if houtEq : outLen = ctx.n then
                            (garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3
                              0 n32 0 0
                              (ctx_inv_b0_u32 (ditInvQU32_size ..) (Nat.le_refl _) (by omega))
                              (ctx_inv_b0_u32 (ditInvQU32_size ..) (Nat.le_refl _) (by omega))
                              (ctx_lt0_u32 (by omega))).out
                          else
                            garnerScaleLoopQU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3
                              (Array.emptyWithCapacity outLen) 0 (UInt32.ofNat outLen).toNat 0 0
                              (ctx_inv_b0_u32 (ditInvQU32_size ..) hout (by omega))
                              (ctx_inv_b0_u32 (ditInvQU32_size ..) hout (by omega))
                              (ctx_inv_b0_u32 (ditInvQU32_size ..) hout (by omega))
                              (ctx_lt0_u32 (by omega))
                        else #[]
                      else #[]
                    else #[]
                  else #[]
                else #[]
              else #[]
            else #[]
          else #[]
        else #[]
      else #[]
    else #[]
  else #[]

/-- **Certified high-slice consuming multiply** (`limbs [start .. fa.len + fb.len)` with zero
initial carry): cuts Garner CRT in half for certified Barrett `Z = uTop * mu` and `cert = mu * y1`.
Proved in `nttMulFwdHiConsumeWithCtx_spec`:
`natOfLimbs out * B^start ≤ a * b < natOfLimbs out * B^start + B^(start + 2)`. -/
def nttMulFwdHiConsumeWithCtx (ctx : NttCtx) (fa fb : NttFwd) (start : Nat) : Array UInt64 :=
  let outLen := fa.len + fb.len
  if hn : ctx.n = pow2Nat ctx.k then
    if h32 : 2 * ctx.n < 2 ^ 32 then
      if hout : outLen ≤ ctx.n then
        if hst : start ≤ outLen then
          if ha1 : fa.f1.size = ctx.n then
            if hb1 : fb.f1.size = ctx.n then
              if ha2 : fa.f2.size = ctx.n then
                if hb2 : fb.f2.size = ctx.n then
                  if ha3 : fa.f3.size = ctx.n then
                    if hb3 : fb.f3.size = ctx.n then
                      if hp1 : ctx.pows1.size = 2 * ctx.n then
                        if hp2 : ctx.pows2.size = 2 * ctx.n then
                          if hp3 : ctx.pows3.size = 2 * ctx.n then
                            let n32 := (UInt32.ofNat ctx.n).toNat
                            let count := outLen - start
                            let p1 := pointwiseMulQLoopU32 q1 q1Inv fa.f1 fb.f1 0 n32
                              (ctx_le0_u32 ha1 (by omega)) (ctx_le0_u32 hb1 (by omega)) (ctx_lt0_u32 (by omega))
                            let p2 := pointwiseMulQLoopU32 q2 q2Inv fa.f2 fb.f2 0 n32
                              (ctx_le0_u32 ha2 (by omega)) (ctx_le0_u32 hb2 (by omega)) (ctx_lt0_u32 (by omega))
                            let p3 := pointwiseMulQLoopU32 q3 q3Inv fa.f3 fb.f3 0 n32
                              (ctx_le0_u32 ha3 (by omega)) (ctx_le0_u32 hb3 (by omega)) (ctx_lt0_u32 (by omega))
                            let b1 := ditInvQU32 q1 q1_2 iJ1 iJ1q p1 ctx.pows1 ctx.k ctx.n (ctx_hn hn) (ctx_pmInU32_sz ha1) hp1 h32
                            let b2 := ditInvQU32 q2 q2_2 iJ2 iJ2q p2 ctx.pows2 ctx.k ctx.n (ctx_hn hn) (ctx_pmInU32_sz ha2) hp2 h32
                            let b3 := ditInvQU32 q3 q3_2 iJ3 iJ3q p3 ctx.pows3 ctx.k ctx.n (ctx_hn hn) (ctx_pmInU32_sz ha3) hp3 h32
                            let gs := ctx.gs
                            garnerScaleLoopQU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3
                              (Array.emptyWithCapacity count) (UInt32.ofNat start) (UInt32.ofNat count).toNat 0 0
                              (ctx_inv_bs_u32 (ditInvQU32_size ..) (by omega) (by omega))
                              (ctx_inv_bs_u32 (ditInvQU32_size ..) (by omega) (by omega))
                              (ctx_inv_bs_u32 (ditInvQU32_size ..) (by omega) (by omega))
                              (ctx_inv_bs32_u32 (by omega))
                          else #[]
                        else #[]
                      else #[]
                    else #[]
                  else #[]
                else #[]
              else #[]
            else #[]
          else #[]
        else #[]
      else #[]
    else #[]
  else #[]

/-- **Certified cyclic convolution mod `B^n - 1` (`mulmod_bnm1`)** consuming `fa` in-place via
`pointwiseMulQLoopU32` + `ditInvQU32` + in-place `garnerScaleLoopQCarryU32` (writes directly into
`b1` with zero output allocation). For any `a.size, b.size ≤ n` (`n = 2^k`, `1 ≤ k ≤ 28`), returns
`⟨out, cy0, cy1⟩` with `out.size = n` and
`(natOfLimbs out + cy0 + cy1 * B) ≡ natOfLimbs a * natOfLimbs b (mod B^n - 1)`. -/
def nttCyclicModBnm1ConsumeWithCtx (ctx : NttCtx) (fa fb : NttFwd) : GarnerOut :=
  if hn : ctx.n = pow2Nat ctx.k then
    if h32 : 2 * ctx.n < 2 ^ 32 then
      if ha1 : fa.f1.size = ctx.n then
        if hb1 : fb.f1.size = ctx.n then
          if ha2 : fa.f2.size = ctx.n then
            if hb2 : fb.f2.size = ctx.n then
              if ha3 : fa.f3.size = ctx.n then
                if hb3 : fb.f3.size = ctx.n then
                  if hp1 : ctx.pows1.size = 2 * ctx.n then
                    if hp2 : ctx.pows2.size = 2 * ctx.n then
                      if hp3 : ctx.pows3.size = 2 * ctx.n then
                        let n32 := (UInt32.ofNat ctx.n).toNat
                        let p1 := pointwiseMulQLoopU32 q1 q1Inv fa.f1 fb.f1 0 n32
                          (ctx_le0_u32 ha1 (by omega)) (ctx_le0_u32 hb1 (by omega)) (ctx_lt0_u32 (by omega))
                        let p2 := pointwiseMulQLoopU32 q2 q2Inv fa.f2 fb.f2 0 n32
                          (ctx_le0_u32 ha2 (by omega)) (ctx_le0_u32 hb2 (by omega)) (ctx_lt0_u32 (by omega))
                        let p3 := pointwiseMulQLoopU32 q3 q3Inv fa.f3 fb.f3 0 n32
                          (ctx_le0_u32 ha3 (by omega)) (ctx_le0_u32 hb3 (by omega)) (ctx_lt0_u32 (by omega))
                        let b1 := ditInvQU32 q1 q1_2 iJ1 iJ1q p1 ctx.pows1 ctx.k ctx.n (ctx_hn hn) (ctx_pmInU32_sz ha1) hp1 h32
                        let b2 := ditInvQU32 q2 q2_2 iJ2 iJ2q p2 ctx.pows2 ctx.k ctx.n (ctx_hn hn) (ctx_pmInU32_sz ha2) hp2 h32
                        let b3 := ditInvQU32 q3 q3_2 iJ3 iJ3q p3 ctx.pows3 ctx.k ctx.n (ctx_hn hn) (ctx_pmInU32_sz ha3) hp3 h32
                        let gs := ctx.gs
                        garnerScaleLoopQCarryU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3
                          0 n32 0 0
                          (ctx_inv_b0_u32 (ditInvQU32_size ..) (Nat.le_refl _) (by omega))
                          (ctx_inv_b0_u32 (ditInvQU32_size ..) (Nat.le_refl _) (by omega))
                          (ctx_lt0_u32 (by omega))
                      else ⟨#[], 0, 0⟩
                    else ⟨#[], 0, 0⟩
                  else ⟨#[], 0, 0⟩
                else ⟨#[], 0, 0⟩
              else ⟨#[], 0, 0⟩
            else ⟨#[], 0, 0⟩
          else ⟨#[], 0, 0⟩
        else ⟨#[], 0, 0⟩
      else ⟨#[], 0, 0⟩
    else ⟨#[], 0, 0⟩
  else ⟨#[], 0, 0⟩

/-- Cyclic convolution slice `[start .. start + count)` at transform size `ctx.n`, consuming
uniquely-owned `fa` in-place via `pointwiseMulQLoopU32` and running Garner CRT starting at index
`start` with zero initial carry. Unproved heuristic helper for `invertApprFast` and `estQWithCtx`. -/
def nttCyclicSliceConsumeWithCtx (ctx : NttCtx) (fa fb : NttFwd) (start count : Nat) : Array UInt64 :=
  if hn : ctx.n = pow2Nat ctx.k then
    if h32 : 2 * ctx.n < 2 ^ 32 then
      if hsc : start + count ≤ ctx.n then
        if ha1 : fa.f1.size = ctx.n then
          if hb1 : fb.f1.size = ctx.n then
            if ha2 : fa.f2.size = ctx.n then
              if hb2 : fb.f2.size = ctx.n then
                if ha3 : fa.f3.size = ctx.n then
                  if hb3 : fb.f3.size = ctx.n then
                    if hp1 : ctx.pows1.size = 2 * ctx.n then
                      if hp2 : ctx.pows2.size = 2 * ctx.n then
                        if hp3 : ctx.pows3.size = 2 * ctx.n then
                          let n32 := (UInt32.ofNat ctx.n).toNat
                          let p1 := pointwiseMulQLoopU32 q1 q1Inv fa.f1 fb.f1 0 n32
                            (ctx_le0_u32 ha1 (by omega)) (ctx_le0_u32 hb1 (by omega)) (ctx_lt0_u32 (by omega))
                          let p2 := pointwiseMulQLoopU32 q2 q2Inv fa.f2 fb.f2 0 n32
                            (ctx_le0_u32 ha2 (by omega)) (ctx_le0_u32 hb2 (by omega)) (ctx_lt0_u32 (by omega))
                          let p3 := pointwiseMulQLoopU32 q3 q3Inv fa.f3 fb.f3 0 n32
                            (ctx_le0_u32 ha3 (by omega)) (ctx_le0_u32 hb3 (by omega)) (ctx_lt0_u32 (by omega))
                          let b1 := ditInvQU32 q1 q1_2 iJ1 iJ1q p1 ctx.pows1 ctx.k ctx.n (ctx_hn hn) (ctx_pmInU32_sz ha1) hp1 h32
                          let b2 := ditInvQU32 q2 q2_2 iJ2 iJ2q p2 ctx.pows2 ctx.k ctx.n (ctx_hn hn) (ctx_pmInU32_sz ha2) hp2 h32
                          let b3 := ditInvQU32 q3 q3_2 iJ3 iJ3q p3 ctx.pows3 ctx.k ctx.n (ctx_hn hn) (ctx_pmInU32_sz ha3) hp3 h32
                          let gs := ctx.gs
                          garnerScaleLoopQU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3
                            (Array.emptyWithCapacity count) (UInt32.ofNat start) (UInt32.ofNat count).toNat 0 0
                            (ctx_inv_bs_u32 (ditInvQU32_size ..) hsc (by omega))
                            (ctx_inv_bs_u32 (ditInvQU32_size ..) hsc (by omega))
                            (ctx_inv_bs_u32 (ditInvQU32_size ..) hsc (by omega))
                            (ctx_inv_bs32_u32 (by omega))
                        else #[]
                      else #[]
                    else #[]
                  else #[]
                else #[]
              else #[]
            else #[]
          else #[]
        else #[]
      else #[]
    else #[]
  else #[]

/-- Non-mutating cyclic convolution slice `[start .. start + count)` preserving both `fa` and `fb`. -/
def nttCyclicSliceWithCtx (ctx : NttCtx) (fa fb : NttFwd) (start count : Nat) : Array UInt64 :=
  if hn : ctx.n = pow2Nat ctx.k then
    if h32 : 2 * ctx.n < 2 ^ 32 then
      if hsc : start + count ≤ ctx.n then
        if ha1 : fa.f1.size = ctx.n then
          if hb1 : fb.f1.size = ctx.n then
            if ha2 : fa.f2.size = ctx.n then
              if hb2 : fb.f2.size = ctx.n then
                if ha3 : fa.f3.size = ctx.n then
                  if hb3 : fb.f3.size = ctx.n then
                    if hp1 : ctx.pows1.size = 2 * ctx.n then
                      if hp2 : ctx.pows2.size = 2 * ctx.n then
                        if hp3 : ctx.pows3.size = 2 * ctx.n then
                          let n32 := (UInt32.ofNat ctx.n).toNat
                          let p1 := pointwiseMulPushQU32 q1 q1Inv fa.f1 fb.f1 (Array.emptyWithCapacity ctx.n) 0 n32
                            (ctx_le0_u32 ha1 (by omega)) (ctx_le0_u32 hb1 (by omega)) (ctx_lt0_u32 (by omega))
                          let p2 := pointwiseMulPushQU32 q2 q2Inv fa.f2 fb.f2 (Array.emptyWithCapacity ctx.n) 0 n32
                            (ctx_le0_u32 ha2 (by omega)) (ctx_le0_u32 hb2 (by omega)) (ctx_lt0_u32 (by omega))
                          let p3 := pointwiseMulPushQU32 q3 q3Inv fa.f3 fb.f3 (Array.emptyWithCapacity ctx.n) 0 n32
                            (ctx_le0_u32 ha3 (by omega)) (ctx_le0_u32 hb3 (by omega)) (ctx_lt0_u32 (by omega))
                          let b1 := ditInvQU32 q1 q1_2 iJ1 iJ1q p1 ctx.pows1 ctx.k ctx.n (ctx_hn hn) (ctx_pmU32_sz (by omega)) hp1 h32
                          let b2 := ditInvQU32 q2 q2_2 iJ2 iJ2q p2 ctx.pows2 ctx.k ctx.n (ctx_hn hn) (ctx_pmU32_sz (by omega)) hp2 h32
                          let b3 := ditInvQU32 q3 q3_2 iJ3 iJ3q p3 ctx.pows3 ctx.k ctx.n (ctx_hn hn) (ctx_pmU32_sz (by omega)) hp3 h32
                          let gs := ctx.gs
                          garnerScaleLoopQU32 gs.s1 gs.s1q gs.s2 gs.s2q gs.s3 gs.s3q b1 b2 b3
                            (Array.emptyWithCapacity count) (UInt32.ofNat start) (UInt32.ofNat count).toNat 0 0
                            (ctx_inv_bs_u32 (ditInvQU32_size ..) hsc (by omega))
                            (ctx_inv_bs_u32 (ditInvQU32_size ..) hsc (by omega))
                            (ctx_inv_bs_u32 (ditInvQU32_size ..) hsc (by omega))
                            (ctx_inv_bs32_u32 (by omega))
                        else #[]
                      else #[]
                    else #[]
                  else #[]
                else #[]
              else #[]
            else #[]
          else #[]
        else #[]
      else #[]
    else #[]
  else #[]

end IxMP.Mpn.NttFast

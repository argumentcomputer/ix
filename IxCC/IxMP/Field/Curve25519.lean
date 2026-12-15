import IxMP.Fixed.Ops

/-!
# Certified Constant-Time `GF(2^255 - 19)` (`Fe25519`) & X25519 (RFC 7748)

Pure-Lean branchless constant-time Curve25519 prime field arithmetic and RFC 7748 X25519
Montgomery ladder built on `IxMP.Fixed.Ops` (`U256`, `U512`, 10-mul `U256.sqr`, `U256.mul`,
`U256.mulRow4`, `U256.ctSelect`):

- **Prime `p = 2^255 - 19`**: `p25519Nat`, `p25519`.
- **Pseudo-Mersenne reduction (`2^256 ≡ 38 mod p`)**: `condSubP`, `reduce512` — branchless 2-fold
  reduction with canonical output `< 2^255 - 19` (no Montgomery domain conversion).
- **Constant-time `Fe25519` field ops**: `zero`, `one`, `a24`, `add`, `sub`, `neg`, `mul`, `sqr`,
  `sqrN`, `mulA24`, `ctSwap`, and `inv` (254-sqr + 11-mul addition chain for `z^(p - 2)`).
- **RFC 7748 byte codecs & scalar clamping**: `decodeU256`, `decodeUCoord`, `encodeUCoord`,
  `clampScalarU256`, `clampScalar`.
- **Constant-time X25519 Montgomery ladder**: `x25519Step`, `x25519LadderLoop`, `x25519U256`,
  `x25519`.
-/

set_option autoImplicit false

namespace IxMP.Field.Curve25519

open IxMP.Fixed

/-! ## Curve25519 Prime `p = 2^255 - 19` -/

/-- Mathematical Curve25519 prime modulus `2^255 - 19`. -/
def p25519Nat : Nat := 2 ^ 255 - 19

/-- Curve25519 prime `2^255 - 19` as a little-endian `U256`. -/
def p25519 : U256 :=
  ⟨0xffffffffffffffed, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff⟩

/-! ## Fast Branchless Pseudo-Mersenne Reduction (`2^256 ≡ 38 mod p`) -/

/-- Constant-time conditional subtraction of `p25519`: returns `a - p25519` if `a ≥ p25519`,
else `a`. -/
@[inline] def condSubP (a : U256) : U256 :=
  let (d, borrow) := U256.subWithBorrow a p25519 0
  U256.ctSelect (0 - borrow) a d

/-- Constant-time pseudo-Mersenne reduction `U512 → U256` modulo `2^255 - 19`:
folds `x.hi * 38` into `x.lo`, folds the resulting carries (`≤ 38` and `≤ 1`) multiplied by `38`,
and applies two constant-time conditional subtractions of `p25519` to guarantee `< 2^255 - 19`. -/
def reduce512 (x : U512) : U256 :=
  let (s0, s1, s2, s3, c4) :=
    U256.mulRow4 x.l0 x.l1 x.l2 x.l3 38 ⟨x.l4, x.l5, x.l6, x.l7⟩
  let (t, c5) := U256.addWithCarry ⟨s0, s1, s2, s3⟩ ⟨c4 * 38, 0, 0, 0⟩ 0
  let (u, _) := U256.addWithCarry t ⟨c5 * 38, 0, 0, 0⟩ 0
  condSubP (condSubP u)

/-! ## Constant-Time `Fe25519` Field Operations -/

/-- Additive identity `0 ∈ GF(2^255 - 19)`. -/
def zero : U256 := U256.zero

/-- Multiplicative identity `1 ∈ GF(2^255 - 19)`. -/
def one : U256 := U256.one

/-- Curve25519 Montgomery constant `a24 = (486662 - 2) / 4 = 121665`. -/
def a24 : U256 := ⟨121665, 0, 0, 0⟩

/-- Constant-time addition modulo `2^255 - 19` (for canonical inputs `< p25519`). -/
@[inline] def add (a b : U256) : U256 := U256.addMod a b p25519

/-- Constant-time subtraction modulo `2^255 - 19` (for canonical inputs `< p25519`). -/
@[inline] def sub (a b : U256) : U256 := U256.subMod a b p25519

/-- Constant-time negation modulo `2^255 - 19` (for canonical input `< p25519`). -/
@[inline] def neg (a : U256) : U256 := U256.subMod U256.zero a p25519

/-- Constant-time multiplication modulo `2^255 - 19` via `U256.mul` and `reduce512`. -/
@[inline] def mul (a b : U256) : U256 := reduce512 (U256.mul a b)

/-- Constant-time squaring modulo `2^255 - 19` via dedicated 10-mul `U256.sqr` and `reduce512`. -/
@[inline] def sqr (a : U256) : U256 := reduce512 (U256.sqr a)

/-- Constant-time multiplication by `a24 = 121665` modulo `2^255 - 19`. -/
@[inline] def mulA24 (a : U256) : U256 := mul a a24

/-- Branchless constant-time swap via `U256.ctSelect`: returns `(a, b)` for `bit = 0` and
`(b, a)` for `bit = 1`. -/
@[inline] def ctSwap (bit : UInt64) (a b : U256) : U256 × U256 :=
  let mask := ctMaskBit bit
  (U256.ctSelect mask b a, U256.ctSelect mask a b)

/-- Repeated squaring `a^(2^n) mod p25519`. -/
def sqrN : Nat → U256 → U256
  | 0, a => a
  | n + 1, a => sqrN n (sqr a)

/-- Constant-time Fermat inversion `z^(2^255 - 21) mod p25519` using the standard
254-squaring, 11-multiplication Curve25519 addition chain. -/
def inv (z : U256) : U256 :=
  let z2 := sqr z
  let z9 := mul (sqrN 2 z2) z
  let z11 := mul z9 z2
  let t0 := sqr z11
  let z5_0 := mul t0 z9
  let z10_0 := mul (sqrN 5 z5_0) z5_0
  let z20_0 := mul (sqrN 10 z10_0) z10_0
  let z40_0 := mul (sqrN 20 z20_0) z20_0
  let z50_0 := mul (sqrN 10 z40_0) z10_0
  let z100_0 := mul (sqrN 50 z50_0) z50_0
  let z200_0 := mul (sqrN 100 z100_0) z100_0
  let z250_0 := mul (sqrN 50 z200_0) z50_0
  mul (sqrN 5 z250_0) z11

/-! ## RFC 7748 Byte Codecs & Scalar Clamping -/

/-- Read byte `i` from `bs` as a `UInt64`, returning `0` if out of bounds. -/
@[inline] def getByteD (bs : ByteArray) (i : Nat) : UInt64 :=
  if h : i < bs.size then (bs.data[i]'h).toUInt64 else 0

/-- Decode 8 little-endian bytes at offset `off` into a `UInt64`. -/
def readLE64 (bs : ByteArray) (off : Nat) : UInt64 :=
  getByteD bs off |||
  (getByteD bs (off + 1) <<< 8) |||
  (getByteD bs (off + 2) <<< 16) |||
  (getByteD bs (off + 3) <<< 24) |||
  (getByteD bs (off + 4) <<< 32) |||
  (getByteD bs (off + 5) <<< 40) |||
  (getByteD bs (off + 6) <<< 48) |||
  (getByteD bs (off + 7) <<< 56)

/-- Append 8 little-endian bytes of `w` onto `out`. -/
def pushLE64 (out : ByteArray) (w : UInt64) : ByteArray :=
  let out := out.push w.toUInt8
  let out := out.push (w >>> 8).toUInt8
  let out := out.push (w >>> 16).toUInt8
  let out := out.push (w >>> 24).toUInt8
  let out := out.push (w >>> 32).toUInt8
  let out := out.push (w >>> 40).toUInt8
  let out := out.push (w >>> 48).toUInt8
  out.push (w >>> 56).toUInt8

/-- Decode 32 little-endian bytes into a raw `U256`. -/
def decodeU256 (bs : ByteArray) : U256 :=
  ⟨readLE64 bs 0, readLE64 bs 8, readLE64 bs 16, readLE64 bs 24⟩

/-- RFC 7748 §5 `decodeUCoordinate`: mask off bit 255 and reduce modulo `2^255 - 19`. -/
def decodeUCoord (bs : ByteArray) : U256 :=
  let raw := decodeU256 bs
  condSubP ⟨raw.l0, raw.l1, raw.l2, raw.l3 &&& 0x7fffffffffffffff⟩

/-- RFC 7748 §5 `encodeUCoordinate`: serialize canonical residue `< 2^255 - 19` to 32
little-endian bytes. -/
def encodeUCoord (u : U256) : ByteArray :=
  let u := condSubP (condSubP u)
  let out := ByteArray.emptyWithCapacity 32
  let out := pushLE64 out u.l0
  let out := pushLE64 out u.l1
  let out := pushLE64 out u.l2
  pushLE64 out u.l3

/-- RFC 7748 §5 scalar clamping on a `U256`: clear bits `0, 1, 2`, clear bit `255`,
and set bit `254`. -/
@[inline] def clampScalarU256 (k : U256) : U256 :=
  ⟨k.l0 &&& 0xfffffffffffffff8, k.l1, k.l2,
   (k.l3 &&& 0x3fffffffffffffff) ||| 0x4000000000000000⟩

/-- RFC 7748 §5 scalar clamping from 32 little-endian bytes. -/
def clampScalar (bs : ByteArray) : U256 :=
  clampScalarU256 (decodeU256 bs)

/-! ## Constant-Time X25519 Montgomery Ladder (RFC 7748 §5) -/

/-- Extract bit `idx` (`0 ≤ idx < 256`) of `k` as `0` or `1`. -/
@[inline] def getBitU256 (k : U256) (idx : Nat) : UInt64 :=
  let w := match idx / 64 with
    | 0 => k.l0
    | 1 => k.l1
    | 2 => k.l2
    | _ => k.l3
  (w >>> UInt64.ofNat (idx % 64)) &&& 1

/-- Single RFC 7748 §5 Montgomery differential doubling and addition step. -/
def x25519Step (x1 x2 z2 x3 z3 : U256) : U256 × U256 × U256 × U256 :=
  let a := add x2 z2
  let aa := sqr a
  let b := sub x2 z2
  let bb := sqr b
  let e := sub aa bb
  let c := add x3 z3
  let d := sub x3 z3
  let da := mul d a
  let cb := mul c b
  let x3' := sqr (add da cb)
  let z3' := mul x1 (sqr (sub da cb))
  let x2' := mul aa bb
  let z2' := mul e (add aa (mulA24 e))
  (x2', z2', x3', z3')

/-- Constant-time Montgomery ladder loop processing bits `rem - 1` down to `0` and performing
the final conditional swap at `rem = 0`. -/
def x25519LadderLoop (k x1 : U256) :
    Nat → UInt64 → U256 → U256 → U256 → U256 → U256 × U256
  | 0, swap, x2, z2, x3, z3 =>
    let (x2, _) := ctSwap swap x2 x3
    let (z2, _) := ctSwap swap z2 z3
    (x2, z2)
  | rem + 1, swap, x2, z2, x3, z3 =>
    let kt := getBitU256 k rem
    let swap' := swap ^^^ kt
    let (x2, x3) := ctSwap swap' x2 x3
    let (z2, z3) := ctSwap swap' z2 z3
    let (x2', z2', x3', z3') := x25519Step x1 x2 z2 x3 z3
    x25519LadderLoop k x1 rem kt x2' z2' x3' z3'

/-- Constant-time X25519 scalar multiplication on `U256` inputs (`clampScalarU256` applied
to `k`, canonical reduction applied to `u`), returning canonical `u' < 2^255 - 19`. -/
def x25519U256 (k u : U256) : U256 :=
  let kClamped := clampScalarU256 k
  let uCanon := condSubP (condSubP u)
  let (x2, z2) := x25519LadderLoop kClamped uCanon 255 0 one zero uCanon one
  mul x2 (inv z2)

/-- RFC 7748 X25519 Diffie-Hellman function on 32-byte little-endian encodings. -/
def x25519 (scalarBytes uBytes : ByteArray) : ByteArray :=
  let k := decodeU256 scalarBytes
  let u := decodeUCoord uBytes
  encodeUCoord (x25519U256 k u)

end IxMP.Field.Curve25519

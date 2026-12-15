import IxMP.Field.Curve25519

/-!
# Certified Constant-Time Ed25519 Twisted Edwards Curve (RFC 8032)

Pure-Lean constant-time Ed25519 twisted Edwards curve `-x² + y² = 1 + d·x²·y²` over
`GF(2^255 - 19)` (`IxMP.Field.Curve25519`) in Hisil-Wong-Carter-Dawson (2008) extended
coordinates `(X : Y : Z : T)` with `X·Y = Z·T`:

- **Curve constants (RFC 8032 §5.1)**: `edD` (`-121665 / 121666 mod p`), `edK` (`2·d mod p`),
  `sqrtM1` (`2^((p - 1) / 4) mod p`), `edOrderL` (`2^252 + 27742317777372353535851937790883648493`),
  and `edBasepoint`.
- **Extended Twisted Edwards group ops**: `EdExt.zero`, `EdExt.neg`, `EdExt.ctSelect`,
  HWCD08 §3.1 complete unified `EdExt.add`, HWCD08 §3.3 fast `EdExt.double`, `EdExt.eq`,
  and branchless constant-time 256-bit `EdExt.scalarMul`.
- **RFC 8032 §5.1.2/5.1.3 compression & decompression**: `powP58` (`x^((p - 5) / 8)`),
  `EdExt.encode`, `EdExt.decode`.
- **Curve & projective predicates**: `EdExt.Canonical`, `EdExt.ProjEq`, `EdExt.onCurve`.
-/

set_option autoImplicit false

namespace IxMP.Curve.Ed25519

open IxMP.Fixed
open IxMP.Field
open IxMP.Field.Curve25519

/-! ## RFC 8032 Ed25519 Curve Constants -/

/-- Twisted Edwards parameter `d = -121665 / 121666 mod (2^255 - 19)`. -/
def edD : U256 :=
  ⟨0x75eb4dca135978a3, 0x00700a4d4141d8ab, 0x8cc740797779e898, 0x52036cee2b6ffe73⟩

/-- Twisted Edwards constant `k = 2 · d mod (2^255 - 19)` used by HWCD08 complete addition. -/
def edK : U256 := Curve25519.add edD edD

/-- Principal square root of `-1` modulo `2^255 - 19`: `2^((p - 1) / 4) mod p`. -/
def sqrtM1 : U256 :=
  ⟨0xc4ee1b274a0ea0b0, 0x2f431806ad2fe478, 0x2b4d00993dfbd7a7, 0x2b8324804fc1df0b⟩

/-- Prime subgroup order `L = 2^252 + 27742317777372353535851937790883648493`. -/
def edOrderL : U256 :=
  ⟨0x5812631a5cf5d3ed, 0x14def9dea2f79cd6, 0x0000000000000000, 0x1000000000000000⟩

/-- RFC 8032 §5.1 basepoint `x`-coordinate (even root for `y = 4/5 mod p`). -/
def edBaseX : U256 :=
  ⟨0xc9562d608f25d51a, 0x692cc7609525a7b2, 0xc0a4e231fdd6dc5c, 0x216936d3cd6e53fe⟩

/-- RFC 8032 §5.1 basepoint `y`-coordinate (`4 / 5 mod p`). -/
def edBaseY : U256 :=
  ⟨0x6666666666666658, 0x6666666666666666, 0x6666666666666666, 0x6666666666666666⟩

/-! ## Extended Twisted Edwards Coordinates (`EdExt`) -/

/-- Extended Twisted Edwards point `(X : Y : Z : T)` representing `(X/Z, Y/Z)` with `X·Y = Z·T`. -/
structure EdExt where
  x : U256
  y : U256
  z : U256
  t : U256
  deriving DecidableEq, Repr, Inhabited

namespace EdExt

/-- Canonicality predicate: all four coordinates are strictly `< 2^255 - 19`. -/
def Canonical (P : EdExt) : Prop :=
  P.x.toNat < p25519Nat ∧ P.y.toNat < p25519Nat ∧
  P.z.toNat < p25519Nat ∧ P.t.toNat < p25519Nat

/-- Projective equality `(X1 : Y1 : Z1) = (X2 : Y2 : Z2)` over `GF(2^255 - 19)`. -/
def ProjEq (P Q : EdExt) : Prop :=
  (P.x.toNat * Q.z.toNat) % p25519Nat = (Q.x.toNat * P.z.toNat) % p25519Nat ∧
  (P.y.toNat * Q.z.toNat) % p25519Nat = (Q.y.toNat * P.z.toNat) % p25519Nat

/-- Extended Twisted Edwards curve invariant: canonical coordinates, `X·Y ≡ Z·T (mod p)`, and
`Y² - X² ≡ Z² + d·T² (mod p)` (which implies `(-X² + Y²)·Z² ≡ Z⁴ + d·X²·Y² (mod p)`). -/
def onCurve (P : EdExt) : Prop :=
  P.Canonical ∧
  (P.x.toNat * P.y.toNat) % p25519Nat = (P.z.toNat * P.t.toNat) % p25519Nat ∧
  (((P.y.toNat : Int) * (P.y.toNat : Int) - (P.x.toNat : Int) * (P.x.toNat : Int)) -
    ((P.z.toNat : Int) * (P.z.toNat : Int) +
      (edD.toNat : Int) * ((P.t.toNat : Int) * (P.t.toNat : Int)))) % (p25519Nat : Int) = 0

/-- Identity element `(0, 1, 1, 0)` on Ed25519. -/
def zero : EdExt :=
  ⟨Curve25519.zero, Curve25519.one, Curve25519.one, Curve25519.zero⟩

/-- Point negation `-(X : Y : Z : T) = (-X : Y : Z : -T)`. -/
@[inline] def neg (P : EdExt) : EdExt :=
  ⟨Curve25519.neg P.x, P.y, P.z, Curve25519.neg P.t⟩

/-- Branchless constant-time point selection: returns `a` if `mask = ctAllOnes`, `b` if `0`. -/
@[inline] def ctSelect (mask : UInt64) (a b : EdExt) : EdExt :=
  ⟨U256.ctSelect mask a.x b.x,
   U256.ctSelect mask a.y b.y,
   U256.ctSelect mask a.z b.z,
   U256.ctSelect mask a.t b.t⟩

/-- HWCD08 §3.1 unified complete addition for `a = -1` (exception-free for all pairs including
`O + P`, `P + O`, `P + P`, and `P + (-P) = O`). -/
def add (P Q : EdExt) : EdExt :=
  let a := mul (sub P.y P.x) (sub Q.y Q.x)
  let b := mul (Curve25519.add P.y P.x) (Curve25519.add Q.y Q.x)
  let c := mul (mul P.t edK) Q.t
  let zz := mul P.z Q.z
  let d := Curve25519.add zz zz
  let e := sub b a
  let f := sub d c
  let g := Curve25519.add d c
  let h := Curve25519.add b a
  ⟨mul e f, mul g h, mul f g, mul e h⟩

/-- HWCD08 §3.3 dedicated fast doubling for `a = -1` (`dbl-2008-hwcd`). -/
def double (P : EdExt) : EdExt :=
  let a := sqr P.x
  let b := sqr P.y
  let zz := sqr P.z
  let c := Curve25519.add zz zz
  let d := Curve25519.neg a
  let xy := Curve25519.add P.x P.y
  let e := sub (sub (sqr xy) a) b
  let g := Curve25519.add d b
  let f := sub g c
  let h := sub d b
  ⟨mul e f, mul g h, mul f g, mul e h⟩

/-- Decidable projective equality check `X1·Z2 == X2·Z1 ∧ Y1·Z2 == Y2·Z1` modulo `2^255 - 19`. -/
def eq (P Q : EdExt) : Bool :=
  mul P.x Q.z == mul Q.x P.z && mul P.y Q.z == mul Q.y P.z

/-- Constant-time MSB-first double-and-add loop processing bits `rem - 1` down to `0`. -/
def scalarMulLoop (k : U256) (P : EdExt) : Nat → EdExt → EdExt
  | 0, acc => acc
  | rem + 1, acc =>
    let doubled := double acc
    let added := add doubled P
    let bit := getBitU256 k rem
    let next := ctSelect (ctMaskBit bit) added doubled
    scalarMulLoop k P rem next

/-- Branchless constant-time 256-bit scalar multiplication `[k] P`. -/
def scalarMul (k : U256) (P : EdExt) : EdExt :=
  scalarMulLoop k P 256 zero

/-! ## RFC 8032 §5.1.2/5.1.3 Point Compression & Decompression -/

/-- Constant-time exponentiation `z^((p - 5) / 8) = z^(2^252 - 3) mod (2^255 - 19)` used for
RFC 8032 square-root recovery during point decompression. -/
def powP58 (z : U256) : U256 :=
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
  mul (sqrN 2 z250_0) z

/-- RFC 8032 §5.1.2 point compression: encode affine `(x, y)` as 32 little-endian bytes of `y`
with bit 255 set to the parity `x & 1`. -/
def encode (P : EdExt) : ByteArray :=
  let zInv := inv P.z
  let x := mul P.x zInv
  let y := mul P.y zInv
  let signBit := (x.l0 &&& 1) <<< 63
  let ySigned : U256 := ⟨y.l0, y.l1, y.l2, y.l3 ||| signBit⟩
  let out := ByteArray.emptyWithCapacity 32
  let out := pushLE64 out ySigned.l0
  let out := pushLE64 out ySigned.l1
  let out := pushLE64 out ySigned.l2
  pushLE64 out ySigned.l3

/-- RFC 8032 §5.1.3 point decompression: unpack `y` and sign bit, verify `y < p25519`, recover
`x` via `powP58`, reject non-square residues and `x = 0 ∧ sign = 1`, and return `(x, y, 1, x·y)`. -/
def decode (bs : ByteArray) : Option EdExt :=
  if bs.size != 32 then none
  else
    let raw := decodeU256 bs
    let sign := (raw.l3 >>> 63) &&& 1
    let y : U256 := ⟨raw.l0, raw.l1, raw.l2, raw.l3 &&& 0x7fffffffffffffff⟩
    if (U256.subWithBorrow y p25519 0).2 != 1 then none
    else
      let y2 := sqr y
      let u := sub y2 Curve25519.one
      let v := Curve25519.add (mul edD y2) Curve25519.one
      let v2 := sqr v
      let v3 := mul v2 v
      let v7 := mul (sqr v3) v
      let uv3 := mul u v3
      let uv7 := mul u v7
      let x0 := mul uv3 (powP58 uv7)
      let vx2 := mul v (sqr x0)
      let xOpt : Option U256 :=
        if vx2 == u then some x0
        else if vx2 == Curve25519.neg u then some (mul x0 sqrtM1)
        else none
      match xOpt with
      | none => none
      | some x1 =>
        if x1 == Curve25519.zero && sign == 1 then none
        else
          let x := if (x1.l0 &&& 1) != sign then Curve25519.neg x1 else x1
          some ⟨x, y, Curve25519.one, mul x y⟩

end EdExt

/-- Official RFC 8032 §5.1 Ed25519 basepoint `B` in extended coordinates. -/
def edBasepoint : EdExt :=
  ⟨edBaseX, edBaseY, Curve25519.one, mul edBaseX edBaseY⟩

end IxMP.Curve.Ed25519

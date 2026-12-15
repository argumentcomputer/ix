import IxMP.Fixed.Ops
import IxMP.Hash.Sha2

/-!
# Certified Secp256k1 Field, Curve (`y² = x³ + 7`) & BIP-340 Schnorr (`IxMP.Curve.Secp256k1`)

Pure-Lean constant-time secp256k1 prime field arithmetic (`GF(p)`), scalar field `ℤ_n`,
complete homogeneous projective elliptic curve `y² = x³ + 7` (Renes-Costello-Batina 2015
Algorithms 7 & 9), and BIP-340 Schnorr signatures built on `IxMP.Fixed.Ops` and `IxMP.Hash.Sha2`:

- **Base field `GF(p)` (`p = 2^256 - 2^32 - 977`)**: `Fp.condSubP`, `Fp.reduce512` (Crandall
  folding `2^256 ≡ 2^32 + 977`), `Fp.add`, `Fp.sub`, `Fp.neg`, `Fp.mul`, `Fp.sqr`, `Fp.inv`
  (255-sqr + 14-mul addition chain), `Fp.sqrt` (253-sqr + 12-mul addition chain), `Fp.isEven`,
  `Fp.fromBytesBE`, `Fp.toBytesBE`.
- **Scalar field `ℤ_n`**: `secpNNat`, `secpN`, `bytes32ToNatBE`, `natToBytes32BE`, `scalarAddModN`,
  `scalarMulModN`.
- **Complete projective curve `SecpPoint`**: `O`, `G`, `neg`, `ctSelect`, `add`, `dbl`, `eqProj`,
  `scalarMul`, `toAffine`, `liftX`, `isOnCurveAffine`.
- **BIP-340 Schnorr**: `bip340TaggedHash`, `bip340PublicKey`, `bip340Sign`, `bip340Verify`.
-/

set_option autoImplicit false

namespace IxMP.Curve.Secp256k1

open IxMP.Fixed
open IxMP.Hash.Sha2

/-! ## Secp256k1 Prime `p = 2^256 - 2^32 - 977` & Order `n` -/

/-- Secp256k1 base field modulus `p = 2^256 - 2^32 - 977`. -/
def secpPNat : Nat := 2 ^ 256 - 2 ^ 32 - 977

/-- Secp256k1 prime `p` as a little-endian `U256`. -/
def secpP : U256 :=
  ⟨0xfffffffefffffc2f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff⟩

/-- Crandall reduction constant `K = 2^32 + 977 = 0x1000003d1` (`2^256 ≡ K mod p`). -/
def secpK : UInt64 := 0x1000003d1

/-- Secp256k1 prime subgroup order `n`. -/
def secpNNat : Nat :=
  0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141

/-- Secp256k1 subgroup order `n` as a little-endian `U256`. -/
def secpN : U256 :=
  ⟨0xbfd25e8cd0364141, 0xbaaedce6af48a03b, 0xfffffffffffffffe, 0xffffffffffffffff⟩

/-- Official SEC2 / BIP-340 generator `x`-coordinate. -/
def secpGx : U256 :=
  ⟨0x59f2815b16f81798, 0x029bfcdb2dce28d9, 0x55a06295ce870b07, 0x79be667ef9dcbbac⟩

/-- Official SEC2 / BIP-340 generator `y`-coordinate. -/
def secpGy : U256 :=
  ⟨0x9c47d08ffb10d4b8, 0xfd17b448a6855419, 0x5da4fbfc0e1108a8, 0x483ada7726a3c465⟩

/-! ## Big-Endian 32-Byte Codecs & Scalar Field `ℤ_n` -/

/-- Decode a big-endian `ByteArray` into a natural number. -/
def bytes32ToNatBE (bs : ByteArray) : Nat :=
  bs.data.toList.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Encode `n mod 2^256` as 32 big-endian bytes. -/
def natToBytes32BE (n : Nat) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := 32) fun i =>
    UInt8.ofNat ((n / 256 ^ (31 - i.val)) % 256)

/-- Scalar addition modulo `n`. -/
def scalarAddModN (a b : U256) : U256 :=
  U256.ofNat ((a.toNat + b.toNat) % secpNNat)

/-- Scalar multiplication modulo `n`. -/
def scalarMulModN (a b : U256) : U256 :=
  U256.ofNat ((a.toNat * b.toNat) % secpNNat)

/-- Bytewise XOR of two 32-byte arrays. -/
def xorBytes32 (a b : ByteArray) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := 32) fun i =>
    byteAt a i.val ^^^ byteAt b i.val

/-! ## Constant-Time Secp256k1 Base Field `Fp = GF(p)` -/

namespace Fp

/-- Canonicality predicate: `a.toNat < secpPNat`. -/
def Canonical (a : U256) : Prop := a.toNat < secpPNat

/-- Additive identity `0 ∈ GF(p)`. -/
def zero : U256 := U256.zero

/-- Multiplicative identity `1 ∈ GF(p)`. -/
def one : U256 := U256.one

/-- Curve parameter `b = 7`. -/
def b7 : U256 := ⟨7, 0, 0, 0⟩

/-- Precomputed `3 · b = 21` for RCB15 complete formulas (`a = 0, b = 7`). -/
def b21 : U256 := ⟨21, 0, 0, 0⟩

/-- Constant-time conditional subtraction of `secpP`: returns `a - secpP` if `a ≥ secpP`,
else `a`. -/
@[inline] def condSubP (a : U256) : U256 :=
  let (d, borrow) := U256.subWithBorrow a secpP 0
  U256.ctSelect (0 - borrow) a d

/-- Constant-time Crandall reduction `U512 → U256` modulo `p = 2^256 - K` (`K = 2^32 + 977`):
folds `x.hi * K` into `x.lo`, folds the wide carry product `c4 * K` via `macU64`, folds the
remaining 1-bit carry `c5 * K`, and applies one constant-time `condSubP`. -/
def reduce512 (x : U512) : U256 :=
  let (s0, s1, s2, s3, c4) :=
    U256.mulRow4 x.l0 x.l1 x.l2 x.l3 secpK ⟨x.l4, x.l5, x.l6, x.l7⟩
  let (p0, p1) := macU64 0 c4 secpK 0
  let (t, c5) := U256.addWithCarry ⟨s0, s1, s2, s3⟩ ⟨p0, p1, 0, 0⟩ 0
  let (u, _) := U256.addWithCarry t ⟨c5 * secpK, 0, 0, 0⟩ 0
  condSubP u

/-- Constant-time addition modulo `p` (for canonical inputs `< p`). -/
@[inline] def add (a b : U256) : U256 := U256.addMod a b secpP

/-- Constant-time subtraction modulo `p` (for canonical inputs `< p`). -/
@[inline] def sub (a b : U256) : U256 := U256.subMod a b secpP

/-- Constant-time negation modulo `p` (for canonical input `< p`). -/
@[inline] def neg (a : U256) : U256 := U256.subMod U256.zero a secpP

/-- Constant-time multiplication modulo `p` via `U256.mul` and `reduce512`. -/
@[inline] def mul (a b : U256) : U256 := reduce512 (U256.mul a b)

/-- Constant-time squaring modulo `p` via 10-mul `U256.sqr` and `reduce512`. -/
@[inline] def sqr (a : U256) : U256 := reduce512 (U256.sqr a)

/-- Repeated squaring `a^(2^n) mod p`. -/
def sqrN : Nat → U256 → U256
  | 0, a => a
  | n + 1, a => sqrN n (sqr a)

/-- Shared prefix `(a^3, a^(2^22 - 1), a^(2^223 - 1))` for both `inv` and `sqrt`. -/
private def powPrefix (a : U256) : U256 × U256 × U256 :=
  let x2 := mul (sqr a) a
  let x3 := mul (sqr x2) a
  let x6 := mul (sqrN 3 x3) x3
  let x9 := mul (sqrN 3 x6) x3
  let x11 := mul (sqrN 2 x9) x2
  let x22 := mul (sqrN 11 x11) x11
  let x44 := mul (sqrN 22 x22) x22
  let x88 := mul (sqrN 44 x44) x44
  let x176 := mul (sqrN 88 x88) x88
  let x220 := mul (sqrN 44 x176) x44
  let x223 := mul (sqrN 3 x220) x3
  (x2, x22, x223)

/-- Constant-time Fermat inversion `a^(p - 2) mod p` (255 squarings + 14 multiplications). -/
def inv (a : U256) : U256 :=
  let (x2, x22, x223) := powPrefix a
  let t := mul (sqrN 23 x223) x22
  let t := mul (sqrN 5 t) a
  let t := mul (sqrN 3 t) x2
  mul (sqrN 2 t) a

/-- Constant-time square root `a^((p + 1) / 4) mod p` (`p ≡ 3 mod 4`, 253 sqrs + 12 muls). -/
def sqrt (a : U256) : U256 :=
  let (x2, x22, x223) := powPrefix a
  let t := mul (sqrN 23 x223) x22
  let t := mul (sqrN 6 t) x2
  sqrN 2 t

/-- Return `true` iff the canonical residue `a` is even (`a.toNat % 2 = 0`). -/
@[inline] def isEven (a : U256) : Bool :=
  (a.l0 &&& 1) == 0

/-- Serialize a canonical `Fp` element to 32 big-endian bytes. -/
def toBytesBE (a : U256) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := 32) fun i =>
    let w := match i.val / 8 with
      | 0 => a.l3 | 1 => a.l2 | 2 => a.l1 | _ => a.l0
    u64BeByte w (i.val % 8)

/-- Parse 32 big-endian bytes into a canonical `Fp` element (`< p`). -/
def fromBytesBE (bs : ByteArray) : Option U256 :=
  if bs.size != 32 then none
  else
    let n := bytes32ToNatBE bs
    if decide (n < secpPNat) then some (U256.ofNat n) else none

end Fp

/-! ## Complete Homogeneous Projective Secp256k1 Curve (`y² = x³ + 7`) -/

/-- Homogeneous projective point `(X : Y : Z)` on `y² = x³ + 7` over `GF(p)`. -/
structure SecpPoint where
  x : U256
  y : U256
  z : U256
  deriving DecidableEq, Repr, BEq

/-- Affine secp256k1 curve membership `y² ≡ x³ + 7 (mod p)` with canonical coordinates. -/
def isOnCurveAffine (x y : U256) : Prop :=
  Fp.Canonical x ∧ Fp.Canonical y ∧
  (y.toNat * y.toNat) % secpPNat = (x.toNat * x.toNat * x.toNat + 7) % secpPNat

namespace SecpPoint

/-- All three projective coordinates are canonical `< secpPNat`. -/
def Canonical (P : SecpPoint) : Prop :=
  Fp.Canonical P.x ∧ Fp.Canonical P.y ∧ Fp.Canonical P.z

/-- Point at infinity `O = (0 : 1 : 0)`. -/
def O : SecpPoint := ⟨Fp.zero, Fp.one, Fp.zero⟩

/-- Official secp256k1 generator `G = (secpGx : secpGy : 1)`. -/
def G : SecpPoint := ⟨secpGx, secpGy, Fp.one⟩

/-- Point negation `-(X : Y : Z) = (X : -Y : Z)`. -/
@[inline] def neg (P : SecpPoint) : SecpPoint := ⟨P.x, Fp.neg P.y, P.z⟩

/-- Branchless constant-time point selection. -/
@[inline] def ctSelect (mask : UInt64) (a b : SecpPoint) : SecpPoint :=
  ⟨U256.ctSelect mask a.x b.x, U256.ctSelect mask a.y b.y, U256.ctSelect mask a.z b.z⟩

/-- Renes-Costello-Batina (2015) Algorithm 7 complete addition for `a = 0, b = 7, b3 = 21`. -/
def add (P Q : SecpPoint) : SecpPoint :=
  let t0 := Fp.mul P.x Q.x
  let t1 := Fp.mul P.y Q.y
  let t2 := Fp.mul P.z Q.z
  let t3 := Fp.sub (Fp.mul (Fp.add P.x P.y) (Fp.add Q.x Q.y)) (Fp.add t0 t1)
  let t4 := Fp.sub (Fp.mul (Fp.add P.y P.z) (Fp.add Q.y Q.z)) (Fp.add t1 t2)
  let y3 := Fp.sub (Fp.mul (Fp.add P.x P.z) (Fp.add Q.x Q.z)) (Fp.add t0 t2)
  let t0 := Fp.add (Fp.add t0 t0) t0
  let t2 := Fp.mul Fp.b21 t2
  let z3 := Fp.add t1 t2
  let t1 := Fp.sub t1 t2
  let y3 := Fp.mul Fp.b21 y3
  let x3 := Fp.sub (Fp.mul t3 t1) (Fp.mul t4 y3)
  let y3 := Fp.add (Fp.mul t1 z3) (Fp.mul y3 t0)
  let z3 := Fp.add (Fp.mul z3 t4) (Fp.mul t0 t3)
  ⟨x3, y3, z3⟩

/-- Renes-Costello-Batina (2015) Algorithm 9 complete doubling for `a = 0, b3 = 21`. -/
def dbl (P : SecpPoint) : SecpPoint :=
  let t0 := Fp.sqr P.y
  let z3 := Fp.add t0 t0
  let z3 := Fp.add z3 z3
  let z3 := Fp.add z3 z3
  let t1 := Fp.mul P.y P.z
  let t2 := Fp.mul Fp.b21 (Fp.sqr P.z)
  let x3 := Fp.mul t2 z3
  let y3 := Fp.add t0 t2
  let z3 := Fp.mul t1 z3
  let t2 := Fp.add (Fp.add t2 t2) t2
  let t0 := Fp.sub t0 t2
  let y3 := Fp.add x3 (Fp.mul t0 y3)
  let t1 := Fp.mul P.x P.y
  let x3 := Fp.mul t0 t1
  let x3 := Fp.add x3 x3
  ⟨x3, y3, z3⟩

/-- Decidable homogeneous projective equality without field inversion. -/
def eqProj (P Q : SecpPoint) : Bool :=
  if P.z == Fp.zero then Q.z == Fp.zero
  else if Q.z == Fp.zero then false
  else Fp.mul P.x Q.z == Fp.mul Q.x P.z && Fp.mul P.y Q.z == Fp.mul Q.y P.z

/-- Extract bit `idx` (`0 ≤ idx < 256`) of `k` as `0` or `1`. -/
@[inline] def getBitU256 (k : U256) (idx : Nat) : UInt64 :=
  let w := match idx / 64 with
    | 0 => k.l0 | 1 => k.l1 | 2 => k.l2 | _ => k.l3
  (w >>> UInt64.ofNat (idx % 64)) &&& 1

/-- Constant-time MSB-first double-and-add loop for `scalarMul`. -/
def scalarMulLoop (k : U256) (P : SecpPoint) : Nat → SecpPoint → SecpPoint
  | 0, acc => acc
  | rem + 1, acc =>
    let doubled := dbl acc
    let added := add doubled P
    let next := ctSelect (ctMaskBit (getBitU256 k rem)) added doubled
    scalarMulLoop k P rem next

/-- Branchless constant-time 256-bit scalar multiplication `[k] P`. -/
def scalarMul (k : U256) (P : SecpPoint) : SecpPoint :=
  scalarMulLoop k P 256 O

/-- Convert a projective point to affine `(X/Z, Y/Z)`, returning `none` for `O`. -/
def toAffine (P : SecpPoint) : Option (U256 × U256) :=
  if P.z == Fp.zero then none
  else
    let zInv := Fp.inv P.z
    some (Fp.mul P.x zInv, Fp.mul P.y zInv)

end SecpPoint

/-- BIP-340 `lift_x`: recover the unique even-`y` affine point `(x, y)` on `y² = x³ + 7` for a
canonical `x < p`, or `none` if `x ≥ p` or `x³ + 7` is not a quadratic residue modulo `p`. -/
def liftX (x : U256) : Option (U256 × U256) :=
  if decide (x.toNat < secpPNat) then
    let c := Fp.add (Fp.mul (Fp.sqr x) x) Fp.b7
    let y0 := Fp.sqrt c
    if Fp.sqr y0 == c then
      let y := if Fp.isEven y0 then y0 else Fp.neg y0
      some (x, y)
    else none
  else none

/-! ## BIP-340 Schnorr Signatures -/

/-- BIP-340 domain-separated tagged hash `SHA256(SHA256(tag) || SHA256(tag) || msg)`. -/
def bip340TaggedHash (tag : String) (msg : ByteArray) : ByteArray :=
  let th := sha256 tag.toUTF8
  sha256 (th ++ th ++ msg)

/-- BIP-340 x-only 32-byte public key derivation from a 32-byte secret key `1 ≤ sk < n`. -/
def bip340PublicKey (sk32 : ByteArray) : Option ByteArray :=
  if sk32.size != 32 then none
  else
    let d' := bytes32ToNatBE sk32
    if decide (d' = 0 ∨ secpNNat ≤ d') then none
    else
      match (SecpPoint.scalarMul (U256.ofNat d') SecpPoint.G).toAffine with
      | none => none
      | some (px, _) => some (Fp.toBytesBE px)

/-- BIP-340 deterministic/hedged Schnorr signing (`sk32`, `msg`, `auxRand32`), returning a 64-byte
signature `r || s`. -/
def bip340Sign (sk32 msg auxRand32 : ByteArray) : ByteArray :=
  let d' := bytes32ToNatBE sk32 % secpNNat
  let pAff := (SecpPoint.scalarMul (U256.ofNat d') SecpPoint.G).toAffine.getD (Fp.zero, Fp.zero)
  let px := pAff.1
  let py := pAff.2
  let d := if Fp.isEven py then d' else (secpNNat - d') % secpNNat
  let t := xorBytes32 (natToBytes32BE d) (bip340TaggedHash "BIP0340/aux" auxRand32)
  let pkBytes := Fp.toBytesBE px
  let rand := bip340TaggedHash "BIP0340/nonce" (t ++ pkBytes ++ msg)
  let k' := bytes32ToNatBE rand % secpNNat
  let rAff := (SecpPoint.scalarMul (U256.ofNat k') SecpPoint.G).toAffine.getD (Fp.zero, Fp.zero)
  let rx := rAff.1
  let ry := rAff.2
  let k := if Fp.isEven ry then k' else (secpNNat - k') % secpNNat
  let rBytes := Fp.toBytesBE rx
  let e := bytes32ToNatBE (bip340TaggedHash "BIP0340/challenge" (rBytes ++ pkBytes ++ msg)) %
    secpNNat
  let s := (k + e * d) % secpNNat
  rBytes ++ natToBytes32BE s

/-- BIP-340 Schnorr signature verification over a 32-byte x-only public key and 64-byte `(r, s)`
signature, checking `r < p`, `s < n`, `liftX pk`, `R = [s]G - [e]P`, `R ≠ O`, `R.y` even,
and `R.x = r`. -/
def bip340Verify (pk32 msg sig64 : ByteArray) : Bool :=
  if pk32.size != 32 || sig64.size != 64 then
    false
  else
    let rBytes := sig64.extract 0 32
    let sBytes := sig64.extract 32 64
    let r := bytes32ToNatBE rBytes
    let s := bytes32ToNatBE sBytes
    if decide (secpPNat ≤ r) || decide (secpNNat ≤ s) then
      false
    else
      let pkNat := bytes32ToNatBE pk32
      if decide (secpPNat ≤ pkNat) then
        false
      else
        match liftX (U256.ofNat pkNat) with
        | none => false
        | some (px, py) =>
          let e := bytes32ToNatBE
            (bip340TaggedHash "BIP0340/challenge" (rBytes ++ pk32 ++ msg)) % secpNNat
          let ptP : SecpPoint := ⟨px, py, Fp.one⟩
          let ptR := SecpPoint.add
            (SecpPoint.scalarMul (U256.ofNat s) SecpPoint.G)
            (SecpPoint.neg (SecpPoint.scalarMul (U256.ofNat e) ptP))
          match ptR.toAffine with
          | none => false
          | some (rx, ry) => Fp.isEven ry && rx.toNat == r

end IxMP.Curve.Secp256k1

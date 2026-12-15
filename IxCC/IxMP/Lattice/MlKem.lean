import IxMP.Hash.Keccak

/-!
# Certified FIPS 203 ML-KEM-768 Post-Quantum Lattice KEM (`IxMP.Lattice.MlKem`)

Pure core Lean 4 implementation of NIST FIPS 203 ML-KEM-768 (`k = 3, η₁ = 2, η₂ = 2, d_u = 10,
d_v = 4`) built directly over `IxMP.Hash.Keccak` (`sha3_256`, `sha3_512`, `shake128`, `shake256`):

- **Kyber prime field `Z_q` (`q = 3329`, primitive 256th root `ζ = 17`)**: `fqAdd`, `fqSub`,
  `fqMul`, `barrettReduce`, `montReduce`, and negacyclic polynomial ring `R_q = Z_q[X]/(X^256+1)`.
- **FIPS 203 Algorithms 9–12 (NTT)**: `ntt`, `invNtt`, `baseCaseMul`, `multiplyNtts`.
- **FIPS 203 Compression & Encoding (Algorithms 5–6)**: `compressD`, `decompressD`,
  `byteEncode`, `byteDecode`.
- **FIPS 203 Sampling (Algorithms 7–8)**: `sampleNTT`, `samplePolyCBD2`.
- **FIPS 203 ML-KEM-768 (Algorithms 13–18)**: `kPkeKeyGen`, `kPkeEncrypt`, `kPkeDecrypt`,
  `mlKem768KeyGen`, `mlKem768Encaps`, `mlKem768Decaps` (with Fujisaki-Okamoto implicit rejection).
-/

set_option autoImplicit false

namespace IxMP.Lattice.MlKem

open IxMP.Hash.Keccak

/-! ## Field `Z_3329` Constants & Arithmetic -/

/-- ML-KEM modulus `q = 3329 = 2^8 · 13 + 1`. -/
def q : Nat := 3329

/-- Primitive 256th root of unity `ζ = 17` modulo `3329` (`17^128 ≡ -1 mod 3329`). -/
def zeta : Nat := 17

/-- Multiplicative inverse of `128` modulo `3329` (`128 · 3303 ≡ 1 mod 3329`). -/
def inv128 : Nat := 3303

/-- Modular addition in `Z_3329`. -/
@[inline] def fqAdd (a b : UInt16) : UInt16 :=
  UInt16.ofNat ((a.toNat + b.toNat) % q)

/-- Modular subtraction in `Z_3329`. -/
@[inline] def fqSub (a b : UInt16) : UInt16 :=
  UInt16.ofNat ((a.toNat % q + q - b.toNat % q) % q)

/-- Modular multiplication in `Z_3329`. -/
@[inline] def fqMul (a b : UInt16) : UInt16 :=
  UInt16.ofNat ((a.toNat * b.toNat) % q)

/-- Barrett reduction modulo `q = 3329` using `⌊2^26 / 3329⌋ = 20158` (exact for `x < 2^26`). -/
@[inline] def barrettReduce (x : Nat) : UInt16 :=
  let qHat := (x * 20158) / 67108864
  let r := x - qHat * q
  UInt16.ofNat (if r ≥ q then r - q else r)

/-- Montgomery reduction modulo `q = 3329` with `R = 2^16` and `q⁻¹ ≡ -3327 (mod 2^16)`
(for `t < 3329 · 2^16`, returns `r < 3329` satisfying `r · 2^16 ≡ t (mod 3329)`). -/
@[inline] def montReduce (t : Nat) : UInt16 :=
  let m := (t * 3327) % 65536
  let u := (t + m * q) / 65536
  UInt16.ofNat (if u ≥ q then u - q else u)

/-- Modular exponentiation `base^exp mod 3329` on `Nat`. -/
def fqPowNat (base : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => (base * fqPowNat base n) % q

/-! ## Polynomial Ring `R_q = Z_q[X] / (X^256 + 1)` -/

/-- Degree-<256 polynomial over `Z_3329` stored as a 256-element `Array UInt16`. -/
abbrev Poly256 := Array UInt16

/-- All-zero 256-coefficient polynomial. -/
def polyZero : Poly256 := Array.replicate 256 0

/-- Safe coefficient read (defaulting to `0` out of bounds). -/
@[inline] def polyGet (f : Poly256) (i : Nat) : UInt16 :=
  f[i]?.getD 0

/-- Coefficient-wise polynomial addition in `R_q`. -/
def polyAdd (a b : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun i => fqAdd (polyGet a i.val) (polyGet b i.val)

/-- Coefficient-wise polynomial subtraction in `R_q`. -/
def polySub (a b : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun i => fqSub (polyGet a i.val) (polyGet b i.val)

/-- Scalar multiplication `c · f` in `R_q`. -/
def polyScale (c : UInt16) (f : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun i => fqMul c (polyGet f i.val)

private def negacyclicCoeffLoop (a b : Poly256) (k : Nat) : Nat → Nat → Nat → UInt16
  | 0, pos, neg => UInt16.ofNat ((pos % q + q - neg % q) % q)
  | rem + 1, pos, neg =>
    let i := rem
    if i ≤ k then
      let term := (polyGet a i).toNat * (polyGet b (k - i)).toNat
      negacyclicCoeffLoop a b k rem (pos + term) neg
    else
      let term := (polyGet a i).toNat * (polyGet b (256 + k - i)).toNat
      negacyclicCoeffLoop a b k rem pos (neg + term)

/-- Reference schoolbook negacyclic polynomial multiplication in `Z_3329[X] / (X^256 + 1)`. -/
def polyMulNegacyclic (a b : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun k => negacyclicCoeffLoop a b k.val 256 0 0

/-! ## FIPS 203 Algorithms 9–12: Number Theoretic Transform (`NTT`, `NTT⁻¹`, `MultiplyNTTs`) -/

/-- 7-bit bit-reversal `BitRev₇(k)` for `0 ≤ k < 128`. -/
def bitRev7 (k : Nat) : Nat :=
  let b0 := (k &&& 1) <<< 6
  let b1 := ((k >>> 1) &&& 1) <<< 5
  let b2 := ((k >>> 2) &&& 1) <<< 4
  let b3 := ((k >>> 3) &&& 1) <<< 3
  let b4 := ((k >>> 4) &&& 1) <<< 2
  let b5 := ((k >>> 5) &&& 1) <<< 1
  let b6 := (k >>> 6) &&& 1
  b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6

/-- FIPS 203 NTT twiddle table `zetas[i] = 17^(BitRev₇(i)) mod 3329` for `0 ≤ i < 128`. -/
def zetas : Array UInt16 :=
  Array.ofFn (n := 128) fun i => UInt16.ofNat (fqPowNat zeta (bitRev7 i.val))

/-- FIPS 203 base-case multiplication roots `γ_i = 17^(2·BitRev₇(i) + 1) mod 3329`
(`0 ≤ i < 128`). -/
def gammas : Array UInt16 :=
  Array.ofFn (n := 128) fun i => UInt16.ofNat (fqPowNat zeta (2 * bitRev7 i.val + 1))

/-- One Gentleman-Sande / Cooley-Tukey butterfly layer of FIPS 203 Algorithm 9 (`NTT`) at
half-block width `len ∈ {128, 64, 32, 16, 8, 4, 2}`. -/
def nttLayer (len : Nat) (f : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun idx =>
    let blk := idx.val / (2 * len)
    let off := idx.val % (2 * len)
    let z := zetas[128 / len + blk]?.getD 0
    if off < len then
      fqAdd (polyGet f idx.val) (fqMul z (polyGet f (idx.val + len)))
    else
      fqSub (polyGet f (idx.val - len)) (fqMul z (polyGet f idx.val))

/-- FIPS 203 Algorithm 9: forward Number Theoretic Transform over `Z_3329[X]/(X^256 + 1)`. -/
def ntt (f : Poly256) : Poly256 :=
  f |> nttLayer 128 |> nttLayer 64 |> nttLayer 32 |> nttLayer 16
    |> nttLayer 8 |> nttLayer 4 |> nttLayer 2

/-- One inverse butterfly layer of FIPS 203 Algorithm 10 (`NTT⁻¹`) at half-block width
`len ∈ {2, 4, 8, 16, 32, 64, 128}`. -/
def invNttLayer (len : Nat) (f : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun idx =>
    let m := 128 / len
    let blk := idx.val / (2 * len)
    let off := idx.val % (2 * len)
    let z := zetas[2 * m - 1 - blk]?.getD 0
    if off < len then
      fqAdd (polyGet f idx.val) (polyGet f (idx.val + len))
    else
      fqMul z (fqSub (polyGet f idx.val) (polyGet f (idx.val - len)))

/-- FIPS 203 Algorithm 10: inverse Number Theoretic Transform over `Z_3329[X]/(X^256 + 1)`. -/
def invNtt (f : Poly256) : Poly256 :=
  let raw :=
    f |> invNttLayer 2 |> invNttLayer 4 |> invNttLayer 8 |> invNttLayer 16
      |> invNttLayer 32 |> invNttLayer 64 |> invNttLayer 128
  polyScale (UInt16.ofNat inv128) raw

/-- FIPS 203 Algorithm 12: degree-1 polynomial product `(a0 + a1·X)(b0 + b1·X) mod (X² - γ)`. -/
@[inline] def baseCaseMul (a0 a1 b0 b1 gamma : UInt16) : UInt16 × UInt16 :=
  let c0 := fqAdd (fqMul a0 b0) (fqMul (fqMul a1 b1) gamma)
  let c1 := fqAdd (fqMul a0 b1) (fqMul a1 b0)
  (c0, c1)

/-- FIPS 203 Algorithm 11: point-wise product of two NTT-domain polynomials across all 128
quadratic factors `X² - γ_i`. -/
def multiplyNtts (a b : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun idx =>
    let pair := idx.val / 2
    let a0 := polyGet a (2 * pair)
    let a1 := polyGet a (2 * pair + 1)
    let b0 := polyGet b (2 * pair)
    let b1 := polyGet b (2 * pair + 1)
    let gamma := gammas[pair]?.getD 0
    let (c0, c1) := baseCaseMul a0 a1 b0 b1 gamma
    if idx.val % 2 == 0 then c0 else c1

/-! ## FIPS 203 Compression, Decompression & Byte Encoding (Algorithms 5–6) -/

/-- FIPS 203 §4.2.1 `Compress_d(x) = ⌈(2^d / q) · x⌋ mod 2^d` (exact integer round-half-up). -/
@[inline] def compressD (d : Nat) (x : UInt16) : UInt16 :=
  let twoD := 1 <<< d
  UInt16.ofNat (((x.toNat * twoD + 1664) / q) % twoD)

/-- FIPS 203 §4.2.1 `Decompress_d(y) = ⌈(q / 2^d) · y⌋` (exact integer round-half-up). -/
@[inline] def decompressD (d : Nat) (y : UInt16) : UInt16 :=
  let half := if d == 0 then 0 else 1 <<< (d - 1)
  UInt16.ofNat ((y.toNat * q + half) / (1 <<< d))

/-- Apply `compressD d` coefficient-wise to a 256-coefficient polynomial. -/
def compressPoly (d : Nat) (f : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun i => compressD d (polyGet f i.val)

/-- Apply `decompressD d` coefficient-wise to a 256-coefficient polynomial. -/
def decompressPoly (d : Nat) (f : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun i => decompressD d (polyGet f i.val)

/-- FIPS 203 Algorithm 5 (`ByteEncode_d`): encode 256 `d`-bit integers into `32 · d` bytes. -/
def byteEncode (d : Nat) (f : Poly256) : ByteArray :=
  if d == 0 then ByteArray.empty
  else
    ByteArray.mk <| Array.ofFn (n := 32 * d) fun bi =>
      let base := 8 * bi.val
      let bit (k : Nat) : UInt8 :=
        let g := base + k
        let v := (polyGet f (g / d)).toNat
        UInt8.ofNat (((v >>> (g % d)) &&& 1) <<< k)
      bit 0 ||| bit 1 ||| bit 2 ||| bit 3 |||
      bit 4 ||| bit 5 ||| bit 6 ||| bit 7

private def readBit (bs : ByteArray) (g : Nat) : Nat :=
  let b := if h : g / 8 < bs.size then bs.data[g / 8]'h else 0
  (b.toNat >>> (g % 8)) &&& 1

private def decodeBits (bs : ByteArray) (base : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, j, acc =>
    decodeBits bs base rem (j + 1) (acc ||| (readBit bs (base + j) <<< j))

/-- FIPS 203 Algorithm 6 (`ByteDecode_d`): decode `32 · d` bytes into 256 coefficients
(reduced mod `q` when `d = 12`, mod `2^d` when `1 ≤ d < 12`). -/
def byteDecode (d : Nat) (bs : ByteArray) : Poly256 :=
  let m := if d == 12 then q else 1 <<< d
  Array.ofFn (n := 256) fun i =>
    UInt16.ofNat (decodeBits bs (i.val * d) d 0 0 % m)

/-! ## FIPS 203 Sampling (Algorithms 7 & 8) -/

private def sampleNTTBlockLoop (blk : Array UInt8) : Nat → Nat → Array UInt16 → Array UInt16
  | 0, _, acc => acc
  | rem + 1, off, acc =>
    if acc.size ≥ 256 then acc
    else
      let b0 := (blk[off]?.getD 0).toNat
      let b1 := (blk[off + 1]?.getD 0).toNat
      let b2 := (blk[off + 2]?.getD 0).toNat
      let d1 := b0 + 256 * (b1 % 16)
      let d2 := (b1 / 16) + 16 * b2
      let acc1 := if d1 < q then acc.push (UInt16.ofNat d1) else acc
      let acc2 := if acc1.size < 256 && d2 < q then acc1.push (UInt16.ofNat d2) else acc1
      sampleNTTBlockLoop blk rem (off + 3) acc2

private def sampleNTTStateLoop : Nat → KeccakState → Array UInt16 → Array UInt16
  | 0, _, acc => acc
  | fuel + 1, st, acc =>
    if acc.size ≥ 256 then acc
    else
      let blk := squeezeBlockBytes st 168
      let acc' := sampleNTTBlockLoop blk 56 0 acc
      if acc'.size ≥ 256 then acc'
      else sampleNTTStateLoop fuel (keccakF1600 st) acc'

/-- FIPS 203 Algorithm 7 (`SampleNTT`): rejection-sample a uniform NTT polynomial from
`SHAKE128(seed34)` (`168 = 56 · 3` bytes per sponge squeeze block). -/
def sampleNTT (seed34 : ByteArray) : Poly256 :=
  let st := keccakAbsorb 168 (pad101 168 0x1F seed34)
  let raw := sampleNTTStateLoop 64 st #[]
  Array.ofFn (n := 256) fun i => raw[i.val]?.getD 0

/-- FIPS 203 Algorithm 8 (`SamplePolyCBD_2`): sample a centered binomial polynomial (`η = 2`)
from 128 pseudorandom bytes. -/
def samplePolyCBD2 (bs : ByteArray) : Poly256 :=
  Array.ofFn (n := 256) fun i =>
    let byteIdx := i.val / 2
    let b := if h : byteIdx < bs.size then (bs.data[byteIdx]'h).toNat else 0
    let nib := if i.val % 2 == 0 then b &&& 0x0F else (b >>> 4) &&& 0x0F
    let x := (nib &&& 1) + ((nib >>> 1) &&& 1)
    let y := ((nib >>> 2) &&& 1) + ((nib >>> 3) &&& 1)
    UInt16.ofNat ((x + q - y) % q)

/-! ## Rank-3 Module Helpers & FIPS 203 ML-KEM-768 (Algorithms 13–18) -/

/-- Rank-3 polynomial vector for ML-KEM-768 (`k = 3`). -/
abbrev Vec3 := Poly256 × Poly256 × Poly256

/-- Rank-3 × 3 polynomial matrix stored row-major (`(row0, row1, row2)`). -/
abbrev Mat3 := Vec3 × Vec3 × Vec3

private def appendByte (bs : ByteArray) (b : UInt8) : ByteArray :=
  bs.push b

private def prf2 (sigma : ByteArray) (nonce : UInt8) : ByteArray :=
  shake256 (appendByte sigma nonce) 128

private def xofSeed (rho : ByteArray) (col row : UInt8) : ByteArray :=
  (rho.push col).push row

private def sampleMatrixA (rho : ByteArray) : Mat3 :=
  let r0 : Vec3 := (sampleNTT (xofSeed rho 0 0),
                    sampleNTT (xofSeed rho 1 0),
                    sampleNTT (xofSeed rho 2 0))
  let r1 : Vec3 := (sampleNTT (xofSeed rho 0 1),
                    sampleNTT (xofSeed rho 1 1),
                    sampleNTT (xofSeed rho 2 1))
  let r2 : Vec3 := (sampleNTT (xofSeed rho 0 2),
                    sampleNTT (xofSeed rho 1 2),
                    sampleNTT (xofSeed rho 2 2))
  (r0, r1, r2)

private def vec3DotNtt (u v : Vec3) : Poly256 :=
  polyAdd (polyAdd (multiplyNtts u.1 v.1) (multiplyNtts u.2.1 v.2.1))
          (multiplyNtts u.2.2 v.2.2)

private def matVecMulNtt (a : Mat3) (s : Vec3) : Vec3 :=
  (vec3DotNtt a.1 s, vec3DotNtt a.2.1 s, vec3DotNtt a.2.2 s)

private def matTVecMulNtt (a : Mat3) (y : Vec3) : Vec3 :=
  let c0 : Vec3 := (a.1.1, a.2.1.1, a.2.2.1)
  let c1 : Vec3 := (a.1.2.1, a.2.1.2.1, a.2.2.2.1)
  let c2 : Vec3 := (a.1.2.2, a.2.1.2.2, a.2.2.2.2)
  (vec3DotNtt c0 y, vec3DotNtt c1 y, vec3DotNtt c2 y)

/-- FIPS 203 Algorithm 13 (`K-PKE.KeyGen` for ML-KEM-768, `k = 3, η₁ = 2`):
takes 32-byte seed `d` and returns `(ekPKE (1184B), dkPKE (1152B))`. -/
def kPkeKeyGen (d : ByteArray) : ByteArray × ByteArray :=
  let g := sha3_512 (appendByte d 3)
  let rho := g.extract 0 32
  let sigma := g.extract 32 64
  let aHat := sampleMatrixA rho
  let sHat : Vec3 := (ntt (samplePolyCBD2 (prf2 sigma 0)),
                      ntt (samplePolyCBD2 (prf2 sigma 1)),
                      ntt (samplePolyCBD2 (prf2 sigma 2)))
  let eHat : Vec3 := (ntt (samplePolyCBD2 (prf2 sigma 3)),
                      ntt (samplePolyCBD2 (prf2 sigma 4)),
                      ntt (samplePolyCBD2 (prf2 sigma 5)))
  let asHat := matVecMulNtt aHat sHat
  let tHat : Vec3 := (polyAdd asHat.1 eHat.1,
                      polyAdd asHat.2.1 eHat.2.1,
                      polyAdd asHat.2.2 eHat.2.2)
  let ekPke := byteEncode 12 tHat.1 ++ byteEncode 12 tHat.2.1 ++ byteEncode 12 tHat.2.2 ++ rho
  let dkPke := byteEncode 12 sHat.1 ++ byteEncode 12 sHat.2.1 ++ byteEncode 12 sHat.2.2
  (ekPke, dkPke)

/-- FIPS 203 Algorithm 14 (`K-PKE.Encrypt` for ML-KEM-768, `k = 3, η₁ = η₂ = 2, d_u = 10, d_v = 4`):
encrypts 32-byte message `m` under `ekPke` (1184B) and randomness `r` (32B) into `c` (1088B). -/
def kPkeEncrypt (ekPke m r : ByteArray) : ByteArray :=
  let tHat : Vec3 := (byteDecode 12 (ekPke.extract 0 384),
                      byteDecode 12 (ekPke.extract 384 768),
                      byteDecode 12 (ekPke.extract 768 1152))
  let rho := ekPke.extract 1152 1184
  let aHat := sampleMatrixA rho
  let yHat : Vec3 := (ntt (samplePolyCBD2 (prf2 r 0)),
                      ntt (samplePolyCBD2 (prf2 r 1)),
                      ntt (samplePolyCBD2 (prf2 r 2)))
  let e1 : Vec3 := (samplePolyCBD2 (prf2 r 3),
                    samplePolyCBD2 (prf2 r 4),
                    samplePolyCBD2 (prf2 r 5))
  let e2 := samplePolyCBD2 (prf2 r 6)
  let atY := matTVecMulNtt aHat yHat
  let u0 := polyAdd (invNtt atY.1) e1.1
  let u1 := polyAdd (invNtt atY.2.1) e1.2.1
  let u2 := polyAdd (invNtt atY.2.2) e1.2.2
  let mu := decompressPoly 1 (byteDecode 1 m)
  let v := polyAdd (polyAdd (invNtt (vec3DotNtt tHat yHat)) e2) mu
  let c1 := byteEncode 10 (compressPoly 10 u0) ++
            byteEncode 10 (compressPoly 10 u1) ++
            byteEncode 10 (compressPoly 10 u2)
  let c2 := byteEncode 4 (compressPoly 4 v)
  c1 ++ c2

/-- FIPS 203 Algorithm 15 (`K-PKE.Decrypt` for ML-KEM-768):
decrypts ciphertext `c` (1088B) using `dkPke` (1152B) into a 32-byte message. -/
def kPkeDecrypt (dkPke c : ByteArray) : ByteArray :=
  let u0 := decompressPoly 10 (byteDecode 10 (c.extract 0 320))
  let u1 := decompressPoly 10 (byteDecode 10 (c.extract 320 640))
  let u2 := decompressPoly 10 (byteDecode 10 (c.extract 640 960))
  let v := decompressPoly 4 (byteDecode 4 (c.extract 960 1088))
  let sHat : Vec3 := (byteDecode 12 (dkPke.extract 0 384),
                      byteDecode 12 (dkPke.extract 384 768),
                      byteDecode 12 (dkPke.extract 768 1152))
  let uHat : Vec3 := (ntt u0, ntt u1, ntt u2)
  let w := polySub v (invNtt (vec3DotNtt sHat uHat))
  byteEncode 1 (compressPoly 1 w)

/-- FIPS 203 Algorithm 16 (`ML-KEM.KeyGen_internal` for ML-KEM-768):
derives `(ek (1184B), dk (2400B))` from 32-byte seeds `(d, z)`. -/
def mlKem768KeyGen (d z : ByteArray) : ByteArray × ByteArray :=
  let (ek, dkPke) := kPkeKeyGen d
  let dk := dkPke ++ ek ++ sha3_256 ek ++ z
  (ek, dk)

/-- FIPS 203 Algorithm 17 (`ML-KEM.Encaps_internal` for ML-KEM-768):
derives `(K (32B), c (1088B))` from encapsulation key `ek` (1184B) and 32-byte randomness `m`. -/
def mlKem768Encaps (ek m : ByteArray) : ByteArray × ByteArray :=
  let g := sha3_512 (m ++ sha3_256 ek)
  let kShared := g.extract 0 32
  let r := g.extract 32 64
  let c := kPkeEncrypt ek m r
  (kShared, c)

/-- FIPS 203 Algorithm 18 (`ML-KEM.Decaps_internal` for ML-KEM-768):
recovers 32-byte shared secret `K` from `(dk, c)` with Fujisaki-Okamoto implicit rejection
`J(z || c) = SHAKE256(z || c, 32)` whenever re-encryption `c' ≠ c`. -/
def mlKem768Decaps (dk c : ByteArray) : ByteArray :=
  let dkPke := dk.extract 0 1152
  let ekPke := dk.extract 1152 2336
  let h := dk.extract 2336 2368
  let z := dk.extract 2368 2400
  let m' := kPkeDecrypt dkPke c
  let g := sha3_512 (m' ++ h)
  let k' := g.extract 0 32
  let r' := g.extract 32 64
  let kBar := shake256 (z ++ c) 32
  let c' := kPkeEncrypt ekPke m' r'
  if c.data == c'.data then k' else kBar

end IxMP.Lattice.MlKem

import IxMP.Hash.Keccak

/-!
# Certified FIPS 204 ML-DSA-44 Post-Quantum Digital Signatures (`IxMP.Lattice.MlDsa`)

Pure core Lean 4 implementation of NIST FIPS 204 ML-DSA-44 (`k = 4, l = 4, η = 2, τ = 39,
γ₁ = 2^17, γ₂ = 95232, β = 78, ω = 80, λ = 128`) built over `IxMP.Hash.Keccak` (`shake128`,
`shake256`):

- **Dilithium prime field `Z_q` (`q = 8380417 = 2^23 - 2^13 + 1`, primitive 512th root
  `ζ = 1753`)**: `dqAdd`, `dqSub`, `dqMul`, `centeredMod`, `Poly256`.
- **FIPS 204 Algorithms 41–42 (Full-split 256-point NTT)**: `ntt`, `invNtt`, `nttMul`.
- **FIPS 204 Rounding & Hint Primitives (Algorithms 35–40)**: `power2Round`, `decompose`,
  `highBits`, `lowBits`, `makeHint`, `useHint`.
- **FIPS 204 Sampling, Packing & ML-DSA-44 (Algorithms 6–8, 20–21, 29–34)**: `sampleInBall`,
  `expandA`, `expandS`, `expandMask`, `mlDsa44KeyGen`, `mlDsa44Sign`, `mlDsa44Verify`.
-/

set_option autoImplicit false

namespace IxMP.Lattice.MlDsa

open IxMP.Hash.Keccak

/-! ## Field `Z_8380417` Constants & Arithmetic -/

/-- ML-DSA modulus `q = 8380417 = 2^23 - 2^13 + 1`. -/
def q : Nat := 8380417

/-- Primitive 512th root of unity `ζ = 1753` modulo `8380417` (`1753^256 ≡ -1 mod q`). -/
def zeta : Nat := 1753

/-- Multiplicative inverse of `256` modulo `8380417` (`256 · 8347681 ≡ 1 mod q`). -/
def inv256 : Nat := 8347681

/-- ML-DSA-44 low-order rounding parameter `γ₁ = 2^17 = 131072`. -/
def gamma1 : Nat := 131072

/-- ML-DSA-44 high-order decomposition parameter `γ₂ = (q - 1) / 88 = 95232`. -/
def gamma2 : Nat := 95232

/-- ML-DSA-44 rejection bound `β = τ · η = 39 · 2 = 78`. -/
def beta : Nat := 78

/-- ML-DSA-44 maximum hint weight `ω = 80`. -/
def omegaMax : Nat := 80

/-- Modular addition in `Z_8380417`. -/
@[inline] def dqAdd (a b : UInt32) : UInt32 :=
  UInt32.ofNat ((a.toNat + b.toNat) % q)

/-- Modular subtraction in `Z_8380417`. -/
@[inline] def dqSub (a b : UInt32) : UInt32 :=
  UInt32.ofNat ((a.toNat % q + q - b.toNat % q) % q)

/-- Modular multiplication in `Z_8380417`. -/
@[inline] def dqMul (a b : UInt32) : UInt32 :=
  UInt32.ofNat ((a.toNat * b.toNat) % q)

/-- Modular negation in `Z_8380417`. -/
@[inline] def dqNeg (a : UInt32) : UInt32 :=
  dqSub 0 a

/-- Centered representative of `r mod q` in `[-(q-1)/2, (q-1)/2]` (`[-4190208, 4190208]`). -/
@[inline] def centeredMod (r : Nat) : Int :=
  let m := r % q
  if m > (q - 1) / 2 then Int.ofNat m - Int.ofNat q else Int.ofNat m

/-- Centered infinity-norm magnitude `|r mod± q|` of a residue `r`. -/
@[inline] def centeredAbs (r : Nat) : Nat :=
  let m := r % q
  if m > (q - 1) / 2 then q - m else m

/-- Modular exponentiation `base^exp mod 8380417` on `Nat`. -/
def dqPowNat (base : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => (base * dqPowNat base n) % q

/-! ## Polynomial Ring `R_q = Z_8380417[X] / (X^256 + 1)` -/

/-- Degree-<256 polynomial over `Z_8380417` stored as a 256-element `Array UInt32`. -/
abbrev Poly256 := Array UInt32

/-- All-zero 256-coefficient polynomial. -/
def polyZero : Poly256 := Array.replicate 256 0

/-- Safe coefficient read (defaulting to `0` out of bounds). -/
@[inline] def polyGet (f : Poly256) (i : Nat) : UInt32 :=
  f[i]?.getD 0

/-- Coefficient-wise polynomial addition in `R_q`. -/
def polyAdd (a b : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun i => dqAdd (polyGet a i.val) (polyGet b i.val)

/-- Coefficient-wise polynomial subtraction in `R_q`. -/
def polySub (a b : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun i => dqSub (polyGet a i.val) (polyGet b i.val)

/-- Scalar multiplication `c · f` in `R_q`. -/
def polyScale (c : UInt32) (f : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun i => dqMul c (polyGet f i.val)

/-- Coefficient-wise negation `-f` in `R_q`. -/
def polyNeg (f : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun i => dqNeg (polyGet f i.val)

private def negacyclicCoeffLoop (a b : Poly256) (k : Nat) : Nat → Nat → Nat → UInt32
  | 0, pos, neg => UInt32.ofNat ((pos % q + q - neg % q) % q)
  | rem + 1, pos, neg =>
    let i := rem
    if i ≤ k then
      let term := (polyGet a i).toNat * (polyGet b (k - i)).toNat
      negacyclicCoeffLoop a b k rem (pos + term) neg
    else
      let term := (polyGet a i).toNat * (polyGet b (256 + k - i)).toNat
      negacyclicCoeffLoop a b k rem pos (neg + term)

/-- Reference schoolbook negacyclic multiplication in `Z_8380417[X] / (X^256 + 1)`. -/
def polyMulNegacyclic (a b : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun k => negacyclicCoeffLoop a b k.val 256 0 0

/-! ## FIPS 204 Algorithms 41–42: Full-Split 256-Point NTT -/

/-- 8-bit bit-reversal `BitRev₈(k)` for `0 ≤ k < 256`. -/
def bitRev8 (k : Nat) : Nat :=
  let b0 := (k &&& 1) <<< 7
  let b1 := ((k >>> 1) &&& 1) <<< 6
  let b2 := ((k >>> 2) &&& 1) <<< 5
  let b3 := ((k >>> 3) &&& 1) <<< 4
  let b4 := ((k >>> 4) &&& 1) <<< 3
  let b5 := ((k >>> 5) &&& 1) <<< 2
  let b6 := ((k >>> 6) &&& 1) <<< 1
  let b7 := (k >>> 7) &&& 1
  b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7

/-- FIPS 204 NTT twiddle table `zetas[k] = 1753^(BitRev₈(k)) mod 8380417` for `0 ≤ k < 256`. -/
def zetas : Array UInt32 :=
  Array.ofFn (n := 256) fun i => UInt32.ofNat (dqPowNat zeta (bitRev8 i.val))

/-- One forward butterfly layer of FIPS 204 Algorithm 41 (`NTT`) at half-block width
`len ∈ {128, 64, 32, 16, 8, 4, 2, 1}`. -/
def nttLayer (len : Nat) (f : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun idx =>
    let blk := idx.val / (2 * len)
    let off := idx.val % (2 * len)
    let z := zetas[128 / len + blk]?.getD 0
    if off < len then
      dqAdd (polyGet f idx.val) (dqMul z (polyGet f (idx.val + len)))
    else
      dqSub (polyGet f (idx.val - len)) (dqMul z (polyGet f idx.val))

/-- FIPS 204 Algorithm 41: full 8-layer forward NTT over `Z_8380417[X]/(X^256 + 1)`. -/
def ntt (f : Poly256) : Poly256 :=
  f |> nttLayer 128 |> nttLayer 64 |> nttLayer 32 |> nttLayer 16
    |> nttLayer 8 |> nttLayer 4 |> nttLayer 2 |> nttLayer 1

/-- One inverse butterfly layer of FIPS 204 Algorithm 42 (`NTT⁻¹`) at half-block width
`len ∈ {1, 2, 4, 8, 16, 32, 64, 128}`. -/
def invNttLayer (len : Nat) (f : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun idx =>
    let m := 128 / len
    let blk := idx.val / (2 * len)
    let off := idx.val % (2 * len)
    let z := zetas[2 * m - 1 - blk]?.getD 0
    if off < len then
      dqAdd (polyGet f idx.val) (polyGet f (idx.val + len))
    else
      dqMul z (dqSub (polyGet f idx.val) (polyGet f (idx.val - len)))

/-- FIPS 204 Algorithm 42: full 8-layer inverse NTT over `Z_8380417[X]/(X^256 + 1)`. -/
def invNtt (f : Poly256) : Poly256 :=
  let raw :=
    f |> invNttLayer 1 |> invNttLayer 2 |> invNttLayer 4 |> invNttLayer 8
      |> invNttLayer 16 |> invNttLayer 32 |> invNttLayer 64 |> invNttLayer 128
  polyScale (UInt32.ofNat inv256) raw

/-- Pointwise NTT multiplication in `Z_8380417^256`. -/
def nttMul (a b : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun i => dqMul (polyGet a i.val) (polyGet b i.val)

/-! ## FIPS 204 Rounding & Hint Primitives (Algorithms 35–40) -/

/-- FIPS 204 Algorithm 35 (`Power2Round`, `d = 13`): decomposes `r mod q` into `(r1, r0)`
with `r1 · 2^13 + r0 = r mod q` and `-4096 < r0 ≤ 4096`. -/
def power2Round (r : Nat) : Nat × Int :=
  let r' := r % q
  let r0Mod := r' % 8192
  if r0Mod > 4096 then
    (r' / 8192 + 1, Int.ofNat r0Mod - 8192)
  else
    (r' / 8192, Int.ofNat r0Mod)

/-- FIPS 204 Algorithm 36 (`Decompose`, `γ₂ = 95232`, `2γ₂ = 190464`): decomposes `r mod q`
into `(r1, r0)` with `r1 ∈ [0, 43]`, `|r0| ≤ γ₂`, and `(r1 · 2γ₂ + r0) mod q = r mod q`. -/
def decompose (r : Nat) : Nat × Int :=
  let r' := r % q
  let twoG2 := 2 * gamma2
  let r0Mod := r' % twoG2
  let r0Init : Int :=
    if r0Mod > gamma2 then Int.ofNat r0Mod - Int.ofNat twoG2 else Int.ofNat r0Mod
  let r1Init : Nat :=
    if r0Mod > gamma2 then r' / twoG2 + 1 else r' / twoG2
  if r1Init == 44 then
    (0, r0Init - 1)
  else
    (r1Init, r0Init)

/-- FIPS 204 Algorithm 37 (`HighBits`): high-order component `r1 ∈ [0, 43]`. -/
@[inline] def highBits (r : Nat) : Nat :=
  (decompose r).1

/-- FIPS 204 Algorithm 38 (`LowBits`): centered low-order component `r0 ∈ [-γ₂, γ₂]`. -/
@[inline] def lowBits (r : Nat) : Int :=
  (decompose r).2

/-- Add signed integer `z` to residue `r` modulo `q = 8380417`. -/
@[inline] def addIntModQ (r : Nat) (z : Int) : Nat :=
  ((Int.ofNat r + z) % Int.ofNat q).toNat

/-- FIPS 204 Algorithm 39 (`MakeHint`): returns `true` iff adding `z` to `r` changes `HighBits`. -/
@[inline] def makeHint (z : Int) (r : Nat) : Bool :=
  highBits r != highBits (addIntModQ r z)

/-- FIPS 204 Algorithm 40 (`UseHint`): recovers `HighBits((r + z) mod q)` from hint `h` and `r`. -/
def useHint (h : Bool) (r : Nat) : Nat :=
  let (r1, r0) := decompose r
  if !h then r1
  else if r0 > 0 then (r1 + 1) % 44
  else (r1 + 43) % 44

/-! ## Generic Bit-Packing & ML-DSA-44 Codecs -/

/-- Pack 256 `w`-bit unsigned integers LSB-first into `32 · w` bytes. -/
def packBits (w : Nat) (f : Poly256) : ByteArray :=
  if w == 0 then ByteArray.empty
  else
    ByteArray.mk <| Array.ofFn (n := 32 * w) fun bi =>
      let base := 8 * bi.val
      let bit (k : Nat) : UInt8 :=
        let g := base + k
        let v := (polyGet f (g / w)).toNat
        UInt8.ofNat (((v >>> (g % w)) &&& 1) <<< k)
      bit 0 ||| bit 1 ||| bit 2 ||| bit 3 |||
      bit 4 ||| bit 5 ||| bit 6 ||| bit 7

private def readBit (bs : ByteArray) (g : Nat) : Nat :=
  let b := if h : g / 8 < bs.size then bs.data[g / 8]'h else 0
  (b.toNat >>> (g % 8)) &&& 1

private def decodeBits (bs : ByteArray) (base : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, j, acc =>
    decodeBits bs base rem (j + 1) (acc ||| (readBit bs (base + j) <<< j))

/-- Unpack `32 · w` bytes LSB-first into 256 `w`-bit unsigned integers. -/
def unpackBits (w : Nat) (bs : ByteArray) : Poly256 :=
  Array.ofFn (n := 256) fun i => UInt32.ofNat (decodeBits bs (i.val * w) w 0 0)

/-- Rank-4 polynomial vector for ML-DSA-44 (`k = l = 4`). -/
abbrev Vec4 := Poly256 × Poly256 × Poly256 × Poly256

/-- Rank-4 × 4 polynomial matrix stored row-major. -/
abbrev Mat4 := Vec4 × Vec4 × Vec4 × Vec4

/-- Rank-4 hint bit-vector (4 arrays of 256 booleans). -/
abbrev HintVec4 := Array Bool × Array Bool × Array Bool × Array Bool

private def mapVec4 (fn : Poly256 → Poly256) (v : Vec4) : Vec4 :=
  (fn v.1, fn v.2.1, fn v.2.2.1, fn v.2.2.2)

private def zipVec4 (fn : Poly256 → Poly256 → Poly256) (u v : Vec4) : Vec4 :=
  (fn u.1 v.1, fn u.2.1 v.2.1, fn u.2.2.1 v.2.2.1, fn u.2.2.2 v.2.2.2)

private def vec4DotNtt (u v : Vec4) : Poly256 :=
  polyAdd
    (polyAdd (nttMul u.1 v.1) (nttMul u.2.1 v.2.1))
    (polyAdd (nttMul u.2.2.1 v.2.2.1) (nttMul u.2.2.2 v.2.2.2))

private def matVecMulNtt (a : Mat4) (s : Vec4) : Vec4 :=
  (vec4DotNtt a.1 s, vec4DotNtt a.2.1 s, vec4DotNtt a.2.2.1 s, vec4DotNtt a.2.2.2 s)

/-- Pack a `t₁` polynomial (10 bits/coeff, 320 bytes). -/
def packT1Poly (p : Poly256) : ByteArray := packBits 10 p
private def unpackT1Poly (bs : ByteArray) : Poly256 := unpackBits 10 bs

/-- Pack an `η = 2` secret polynomial (`2 - c`, 3 bits/coeff, 96 bytes). -/
def packEtaPoly (p : Poly256) : ByteArray :=
  let mapped := Array.ofFn (n := 256) fun i =>
    let c := centeredMod (polyGet p i.val).toNat
    UInt32.ofNat (2 - c).toNat
  packBits 3 mapped

private def unpackEtaPoly (bs : ByteArray) : Poly256 :=
  let raw := unpackBits 3 bs
  Array.ofFn (n := 256) fun i =>
    UInt32.ofNat ((2 + q - (polyGet raw i.val).toNat % q) % q)

/-- Pack a `t₀` polynomial (`2^12 - c`, 13 bits/coeff, 416 bytes). -/
def packT0Poly (p : Poly256) : ByteArray :=
  let mapped := Array.ofFn (n := 256) fun i =>
    let c := centeredMod (polyGet p i.val).toNat
    UInt32.ofNat (4096 - c).toNat
  packBits 13 mapped

private def unpackT0Poly (bs : ByteArray) : Poly256 :=
  let raw := unpackBits 13 bs
  Array.ofFn (n := 256) fun i =>
    UInt32.ofNat ((4096 + q - (polyGet raw i.val).toNat % q) % q)

/-- Pack a `z` response polynomial (`γ₁ - c`, 18 bits/coeff, 576 bytes). -/
def packZPoly (p : Poly256) : ByteArray :=
  let mapped := Array.ofFn (n := 256) fun i =>
    let c := centeredMod (polyGet p i.val).toNat
    UInt32.ofNat (Int.ofNat gamma1 - c).toNat
  packBits 18 mapped

private def unpackZPoly (bs : ByteArray) : Poly256 :=
  let raw := unpackBits 18 bs
  Array.ofFn (n := 256) fun i =>
    UInt32.ofNat ((gamma1 + q - (polyGet raw i.val).toNat % q) % q)

private def packW1Poly (p : Poly256) : ByteArray := packBits 6 p

/-- Pack all 4 polynomials of a rank-4 vector sequentially. -/
def packVec4 (packOne : Poly256 → ByteArray) (v : Vec4) : ByteArray :=
  packOne v.1 ++ packOne v.2.1 ++ packOne v.2.2.1 ++ packOne v.2.2.2

/-- Unpack 4 packed `z` polynomials (2304 bytes = 4 × 576B) for ML-DSA-44. -/
def unpackZVec (bs : ByteArray) : Vec4 :=
  (unpackZPoly (bs.extract 0 576),
   unpackZPoly (bs.extract 576 1152),
   unpackZPoly (bs.extract 1152 1728),
   unpackZPoly (bs.extract 1728 2304))

private def unpackT1Vec (bs : ByteArray) : Vec4 :=
  (unpackT1Poly (bs.extract 0 320),
   unpackT1Poly (bs.extract 320 640),
   unpackT1Poly (bs.extract 640 960),
   unpackT1Poly (bs.extract 960 1280))

private def unpackEtaVec (bs : ByteArray) : Vec4 :=
  (unpackEtaPoly (bs.extract 0 96),
   unpackEtaPoly (bs.extract 96 192),
   unpackEtaPoly (bs.extract 192 288),
   unpackEtaPoly (bs.extract 288 384))

private def unpackT0Vec (bs : ByteArray) : Vec4 :=
  (unpackT0Poly (bs.extract 0 416),
   unpackT0Poly (bs.extract 416 832),
   unpackT0Poly (bs.extract 832 1248),
   unpackT0Poly (bs.extract 1248 1664))

/-! ## Hint Vector Packing & Unpacking (FIPS 204 Algorithms 20 & 21) -/

private def collectHintsLoop (h : Array Bool) : Nat → Nat → Array UInt8 → Array UInt8
  | 0, _, acc => acc
  | rem + 1, j, acc =>
    let acc' := if h[j]?.getD false then acc.push (UInt8.ofNat j) else acc
    collectHintsLoop h rem (j + 1) acc'

/-- FIPS 204 Algorithm 20 (`HintBitPack` for `ω = 80, k = 4`, 84 bytes). -/
def hintBitPack (hv : HintVec4) : ByteArray :=
  let a0 := collectHintsLoop hv.1 256 0 #[]
  let c0 := a0.size
  let a1 := collectHintsLoop hv.2.1 256 0 a0
  let c1 := a1.size
  let a2 := collectHintsLoop hv.2.2.1 256 0 a1
  let c2 := a2.size
  let a3 := collectHintsLoop hv.2.2.2 256 0 a2
  let c3 := a3.size
  ByteArray.mk <| Array.ofFn (n := 84) fun i =>
    if i.val < 80 then a3[i.val]?.getD 0
    else if i.val == 80 then UInt8.ofNat c0
    else if i.val == 81 then UInt8.ofNat c1
    else if i.val == 82 then UInt8.ofNat c2
    else UInt8.ofNat c3

private def unpackOneHintLoop (bs : ByteArray) (stop : Nat) :
    Nat → Nat → Nat → Bool → Array Bool → Option (Array Bool)
  | 0, _, _, _, acc => some acc
  | rem + 1, idx, prev, hasPrev, acc =>
    if idx ≥ stop then some acc
    else
      let v := (bs.data[idx]?.getD 0).toNat
      if hasPrev && v ≤ prev then none
      else
        let acc' := if hlt : v < acc.size then acc.set v true hlt else acc
        unpackOneHintLoop bs stop rem (idx + 1) v true acc'

private def checkZeroTail (bs : ByteArray) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, idx =>
    if (bs.data[idx]?.getD 0) != 0 then false
    else checkZeroTail bs rem (idx + 1)

/-- FIPS 204 Algorithm 21 (`HintBitUnpack` for `ω = 80, k = 4`) with strict canonicality checks. -/
def hintBitUnpack (bs : ByteArray) : Option HintVec4 :=
  if bs.size != 84 then none
  else
    let e0 := (bs.data[80]?.getD 0).toNat
    let e1 := (bs.data[81]?.getD 0).toNat
    let e2 := (bs.data[82]?.getD 0).toNat
    let e3 := (bs.data[83]?.getD 0).toNat
    if e0 > e1 || e1 > e2 || e2 > e3 || e3 > omegaMax then none
    else if !checkZeroTail bs (omegaMax - e3) e3 then none
    else
      let init := Array.replicate 256 false
      match unpackOneHintLoop bs e0 e0 0 0 false init,
            unpackOneHintLoop bs e1 (e1 - e0) e0 0 false init,
            unpackOneHintLoop bs e2 (e2 - e1) e1 0 false init,
            unpackOneHintLoop bs e3 (e3 - e2) e2 0 false init with
      | some h0, some h1, some h2, some h3 => some (h0, h1, h2, h3)
      | _, _, _, _ => none

/-! ## FIPS 204 Sampling (`SampleInBall`, `ExpandA`, `ExpandS`, `ExpandMask`) -/

private def sampleInBallLoop (stream : ByteArray) (signBits : UInt64) :
    Nat → Nat → Nat → Nat → Poly256 → Poly256
  | 0, _, _, _, c => c
  | fuel + 1, step, i, pos, c =>
    if i ≥ 256 then c
    else
      let j := (stream.data[pos]?.getD 0).toNat
      if j > i then
        sampleInBallLoop stream signBits fuel step i (pos + 1) c
      else
        let ci := polyGet c j
        let signBit := ((signBits >>> UInt64.ofNat step) &&& 1)
        let cj : UInt32 := if signBit == 1 then UInt32.ofNat (q - 1) else 1
        let c1 := if hi : i < c.size then c.set i ci hi else c
        let c2 := if hj : j < c1.size then c1.set j cj hj else c1
        sampleInBallLoop stream signBits fuel (step + 1) (i + 1) (pos + 1) c2

private def readLeU64 (bs : ByteArray) : UInt64 :=
  let b (k : Nat) : UInt64 := (bs.data[k]?.getD 0).toUInt64 <<< UInt64.ofNat (8 * k)
  b 0 ||| b 1 ||| b 2 ||| b 3 ||| b 4 ||| b 5 ||| b 6 ||| b 7

/-- FIPS 204 Algorithm 29 (`SampleInBall`, `τ = 39`): samples a challenge polynomial
`c ∈ {-1, 0, 1}^256` with Hamming weight 39 from 32-byte seed `cTilde`. -/
def sampleInBall (cTilde : ByteArray) : Poly256 :=
  let stream := shake256 cTilde 272
  let signs := readLeU64 stream
  sampleInBallLoop stream signs 256 0 217 8 polyZero

private def rejNTTBlockLoop (blk : Array UInt8) : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, acc => acc
  | rem + 1, off, acc =>
    if acc.size ≥ 256 then acc
    else
      let b0 := (blk[off]?.getD 0).toNat
      let b1 := (blk[off + 1]?.getD 0).toNat
      let b2 := ((blk[off + 2]?.getD 0) &&& 0x7F).toNat
      let z := b0 + 256 * b1 + 65536 * b2
      let acc' := if z < q then acc.push (UInt32.ofNat z) else acc
      rejNTTBlockLoop blk rem (off + 3) acc'

private def rejNTTStateLoop : Nat → KeccakState → Array UInt32 → Array UInt32
  | 0, _, acc => acc
  | fuel + 1, st, acc =>
    if acc.size ≥ 256 then acc
    else
      let blk := squeezeBlockBytes st 168
      let acc' := rejNTTBlockLoop blk 56 0 acc
      if acc'.size ≥ 256 then acc'
      else rejNTTStateLoop fuel (keccakF1600 st) acc'

/-- FIPS 204 Algorithm 30 (`RejNTTPoly`): rejection-sample a uniform NTT polynomial from
`SHAKE128(ρ || col || row)`. -/
def rejNTTPoly (seed34 : ByteArray) : Poly256 :=
  let st := keccakAbsorb 168 (pad101 168 0x1F seed34)
  let raw := rejNTTStateLoop 64 st #[]
  Array.ofFn (n := 256) fun i => raw[i.val]?.getD 0

private def rejEtaBlockLoop (blk : Array UInt8) : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, acc => acc
  | rem + 1, off, acc =>
    if acc.size ≥ 256 then acc
    else
      let b := (blk[off]?.getD 0).toNat
      let z0 := b &&& 0x0F
      let z1 := b >>> 4
      let acc1 :=
        if z0 < 15 then acc.push (UInt32.ofNat ((2 + q - z0 % 5) % q)) else acc
      let acc2 :=
        if acc1.size < 256 && z1 < 15 then
          acc1.push (UInt32.ofNat ((2 + q - z1 % 5) % q))
        else acc1
      rejEtaBlockLoop blk rem (off + 1) acc2

private def rejEtaStateLoop : Nat → KeccakState → Array UInt32 → Array UInt32
  | 0, _, acc => acc
  | fuel + 1, st, acc =>
    if acc.size ≥ 256 then acc
    else
      let blk := squeezeBlockBytes st 136
      let acc' := rejEtaBlockLoop blk 136 0 acc
      if acc'.size ≥ 256 then acc'
      else rejEtaStateLoop fuel (keccakF1600 st) acc'

/-- FIPS 204 Algorithm 31 (`RejBoundedPoly`, `η = 2`): sample a secret polynomial with
coefficients in `[-2, 2]` from `SHAKE256(ρ' || le16(nonce))`. -/
def rejBoundedPoly (seed66 : ByteArray) : Poly256 :=
  let st := keccakAbsorb 136 (pad101 136 0x1F seed66)
  let raw := rejEtaStateLoop 64 st #[]
  Array.ofFn (n := 256) fun i => raw[i.val]?.getD 0

private def pushLe16 (bs : ByteArray) (n : Nat) : ByteArray :=
  (bs.push (UInt8.ofNat (n % 256))).push (UInt8.ofNat ((n / 256) % 256))

/-- FIPS 204 Algorithm 32 (`ExpandA` for `k = l = 4`): expand `4 × 4` NTT matrix `Â`. -/
def expandA (rho : ByteArray) : Mat4 :=
  let row (r : UInt8) : Vec4 :=
    (rejNTTPoly ((rho.push 0).push r),
     rejNTTPoly ((rho.push 1).push r),
     rejNTTPoly ((rho.push 2).push r),
     rejNTTPoly ((rho.push 3).push r))
  (row 0, row 1, row 2, row 3)

/-- FIPS 204 Algorithm 33 (`ExpandS` for `k = l = 4, η = 2`): expand `(s₁, s₂)`. -/
def expandS (rhoPrime : ByteArray) : Vec4 × Vec4 :=
  let s1 : Vec4 :=
    (rejBoundedPoly (pushLe16 rhoPrime 0), rejBoundedPoly (pushLe16 rhoPrime 1),
     rejBoundedPoly (pushLe16 rhoPrime 2), rejBoundedPoly (pushLe16 rhoPrime 3))
  let s2 : Vec4 :=
    (rejBoundedPoly (pushLe16 rhoPrime 4), rejBoundedPoly (pushLe16 rhoPrime 5),
     rejBoundedPoly (pushLe16 rhoPrime 6), rejBoundedPoly (pushLe16 rhoPrime 7))
  (s1, s2)

/-- FIPS 204 Algorithm 34 (`ExpandMask` for `l = 4, γ₁ = 2^17`): expand masking vector `y`. -/
def expandMask (rhoPrime2 : ByteArray) (kappa : Nat) : Vec4 :=
  (unpackZPoly (shake256 (pushLe16 rhoPrime2 kappa) 576),
   unpackZPoly (shake256 (pushLe16 rhoPrime2 (kappa + 1)) 576),
   unpackZPoly (shake256 (pushLe16 rhoPrime2 (kappa + 2)) 576),
   unpackZPoly (shake256 (pushLe16 rhoPrime2 (kappa + 3)) 576))

/-! ## Norm, Rounding & Hint Vector Helpers -/

private def polyNormLtLoop (f : Poly256) (bound : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if centeredAbs (polyGet f rem).toNat ≥ bound then false
    else polyNormLtLoop f bound rem

/-- Check `‖f‖∞ < bound` in centered representation mod `q`. -/
def polyNormLt (f : Poly256) (bound : Nat) : Bool :=
  polyNormLtLoop f bound 256

/-- Check `‖v‖∞ < bound` across all 4 polynomials of `v`. -/
def vec4NormLt (v : Vec4) (bound : Nat) : Bool :=
  polyNormLt v.1 bound && polyNormLt v.2.1 bound &&
  polyNormLt v.2.2.1 bound && polyNormLt v.2.2.2 bound

private def lowBitsNormLtLoop (f : Poly256) (bound : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    if (lowBits (polyGet f rem).toNat).natAbs ≥ bound then false
    else lowBitsNormLtLoop f bound rem

private def vec4LowBitsNormLt (v : Vec4) (bound : Nat) : Bool :=
  lowBitsNormLtLoop v.1 bound 256 && lowBitsNormLtLoop v.2.1 bound 256 &&
  lowBitsNormLtLoop v.2.2.1 bound 256 && lowBitsNormLtLoop v.2.2.2 bound 256

private def power2RoundPoly (p : Poly256) : Poly256 × Poly256 :=
  let t1 := Array.ofFn (n := 256) fun i => UInt32.ofNat (power2Round (polyGet p i.val).toNat).1
  let t0 := Array.ofFn (n := 256) fun i =>
    let r0 := (power2Round (polyGet p i.val).toNat).2
    UInt32.ofNat (addIntModQ 0 r0)
  (t1, t0)

private def highBitsPoly (p : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun i => UInt32.ofNat (highBits (polyGet p i.val).toNat)

private def makeHintPoly (zPoly rPoly : Poly256) : Array Bool :=
  Array.ofFn (n := 256) fun i =>
    makeHint (centeredMod (polyGet zPoly i.val).toNat) (polyGet rPoly i.val).toNat

private def makeHintVec (zVec rVec : Vec4) : HintVec4 :=
  (makeHintPoly zVec.1 rVec.1, makeHintPoly zVec.2.1 rVec.2.1,
   makeHintPoly zVec.2.2.1 rVec.2.2.1, makeHintPoly zVec.2.2.2 rVec.2.2.2)

private def countHintsLoop (h : Array Bool) : Nat → Nat → Nat
  | 0, acc => acc
  | rem + 1, acc => countHintsLoop h rem (if h[rem]?.getD false then acc + 1 else acc)

private def hintWeight (hv : HintVec4) : Nat :=
  countHintsLoop hv.1 256 0 + countHintsLoop hv.2.1 256 0 +
  countHintsLoop hv.2.2.1 256 0 + countHintsLoop hv.2.2.2 256 0

private def useHintPoly (h : Array Bool) (rPoly : Poly256) : Poly256 :=
  Array.ofFn (n := 256) fun i =>
    UInt32.ofNat (useHint (h[i.val]?.getD false) (polyGet rPoly i.val).toNat)

private def useHintVec (hv : HintVec4) (rVec : Vec4) : Vec4 :=
  (useHintPoly hv.1 rVec.1, useHintPoly hv.2.1 rVec.2.1,
   useHintPoly hv.2.2.1 rVec.2.2.1, useHintPoly hv.2.2.2 rVec.2.2.2)

/-! ## FIPS 204 ML-DSA-44 KeyGen, Sign & Verify (Algorithms 6, 7, 8) -/

/-- FIPS 204 Algorithm 6 (`ML-DSA.KeyGen_internal` for ML-DSA-44):
derives `(pk (1312B), sk (2560B))` from 32-byte seed `xi`. -/
def mlDsa44KeyGen (xi : ByteArray) : ByteArray × ByteArray :=
  let h := shake256 ((xi.push 4).push 4) 128
  let rho := h.extract 0 32
  let rhoPrime := h.extract 32 96
  let kSeed := h.extract 96 128
  let aHat := expandA rho
  let (s1, s2) := expandS rhoPrime
  let as1 := mapVec4 invNtt (matVecMulNtt aHat (mapVec4 ntt s1))
  let t := zipVec4 polyAdd as1 s2
  let (t1_0, t0_0) := power2RoundPoly t.1
  let (t1_1, t0_1) := power2RoundPoly t.2.1
  let (t1_2, t0_2) := power2RoundPoly t.2.2.1
  let (t1_3, t0_3) := power2RoundPoly t.2.2.2
  let t1 : Vec4 := (t1_0, t1_1, t1_2, t1_3)
  let t0 : Vec4 := (t0_0, t0_1, t0_2, t0_3)
  let pk := rho ++ packVec4 packT1Poly t1
  let tr := shake256 pk 64
  let sk := rho ++ kSeed ++ tr ++
            packVec4 packEtaPoly s1 ++ packVec4 packEtaPoly s2 ++ packVec4 packT0Poly t0
  (pk, sk)

/-- Rejection-sampling signing loop for ML-DSA-44. -/
def signRejectionLoop (aHat : Mat4) (s1Hat s2Hat t0Hat : Vec4)
    (mu rhoPrime2 : ByteArray) : Nat → Nat → ByteArray
  | 0, _ => ByteArray.mk (Array.replicate 2420 0)
  | fuel + 1, kappa =>
    let y := expandMask rhoPrime2 kappa
    let w := mapVec4 invNtt (matVecMulNtt aHat (mapVec4 ntt y))
    let w1 := mapVec4 highBitsPoly w
    let cTilde := shake256 (mu ++ packVec4 packW1Poly w1) 32
    let cHat := ntt (sampleInBall cTilde)
    let cs1 := mapVec4 (fun s => invNtt (nttMul cHat s)) s1Hat
    let cs2 := mapVec4 (fun s => invNtt (nttMul cHat s)) s2Hat
    let z := zipVec4 polyAdd y cs1
    let wMinusCs2 := zipVec4 polySub w cs2
    if !vec4NormLt z (gamma1 - beta) || !vec4LowBitsNormLt wMinusCs2 (gamma2 - beta) then
      signRejectionLoop aHat s1Hat s2Hat t0Hat mu rhoPrime2 fuel (kappa + 4)
    else
      let ct0 := mapVec4 (fun t => invNtt (nttMul cHat t)) t0Hat
      let hv := makeHintVec (mapVec4 polyNeg ct0) (zipVec4 polyAdd wMinusCs2 ct0)
      if !vec4NormLt ct0 gamma2 || hintWeight hv > omegaMax then
        signRejectionLoop aHat s1Hat s2Hat t0Hat mu rhoPrime2 fuel (kappa + 4)
      else
        cTilde ++ packVec4 packZPoly z ++ hintBitPack hv

/-- FIPS 204 Algorithm 7 (`ML-DSA.Sign_internal` for ML-DSA-44):
produces a 2420-byte signature over `msg` using `sk` (2560B) and 32-byte `rnd`
(set `rnd = 0^32` for deterministic signing). -/
def mlDsa44Sign (sk msg rnd : ByteArray) : ByteArray :=
  let rho := sk.extract 0 32
  let kSeed := sk.extract 32 64
  let tr := sk.extract 64 128
  let s1 := unpackEtaVec (sk.extract 128 512)
  let s2 := unpackEtaVec (sk.extract 512 896)
  let t0 := unpackT0Vec (sk.extract 896 2560)
  let s1Hat := mapVec4 ntt s1
  let s2Hat := mapVec4 ntt s2
  let t0Hat := mapVec4 ntt t0
  let aHat := expandA rho
  let mu := shake256 (tr ++ msg) 64
  let rhoPrime2 := shake256 (kSeed ++ rnd ++ mu) 64
  signRejectionLoop aHat s1Hat s2Hat t0Hat mu rhoPrime2 256 0

/-- FIPS 204 Algorithm 8 (`ML-DSA.Verify_internal` for ML-DSA-44):
checks key/signature sizes (`1312B / 2420B`), strict `‖z‖∞ < γ₁ - β`, canonical hint packing
with weight `≤ ω`, and challenge hash reconstruction `c̃' == c̃`. -/
def mlDsa44Verify (pk msg sig : ByteArray) : Bool :=
  if pk.size != 1312 || sig.size != 2420 then
    false
  else
    let z := unpackZVec (sig.extract 32 2336)
    if !vec4NormLt z (gamma1 - beta) then
      false
    else
      match hintBitUnpack (sig.extract 2336 2420) with
      | none => false
      | some hv =>
        let rho := pk.extract 0 32
        let t1 := unpackT1Vec (pk.extract 32 1312)
        let cTilde := sig.extract 0 32
        let aHat := expandA rho
        let tr := shake256 pk 64
        let mu := shake256 (tr ++ msg) 64
        let cHat := ntt (sampleInBall cTilde)
        let az := matVecMulNtt aHat (mapVec4 ntt z)
        let t1Scaled := mapVec4 (fun p => ntt (polyScale 8192 p)) t1
        let ct1 := mapVec4 (fun p => nttMul cHat p) t1Scaled
        let wApprox := mapVec4 invNtt (zipVec4 polySub az ct1)
        let w1 := useHintVec hv wApprox
        let cTilde' := shake256 (mu ++ packVec4 packW1Poly w1) 32
        cTilde'.data == cTilde.data

end IxMP.Lattice.MlDsa

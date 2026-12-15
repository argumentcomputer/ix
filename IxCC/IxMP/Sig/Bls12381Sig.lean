import IxMP.Hash.Sha2
import IxMP.Pairing.KzgGroth16

/-!
# Certified HKDF-SHA256, `expand_message_xmd` & IETF BLS12-381 Aggregate Signatures

Implements:
- **RFC 5869 HKDF-SHA256**: `hkdfExtract`, `hkdfExpand`, `hkdfSha256`.
- **IETF BLS KeyGen (`draft-irtf-cfrg-bls-signature` §2.3 / EIP-2333)**: `blsKeyGen`.
- **RFC 9380 §5.3.1 `expand_message_xmd` (SHA-256)**: `expandMessageXmd`.
- **BLS12-381 Minimal-Pubkey-Size Signatures (`pk ∈ G₁`, `sig ∈ G₂`)**: `blsSkToPk`,
  `hashToScalar`, `hashToScalarG2`, `blsSign`, `blsVerify`, `blsVerifyMultiPairing`.
- **BLS Aggregate Signatures**: `blsAggregate`, `blsAggregatePk`, `blsFastAggregateVerify`
  (same-message multi-signer aggregation), and `blsAggregateVerify` (distinct-message
  multi-pairing verification).
-/

set_option autoImplicit false

namespace IxMP.Sig.Bls12381Sig

open IxMP.Fixed
open IxMP.Hash.Sha2
open IxMP.Field.Bls12381
open IxMP.Curve.Bls12381
open IxMP.Pairing.Bls12381

/-! ## ByteArray & Integer Codec Helpers -/

/-- Read byte `i` from `bs`, returning `0` if out of bounds. -/
@[inline] def getByteD (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs.data[i]'h else 0

/-- Append `rem` zero bytes onto `out`. -/
def pushZeros : Nat → ByteArray → ByteArray
  | 0, out => out
  | k + 1, out => pushZeros k (out.push 0)

/-- Append `rem` bytes of `src` starting at index `j` onto `out`. -/
def pushBytesChunk (src : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | rem + 1, j, out => pushBytesChunk src rem (j + 1) (out.push (getByteD src j))

/-- Extract the first `k` bytes of `bs` transparently. -/
def takeBytes (bs : ByteArray) (k : Nat) : ByteArray :=
  pushBytesChunk bs k 0 (ByteArray.emptyWithCapacity k)

/-- Bitwise XOR of two 32-byte arrays (`j = 0..31`). -/
def xorBytesLoop (a b : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | rem + 1, i, out =>
    xorBytesLoop a b rem (i + 1) (out.push (getByteD a i ^^^ getByteD b i))

/-- Bitwise XOR of two 32-byte arrays. -/
def xorBytes32 (a b : ByteArray) : ByteArray :=
  xorBytesLoop a b 32 0 (ByteArray.emptyWithCapacity 32)

/-- RFC 8017 / RFC 9380 `OS2IP`: decode a big-endian `ByteArray` into a `Nat`. -/
def os2ipLoop (bs : ByteArray) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, i, acc => os2ipLoop bs rem (i + 1) (acc * 256 + (getByteD bs i).toNat)

/-- Decode a big-endian `ByteArray` into a `Nat`. -/
def os2ip (bs : ByteArray) : Nat :=
  os2ipLoop bs bs.size 0 0

/-- Append `I2OSP(n, 2)` (2 big-endian bytes) onto `out`. -/
@[inline] def pushBE16 (out : ByteArray) (n : Nat) : ByteArray :=
  (out.push (UInt8.ofNat (n / 256))).push (UInt8.ofNat (n % 256))

/-! ## RFC 5869 HKDF-SHA256 -/

/-- RFC 5869 §2.2 `HKDF-Extract(salt, IKM)` using HMAC-SHA256 (32-byte PRK). -/
def hkdfExtract (salt ikm : ByteArray) : ByteArray :=
  let s :=
    if salt.size == 0 then pushZeros 32 (ByteArray.emptyWithCapacity 32)
    else salt
  hmacSha256 s ikm

/-- Pure 0-indexed HKDF-Expand block recurrence: `hkdfBlock prk info k = T(k + 1)`. -/
def hkdfBlock (prk info : ByteArray) : Nat → ByteArray
  | 0 => hmacSha256 prk ((ByteArray.empty ++ info).push 1)
  | k + 1 => hmacSha256 prk ((hkdfBlock prk info k ++ info).push (UInt8.ofNat (k + 2)))

/-- Iterative HKDF-Expand block loop threading `prevT = T(blkIdx)` for linear complexity. -/
def hkdfExpandBlocks (prk info : ByteArray) (totalLen : Nat) :
    Nat → Nat → ByteArray → ByteArray → ByteArray
  | 0, _, _, out => out
  | rem + 1, blkIdx, prevT, out =>
    let curT := hmacSha256 prk ((prevT ++ info).push (UInt8.ofNat (blkIdx + 1)))
    let off := blkIdx * 32
    let chunk := min 32 (totalLen - off)
    let out' := pushBytesChunk curT chunk 0 out
    hkdfExpandBlocks prk info totalLen rem (blkIdx + 1) curT out'

/-- RFC 5869 §2.3 `HKDF-Expand(PRK, info, L)` using HMAC-SHA256 (`L` bytes, `L ≤ 255 × 32`). -/
def hkdfExpand (prk info : ByteArray) (len : Nat) : ByteArray :=
  let numBlocks := (len + 31) / 32
  hkdfExpandBlocks prk info len numBlocks 0 ByteArray.empty (ByteArray.emptyWithCapacity len)

/-- Combined RFC 5869 `HKDF-SHA256(salt, IKM, info, L)` returning `L` bytes. -/
def hkdfSha256 (salt ikm info : ByteArray) (len : Nat) : ByteArray :=
  hkdfExpand (hkdfExtract salt ikm) info len

/-! ## IETF BLS KeyGen (`draft-irtf-cfrg-bls-signature` §2.3 / EIP-2333) -/

/-- Standard initial salt string for BLS12-381 key generation. -/
def blsKeyGenSalt : ByteArray :=
  "BLS-SIG-KEYGEN-SALT-".toUTF8

/-- Fuel-bounded IETF BLS `KeyGen` retry loop (`salt ← SHA-256(salt)` until `SK ≠ 0`). -/
def blsKeyGenLoop (ikm keyInfo : ByteArray) : Nat → ByteArray → Nat
  | 0, _ => 0
  | fuel + 1, salt =>
    let salt' := sha256 salt
    let prk := hkdfExtract salt' (ikm.push 0)
    let okm := hkdfExpand prk (pushBE16 keyInfo 48) 48
    let sk := os2ip okm % bls12381OrderR
    if sk == 0 then blsKeyGenLoop ikm keyInfo fuel salt' else sk

/-- IETF BLS12-381 `KeyGen(IKM, key_info)` returning a canonical scalar `< r`. -/
def blsKeyGen (ikm keyInfo : ByteArray) : Nat :=
  blsKeyGenLoop ikm keyInfo 16 blsKeyGenSalt

/-! ## RFC 9380 §5.3.1 `expand_message_xmd` (SHA-256) -/

/-- RFC 9380 §5.3.3 `DST_prime`: hashes oversized DSTs (`> 255` bytes) with `"H2C-OVERSIZE-DST-"`
and appends 1-byte length `I2OSP(|DST'|, 1)`. -/
def xmdDstPrime (dst : ByteArray) : ByteArray :=
  let d :=
    if dst.size > 255 then sha256 ("H2C-OVERSIZE-DST-".toUTF8 ++ dst)
    else dst
  d.push (UInt8.ofNat d.size)

/-- Emit `rem` remaining 32-byte XMD blocks (`b₂, b₃, …`) after `b₁`. -/
def xmdBlocksLoop (b0 dstPrime : ByteArray) (totalLen : Nat) :
    Nat → Nat → ByteArray → ByteArray → ByteArray
  | 0, _, _, out => out
  | rem + 1, blkIdx, prevB, out =>
    let curB := sha256 ((xorBytes32 b0 prevB).push (UInt8.ofNat (blkIdx + 1)) ++ dstPrime)
    let off := blkIdx * 32
    let chunk := min 32 (totalLen - off)
    let out' := pushBytesChunk curB chunk 0 out
    xmdBlocksLoop b0 dstPrime totalLen rem (blkIdx + 1) curB out'

/-- RFC 9380 §5.3.1 `expand_message_xmd(msg, DST, len_in_bytes)` using SHA-256. -/
def expandMessageXmd (msg dst : ByteArray) (lenInBytes : Nat) : ByteArray :=
  if lenInBytes == 0 then
    ByteArray.empty
  else
    let dstPrime := xmdDstPrime dst
    let zPad := pushZeros 64 (ByteArray.emptyWithCapacity 64)
    let msgPrime := (pushBE16 (zPad ++ msg) lenInBytes).push 0 ++ dstPrime
    let b0 := sha256 msgPrime
    let b1 := sha256 (b0.push 1 ++ dstPrime)
    let chunk0 := min 32 lenInBytes
    let out0 := pushBytesChunk b1 chunk0 0 (ByteArray.emptyWithCapacity lenInBytes)
    let ell := (lenInBytes + 31) / 32
    xmdBlocksLoop b0 dstPrime lenInBytes (ell - 1) 1 b1 out0

/-! ## BLS12-381 Minimal-Pubkey-Size Signatures & Aggregate Verification -/

/-- Standard BLS12-381 G2 domain separation tag for basic / augmented / PoP schemes. -/
def blsDefaultDst : ByteArray :=
  "BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_NUL_".toUTF8

/-- Check whether a projective `G1` point represents the point at infinity (`Z = 0`). -/
@[inline] def g1IsZero (P : G1Proj) : Bool :=
  P.z == Fq.zero

/-- Derive the BLS12-381 `G₁` public key `[sk]G₁` from a secret scalar `sk`. -/
def blsSkToPk (sk : Nat) : G1Proj :=
  G1Proj.scalarMul (frToU256 sk) g1Generator

/-- Hash `(dst, msg)` into a canonical scalar in `Fr = ℤ_r` using RFC 9380 `expand_message_xmd`. -/
def hashToScalar (dst msg : ByteArray) : Nat :=
  os2ip (expandMessageXmd msg dst 48) % bls12381OrderR

/-- Deterministic canonical hash-to-`G₂`: `[hashToScalar dst msg]G₂`. -/
def hashToScalarG2 (dst msg : ByteArray) : G2Proj :=
  G2Proj.scalarMul (frToU256 (hashToScalar dst msg)) g2Generator

/-- Sign `msg` under domain separation tag `dst` with secret scalar `sk`: `σ = [sk]H(msg) ∈ G₂`. -/
def blsSign (sk : Nat) (dst msg : ByteArray) : G2Proj :=
  G2Proj.scalarMul (frToU256 sk) (hashToScalarG2 dst msg)

/-- Two-pairing BLS signature verification: `pk ≠ O ∧ e(pk, H(msg)) == e(G₁, sig)`. -/
def blsVerify (pk : G1Proj) (dst msg : ByteArray) (sig : G2Proj) : Bool :=
  if g1IsZero pk then false
  else pairing pk (hashToScalarG2 dst msg) == pairing g1Generator sig

/-- Single-final-exponentiation BLS signature verification:
`pk ≠ O ∧ finalExp(millerLoop(pk, H(msg)) · millerLoop(-G₁, sig)) == 1`. -/
def blsVerifyMultiPairing (pk : G1Proj) (dst msg : ByteArray) (sig : G2Proj) : Bool :=
  if g1IsZero pk then false
  else
    let prod := Fq12.mul (millerLoop pk (hashToScalarG2 dst msg))
      (millerLoop (G1Proj.neg g1Generator) sig)
    finalExp prod == Fq12.one

/-- Aggregate a list of `G₂` BLS signatures by projective group addition `∑ sigᵢ`. -/
def blsAggregate : List G2Proj → G2Proj
  | [] => G2Proj.zero
  | s :: rest => G2Proj.add s (blsAggregate rest)

/-- Aggregate a list of `G₁` BLS public keys by projective group addition `∑ pkᵢ`. -/
def blsAggregatePk : List G1Proj → G1Proj
  | [] => G1Proj.zero
  | pk :: rest => G1Proj.add pk (blsAggregatePk rest)

/-- Return `true` if any `G₁` public key in `pks` is the point at infinity (`Z = 0`). -/
def anyG1Zero : List G1Proj → Bool
  | [] => false
  | pk :: rest => g1IsZero pk || anyG1Zero rest

/-- Same-message multi-signer aggregate verification (`FastAggregateVerify`):
rejects empty key lists and any identity public key, then verifies the aggregated public key
against `aggSig` with a single final exponentiation. -/
def blsFastAggregateVerify (pks : List G1Proj) (dst msg : ByteArray) (aggSig : G2Proj) : Bool :=
  match pks with
  | [] => false
  | _ =>
    if anyG1Zero pks then false
    else blsVerifyMultiPairing (blsAggregatePk pks) dst msg aggSig

/-- Accumulate `∏ millerLoop(pkᵢ, H(mᵢ))` over a list of `(pk, msg)` pairs. -/
def blsAggregateMillerLoop (dst : ByteArray) : List (G1Proj × ByteArray) → Fq12 → Fq12
  | [], acc => acc
  | (pk, msg) :: rest, acc =>
    blsAggregateMillerLoop dst rest (Fq12.mul acc (millerLoop pk (hashToScalarG2 dst msg)))

/-- Distinct-message multi-pairing aggregate verification (`AggregateVerify`):
rejects empty pair lists and any identity public key, then checks
`finalExp(millerLoop(-G₁, aggSig) · ∏ millerLoop(pkᵢ, H(mᵢ))) == 1`. -/
def blsAggregateVerify (pairs : List (G1Proj × ByteArray)) (dst : ByteArray)
    (aggSig : G2Proj) : Bool :=
  match pairs with
  | [] => false
  | _ =>
    if anyG1Zero (pairs.map Prod.fst) then false
    else
      let acc := blsAggregateMillerLoop dst pairs (millerLoop (G1Proj.neg g1Generator) aggSig)
      finalExp acc == Fq12.one

/-- Sum of scalars in `Fr = ℤ_r`. -/
def frSum : List Nat → Nat
  | [] => 0
  | x :: xs => frAdd x (frSum xs)

end IxMP.Sig.Bls12381Sig

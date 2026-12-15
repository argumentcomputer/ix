/-!
# Certified FIPS 180-4 SHA-256, SHA-512 & RFC 4231 HMAC (`IxMP.Hash.Sha2`)

Pure core Lean 4 implementations of standard NIST FIPS 180-4 SHA-256 and SHA-512 cryptographic
hash functions and RFC 2104 / RFC 4231 HMAC-SHA256 and HMAC-SHA512 over `ByteArray`:

- **Nothing-up-my-sleeve FIPS 180-4 constants**: derived directly from integer square roots and
  cube roots of the first 8 and 80 primes (`sha256Init`, `sha256K`, `sha512Init`, `sha512K`).
- **SHA-256**: flat 8-word `Sha256State`, `sha256Pad`, `sha256Compress`, `sha256CompressBlock`,
  `sha256Encode`, `sha256`.
- **SHA-512**: flat 8-word `Sha512State`, `sha512Pad`, `sha512Compress`, `sha512CompressBlock`,
  `sha512Encode`, `sha512`.
- **HMAC**: `hmacCore`, `hmacSha256`, `hmacSha512`.
-/

set_option autoImplicit false

namespace IxMP.Hash.Sha2

/-! ## Shared Byte & Constant Generation Primitives -/

/-- Big-endian byte `idx ∈ {0..3}` of a 32-bit word (`idx = 0` is the MSB). -/
@[inline] def u32BeByte (v : UInt32) (idx : Nat) : UInt8 :=
  (v >>> ((3 - idx) * 8).toUInt32).toUInt8

/-- Big-endian byte `idx ∈ {0..7}` of a 64-bit word (`idx = 0` is the MSB). -/
@[inline] def u64BeByte (v : UInt64) (idx : Nat) : UInt8 :=
  (v >>> ((7 - idx) * 8).toUInt64).toUInt8

/-- Read byte `idx` from `bs`, returning `0` if out of bounds. -/
@[inline] def byteAt (bs : ByteArray) (idx : Nat) : UInt8 :=
  if h : idx < bs.size then bs.data[idx]'h else 0

/-- Read a big-endian `UInt32` from `bs` at byte offset `off`. -/
@[inline] def readBeU32 (bs : ByteArray) (off : Nat) : UInt32 :=
  ((byteAt bs off).toUInt32 <<< 24) |||
  ((byteAt bs (off + 1)).toUInt32 <<< 16) |||
  ((byteAt bs (off + 2)).toUInt32 <<< 8) |||
  (byteAt bs (off + 3)).toUInt32

/-- Read a big-endian `UInt64` from `bs` at byte offset `off`. -/
@[inline] def readBeU64 (bs : ByteArray) (off : Nat) : UInt64 :=
  ((byteAt bs off).toUInt64 <<< 56) |||
  ((byteAt bs (off + 1)).toUInt64 <<< 48) |||
  ((byteAt bs (off + 2)).toUInt64 <<< 40) |||
  ((byteAt bs (off + 3)).toUInt64 <<< 32) |||
  ((byteAt bs (off + 4)).toUInt64 <<< 24) |||
  ((byteAt bs (off + 5)).toUInt64 <<< 16) |||
  ((byteAt bs (off + 6)).toUInt64 <<< 8) |||
  (byteAt bs (off + 7)).toUInt64

/-- Extract a fixed-size block of `blockSize` bytes from `bs` starting at byte offset `off`. -/
def extractBlock (blockSize : Nat) (bs : ByteArray) (off : Nat) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := blockSize) fun i =>
    if h : off + i.val < bs.size then bs.data[off + i.val]'h else 0

/-- Split `bs` into `bs.size / blockSize` fixed-size blocks of length `blockSize`. -/
def splitBlocks (blockSize : Nat) (bs : ByteArray) : List ByteArray :=
  (List.range (bs.size / blockSize)).map fun b =>
    extractBlock blockSize bs (b * blockSize)

private def isqrtBits (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | b + 1, acc =>
    let cand := acc + (1 <<< b)
    if cand * cand ≤ n then isqrtBits n b cand else isqrtBits n b acc

private def icbrtBits (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | b + 1, acc =>
    let cand := acc + (1 <<< b)
    if cand * cand * cand ≤ n then icbrtBits n b cand else icbrtBits n b acc

private def isPrimeLoop (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeLoop n fuel (d + 1)

private def isPrime (n : Nat) : Bool :=
  decide (2 ≤ n) && isPrimeLoop n n 2

private def firstPrimesLoop (need : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | fuel + 1, cand, acc =>
    if acc.size == need then acc
    else if isPrime cand then firstPrimesLoop need fuel (cand + 1) (acc.push cand)
    else firstPrimesLoop need fuel (cand + 1) acc

private def firstPrimes (need : Nat) : Array Nat :=
  firstPrimesLoop need 500 2 #[]

private def fracSqrt32 (p : Nat) : UInt32 :=
  (isqrtBits (p <<< 64) 36 0).toUInt32

private def fracCbrt32 (p : Nat) : UInt32 :=
  (icbrtBits (p <<< 96) 36 0).toUInt32

private def fracSqrt64 (p : Nat) : UInt64 :=
  (isqrtBits (p <<< 128) 68 0).toUInt64

private def fracCbrt64 (p : Nat) : UInt64 :=
  (icbrtBits (p <<< 192) 68 0).toUInt64

/-! ## FIPS 180-4 SHA-256 -/

/-- Flat 8-word internal chaining state of SHA-256. -/
structure Sha256State where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  h5 : UInt32
  h6 : UInt32
  h7 : UInt32
  deriving DecidableEq, Repr, BEq

/-- FIPS 180-4 §5.3.3 SHA-256 initial hash values (fractional parts of `√p` for first 8 primes). -/
def sha256Init : Sha256State :=
  { h0 := fracSqrt32 2
    h1 := fracSqrt32 3
    h2 := fracSqrt32 5
    h3 := fracSqrt32 7
    h4 := fracSqrt32 11
    h5 := fracSqrt32 13
    h6 := fracSqrt32 17
    h7 := fracSqrt32 19 }

/-- FIPS 180-4 §4.2.2 SHA-256 round constants (fractional parts of `p^(1/3)` for 64 primes). -/
def sha256K : Array UInt32 :=
  (firstPrimes 64).map fracCbrt32

@[inline] def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] def ch32 (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

@[inline] def maj32 (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

@[inline] def bigSigma0_32 (x : UInt32) : UInt32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

@[inline] def bigSigma1_32 (x : UInt32) : UInt32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

@[inline] def smallSigma0_32 (x : UInt32) : UInt32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

@[inline] def smallSigma1_32 (x : UInt32) : UInt32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

/-- Exact FIPS 180-4 SHA-256 padded byte length (`0 < len'`, `len' % 64 = 0`). -/
def sha256PadLen (len : Nat) : Nat :=
  let rem := (len + 9) % 64
  let zeros := if rem == 0 then 0 else 64 - rem
  len + 1 + zeros + 8

/-- FIPS 180-4 §5.1.1 SHA-256 padding: appends `0x80`, zero bytes to `56 mod 64`, and the
64-bit big-endian message bit length. -/
def sha256Pad (msg : ByteArray) : ByteArray :=
  let len := msg.size
  let total := sha256PadLen len
  let bitLen : UInt64 := UInt64.ofNat (len * 8)
  ByteArray.mk <| Array.ofFn (n := total) fun i =>
    if h : i.val < len then
      msg.data[i.val]'h
    else if i.val == len then
      0x80
    else if i.val < total - 8 then
      0x00
    else
      u64BeByte bitLen (i.val - (total - 8))

private def sha256ExpandLoop : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, w => w
  | rem + 1, t, w =>
    let w2 := w[t - 2]?.getD 0
    let w7 := w[t - 7]?.getD 0
    let w15 := w[t - 15]?.getD 0
    let w16 := w[t - 16]?.getD 0
    let wt := smallSigma1_32 w2 + w7 + smallSigma0_32 w15 + w16
    sha256ExpandLoop rem (t + 1) (w.push wt)

private def sha256Schedule (block : ByteArray) (off : Nat) : Array UInt32 :=
  let w16 := Array.ofFn (n := 16) fun i => readBeU32 block (off + 4 * i.val)
  sha256ExpandLoop 48 16 w16

private def sha256RoundLoop (w : Array UInt32) : Nat → Nat → Sha256State → Sha256State
  | 0, _, s => s
  | rem + 1, t, s =>
    let kt := sha256K[t]?.getD 0
    let wt := w[t]?.getD 0
    let t1 := s.h7 + bigSigma1_32 s.h4 + ch32 s.h4 s.h5 s.h6 + kt + wt
    let t2 := bigSigma0_32 s.h0 + maj32 s.h0 s.h1 s.h2
    let s' : Sha256State :=
      { h0 := t1 + t2
        h1 := s.h0
        h2 := s.h1
        h3 := s.h2
        h4 := s.h3 + t1
        h5 := s.h4
        h6 := s.h5
        h7 := s.h6 }
    sha256RoundLoop w rem (t + 1) s'

/-- FIPS 180-4 §6.2.2 SHA-256 compression function on one 64-byte block at offset `off`. -/
def sha256Compress (st : Sha256State) (block : ByteArray) (off : Nat) : Sha256State :=
  let w := sha256Schedule block off
  let r := sha256RoundLoop w 64 0 st
  { h0 := st.h0 + r.h0
    h1 := st.h1 + r.h1
    h2 := st.h2 + r.h2
    h3 := st.h3 + r.h3
    h4 := st.h4 + r.h4
    h5 := st.h5 + r.h5
    h6 := st.h6 + r.h6
    h7 := st.h7 + r.h7 }

/-- Standalone SHA-256 block compression function for a 64-byte block. -/
def sha256CompressBlock (st : Sha256State) (blk : ByteArray) : Sha256State :=
  sha256Compress st blk 0

/-- Serialize `Sha256State` to a 32-byte big-endian digest. -/
def sha256Encode (st : Sha256State) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := 32) fun i =>
    let w := match i.val / 4 with
      | 0 => st.h0 | 1 => st.h1 | 2 => st.h2 | 3 => st.h3
      | 4 => st.h4 | 5 => st.h5 | 6 => st.h6 | _ => st.h7
    u32BeByte w (i.val % 4)

/-- FIPS 180-4 SHA-256 hash function returning a 32-byte big-endian digest. -/
def sha256 (msg : ByteArray) : ByteArray :=
  let blocks := splitBlocks 64 (sha256Pad msg)
  sha256Encode (blocks.foldl sha256CompressBlock sha256Init)

/-! ## FIPS 180-4 SHA-512 -/

/-- Flat 8-word internal chaining state of SHA-512. -/
structure Sha512State where
  h0 : UInt64
  h1 : UInt64
  h2 : UInt64
  h3 : UInt64
  h4 : UInt64
  h5 : UInt64
  h6 : UInt64
  h7 : UInt64
  deriving DecidableEq, Repr, BEq

/-- FIPS 180-4 §5.3.5 SHA-512 initial hash values (fractional parts of `√p` for first 8 primes). -/
def sha512Init : Sha512State :=
  { h0 := fracSqrt64 2
    h1 := fracSqrt64 3
    h2 := fracSqrt64 5
    h3 := fracSqrt64 7
    h4 := fracSqrt64 11
    h5 := fracSqrt64 13
    h6 := fracSqrt64 17
    h7 := fracSqrt64 19 }

/-- FIPS 180-4 §4.2.3 SHA-512 round constants (fractional parts of `p^(1/3)` for 80 primes). -/
def sha512K : Array UInt64 :=
  (firstPrimes 80).map fracCbrt64

@[inline] def rotr64 (x n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

@[inline] def ch64 (x y z : UInt64) : UInt64 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

@[inline] def maj64 (x y z : UInt64) : UInt64 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

@[inline] def bigSigma0_64 (x : UInt64) : UInt64 :=
  rotr64 x 28 ^^^ rotr64 x 34 ^^^ rotr64 x 39

@[inline] def bigSigma1_64 (x : UInt64) : UInt64 :=
  rotr64 x 14 ^^^ rotr64 x 18 ^^^ rotr64 x 41

@[inline] def smallSigma0_64 (x : UInt64) : UInt64 :=
  rotr64 x 1 ^^^ rotr64 x 8 ^^^ (x >>> 7)

@[inline] def smallSigma1_64 (x : UInt64) : UInt64 :=
  rotr64 x 19 ^^^ rotr64 x 61 ^^^ (x >>> 6)

/-- Exact FIPS 180-4 SHA-512 padded byte length (`0 < len'`, `len' % 128 = 0`). -/
def sha512PadLen (len : Nat) : Nat :=
  let rem := (len + 17) % 128
  let zeros := if rem == 0 then 0 else 128 - rem
  len + 1 + zeros + 16

/-- FIPS 180-4 §5.1.2 SHA-512 padding: appends `0x80`, zero bytes to `112 mod 128`, and the
128-bit big-endian message bit length. -/
def sha512Pad (msg : ByteArray) : ByteArray :=
  let len := msg.size
  let total := sha512PadLen len
  let bitLenHi : UInt64 := UInt64.ofNat (len >>> 61)
  let bitLenLo : UInt64 := UInt64.ofNat (len * 8)
  ByteArray.mk <| Array.ofFn (n := total) fun i =>
    if h : i.val < len then
      msg.data[i.val]'h
    else if i.val == len then
      0x80
    else if i.val < total - 16 then
      0x00
    else if i.val < total - 8 then
      u64BeByte bitLenHi (i.val - (total - 16))
    else
      u64BeByte bitLenLo (i.val - (total - 8))

private def sha512ExpandLoop : Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, w => w
  | rem + 1, t, w =>
    let w2 := w[t - 2]?.getD 0
    let w7 := w[t - 7]?.getD 0
    let w15 := w[t - 15]?.getD 0
    let w16 := w[t - 16]?.getD 0
    let wt := smallSigma1_64 w2 + w7 + smallSigma0_64 w15 + w16
    sha512ExpandLoop rem (t + 1) (w.push wt)

private def sha512Schedule (block : ByteArray) (off : Nat) : Array UInt64 :=
  let w16 := Array.ofFn (n := 16) fun i => readBeU64 block (off + 8 * i.val)
  sha512ExpandLoop 64 16 w16

private def sha512RoundLoop (w : Array UInt64) : Nat → Nat → Sha512State → Sha512State
  | 0, _, s => s
  | rem + 1, t, s =>
    let kt := sha512K[t]?.getD 0
    let wt := w[t]?.getD 0
    let t1 := s.h7 + bigSigma1_64 s.h4 + ch64 s.h4 s.h5 s.h6 + kt + wt
    let t2 := bigSigma0_64 s.h0 + maj64 s.h0 s.h1 s.h2
    let s' : Sha512State :=
      { h0 := t1 + t2
        h1 := s.h0
        h2 := s.h1
        h3 := s.h2
        h4 := s.h3 + t1
        h5 := s.h4
        h6 := s.h5
        h7 := s.h6 }
    sha512RoundLoop w rem (t + 1) s'

/-- FIPS 180-4 §6.4.2 SHA-512 compression function on one 128-byte block at offset `off`. -/
def sha512Compress (st : Sha512State) (block : ByteArray) (off : Nat) : Sha512State :=
  let w := sha512Schedule block off
  let r := sha512RoundLoop w 80 0 st
  { h0 := st.h0 + r.h0
    h1 := st.h1 + r.h1
    h2 := st.h2 + r.h2
    h3 := st.h3 + r.h3
    h4 := st.h4 + r.h4
    h5 := st.h5 + r.h5
    h6 := st.h6 + r.h6
    h7 := st.h7 + r.h7 }

/-- Standalone SHA-512 block compression function for a 128-byte block. -/
def sha512CompressBlock (st : Sha512State) (blk : ByteArray) : Sha512State :=
  sha512Compress st blk 0

/-- Serialize `Sha512State` to a 64-byte big-endian digest. -/
def sha512Encode (st : Sha512State) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := 64) fun i =>
    let w := match i.val / 8 with
      | 0 => st.h0 | 1 => st.h1 | 2 => st.h2 | 3 => st.h3
      | 4 => st.h4 | 5 => st.h5 | 6 => st.h6 | _ => st.h7
    u64BeByte w (i.val % 8)

/-- FIPS 180-4 SHA-512 hash function returning a 64-byte big-endian digest. -/
def sha512 (msg : ByteArray) : ByteArray :=
  let blocks := splitBlocks 128 (sha512Pad msg)
  sha512Encode (blocks.foldl sha512CompressBlock sha512Init)

/-! ## RFC 2104 / RFC 4231 HMAC-SHA256 & HMAC-SHA512 -/

/-- Generic RFC 2104 HMAC construction parameterized by underlying hash and block size. -/
def hmacCore (hash : ByteArray → ByteArray) (blockSize : Nat) (key msg : ByteArray) : ByteArray :=
  let k0 := if blockSize < key.size then hash key else key
  let iPad := ByteArray.mk <| Array.ofFn (n := blockSize) fun i =>
    (if h : i.val < k0.size then k0.data[i.val]'h else 0) ^^^ 0x36
  let oPad := ByteArray.mk <| Array.ofFn (n := blockSize) fun i =>
    (if h : i.val < k0.size then k0.data[i.val]'h else 0) ^^^ 0x5c
  hash (oPad ++ hash (iPad ++ msg))

/-- RFC 4231 HMAC-SHA256 returning a 32-byte MAC. -/
def hmacSha256 (key msg : ByteArray) : ByteArray :=
  hmacCore sha256 64 key msg

/-- RFC 4231 HMAC-SHA512 returning a 64-byte MAC. -/
def hmacSha512 (key msg : ByteArray) : ByteArray :=
  hmacCore sha512 128 key msg

end IxMP.Hash.Sha2

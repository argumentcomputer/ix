/-!
# Certified FIPS 197 AES-128/256 and NIST SP 800-38D AES-GCM AEAD (`IxMP.Cipher.AesGcm`)

Pure-Lean constant-time implementation of:
- **Rijndael `GF(2^8)` field (`x^8 + x^4 + x^3 + x + 1 = 0x11b`)**: branchless `xtime`,
  `gf256Mul`, Fermat `gf256Inv` (`a^254`), algebraic affine `sboxByte` and `invSboxByte`.
- **FIPS 197 AES-128 & AES-256 block cipher**: flat 16-byte `AesBlock`, `subBytes`/`invSubBytes`,
  `shiftRows`/`invShiftRows`, `mixColumns`/`invMixColumns`, `addRoundKey`, `aes128ExpandKey`,
  `aes256ExpandKey`, `aesEncryptBlock`, and `aesDecryptBlock`.
- **NIST SP 800-38D `GF(2^128)` GHASH & AES-GCM AEAD**: branchless `gf128Add`/`gf128Mul`
  (`x^128 + x^7 + x^2 + x + 1`, `R = 0xE100000000000000`), `ghash`, `inc32`, `gctr`,
  constant-time `ctBytesEq`, `aesGcmEncrypt`, and `aesGcmDecrypt`.
-/

set_option autoImplicit false

namespace IxMP.Cipher.AesGcm

/-! ## Rijndael `GF(2^8)` Field (`x^8 + x^4 + x^3 + x + 1`) and Algebraic S-Box -/

/-- Branchless multiplication by `x` (`0x02`) in `GF(2^8)` modulo `x^8 + x^4 + x^3 + x + 1`. -/
@[inline] def xtime (x : UInt8) : UInt8 :=
  let hi := (x >>> 7) &&& 1
  let mask : UInt8 := 0 - hi
  (x <<< 1) ^^^ (0x1b &&& mask)

/-- Unrolled branchless constant-time multiplication in `GF(2^8)` modulo `0x11b`. -/
def gf256Mul (a b : UInt8) : UInt8 :=
  let r0 : UInt8 := a &&& ((0 : UInt8) - (b &&& 1))
  let a1 := xtime a
  let r1 := r0 ^^^ (a1 &&& ((0 : UInt8) - ((b >>> 1) &&& 1)))
  let a2 := xtime a1
  let r2 := r1 ^^^ (a2 &&& ((0 : UInt8) - ((b >>> 2) &&& 1)))
  let a3 := xtime a2
  let r3 := r2 ^^^ (a3 &&& ((0 : UInt8) - ((b >>> 3) &&& 1)))
  let a4 := xtime a3
  let r4 := r3 ^^^ (a4 &&& ((0 : UInt8) - ((b >>> 4) &&& 1)))
  let a5 := xtime a4
  let r5 := r4 ^^^ (a5 &&& ((0 : UInt8) - ((b >>> 5) &&& 1)))
  let a6 := xtime a5
  let r6 := r5 ^^^ (a6 &&& ((0 : UInt8) - ((b >>> 6) &&& 1)))
  let a7 := xtime a6
  r6 ^^^ (a7 &&& ((0 : UInt8) - ((b >>> 7) &&& 1)))

/-- Multiplicative inverse in `GF(2^8)` via Fermat's Little Theorem `a^254` (`gf256Inv 0 = 0`). -/
def gf256Inv (a : UInt8) : UInt8 :=
  let a2 := gf256Mul a a
  let a4 := gf256Mul a2 a2
  let a8 := gf256Mul a4 a4
  let a16 := gf256Mul a8 a8
  let a32 := gf256Mul a16 a16
  let a64 := gf256Mul a32 a32
  let a128 := gf256Mul a64 a64
  gf256Mul (gf256Mul (gf256Mul (gf256Mul (gf256Mul (gf256Mul a2 a4) a8) a16) a32) a64) a128

/-- Circular left rotation of an 8-bit byte by `k` bits (`1 ≤ k ≤ 7`). -/
@[inline] def rotl8 (v k : UInt8) : UInt8 :=
  (v <<< k) ||| (v >>> (8 - k))

/-- FIPS 197 §5.1.1 affine transformation over `GF(2)^8`. -/
@[inline] def sboxAffine (y : UInt8) : UInt8 :=
  y ^^^ rotl8 y 1 ^^^ rotl8 y 2 ^^^ rotl8 y 3 ^^^ rotl8 y 4 ^^^ 0x63

/-- FIPS 197 §5.3.2 inverse affine transformation over `GF(2)^8`. -/
@[inline] def invSboxAffine (y : UInt8) : UInt8 :=
  rotl8 y 1 ^^^ rotl8 y 3 ^^^ rotl8 y 6 ^^^ 0x05

/-- FIPS 197 AES S-box derived algebraically from `gf256Inv` and `sboxAffine`. -/
def sboxByte (x : UInt8) : UInt8 :=
  sboxAffine (gf256Inv x)

/-- FIPS 197 AES inverse S-box derived algebraically from `invSboxAffine` and `gf256Inv`. -/
def invSboxByte (x : UInt8) : UInt8 :=
  gf256Inv (invSboxAffine x)

/-- Fast constant-time `GF(2^8)` fixed-constant multipliers for `MixColumns`/`InvMixColumns`. -/
@[inline] def mul2 (x : UInt8) : UInt8 := xtime x
@[inline] def mul3 (x : UInt8) : UInt8 := xtime x ^^^ x
@[inline] def mul9 (x : UInt8) : UInt8 := xtime (xtime (xtime x)) ^^^ x
@[inline] def mul11 (x : UInt8) : UInt8 := xtime (xtime (xtime x)) ^^^ xtime x ^^^ x
@[inline] def mul13 (x : UInt8) : UInt8 := xtime (xtime (xtime x)) ^^^ xtime (xtime x) ^^^ x
@[inline] def mul14 (x : UInt8) : UInt8 :=
  xtime (xtime (xtime x)) ^^^ xtime (xtime x) ^^^ xtime x

/-! ## FIPS 197 AES-128 and AES-256 Block Cipher -/

/-- 16-byte AES state block in FIPS 197 column-major order (`b_{r + 4c}` = row `r`, col `c`). -/
structure AesBlock where
  b0 : UInt8
  b1 : UInt8
  b2 : UInt8
  b3 : UInt8
  b4 : UInt8
  b5 : UInt8
  b6 : UInt8
  b7 : UInt8
  b8 : UInt8
  b9 : UInt8
  b10 : UInt8
  b11 : UInt8
  b12 : UInt8
  b13 : UInt8
  b14 : UInt8
  b15 : UInt8
  deriving Repr, DecidableEq, BEq

def AesBlock.zero : AesBlock :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Read byte `i` from `bs`, returning `0` if out of bounds. -/
@[inline] def getByteD (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs.data[i]'h else 0

/-- Load a 16-byte `AesBlock` from `bs` starting at offset `off` (zero-padded past end). -/
def bytesToAesBlock (bs : ByteArray) (off : Nat) : AesBlock :=
  ⟨getByteD bs off, getByteD bs (off + 1), getByteD bs (off + 2), getByteD bs (off + 3),
   getByteD bs (off + 4), getByteD bs (off + 5), getByteD bs (off + 6), getByteD bs (off + 7),
   getByteD bs (off + 8), getByteD bs (off + 9), getByteD bs (off + 10), getByteD bs (off + 11),
   getByteD bs (off + 12), getByteD bs (off + 13), getByteD bs (off + 14), getByteD bs (off + 15)⟩

/-- Append all 16 bytes of an `AesBlock` onto an `Array UInt8`. -/
def pushAesBlock (arr : Array UInt8) (s : AesBlock) : Array UInt8 :=
  arr.push s.b0 |>.push s.b1 |>.push s.b2 |>.push s.b3
    |>.push s.b4 |>.push s.b5 |>.push s.b6 |>.push s.b7
    |>.push s.b8 |>.push s.b9 |>.push s.b10 |>.push s.b11
    |>.push s.b12 |>.push s.b13 |>.push s.b14 |>.push s.b15

/-- Serialize an `AesBlock` into a 16-byte `ByteArray`. -/
def aesBlockToBytes (s : AesBlock) : ByteArray :=
  ByteArray.mk (pushAesBlock (Array.mkEmpty 16) s)

/-- FIPS 197 §5.1.4 `AddRoundKey` (bitwise XOR of state and 16-byte round key). -/
def addRoundKey (s k : AesBlock) : AesBlock :=
  ⟨s.b0 ^^^ k.b0, s.b1 ^^^ k.b1, s.b2 ^^^ k.b2, s.b3 ^^^ k.b3,
   s.b4 ^^^ k.b4, s.b5 ^^^ k.b5, s.b6 ^^^ k.b6, s.b7 ^^^ k.b7,
   s.b8 ^^^ k.b8, s.b9 ^^^ k.b9, s.b10 ^^^ k.b10, s.b11 ^^^ k.b11,
   s.b12 ^^^ k.b12, s.b13 ^^^ k.b13, s.b14 ^^^ k.b14, s.b15 ^^^ k.b15⟩

/-- FIPS 197 §5.1.1 `SubBytes`. -/
def subBytes (s : AesBlock) : AesBlock :=
  ⟨sboxByte s.b0, sboxByte s.b1, sboxByte s.b2, sboxByte s.b3,
   sboxByte s.b4, sboxByte s.b5, sboxByte s.b6, sboxByte s.b7,
   sboxByte s.b8, sboxByte s.b9, sboxByte s.b10, sboxByte s.b11,
   sboxByte s.b12, sboxByte s.b13, sboxByte s.b14, sboxByte s.b15⟩

/-- FIPS 197 §5.3.2 `InvSubBytes`. -/
def invSubBytes (s : AesBlock) : AesBlock :=
  ⟨invSboxByte s.b0, invSboxByte s.b1, invSboxByte s.b2, invSboxByte s.b3,
   invSboxByte s.b4, invSboxByte s.b5, invSboxByte s.b6, invSboxByte s.b7,
   invSboxByte s.b8, invSboxByte s.b9, invSboxByte s.b10, invSboxByte s.b11,
   invSboxByte s.b12, invSboxByte s.b13, invSboxByte s.b14, invSboxByte s.b15⟩

/-- FIPS 197 §5.1.2 `ShiftRows`. -/
def shiftRows (s : AesBlock) : AesBlock :=
  ⟨s.b0, s.b5, s.b10, s.b15,
   s.b4, s.b9, s.b14, s.b3,
   s.b8, s.b13, s.b2, s.b7,
   s.b12, s.b1, s.b6, s.b11⟩

/-- FIPS 197 §5.3.1 `InvShiftRows`. -/
def invShiftRows (s : AesBlock) : AesBlock :=
  ⟨s.b0, s.b13, s.b10, s.b7,
   s.b4, s.b1, s.b14, s.b11,
   s.b8, s.b5, s.b2, s.b15,
   s.b12, s.b9, s.b6, s.b3⟩

/-- Single-column `MixColumns` MDS linear map over `GF(2^8)`. -/
@[inline] def mixCol (c0 c1 c2 c3 : UInt8) : UInt8 × UInt8 × UInt8 × UInt8 :=
  (mul2 c0 ^^^ mul3 c1 ^^^ c2 ^^^ c3,
   c0 ^^^ mul2 c1 ^^^ mul3 c2 ^^^ c3,
   c0 ^^^ c1 ^^^ mul2 c2 ^^^ mul3 c3,
   mul3 c0 ^^^ c1 ^^^ c2 ^^^ mul2 c3)

/-- Single-column `InvMixColumns` inverse MDS linear map over `GF(2^8)`. -/
@[inline] def invMixCol (c0 c1 c2 c3 : UInt8) : UInt8 × UInt8 × UInt8 × UInt8 :=
  (mul14 c0 ^^^ mul11 c1 ^^^ mul13 c2 ^^^ mul9 c3,
   mul9 c0 ^^^ mul14 c1 ^^^ mul11 c2 ^^^ mul13 c3,
   mul13 c0 ^^^ mul9 c1 ^^^ mul14 c2 ^^^ mul11 c3,
   mul11 c0 ^^^ mul13 c1 ^^^ mul9 c2 ^^^ mul14 c3)

/-- FIPS 197 §5.1.3 `MixColumns`. -/
def mixColumns (s : AesBlock) : AesBlock :=
  let (a0, a1, a2, a3) := mixCol s.b0 s.b1 s.b2 s.b3
  let (a4, a5, a6, a7) := mixCol s.b4 s.b5 s.b6 s.b7
  let (a8, a9, a10, a11) := mixCol s.b8 s.b9 s.b10 s.b11
  let (a12, a13, a14, a15) := mixCol s.b12 s.b13 s.b14 s.b15
  ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩

/-- FIPS 197 §5.3.3 `InvMixColumns`. -/
def invMixColumns (s : AesBlock) : AesBlock :=
  let (a0, a1, a2, a3) := invMixCol s.b0 s.b1 s.b2 s.b3
  let (a4, a5, a6, a7) := invMixCol s.b4 s.b5 s.b6 s.b7
  let (a8, a9, a10, a11) := invMixCol s.b8 s.b9 s.b10 s.b11
  let (a12, a13, a14, a15) := invMixCol s.b12 s.b13 s.b14 s.b15
  ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩

/-- 4-byte key-schedule word. -/
abbrev AesWord := UInt8 × UInt8 × UInt8 × UInt8

@[inline] def rotWord (w : AesWord) : AesWord := (w.2.1, w.2.2.1, w.2.2.2, w.1)

@[inline] def subWord (w : AesWord) : AesWord :=
  (sboxByte w.1, sboxByte w.2.1, sboxByte w.2.2.1, sboxByte w.2.2.2)

@[inline] def xorWord (a b : AesWord) : AesWord :=
  (a.1 ^^^ b.1, a.2.1 ^^^ b.2.1, a.2.2.1 ^^^ b.2.2.1, a.2.2.2 ^^^ b.2.2.2)

/-- FIPS 197 §5.2 round constant `Rcon[i] = x^(i - 1)` in `GF(2^8)` (`i ≥ 1`). -/
def rcon : Nat → UInt8
  | 0 => 0
  | 1 => 1
  | n + 2 => xtime (rcon (n + 1))

private def readWord (bs : ByteArray) (off : Nat) : AesWord :=
  (getByteD bs off, getByteD bs (off + 1), getByteD bs (off + 2), getByteD bs (off + 3))

private def wordsToBlock (w0 w1 w2 w3 : AesWord) : AesBlock :=
  ⟨w0.1, w0.2.1, w0.2.2.1, w0.2.2.2,
   w1.1, w1.2.1, w1.2.2.1, w1.2.2.2,
   w2.1, w2.2.1, w2.2.2.1, w2.2.2.2,
   w3.1, w3.2.1, w3.2.2.1, w3.2.2.2⟩

private def getWordD (ws : Array AesWord) (i : Nat) : AesWord :=
  if h : i < ws.size then ws[i]'h else (0, 0, 0, 0)

private def expandLoop (nk : Nat) (ws : Array AesWord) (i : Nat) : Nat → Array AesWord
  | 0 => ws
  | fuel + 1 =>
    let prev := getWordD ws (i - 1)
    let temp :=
      if i % nk == 0 then
        xorWord (subWord (rotWord prev)) (rcon (i / nk), 0, 0, 0)
      else if nk == 8 && i % nk == 4 then
        subWord prev
      else
        prev
    let w := xorWord (getWordD ws (i - nk)) temp
    expandLoop nk (ws.push w) (i + 1) fuel

private def packRoundKeys (ws : Array AesWord) (numKeys : Nat) : Array AesBlock :=
  Array.ofFn (n := numKeys) fun r =>
    wordsToBlock (getWordD ws (4 * r.val)) (getWordD ws (4 * r.val + 1))
      (getWordD ws (4 * r.val + 2)) (getWordD ws (4 * r.val + 3))

/-- FIPS 197 §5.2 AES-128 key expansion producing 11 round keys (`Nr = 10`). -/
def aes128ExpandKey (key : ByteArray) : Array AesBlock :=
  let init := #[readWord key 0, readWord key 4, readWord key 8, readWord key 12]
  let ws := expandLoop 4 init 4 40
  packRoundKeys ws 11

/-- FIPS 197 §5.2 AES-256 key expansion producing 15 round keys (`Nr = 14`). -/
def aes256ExpandKey (key : ByteArray) : Array AesBlock :=
  let init := #[readWord key 0, readWord key 4, readWord key 8, readWord key 12,
                readWord key 16, readWord key 20, readWord key 24, readWord key 28]
  let ws := expandLoop 8 init 8 52
  packRoundKeys ws 15

/-- Dispatch AES-128 (16-byte key) or AES-256 (32-byte key) key expansion. -/
def aesExpandKey (key : ByteArray) : Array AesBlock :=
  if key.size == 32 then aes256ExpandKey key else aes128ExpandKey key

@[inline] def getRoundKeyD (rk : Array AesBlock) (r : Nat) : AesBlock :=
  if h : r < rk.size then rk[r]'h else AesBlock.zero

/-- Middle encryption rounds `r, r + 1, ..., r + fuel - 1`. -/
def aesEncMidRounds (rk : Array AesBlock) (s : AesBlock) (r : Nat) : Nat → AesBlock
  | 0 => s
  | fuel + 1 =>
    let s' := addRoundKey (mixColumns (shiftRows (subBytes s))) (getRoundKeyD rk r)
    aesEncMidRounds rk s' (r + 1) fuel

/-- Middle decryption rounds `r, r - 1, ..., r - fuel + 1`. -/
def aesDecMidRounds (rk : Array AesBlock) (s : AesBlock) (r : Nat) : Nat → AesBlock
  | 0 => s
  | fuel + 1 =>
    let s' := invSubBytes (invShiftRows (invMixColumns (addRoundKey s (getRoundKeyD rk r))))
    aesDecMidRounds rk s' (r - 1) fuel

/-- FIPS 197 §5.1 AES block encryption (works for both AES-128 and AES-256 round keys). -/
def aesEncryptBlock (rk : Array AesBlock) (pt : AesBlock) : AesBlock :=
  let nr := rk.size - 1
  let s0 := addRoundKey pt (getRoundKeyD rk 0)
  let sMid := aesEncMidRounds rk s0 1 (nr - 1)
  addRoundKey (shiftRows (subBytes sMid)) (getRoundKeyD rk nr)

/-- FIPS 197 §5.3 AES block decryption (exact inverse of `aesEncryptBlock`). -/
def aesDecryptBlock (rk : Array AesBlock) (ct : AesBlock) : AesBlock :=
  let nr := rk.size - 1
  let sLast := invSubBytes (invShiftRows (addRoundKey ct (getRoundKeyD rk nr)))
  let sMid := aesDecMidRounds rk sLast (nr - 1) (nr - 1)
  addRoundKey sMid (getRoundKeyD rk 0)

/-! ## NIST SP 800-38D `GF(2^128)` GHASH and AES-GCM AEAD -/

/-- 128-bit `GF(2^128)` element in NIST SP 800-38D big-endian bit-reflected layout
(`x^0` at bit 63 of `hi`, `x^127` at bit 0 of `lo`, modulus `x^128 + x^7 + x^2 + x + 1`). -/
structure GhashBlock where
  hi : UInt64
  lo : UInt64
  deriving Repr, DecidableEq, BEq

def GhashBlock.zero : GhashBlock := ⟨0, 0⟩

/-- Addition in `GF(2^128)` (bitwise XOR). -/
@[inline] def gf128Add (a b : GhashBlock) : GhashBlock :=
  ⟨a.hi ^^^ b.hi, a.lo ^^^ b.lo⟩

/-- Extract MSB-first bit `i` (`0 ≤ i < 128`) of `x : GhashBlock` as `0` or `1`. -/
@[inline] def ghashBit (x : GhashBlock) (i : Nat) : UInt64 :=
  if i < 64 then
    (x.hi >>> UInt64.ofNat (63 - i)) &&& 1
  else
    (x.lo >>> UInt64.ofNat (127 - i)) &&& 1

/-- Reduction polynomial constant `R = 0xE100000000000000` (`x^0 + x^1 + x^2 + x^7`). -/
def ghashPolyR : UInt64 := 0xE100000000000000

/-- Constant-time SP 800-38D Algorithm 1 right-shift-and-XOR loop in `GF(2^128)`. -/
def gf128MulLoop (x z v : GhashBlock) (i : Nat) : Nat → GhashBlock
  | 0 => z
  | fuel + 1 =>
    let mask : UInt64 := 0 - ghashBit x i
    let z' : GhashBlock := ⟨z.hi ^^^ (v.hi &&& mask), z.lo ^^^ (v.lo &&& mask)⟩
    let rMask : UInt64 := 0 - (v.lo &&& 1)
    let vLo' := (v.lo >>> 1) ||| (v.hi <<< 63)
    let vHi' := (v.hi >>> 1) ^^^ (ghashPolyR &&& rMask)
    gf128MulLoop x z' ⟨vHi', vLo'⟩ (i + 1) fuel

/-- Constant-time multiplication in `GF(2^128)` per NIST SP 800-38D §6.3. -/
def gf128Mul (x y : GhashBlock) : GhashBlock :=
  gf128MulLoop x GhashBlock.zero y 0 128

private def packBE64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  (b0.toUInt64 <<< 56) ||| (b1.toUInt64 <<< 48) ||| (b2.toUInt64 <<< 40) |||
  (b3.toUInt64 <<< 32) ||| (b4.toUInt64 <<< 24) ||| (b5.toUInt64 <<< 16) |||
  (b6.toUInt64 <<< 8) ||| b7.toUInt64

/-- Convert a 16-byte `AesBlock` to a big-endian `GhashBlock`. -/
def aesBlockToGhash (s : AesBlock) : GhashBlock :=
  ⟨packBE64 s.b0 s.b1 s.b2 s.b3 s.b4 s.b5 s.b6 s.b7,
   packBE64 s.b8 s.b9 s.b10 s.b11 s.b12 s.b13 s.b14 s.b15⟩

/-- Convert a big-endian `GhashBlock` back to a 16-byte `AesBlock`. -/
def ghashBlockToAes (g : GhashBlock) : AesBlock :=
  ⟨UInt8.ofNat ((g.hi >>> 56).toNat), UInt8.ofNat ((g.hi >>> 48).toNat),
   UInt8.ofNat ((g.hi >>> 40).toNat), UInt8.ofNat ((g.hi >>> 32).toNat),
   UInt8.ofNat ((g.hi >>> 24).toNat), UInt8.ofNat ((g.hi >>> 16).toNat),
   UInt8.ofNat ((g.hi >>> 8).toNat), UInt8.ofNat g.hi.toNat,
   UInt8.ofNat ((g.lo >>> 56).toNat), UInt8.ofNat ((g.lo >>> 48).toNat),
   UInt8.ofNat ((g.lo >>> 40).toNat), UInt8.ofNat ((g.lo >>> 32).toNat),
   UInt8.ofNat ((g.lo >>> 24).toNat), UInt8.ofNat ((g.lo >>> 16).toNat),
   UInt8.ofNat ((g.lo >>> 8).toNat), UInt8.ofNat g.lo.toNat⟩

/-- Absorb `numBlocks` 16-byte blocks from `bs` (last block zero-padded) into GHASH state `y`. -/
def ghashBytesLoop (h : GhashBlock) (bs : ByteArray) (y : GhashBlock) (off : Nat) :
    Nat → GhashBlock
  | 0 => y
  | fuel + 1 =>
    let blk := aesBlockToGhash (bytesToAesBlock bs off)
    ghashBytesLoop h bs (gf128Mul (gf128Add y blk) h) (off + 16) fuel

/-- NIST SP 800-38D §6.4 GHASH over arbitrary-length `aad` and `ct` plus 64-bit bit-lengths. -/
def ghash (h : GhashBlock) (aad ct : ByteArray) : GhashBlock :=
  let y1 := ghashBytesLoop h aad GhashBlock.zero 0 ((aad.size + 15) / 16)
  let y2 := ghashBytesLoop h ct y1 0 ((ct.size + 15) / 16)
  let lenBlk : GhashBlock := ⟨UInt64.ofNat (aad.size * 8), UInt64.ofNat (ct.size * 8)⟩
  gf128Mul (gf128Add y2 lenBlk) h

/-- NIST SP 800-38D §6.2 `inc₃₂`: increment the rightmost 32 bits big-endian modulo `2^32`. -/
def inc32 (cb : AesBlock) : AesBlock :=
  let ctr : UInt32 :=
    (cb.b12.toUInt32 <<< 24) ||| (cb.b13.toUInt32 <<< 16) |||
    (cb.b14.toUInt32 <<< 8) ||| cb.b15.toUInt32
  let ctr' := ctr + 1
  { cb with
    b12 := UInt8.ofNat ((ctr' >>> 24).toNat)
    b13 := UInt8.ofNat ((ctr' >>> 16).toNat)
    b14 := UInt8.ofNat ((ctr' >>> 8).toNat)
    b15 := UInt8.ofNat ctr'.toNat }

private def gctrKeystreamLoop (rk : Array AesBlock) (cb : AesBlock) (acc : Array UInt8) :
    Nat → Array UInt8
  | 0 => acc
  | fuel + 1 =>
    let blk := aesEncryptBlock rk cb
    gctrKeystreamLoop rk (inc32 cb) (pushAesBlock acc blk) fuel

/-- Generate `n` bytes of AES-GCTR keystream starting from initial counter block `icb`. -/
def gctrKeystream (rk : Array AesBlock) (icb : AesBlock) (n : Nat) : ByteArray :=
  let full := gctrKeystreamLoop rk icb (Array.mkEmpty (((n + 15) / 16) * 16)) ((n + 15) / 16)
  ByteArray.mk (Array.ofFn (n := n) fun i =>
    if h : i.val < full.size then full[i.val]'h else 0)

/-- NIST SP 800-38D §6.5 `GCTR`: XOR `msg` with the `msg.size`-byte AES-CTR keystream. -/
def gctr (rk : Array AesBlock) (icb : AesBlock) (msg : ByteArray) : ByteArray :=
  let ks := gctrKeystream rk icb msg.size
  ByteArray.mk (Array.ofFn (n := msg.size) fun i =>
    msg.data[i.val]'(i.isLt) ^^^ (if h : i.val < ks.data.size then ks.data[i.val]'h else 0))

/-- Branchless constant-time byte-comparison loop accumulating `diff ||| (a[i] ^^^ b[i])`. -/
def ctBytesEqLoop (a b : ByteArray) : Nat → Nat → UInt8 → UInt8
  | 0, _, diff => diff
  | rem + 1, i, diff =>
    ctBytesEqLoop a b rem (i + 1) (diff ||| (getByteD a i ^^^ getByteD b i))

/-- Constant-time `ByteArray` equality check (zero early exit on mismatching bytes). -/
def ctBytesEq (a b : ByteArray) : Bool :=
  if a.size != b.size then false
  else ctBytesEqLoop a b a.size 0 0 == 0

/-- Compute the NIST SP 800-38D §7.1 initial counter block `J₀` from `H` and `nonce`. -/
def aesGcmJ0 (h : GhashBlock) (nonce : ByteArray) : AesBlock :=
  if nonce.size == 12 then
    ⟨getByteD nonce 0, getByteD nonce 1, getByteD nonce 2, getByteD nonce 3,
     getByteD nonce 4, getByteD nonce 5, getByteD nonce 6, getByteD nonce 7,
     getByteD nonce 8, getByteD nonce 9, getByteD nonce 10, getByteD nonce 11,
     0, 0, 0, 1⟩
  else
    ghashBlockToAes (ghash h ByteArray.empty nonce)

/-- NIST SP 800-38D §7.1 AES-GCM authenticated encryption (AES-128-GCM / AES-256-GCM)
returning `(ciphertext, tag16)`. -/
def aesGcmEncrypt (key nonce aad pt : ByteArray) : ByteArray × ByteArray :=
  let rk := aesExpandKey key
  let h := aesBlockToGhash (aesEncryptBlock rk AesBlock.zero)
  let j0 := aesGcmJ0 h nonce
  let ct := gctr rk (inc32 j0) pt
  let s := ghash h aad ct
  let tag := aesBlockToBytes (addRoundKey (ghashBlockToAes s) (aesEncryptBlock rk j0))
  (ct, tag)

/-- NIST SP 800-38D §7.2 AES-GCM authenticated decryption verifying the 16-byte tag in
constant time before releasing the decrypted plaintext. -/
def aesGcmDecrypt (key nonce aad ct tag : ByteArray) : Option ByteArray :=
  let rk := aesExpandKey key
  let h := aesBlockToGhash (aesEncryptBlock rk AesBlock.zero)
  let j0 := aesGcmJ0 h nonce
  let s := ghash h aad ct
  let expected := aesBlockToBytes (addRoundKey (ghashBlockToAes s) (aesEncryptBlock rk j0))
  if ctBytesEq expected tag then
    some (gctr rk (inc32 j0) ct)
  else
    none

end IxMP.Cipher.AesGcm

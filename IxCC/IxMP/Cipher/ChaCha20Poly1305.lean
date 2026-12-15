import IxMP.Fixed.Ops

/-!
# Certified Constant-Time ChaCha20-Poly1305 AEAD (RFC 8439)

Pure-Lean constant-time implementation of the RFC 8439 authenticated encryption suite:

- **ChaCha20 (§2.1–2.4)**: flat 16-word `ChaChaState`, `rotl32`, `quarterRound`, `doubleRound`,
  20-round `chacha20Block`, and block-batched `chacha20Xor`.
- **Poly1305 (§2.5, `p = 2^130 - 5`)**: RFC 8439 clamping (`clampR`, `clampRU256`), branchless
  limb-folded reduction `reduce130` (`2^130 ≡ 5 mod p`), fast `poly1305Mac`, and pure-`Nat`
  reference polynomial spec `poly1305Spec`.
- **ChaCha20-Poly1305 AEAD (§2.8)**: `poly1305KeyGen`, `aeadMacData`, constant-time `ctBytesEq`,
  `aeadEncrypt`, and `aeadDecrypt`.
-/

set_option autoImplicit false

namespace IxMP.Cipher.ChaCha20Poly1305

open IxMP.Fixed

/-! ## Little-Endian ByteArray Helpers -/

/-- Read byte `i` from `bs`, returning `0` if out of bounds. -/
@[inline] def getByteD (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs.data[i]'h else 0

/-- Decode 4 little-endian bytes at offset `off` into a `UInt32`. -/
@[inline] def readLE32 (bs : ByteArray) (off : Nat) : UInt32 :=
  (getByteD bs off).toUInt32 |||
  ((getByteD bs (off + 1)).toUInt32 <<< 8) |||
  ((getByteD bs (off + 2)).toUInt32 <<< 16) |||
  ((getByteD bs (off + 3)).toUInt32 <<< 24)

/-- Decode 8 little-endian bytes at offset `off` into a `UInt64`. -/
@[inline] def readLE64 (bs : ByteArray) (off : Nat) : UInt64 :=
  (getByteD bs off).toUInt64 |||
  ((getByteD bs (off + 1)).toUInt64 <<< 8) |||
  ((getByteD bs (off + 2)).toUInt64 <<< 16) |||
  ((getByteD bs (off + 3)).toUInt64 <<< 24) |||
  ((getByteD bs (off + 4)).toUInt64 <<< 32) |||
  ((getByteD bs (off + 5)).toUInt64 <<< 40) |||
  ((getByteD bs (off + 6)).toUInt64 <<< 48) |||
  ((getByteD bs (off + 7)).toUInt64 <<< 56)

/-- Append 4 little-endian bytes of `w` onto `out`. -/
@[inline] def pushLE32 (out : ByteArray) (w : UInt32) : ByteArray :=
  let out := out.push w.toUInt8
  let out := out.push (w >>> 8).toUInt8
  let out := out.push (w >>> 16).toUInt8
  out.push (w >>> 24).toUInt8

/-- Append 8 little-endian bytes of `w` onto `out`. -/
@[inline] def pushLE64 (out : ByteArray) (w : UInt64) : ByteArray :=
  let out := out.push w.toUInt8
  let out := out.push (w >>> 8).toUInt8
  let out := out.push (w >>> 16).toUInt8
  let out := out.push (w >>> 24).toUInt8
  let out := out.push (w >>> 32).toUInt8
  let out := out.push (w >>> 40).toUInt8
  let out := out.push (w >>> 48).toUInt8
  out.push (w >>> 56).toUInt8

/-! ## RFC 8439 §2.1–2.4 ChaCha20 -/

/-- Flat 16-word ChaCha20 matrix state (zero `Array` allocation overhead). -/
structure ChaChaState where
  s0 : UInt32
  s1 : UInt32
  s2 : UInt32
  s3 : UInt32
  s4 : UInt32
  s5 : UInt32
  s6 : UInt32
  s7 : UInt32
  s8 : UInt32
  s9 : UInt32
  s10 : UInt32
  s11 : UInt32
  s12 : UInt32
  s13 : UInt32
  s14 : UInt32
  s15 : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- 32-bit left rotation by `n` bits (`0 < n < 32`). -/
@[inline] def rotl32 (x n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> (32 - n))

/-- RFC 8439 §2.1 ChaCha20 quarter round. -/
@[inline] def quarterRound (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b; let d := rotl32 (d ^^^ a) 16
  let c := c + d; let b := rotl32 (b ^^^ c) 12
  let a := a + b; let d := rotl32 (d ^^^ a) 8
  let c := c + d; let b := rotl32 (b ^^^ c) 7
  (a, b, c, d)

/-- RFC 8439 §2.3 ChaCha20 double round (4 column QRs followed by 4 diagonal QRs). -/
def doubleRound (st : ChaChaState) : ChaChaState :=
  let (s0, s4, s8, s12) := quarterRound st.s0 st.s4 st.s8 st.s12
  let (s1, s5, s9, s13) := quarterRound st.s1 st.s5 st.s9 st.s13
  let (s2, s6, s10, s14) := quarterRound st.s2 st.s6 st.s10 st.s14
  let (s3, s7, s11, s15) := quarterRound st.s3 st.s7 st.s11 st.s15
  let (s0, s5, s10, s15) := quarterRound s0 s5 s10 s15
  let (s1, s6, s11, s12) := quarterRound s1 s6 s11 s12
  let (s2, s7, s8, s13) := quarterRound s2 s7 s8 s13
  let (s3, s4, s9, s14) := quarterRound s3 s4 s9 s14
  ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩

/-- Iterate `doubleRound` `n` times. -/
def repeatDoubleRound : Nat → ChaChaState → ChaChaState
  | 0, st => st
  | n + 1, st => repeatDoubleRound n (doubleRound st)

/-- Build the initial ChaCha20 state from 32-byte key, 32-bit block counter, and 12-byte nonce. -/
def chacha20InitState (key : ByteArray) (ctr : UInt32) (nonce : ByteArray) : ChaChaState :=
  ⟨0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
   readLE32 key 0, readLE32 key 4, readLE32 key 8, readLE32 key 12,
   readLE32 key 16, readLE32 key 20, readLE32 key 24, readLE32 key 28,
   ctr, readLE32 nonce 0, readLE32 nonce 4, readLE32 nonce 8⟩

/-- Serialize a `ChaChaState` to 64 little-endian bytes. -/
def serializeState (st : ChaChaState) : ByteArray :=
  let out := ByteArray.emptyWithCapacity 64
  let out := pushLE32 out st.s0
  let out := pushLE32 out st.s1
  let out := pushLE32 out st.s2
  let out := pushLE32 out st.s3
  let out := pushLE32 out st.s4
  let out := pushLE32 out st.s5
  let out := pushLE32 out st.s6
  let out := pushLE32 out st.s7
  let out := pushLE32 out st.s8
  let out := pushLE32 out st.s9
  let out := pushLE32 out st.s10
  let out := pushLE32 out st.s11
  let out := pushLE32 out st.s12
  let out := pushLE32 out st.s13
  let out := pushLE32 out st.s14
  pushLE32 out st.s15

/-- RFC 8439 §2.3 ChaCha20 64-byte keystream block function (20 rounds + feedforward). -/
def chacha20Block (key : ByteArray) (ctr : UInt32) (nonce : ByteArray) : ByteArray :=
  let init := chacha20InitState key ctr nonce
  let work := repeatDoubleRound 10 init
  let final : ChaChaState :=
    ⟨work.s0 + init.s0, work.s1 + init.s1, work.s2 + init.s2, work.s3 + init.s3,
     work.s4 + init.s4, work.s5 + init.s5, work.s6 + init.s6, work.s7 + init.s7,
     work.s8 + init.s8, work.s9 + init.s9, work.s10 + init.s10, work.s11 + init.s11,
     work.s12 + init.s12, work.s13 + init.s13, work.s14 + init.s14, work.s15 + init.s15⟩
  serializeState final

/-- XOR `rem` consecutive bytes of `msg` starting at `off + j` against `blk[j]`. -/
def chacha20XorChunk (blk msg : ByteArray) (off : Nat) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | rem + 1, j, out =>
    let b := getByteD msg (off + j) ^^^ getByteD blk j
    chacha20XorChunk blk msg off rem (j + 1) (out.push b)

/-- Process `remBlocks` 64-byte blocks starting at block index `blkIdx`. -/
def chacha20XorBlocks (key nonce msg : ByteArray) (ctr : UInt32) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | rem + 1, blkIdx, out =>
    let off := blkIdx * 64
    let chunk := min 64 (msg.size - off)
    let blk := chacha20Block key (ctr + UInt32.ofNat blkIdx) nonce
    let out' := chacha20XorChunk blk msg off chunk 0 out
    chacha20XorBlocks key nonce msg ctr rem (blkIdx + 1) out'

/-- RFC 8439 §2.4 ChaCha20 encryption / decryption (XOR with consecutive 64-byte keystream
blocks starting at `ctr`). -/
def chacha20Xor (key : ByteArray) (ctr : UInt32) (nonce msg : ByteArray) : ByteArray :=
  let numBlocks := (msg.size + 63) / 64
  chacha20XorBlocks key nonce msg ctr numBlocks 0 (ByteArray.emptyWithCapacity msg.size)

/-! ## RFC 8439 §2.5 Poly1305 (`p = 2^130 - 5`) -/

/-- Poly1305 prime modulus `2^130 - 5`. -/
def p1305 : Nat := 2 ^ 130 - 5

/-- Poly1305 prime `2^130 - 5` as a little-endian `U256`. -/
def p1305U256 : U256 := ⟨0xfffffffffffffffb, 0xffffffffffffffff, 3, 0⟩

/-- RFC 8439 §2.5 clamped `r` as a little-endian `U256` (`r < 2^124`). -/
def clampRU256 (key32 : ByteArray) : U256 :=
  ⟨readLE64 key32 0 &&& 0x0ffffffc0fffffff,
   readLE64 key32 8 &&& 0x0ffffffc0ffffffc,
   0, 0⟩

/-- RFC 8439 §2.5 clamped `r` as a `Nat`. -/
def clampR (key32 : ByteArray) : Nat :=
  (clampRU256 key32).toNat

/-- Poly1305 one-time pad `s` (bytes `16..31` of `key32`) as a `U256`. -/
def readSU256 (key32 : ByteArray) : U256 :=
  ⟨readLE64 key32 16, readLE64 key32 24, 0, 0⟩

/-- Constant-time conditional subtraction of `p1305` (`a - p1305` if `a ≥ p1305`, else `a`). -/
@[inline] def condSubP1305 (a : U256) : U256 :=
  let (d, borrow) := U256.subWithBorrow a p1305U256 0
  U256.ctSelect (0 - borrow) a d

/-- Constant-time limb-folded reduction modulo `2^130 - 5` (`U256 → U256`, canonical `< p1305`)
exploiting `2^130 ≡ 5 (mod 2^130 - 5)`. -/
def reduce130 (x : U256) : U256 :=
  let lo2 := x.l2 &&& 3
  let hi0 := (x.l2 >>> 2) + (x.l3 <<< 62)
  let hi1 := x.l3 >>> 2
  let (s0, s1, s2, _, _) := U256.mulRow4 x.l0 x.l1 lo2 0 5 ⟨hi0, hi1, 0, 0⟩
  let c := s2 >>> 2
  let (t, _) := U256.addWithCarry ⟨s0, s1, s2 &&& 3, 0⟩ ⟨c * 5, 0, 0, 0⟩ 0
  condSubP1305 t

/-- Read a Poly1305 message block of `len` bytes (`1 ≤ len ≤ 16`) at offset `off` with the
RFC 8439 §2.5 `0x01` high-bit appended at byte position `len`, as a `U256`. -/
def readPolyBlockU256 (msg : ByteArray) (off len : Nat) : U256 :=
  let b (k : Nat) : UInt64 :=
    if k < len then (getByteD msg (off + k)).toUInt64
    else if k == len then 1
    else 0
  let w0 := b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
    (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)
  let w1 := b 8 ||| (b 9 <<< 8) ||| (b 10 <<< 16) ||| (b 11 <<< 24) |||
    (b 12 <<< 32) ||| (b 13 <<< 40) ||| (b 14 <<< 48) ||| (b 15 <<< 56)
  let w2 := if len == 16 then 1 else 0
  ⟨w0, w1, w2, 0⟩

/-- Single Poly1305 Horner step `h ← (h + blk) * r mod (2^130 - 5)` using `reduce130`. -/
@[inline] def poly1305Step (h r blk : U256) : U256 :=
  let (s, _) := U256.addWithCarry h blk 0
  let p := U256.mul s r
  reduce130 ⟨p.l0, p.l1, p.l2, p.l3⟩

/-- Fast limb-folded Poly1305 block accumulation loop. -/
def poly1305Loop (r : U256) (msg : ByteArray) : Nat → Nat → U256 → U256
  | 0, _, acc => acc
  | rem + 1, off, acc =>
    let len := min 16 (msg.size - off)
    let blk := readPolyBlockU256 msg off len
    poly1305Loop r msg rem (off + 16) (poly1305Step acc r blk)

/-- Encode the low 128 bits of `tag` to 16 little-endian bytes. -/
def encodeTag16 (tag : U256) : ByteArray :=
  let out := ByteArray.emptyWithCapacity 16
  let out := pushLE64 out tag.l0
  pushLE64 out tag.l1

/-- RFC 8439 §2.5 Poly1305 authenticator (fast limb-folded implementation, 16-byte tag). -/
def poly1305Mac (key32 msg : ByteArray) : ByteArray :=
  let r := clampRU256 key32
  let s := readSU256 key32
  let numBlocks := (msg.size + 15) / 16
  let acc := poly1305Loop r msg numBlocks 0 U256.zero
  let (tag, _) := U256.addWithCarry acc s 0
  encodeTag16 tag

/-- Pure-`Nat` mathematical Poly1305 accumulation loop modulo `2^130 - 5`. -/
def poly1305SpecLoop (r : Nat) (msg : ByteArray) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, off, acc =>
    let len := min 16 (msg.size - off)
    let blk := (readPolyBlockU256 msg off len).toNat
    poly1305SpecLoop r msg rem (off + 16) (((acc + blk) * r) % p1305)

/-- Pure-`Nat` mathematical Poly1305 specification producing a 16-byte little-endian tag. -/
def poly1305Spec (r s : Nat) (msg : ByteArray) : ByteArray :=
  let numBlocks := (msg.size + 15) / 16
  let acc := poly1305SpecLoop r msg numBlocks 0 0
  let total := acc + s
  let out := ByteArray.emptyWithCapacity 16
  let out := pushLE64 out (UInt64.ofNat total)
  pushLE64 out (UInt64.ofNat (total / 2 ^ 64))

/-! ## RFC 8439 §2.8 ChaCha20-Poly1305 AEAD -/

/-- RFC 8439 §2.6 Poly1305 one-time key generation (first 32 bytes of ChaCha20 block 0). -/
def poly1305KeyGen (key nonce : ByteArray) : ByteArray :=
  (chacha20Block key 0 nonce).extract 0 32

/-- Number of zero padding bytes needed to align `n` to a 16-byte boundary. -/
@[inline] def pad16Len (n : Nat) : Nat :=
  (16 - n % 16) % 16

/-- Append `k` zero bytes onto `out`. -/
def pushZeros : Nat → ByteArray → ByteArray
  | 0, out => out
  | k + 1, out => pushZeros k (out.push 0)

/-- RFC 8439 §2.8 Poly1305 authenticated data construction:
`aad || pad16(aad) || ct || pad16(ct) || le64(aad.size) || le64(ct.size)`. -/
def aeadMacData (aad ct : ByteArray) : ByteArray :=
  let padA := pad16Len aad.size
  let padC := pad16Len ct.size
  let out := ByteArray.emptyWithCapacity (aad.size + padA + ct.size + padC + 16)
  let out := out ++ aad
  let out := pushZeros padA out
  let out := out ++ ct
  let out := pushZeros padC out
  let out := pushLE64 out (UInt64.ofNat aad.size)
  pushLE64 out (UInt64.ofNat ct.size)

/-- Branchless constant-time byte-comparison loop accumulating `diff ||| (a[i] ^^^ b[i])`. -/
def ctBytesEqLoop (a b : ByteArray) : Nat → Nat → UInt8 → UInt8
  | 0, _, diff => diff
  | rem + 1, i, diff =>
    ctBytesEqLoop a b rem (i + 1) (diff ||| (getByteD a i ^^^ getByteD b i))

/-- Constant-time `ByteArray` equality check (zero early exit on mismatching bytes). -/
def ctBytesEq (a b : ByteArray) : Bool :=
  if a.size != b.size then false
  else ctBytesEqLoop a b a.size 0 0 == 0

/-- RFC 8439 §2.8 ChaCha20-Poly1305 AEAD encryption returning `(ciphertext, tag16)`. -/
def aeadEncrypt (key nonce aad pt : ByteArray) : ByteArray × ByteArray :=
  let otk := poly1305KeyGen key nonce
  let ct := chacha20Xor key 1 nonce pt
  let tag := poly1305Mac otk (aeadMacData aad ct)
  (ct, tag)

/-- RFC 8439 §2.8 ChaCha20-Poly1305 AEAD decryption verifying `tag` in constant time before
releasing the decrypted plaintext. -/
def aeadDecrypt (key nonce aad ct tag : ByteArray) : Option ByteArray :=
  let otk := poly1305KeyGen key nonce
  let expected := poly1305Mac otk (aeadMacData aad ct)
  if ctBytesEq tag expected then
    some (chacha20Xor key 1 nonce ct)
  else
    none

end IxMP.Cipher.ChaCha20Poly1305

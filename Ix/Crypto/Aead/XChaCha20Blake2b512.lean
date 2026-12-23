/-
  `EA 09` `XChaCha20-BLAKE2b-512` Key-Committing AEAD (`CMT-4`).

  Implements:
  - Pure RFC 8439 ChaCha20 quarter-round, block function, and XOR stream cipher.
  - Pure `draft-irtf-cfrg-xchacha` `HChaCha20` (32 B key, 16 B nonce -> 32 B subkey)
    and `XChaCha20` (32 B key, 24 B extended nonce -> `HChaCha20` subkey +
    `0^4 || nonce[16..24]` RFC 8439 nonce).
  - Key-committing `CMT-4` AEAD backed by `Ix.Crypto.Blake2b512`, reusing
    `DomainTag.ixAeadKdf` and `DomainTag.ixAeadMac`:
      * Derive independent `(encKey : 32 B, macKey : 64 B, commitKey : 64 B)` via
        `hashKeyedWithSaltPersonal` under `DomainTag.ixAeadKdf` from
        `(masterKey[32], nonce[24])` with distinct 1-byte labels `0x01/0x02/0x03`.
      * Encrypt with `XChaCha20(encKey, nonce, counter = 1)`.
      * Authenticate with 64-byte `BLAKE2b-512` under `DomainTag.ixAeadMac` using
        key `macKey`, salt `nonce[0..16]`, over canonical length-prefixed framing
        `header[4] || len(aad)[8 LE] || aad || len(ct)[8 LE] || ct || nonce[24] || commitKey[64]`.
      * Verify tag in constant time (`ctEq`, foldl OR/XOR accumulator, no early exit).
  - Canonical `EA 09` wire envelope:
      `[0xEA, 0x09, 0x00, 0x06] || nonce[24] || tag[64] || ciphertext[n]`.
    Fail-closed on wrong tag/header/version, truncated input, or tag mismatch.

  Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`,
  `partial`, `@[extern]`, or `Lean.Json`. Standard axioms only.
-/

module

public import Ix.Version
public import Ix.TagRegistry
public import Ix.Crypto.Blake2b512

set_option autoImplicit false

@[expose] public section

namespace Ix.Crypto.Aead.XChaCha20Blake2b512

open Ix
open Ix.TagRegistry
open Ix.Crypto.Blake2b512

/-! ## Constants & Little-Endian 32-Bit Helpers -/

def keySize : Nat := 32
def nonce12Size : Nat := 12
def hchachaNonceSize : Nat := 16
def nonce24Size : Nat := 24
def tagSize : Nat := 64
def headerSize : Nat := 4
def envelopeOverhead : Nat := headerSize + nonce24Size + tagSize

/-- Maximum plaintext length accepted by RFC 8439 ChaCha20 starting at counter `1`. -/
def maxPlaintextSize : Nat := 0xFFFFFFFE * 64

/-- Frozen `EA 09` header bytes `[0xEA, 0x09, 0x00, 0x06]`. -/
def envelopeHeader : ByteArray :=
  Ix.TagRegistry.encodeHeader .sealedEnvelope IxVersion.current

/-- 32-bit little-endian word at byte offset `i`, zero-padded past the end. -/
@[inline] def word32 (bytes : ByteArray) (i : Nat) : UInt32 :=
  (byteOrZero bytes i).toUInt32
    ||| ((byteOrZero bytes (i + 1)).toUInt32 <<< 8)
    ||| ((byteOrZero bytes (i + 2)).toUInt32 <<< 16)
    ||| ((byteOrZero bytes (i + 3)).toUInt32 <<< 24)

/-- 32-bit left rotation. -/
@[inline] def rotL32 (x n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> (32 - n))

/-- RFC 8439 §2.1 ChaCha20 quarter-round. -/
@[inline] def quarterRound (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b
  let d := rotL32 (d ^^^ a) 16
  let c := c + d
  let b := rotL32 (b ^^^ c) 12
  let a := a + b
  let d := rotL32 (d ^^^ a) 8
  let c := c + d
  let b := rotL32 (b ^^^ c) 7
  (a, b, c, d)

/-- ChaCha20 16-word (64-byte) state matrix. -/
structure ChaChaState where
  w0  : UInt32
  w1  : UInt32
  w2  : UInt32
  w3  : UInt32
  w4  : UInt32
  w5  : UInt32
  w6  : UInt32
  w7  : UInt32
  w8  : UInt32
  w9  : UInt32
  w10 : UInt32
  w11 : UInt32
  w12 : UInt32
  w13 : UInt32
  w14 : UInt32
  w15 : UInt32
  deriving BEq, DecidableEq, Inhabited

/-- RFC 8439 `"expand 32-byte k"` constants. -/
def c0 : UInt32 := 0x61707865
def c1 : UInt32 := 0x3320646e
def c2 : UInt32 := 0x79622d32
def c3 : UInt32 := 0x6b206574

def columnRound (s : ChaChaState) : ChaChaState :=
  let (w0, w4, w8,  w12) := quarterRound s.w0 s.w4 s.w8  s.w12
  let (w1, w5, w9,  w13) := quarterRound s.w1 s.w5 s.w9  s.w13
  let (w2, w6, w10, w14) := quarterRound s.w2 s.w6 s.w10 s.w14
  let (w3, w7, w11, w15) := quarterRound s.w3 s.w7 s.w11 s.w15
  ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩

def diagonalRound (s : ChaChaState) : ChaChaState :=
  let (w0, w5, w10, w15) := quarterRound s.w0 s.w5 s.w10 s.w15
  let (w1, w6, w11, w12) := quarterRound s.w1 s.w6 s.w11 s.w12
  let (w2, w7, w8,  w13) := quarterRound s.w2 s.w7 s.w8  s.w13
  let (w3, w4, w9,  w14) := quarterRound s.w3 s.w4 s.w9  s.w14
  ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩

def doubleRound (s : ChaChaState) : ChaChaState :=
  diagonalRound (columnRound s)

def doubleRounds : Nat → ChaChaState → ChaChaState
  | 0, s => s
  | n + 1, s => doubleRounds n (doubleRound s)

def rounds20 (s : ChaChaState) : ChaChaState :=
  doubleRounds 10 s

def addState (a b : ChaChaState) : ChaChaState :=
  ⟨a.w0 + b.w0, a.w1 + b.w1, a.w2 + b.w2, a.w3 + b.w3,
   a.w4 + b.w4, a.w5 + b.w5, a.w6 + b.w6, a.w7 + b.w7,
   a.w8 + b.w8, a.w9 + b.w9, a.w10 + b.w10, a.w11 + b.w11,
   a.w12 + b.w12, a.w13 + b.w13, a.w14 + b.w14, a.w15 + b.w15⟩

/-- Serialize a full 16-word ChaCha20 state as 64 little-endian bytes. -/
def serializeState (s : ChaChaState) : ByteArray :=
  [s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7,
   s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15].foldl
    pushWord32 (ByteArray.emptyWithCapacity 64)

/-- RFC 8439 §2.3 ChaCha20 initial state from 32 B key, 32-bit counter, 12 B nonce. -/
def chacha20InitState (key : ByteArray) (counter : UInt32) (nonce12 : ByteArray) : ChaChaState :=
  ⟨c0, c1, c2, c3,
   word32 key 0, word32 key 4, word32 key 8, word32 key 12,
   word32 key 16, word32 key 20, word32 key 24, word32 key 28,
   counter, word32 nonce12 0, word32 nonce12 4, word32 nonce12 8⟩

/-- RFC 8439 §2.3 ChaCha20 64-byte block function. -/
def chacha20Block (key : ByteArray) (counter : UInt32) (nonce12 : ByteArray) : ByteArray :=
  let s0 := chacha20InitState key counter nonce12
  serializeState (addState (rounds20 s0) s0)

/-- `draft-irtf-cfrg-xchacha` §2.2 `HChaCha20` initial state from 32 B key and 16 B nonce. -/
def hchacha20InitState (key : ByteArray) (nonce16 : ByteArray) : ChaChaState :=
  ⟨c0, c1, c2, c3,
   word32 key 0, word32 key 4, word32 key 8, word32 key 12,
   word32 key 16, word32 key 20, word32 key 24, word32 key 28,
   word32 nonce16 0, word32 nonce16 4, word32 nonce16 8, word32 nonce16 12⟩

/-- `draft-irtf-cfrg-xchacha` §2.2 `HChaCha20`: 20 rounds (no feed-forward),
returning words `0..3 || 12..15` as a 32-byte little-endian subkey. -/
def hchacha20 (key : ByteArray) (nonce16 : ByteArray) : ByteArray :=
  let s := rounds20 (hchacha20InitState key nonce16)
  [s.w0, s.w1, s.w2, s.w3, s.w12, s.w13, s.w14, s.w15].foldl
    pushWord32 (ByteArray.emptyWithCapacity 32)

/-- Derive the 32-byte `XChaCha20` subkey from a 32-byte key and 24-byte nonce. -/
def xchacha20Subkey (key nonce24 : ByteArray) : ByteArray :=
  hchacha20 key (nonce24.extract 0 16)

/-- Derive the 12-byte RFC 8439 nonce (`0^4 || nonce24[16..24]`). -/
def xchacha20Nonce12 (nonce24 : ByteArray) : ByteArray :=
  ByteArray.mk #[0, 0, 0, 0] ++ nonce24.extract 16 24

/-! ## Stream Cipher (`ChaCha20` & `XChaCha20`) -/

def chacha20KeystreamAux (key : ByteArray) (nonce12 : ByteArray) :
    Nat → UInt32 → ByteArray → ByteArray
  | 0, _, acc => acc
  | n + 1, ctr, acc =>
    chacha20KeystreamAux key nonce12 n (ctr + 1) (acc ++ chacha20Block key ctr nonce12)

/-- Generate at least `len` bytes of ChaCha20 keystream (exact length `64 * ceil(len / 64)`). -/
def chacha20Keystream (key : ByteArray) (initialCounter : UInt32) (nonce12 : ByteArray)
    (len : Nat) : ByteArray :=
  let numBlocks := (len + 63) / 64
  chacha20KeystreamAux key nonce12 numBlocks initialCounter (ByteArray.emptyWithCapacity (numBlocks * 64))

/-- XOR `input` bytewise with `ks` (zero-padded past end if ever shorter). -/
def xorWithKeystream (ks input : ByteArray) : ByteArray :=
  ByteArray.mk <| input.data.mapIdx fun i b => b ^^^ byteOrZero ks i

/-- RFC 8439 §2.4 ChaCha20 stream cipher XOR. -/
def chacha20Xor (key : ByteArray) (initialCounter : UInt32) (nonce12 : ByteArray)
    (input : ByteArray) : ByteArray :=
  xorWithKeystream (chacha20Keystream key initialCounter nonce12 input.size) input

/-- `draft-irtf-cfrg-xchacha` §2.3 `XChaCha20` stream cipher XOR. -/
def xchacha20Xor (key nonce24 : ByteArray) (initialCounter : UInt32)
    (input : ByteArray) : ByteArray :=
  chacha20Xor (xchacha20Subkey key nonce24) initialCounter (xchacha20Nonce12 nonce24) input

/-! ## Constant-Time Equality -/

/-- Constant-time byte-array equality using a full-length OR/XOR accumulator
with no early exit on mismatching byte content. -/
def ctEq (a b : ByteArray) : Bool :=
  if a.size != b.size then false
  else
    let acc : UInt8 := (List.range a.size).foldl
      (fun acc i => acc ||| (byteOrZero a i ^^^ byteOrZero b i)) 0
    acc == 0

/-! ## Key-Committing `CMT-4` Key Derivation & Tag -/

/-- Independent keys derived from `(masterKey[32], nonce[24])` under `DomainTag.ixAeadKdf`. -/
structure DerivedKeys where
  encKey    : ByteArray  -- 32 bytes
  macKey    : ByteArray  -- 64 bytes
  commitKey : ByteArray  -- 64 bytes
  deriving BEq, DecidableEq, Inhabited

/-- Domain-separated KDF using RFC 7693 `BLAKE2b-512` keyed with `masterKey[32]`,
`salt = nonce[0..16]`, `personal = DomainTag.ixAeadKdf.personal`, and message
`nonce[16..24] || label` for labels `0x01`, `0x02`, `0x03`. -/
def deriveKeys (masterKey nonce24 : ByteArray) : DerivedKeys :=
  let salt := nonce24.extract 0 16
  let tail := nonce24.extract 16 24
  let pers := DomainTag.ixAeadKdf.personal
  let encFull := hashKeyedWithSaltPersonal masterKey salt pers (tail.push 0x01)
  let macFull := hashKeyedWithSaltPersonal masterKey salt pers (tail.push 0x02)
  let comFull := hashKeyedWithSaltPersonal masterKey salt pers (tail.push 0x03)
  ⟨encFull.toBytes.extract 0 32, macFull.toBytes, comFull.toBytes⟩

/-- Canonical length-prefixed framing for the `CMT-4` tag:
`header[4] || len(aad)[8 LE] || aad || len(ct)[8 LE] || ct || nonce[24] || commitKey[64]`. -/
def buildTagInput (aad ct nonce24 commitKey : ByteArray) : ByteArray :=
  let out := ByteArray.emptyWithCapacity
    (headerSize + 8 + aad.size + 8 + ct.size + nonce24.size + commitKey.size)
  let out := out ++ envelopeHeader
  let out := pushWord64 out aad.size.toUInt64
  let out := out ++ aad
  let out := pushWord64 out ct.size.toUInt64
  let out := out ++ ct
  let out := out ++ nonce24
  out ++ commitKey

/-- Compute the 64-byte `BLAKE2b-512` `CMT-4` authentication tag under `DomainTag.ixAeadMac`. -/
def computeTag (keys : DerivedKeys) (aad ct nonce24 : ByteArray) : Digest64 :=
  let salt := nonce24.extract 0 16
  let pers := DomainTag.ixAeadMac.personal
  let msg := buildTagInput aad ct nonce24 keys.commitKey
  hashKeyedWithSaltPersonal keys.macKey salt pers msg

/-! ## `EA 09` Wire Envelope Codec -/

/-- Decoded `EA 09` sealed envelope payload (`nonce[24] || tag[64] || ciphertext[n]`). -/
structure SealedEnvelope where
  nonce      : ByteArray
  tag        : Digest64
  ciphertext : ByteArray
  deriving BEq, DecidableEq, Inhabited

/-- Encode `env` as `[0xEA, 0x09, 0x00, 0x06] || nonce[24] || tag[64] || ciphertext[n]`. -/
def encodeEnvelope (env : SealedEnvelope) : ByteArray :=
  envelopeHeader ++ env.nonce ++ env.tag.toBytes ++ env.ciphertext

/-- Fail-closed decoder for `[0xEA, 0x09, 0x00, 0x06] || nonce[24] || tag[64] || ciphertext[n]`. -/
def decodeEnvelope? (bytes : ByteArray) : Option SealedEnvelope :=
  if bytes.size < envelopeOverhead then
    none
  else
    match Ix.TagRegistry.peekHeader bytes with
    | .ok h =>
      if h.tag == .sealedEnvelope && h.version? == some IxVersion.current && h.payloadOffset == 4 then
        let nonce := bytes.extract 4 28
        match Digest64.ofBytes? (bytes.extract 28 92) with
        | some tag =>
          let ct := bytes.extract 92 bytes.size
          some ⟨nonce, tag, ct⟩
        | none => none
      else
        none
    | .error _ => none

/-- Encrypt and authenticate `plaintext` with `aad` under `(key[32], nonce[24])`,
returning the wire-encoded `EA 09` envelope (or `none` on invalid input lengths). -/
def sealEnvelope (key nonce aad plaintext : ByteArray) : Option ByteArray :=
  if key.size != keySize || nonce.size != nonce24Size || plaintext.size > maxPlaintextSize then
    none
  else
    let keys := deriveKeys key nonce
    let ct := xchacha20Xor keys.encKey nonce 1 plaintext
    let tag := computeTag keys aad ct nonce
    some (encodeEnvelope ⟨nonce, tag, ct⟩)

/-- Verify and decrypt an `EA 09` wire envelope under `(key[32], aad)`.
Fail-closed: rejects invalid key length, bad header/version, truncation, or tag mismatch
without invoking decryption or returning partial plaintext. -/
def open? (key aad envelope : ByteArray) : Option ByteArray :=
  if key.size != keySize then
    none
  else
    match decodeEnvelope? envelope with
    | none => none
    | some env =>
      if env.ciphertext.size > maxPlaintextSize then
        none
      else
        let keys := deriveKeys key env.nonce
        let expectedTag := computeTag keys aad env.ciphertext env.nonce
        if ctEq env.tag.toBytes expectedTag.toBytes then
          some (xchacha20Xor keys.encKey env.nonce 1 env.ciphertext)
        else
          none

/-! ## Helper Lemmas & Proved Theorems -/

private theorem uint8_xor_cancel (a b : UInt8) : (a ^^^ b) ^^^ b = a := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem uint8_or_eq_zero_iff (a b : UInt8) : (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hb : (a ||| b).toBitVec = (0 : UInt8).toBitVec := congrArg UInt8.toBitVec h
    have ha : a.toBitVec = 0 := by
      ext i
      have hi := congrFun (congrArg BitVec.getLsbD hb) i
      simp only [UInt8.toBitVec_or, BitVec.getLsbD_or] at hi
      cases h1 : a.toBitVec.getLsbD i <;> simp_all
    have hbb : b.toBitVec = 0 := by
      ext i
      have hi := congrFun (congrArg BitVec.getLsbD hb) i
      simp only [UInt8.toBitVec_or, BitVec.getLsbD_or] at hi
      cases h2 : b.toBitVec.getLsbD i <;> simp_all
    exact ⟨UInt8.toBitVec_inj.mp ha, UInt8.toBitVec_inj.mp hbb⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem uint8_xor_eq_zero_iff (a b : UInt8) : (a ^^^ b) = 0 ↔ a = b := by
  constructor
  · intro h
    have hb : (a ^^^ b).toBitVec = (0 : UInt8).toBitVec := congrArg UInt8.toBitVec h
    apply UInt8.toBitVec_inj.mp
    ext i
    have hi := congrFun (congrArg BitVec.getLsbD hb) i
    simp only [UInt8.toBitVec_xor, BitVec.getLsbD_xor] at hi
    cases h1 : a.toBitVec.getLsbD i <;> cases h2 : b.toBitVec.getLsbD i <;> simp_all
  · rintro rfl
    apply UInt8.toBitVec_inj.mp
    simp

private theorem foldl_or_eq_zero_iff {α : Type} (f : α → UInt8) :
    ∀ (xs : List α) (init : UInt8),
      xs.foldl (fun acc x => acc ||| f x) init = 0 ↔ init = 0 ∧ ∀ x ∈ xs, f x = 0
  | [], init => by simp
  | x :: xs, init => by
    rw [List.foldl_cons, foldl_or_eq_zero_iff f xs (init ||| f x), uint8_or_eq_zero_iff]
    constructor
    · rintro ⟨⟨hi, hx⟩, hxs⟩
      refine ⟨hi, fun y hy => ?_⟩
      cases hy with
      | head => exact hx
      | tail _ h => exact hxs y h
    · rintro ⟨hi, hall⟩
      exact ⟨⟨hi, hall x (List.Mem.head _)⟩, fun y hy => hall y (List.Mem.tail _ hy)⟩

private theorem byteArray_ext_of_size_getElem {a b : ByteArray}
    (hsz : a.size = b.size)
    (hget : ∀ i (ha : i < a.size), a[i]'ha = b[i]'(hsz ▸ ha)) : a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      congr 1
      apply Array.ext
      · exact hsz
      · intro i h1 h2
        exact hget i h1

/-- Constant-time equality returns `true` if and only if the two byte arrays are equal. -/
theorem ctEq_eq_true_iff (a b : ByteArray) : ctEq a b = true ↔ a = b := by
  unfold ctEq
  by_cases hsz : a.size = b.size
  · have hne : (a.size != b.size) = false := by simp [hsz]
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    rw [foldl_or_eq_zero_iff]
    simp only [true_and, List.mem_range]
    constructor
    · intro hall
      apply byteArray_ext_of_size_getElem hsz
      intro i ha
      have hbi : i < b.size := hsz ▸ ha
      have hi := (uint8_xor_eq_zero_iff _ _).mp (hall i ha)
      simpa [byteOrZero, ha, hbi] using hi
    · rintro rfl i hi
      exact (uint8_xor_eq_zero_iff _ _).mpr rfl
  · have hne : (a.size != b.size) = true := by simp [hsz]
    rw [hne]
    simp only [↓reduceIte, Bool.false_eq_true, false_iff]
    intro heq
    exact hsz (congrArg ByteArray.size heq)

theorem ctEq_self (a : ByteArray) : ctEq a a = true :=
  (ctEq_eq_true_iff a a).mpr rfl

theorem xorWithKeystream_size (ks input : ByteArray) :
    (xorWithKeystream ks input).size = input.size := by
  change (input.data.mapIdx (fun i b => b ^^^ byteOrZero ks i)).size = input.data.size
  simp [Array.size_mapIdx]

theorem xorWithKeystream_involution (ks input : ByteArray) :
    xorWithKeystream ks (xorWithKeystream ks input) = input := by
  have hsz : (xorWithKeystream ks (xorWithKeystream ks input)).size = input.size := by
    rw [xorWithKeystream_size, xorWithKeystream_size]
  apply byteArray_ext_of_size_getElem hsz
  intro i hi
  have hi0 : i < input.size := hsz ▸ hi
  change (input.data.mapIdx (fun j b => b ^^^ byteOrZero ks j) |>.mapIdx
      (fun j b => b ^^^ byteOrZero ks j))[i]'(by simpa [Array.size_mapIdx] using hi0) =
    input.data[i]'hi0
  rw [Array.getElem_mapIdx, Array.getElem_mapIdx]
  exact uint8_xor_cancel (input.data[i]'hi0) (byteOrZero ks i)

/-- Frozen `EA 09` header bytes match `[0xEA, 0x09, 0x00, 0x06]`. -/
theorem envelopeHeader_bytes :
    envelopeHeader.data.toList = [0xEA, 0x09, 0x00, 0x06] := by
  decide

/-- `EA 09` + `IxVersion.current = [0x00, 0x06]` round-trips through `Ix.TagRegistry.peekHeader`. -/
theorem header_roundtrip :
    Ix.TagRegistry.peekHeader envelopeHeader =
      .ok ⟨.sealedEnvelope, some IxVersion.current, 4, none⟩ := by
  rfl

/-- Applying `chacha20Xor` twice with the same `(key, counter, nonce12)` recovers exact plaintext. -/
theorem chacha20Xor_involution (key : ByteArray) (counter : UInt32) (nonce12 pt : ByteArray) :
    chacha20Xor key counter nonce12 (chacha20Xor key counter nonce12 pt) = pt := by
  unfold chacha20Xor
  rw [xorWithKeystream_size]
  exact xorWithKeystream_involution _ pt

/-- Applying `xchacha20Xor` twice with the same `(key, nonce24, counter)` recovers exact plaintext. -/
theorem xchacha20_xor_involution (key nonce24 : ByteArray) (counter : UInt32) (pt : ByteArray) :
    xchacha20Xor key nonce24 counter (xchacha20Xor key nonce24 counter pt) = pt :=
  chacha20Xor_involution (xchacha20Subkey key nonce24) counter (xchacha20Nonce12 nonce24) pt

private theorem byteArray_data_toList_append (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  simp [ByteArray.data_append, Array.toList_append]

private theorem byteArray_eq_of_toList {a b : ByteArray}
    (h : a.data.toList = b.data.toList) : a = b := by
  cases a; cases b
  congr 1
  exact Array.toList_inj.mp h

private theorem byteArray_extract_append_mid (pre mid suf : ByteArray) :
    (pre ++ mid ++ suf).extract pre.size (pre.size + mid.size) = mid := by
  have hsz : ((pre ++ mid ++ suf).extract pre.size (pre.size + mid.size)).size = mid.size := by
    rw [ByteArray.size_extract]; simp [ByteArray.size_append]
  apply byteArray_ext_of_size_getElem hsz
  intro i hi
  have hmi : i < mid.size := hsz ▸ hi
  rw [ByteArray.getElem_extract]
  have hlen_pm : pre.size + i < (pre ++ mid).size := by
    rw [ByteArray.size_append]; omega
  rw [ByteArray.getElem_append_left hlen_pm,
      ByteArray.getElem_append_right (by omega)]
  congr 1; omega

private theorem byteArray_extract_append_tail (pre suf : ByteArray) :
    (pre ++ suf).extract pre.size (pre ++ suf).size = suf := by
  have hsz : ((pre ++ suf).extract pre.size (pre ++ suf).size).size = suf.size := by
    rw [ByteArray.size_extract]; simp [ByteArray.size_append]
  apply byteArray_ext_of_size_getElem hsz
  intro i hi
  have hsi : i < suf.size := hsz ▸ hi
  rw [ByteArray.getElem_extract, ByteArray.getElem_append_right (by omega)]
  congr 1; omega

private theorem testBit_byte_shift64 (w : UInt64) (sh i : Nat) (hsh : sh ≤ 56) (hmod : sh % 8 = 0)
    (_hi : i < 64) :
    (((w >>> sh.toUInt64).toUInt8.toUInt64 <<< sh.toUInt64).toNat).testBit i =
      (decide (sh ≤ i ∧ i < sh + 8) && w.toNat.testBit i) := by
  have hsh_nat : sh.toUInt64.toNat = sh := by
    simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)]
  have hlt_pow : 2 ^ sh * (w.toNat / 2 ^ sh % 256) < 2 ^ 64 := by
    have h1 : w.toNat / 2 ^ sh % 256 < 2 ^ 8 := Nat.mod_lt _ (by omega)
    calc 2 ^ sh * (w.toNat / 2 ^ sh % 256)
        < 2 ^ sh * 2 ^ 8 := Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos sh)
      _ = 2 ^ (sh + 8) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  have hmod_eq : ((w >>> sh.toUInt64).toUInt8.toUInt64 <<< sh.toUInt64).toNat =
      (w.toNat / 2 ^ sh % 256) * 2 ^ sh := by
    have hshr : (w >>> sh.toUInt64).toNat = w.toNat / 2 ^ sh := by
      simp [UInt64.toNat_shiftRight, hsh_nat, Nat.mod_eq_of_lt (by omega : sh < 64),
        Nat.shiftRight_eq_div_pow]
    have hu8 : (w >>> sh.toUInt64).toUInt8.toUInt64.toNat = w.toNat / 2 ^ sh % 256 := by
      rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, hshr]
    rw [UInt64.toNat_shiftLeft, hu8, hsh_nat, Nat.mod_eq_of_lt (by omega : sh < 64),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; exact hlt_pow)]
  rw [hmod_eq, Nat.testBit_mul_two_pow]
  by_cases hge : sh ≤ i
  · by_cases hlt : i < sh + 8
    · have his : i - sh < 8 := by omega
      simp only [hge, hlt, and_self, decide_true, Bool.true_and, Nat.testBit_mod_two_pow,
        show 256 = 2 ^ 8 by decide, his, Nat.testBit_div_two_pow]
      congr 1; omega
    · have hnis : ¬ (i - sh < 8) := by omega
      simp only [hge, hlt, and_false, decide_false, Bool.false_and]
      rw [show 256 = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
      simp [hnis]
  · simp [hge]

private theorem word64_of_bytes_eq (w : UInt64) :
    ((w.toUInt8).toUInt64
      ||| ((w >>> 8).toUInt8.toUInt64 <<< 8)
      ||| ((w >>> 16).toUInt8.toUInt64 <<< 16)
      ||| ((w >>> 24).toUInt8.toUInt64 <<< 24)
      ||| ((w >>> 32).toUInt8.toUInt64 <<< 32)
      ||| ((w >>> 40).toUInt8.toUInt64 <<< 40)
      ||| ((w >>> 48).toUInt8.toUInt64 <<< 48)
      ||| ((w >>> 56).toUInt8.toUInt64 <<< 56)) = w := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · simp only [UInt64.toNat_or, Nat.testBit_or]
    have h0 := testBit_byte_shift64 w 0  i (by omega) (by omega) hi
    have h1 := testBit_byte_shift64 w 8  i (by omega) (by omega) hi
    have h2 := testBit_byte_shift64 w 16 i (by omega) (by omega) hi
    have h3 := testBit_byte_shift64 w 24 i (by omega) (by omega) hi
    have h4 := testBit_byte_shift64 w 32 i (by omega) (by omega) hi
    have h5 := testBit_byte_shift64 w 40 i (by omega) (by omega) hi
    have h6 := testBit_byte_shift64 w 48 i (by omega) (by omega) hi
    have h7 := testBit_byte_shift64 w 56 i (by omega) (by omega) hi
    simp only [show (0 : Nat).toUInt64 = 0 by rfl, UInt64.shiftRight_zero, UInt64.shiftLeft_zero] at h0
    simp only [show (8 : Nat).toUInt64 = 8 by rfl] at h1
    simp only [show (16 : Nat).toUInt64 = 16 by rfl] at h2
    simp only [show (24 : Nat).toUInt64 = 24 by rfl] at h3
    simp only [show (32 : Nat).toUInt64 = 32 by rfl] at h4
    simp only [show (40 : Nat).toUInt64 = 40 by rfl] at h5
    simp only [show (48 : Nat).toUInt64 = 48 by rfl] at h6
    simp only [show (56 : Nat).toUInt64 = 56 by rfl] at h7
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    by_cases c0 : i < 8
    · simp [c0, show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega,
        show ¬ 32 ≤ i by omega, show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega]
    by_cases c1 : i < 16
    · simp [c0, c1, show 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega,
        show ¬ 32 ≤ i by omega, show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega]
    by_cases c2 : i < 24
    · simp [c0, c1, c2, show 16 ≤ i by omega, show ¬ 24 ≤ i by omega,
        show ¬ 32 ≤ i by omega, show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega]
    by_cases c3 : i < 32
    · simp [c0, c1, c2, c3, show 24 ≤ i by omega,
        show ¬ 32 ≤ i by omega, show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega]
    by_cases c4 : i < 40
    · simp [c0, c1, c2, c3, c4, show 32 ≤ i by omega,
        show ¬ 40 ≤ i by omega, show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega]
    by_cases c5 : i < 48
    · simp [c0, c1, c2, c3, c4, c5, show 40 ≤ i by omega,
        show ¬ 48 ≤ i by omega, show ¬ 56 ≤ i by omega]
    by_cases c6 : i < 56
    · simp [c0, c1, c2, c3, c4, c5, c6, show 48 ≤ i by omega, show ¬ 56 ≤ i by omega]
    · simp [c0, c1, c2, c3, c4, c5, c6, show 56 ≤ i by omega, hi]
  · have hge : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt_lhs : ∀ x : UInt64, x.toNat.testBit i = false := fun x =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt_size hge)
    rw [hlt_lhs, hlt_lhs]

private theorem byteOrZero_at (bs : ByteArray) (i : Nat) (hi : i < bs.size) :
    byteOrZero bs i = bs.data.toList[i]'(by change i < bs.size; exact hi) := by
  unfold byteOrZero
  rw [dite_eq_left hi]
  rfl

private theorem word64_byteArray_at_eq (bs : ByteArray) (off : Nat) (w : UInt64)
    (hsz : off + 8 ≤ bs.size)
    (hb : ∀ k (hk : k < 8),
      bs.data.toList[off + k]'(by change off + k < bs.data.toList.length; rw [Array.length_toList]; change off + k < bs.size; omega) =
        ([w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
          (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8] : List UInt8)[k]'hk) :
    word64 bs off = w := by
  have hz : ∀ k (hk : k < 8), byteOrZero bs (off + k) =
      ([w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
        (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8] : List UInt8)[k]'hk :=
    fun k hk => by rw [byteOrZero_at bs (off + k) (by omega)]; exact hb k hk
  unfold word64
  rw [show byteOrZero bs off = byteOrZero bs (off + 0) by congr 1,
      hz 0 (by omega), hz 1 (by omega), hz 2 (by omega), hz 3 (by omega),
      hz 4 (by omega), hz 5 (by omega), hz 6 (by omega), hz 7 (by omega)]
  exact word64_of_bytes_eq w

private theorem pushWord64_toList_local (bs : ByteArray) (w : UInt64) :
    (pushWord64 bs w).data.toList = bs.data.toList ++
      [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
       (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8] := by
  simp only [pushWord64, ByteArray.push, Array.toList_push, List.append_assoc]
  rfl

private def word64List (w : UInt64) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
   (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]

private theorem word64List_length (w : UInt64) : (word64List w).length = 8 := rfl

private theorem word64_of_list_eq (ws : List UInt8) (w : UInt64)
    (hws : ws = word64List w)
    (bs : ByteArray) (pre suf : List UInt8)
    (hbs : bs.data.toList = pre ++ ws ++ suf) :
    word64 bs pre.length = w := by
  subst hws
  have hlen : pre.length + 8 ≤ bs.size := by
    change pre.length + 8 ≤ bs.data.size
    rw [← Array.length_toList, hbs]
    simp [word64List_length]
  apply word64_byteArray_at_eq bs pre.length w hlen
  intro k hk
  have h1 : (pre ++ word64List w ++ suf)[pre.length + k]'(by simp [word64List_length]; omega) =
      (word64List w)[k]'(by rw [word64List_length]; exact hk) := by
    rw [List.getElem_append_left (by simp [word64List_length]; omega),
        List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
  have h2 : bs.data.toList[pre.length + k]'(by rw [hbs]; simp [word64List_length]; omega) =
      (pre ++ word64List w ++ suf)[pre.length + k]'(by simp [word64List_length]; omega) := by
    congr 1
  exact h2.trans h1

private theorem digest64_toBytes_words (d : Digest64) :
    d.toBytes.data.toList =
      word64List d.w0 ++ word64List d.w1 ++ word64List d.w2 ++ word64List d.w3 ++
      word64List d.w4 ++ word64List d.w5 ++ word64List d.w6 ++ word64List d.w7 := by
  unfold Digest64.toBytes
  simp only [List.foldl_cons, List.foldl_nil, pushWord64_toList_local, word64List]
  rfl

/-- Decoding `d.toBytes` recovers exact `d`. -/
theorem digest64_ofBytes_toBytes (d : Digest64) :
    Digest64.ofBytes? d.toBytes = some d := by
  unfold Digest64.ofBytes?
  have hsz : d.toBytes.size = 64 := Digest64.toBytes_size d
  rw [ite_eq_left hsz]
  have hw := digest64_toBytes_words d
  have h0 : word64 d.toBytes 0 = d.w0 := by
    have := word64_of_list_eq (word64List d.w0) d.w0 rfl d.toBytes []
      (word64List d.w1 ++ word64List d.w2 ++ word64List d.w3 ++ word64List d.w4 ++
       word64List d.w5 ++ word64List d.w6 ++ word64List d.w7)
      (by rw [hw]; simp [List.append_assoc])
    simpa using this
  have h1 : word64 d.toBytes 8 = d.w1 := by
    have := word64_of_list_eq (word64List d.w1) d.w1 rfl d.toBytes (word64List d.w0)
      (word64List d.w2 ++ word64List d.w3 ++ word64List d.w4 ++
       word64List d.w5 ++ word64List d.w6 ++ word64List d.w7)
      (by rw [hw]; simp [List.append_assoc])
    simpa [word64List_length] using this
  have h2 : word64 d.toBytes 16 = d.w2 := by
    have := word64_of_list_eq (word64List d.w2) d.w2 rfl d.toBytes
      (word64List d.w0 ++ word64List d.w1)
      (word64List d.w3 ++ word64List d.w4 ++ word64List d.w5 ++ word64List d.w6 ++ word64List d.w7)
      (by rw [hw]; simp [List.append_assoc])
    simpa [word64List_length] using this
  have h3 : word64 d.toBytes 24 = d.w3 := by
    have := word64_of_list_eq (word64List d.w3) d.w3 rfl d.toBytes
      (word64List d.w0 ++ word64List d.w1 ++ word64List d.w2)
      (word64List d.w4 ++ word64List d.w5 ++ word64List d.w6 ++ word64List d.w7)
      (by rw [hw]; simp [List.append_assoc])
    simpa [word64List_length] using this
  have h4 : word64 d.toBytes 32 = d.w4 := by
    have := word64_of_list_eq (word64List d.w4) d.w4 rfl d.toBytes
      (word64List d.w0 ++ word64List d.w1 ++ word64List d.w2 ++ word64List d.w3)
      (word64List d.w5 ++ word64List d.w6 ++ word64List d.w7)
      (by rw [hw]; simp [List.append_assoc])
    simpa [word64List_length] using this
  have h5 : word64 d.toBytes 40 = d.w5 := by
    have := word64_of_list_eq (word64List d.w5) d.w5 rfl d.toBytes
      (word64List d.w0 ++ word64List d.w1 ++ word64List d.w2 ++ word64List d.w3 ++ word64List d.w4)
      (word64List d.w6 ++ word64List d.w7)
      (by rw [hw]; simp [List.append_assoc])
    simpa [word64List_length] using this
  have h6 : word64 d.toBytes 48 = d.w6 := by
    have := word64_of_list_eq (word64List d.w6) d.w6 rfl d.toBytes
      (word64List d.w0 ++ word64List d.w1 ++ word64List d.w2 ++ word64List d.w3 ++
       word64List d.w4 ++ word64List d.w5)
      (word64List d.w7)
      hw
    simpa [word64List_length] using this
  have h7 : word64 d.toBytes 56 = d.w7 := by
    have := word64_of_list_eq (word64List d.w7) d.w7 rfl d.toBytes
      (word64List d.w0 ++ word64List d.w1 ++ word64List d.w2 ++ word64List d.w3 ++
       word64List d.w4 ++ word64List d.w5 ++ word64List d.w6)
      []
      (by rw [hw]; simp)
    simpa [word64List_length] using this
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem peekHeader_envelope (rest : ByteArray) :
    Ix.TagRegistry.peekHeader (envelopeHeader ++ rest) =
      .ok ⟨.sealedEnvelope, some IxVersion.current, 4, none⟩ := by
  have hlist : (envelopeHeader ++ rest).data.toList =
      [0xEA, 0x09, 0x00, 0x06] ++ rest.data.toList := by
    rw [byteArray_data_toList_append, envelopeHeader_bytes]
  have hsz : 4 ≤ (envelopeHeader ++ rest).size := by
    rw [ByteArray.size, ← Array.length_toList, hlist]; simp
  have hget : ∀ i (hi : i < 4),
      (envelopeHeader ++ rest)[i]'(by omega) = ([0xEA, 0x09, 0x00, 0x06] : List UInt8)[i]'hi := by
    intro i hi
    change (envelopeHeader ++ rest).data.toList[i]'(by rw [hlist]; simp; omega) = _
    simp only [hlist]
    rw [List.getElem_append_left (by simp; omega)]
  have h0 : (envelopeHeader ++ rest)[0]'(by omega) = 0xEA := hget 0 (by omega)
  have h1 : (envelopeHeader ++ rest)[1]'(by omega) = 0x09 := hget 1 (by omega)
  have h2 : (envelopeHeader ++ rest)[2]'(by omega) = 0x00 := hget 2 (by omega)
  have h3 : (envelopeHeader ++ rest)[3]'(by omega) = 0x06 := hget 3 (by omega)
  unfold Ix.TagRegistry.peekHeader
  have hs0 : 0 < (envelopeHeader ++ rest).size := by omega
  have hs1 : 1 < (envelopeHeader ++ rest).size := by omega
  simp only [hs0, hs1, ↓reduceDIte, h0, h1, isFrozenCoreNibble, decodeEA?,
    ObjectTag.isTestOnly, ObjectTag.carriesIxVersion, IxVersion.ofBytesAt?,
    show (2 : Nat) + 1 < (envelopeHeader ++ rest).size by omega,
    h2, h3, IxVersion.validateProduction, IxVersion.MAJOR_DEV, IxVersion.MAJOR_CURRENT,
    IxVersion.MINOR_CURRENT,
    ObjectTag.securityLevel?, ObjectTag.toCryptoPayloadTag?, IxVersion.current]
  rfl

/-- `encodeEnvelope` / `decodeEnvelope?` round-trip for every 24-byte nonce. -/
theorem decodeEnvelope_encodeEnvelope (env : SealedEnvelope) (hnonce : env.nonce.size = 24) :
    decodeEnvelope? (encodeEnvelope env) = some env := by
  have hhdr_sz : envelopeHeader.size = 4 := by
    rw [ByteArray.size, ← Array.length_toList, envelopeHeader_bytes]; rfl
  have htag_sz : env.tag.toBytes.size = 64 := Digest64.toBytes_size env.tag
  have hfull_eq : encodeEnvelope env =
      envelopeHeader ++ (env.nonce ++ env.tag.toBytes ++ env.ciphertext) := by
    unfold encodeEnvelope
    simp [ByteArray.append_assoc]
  have hfull_sz : (encodeEnvelope env).size = 92 + env.ciphertext.size := by
    rw [hfull_eq]
    simp [ByteArray.size_append, hhdr_sz, hnonce, htag_sz]
    omega
  have hge : ¬ ((encodeEnvelope env).size < envelopeOverhead) := by
    simp [envelopeOverhead, headerSize, nonce24Size, tagSize, hfull_sz]
  unfold decodeEnvelope?
  rw [ite_eq_right hge, hfull_eq, peekHeader_envelope]
  have hnonce_ext :
      (envelopeHeader ++ (env.nonce ++ env.tag.toBytes ++ env.ciphertext)).extract 4 28 = env.nonce := by
    rw [show envelopeHeader ++ (env.nonce ++ env.tag.toBytes ++ env.ciphertext) =
        envelopeHeader ++ env.nonce ++ (env.tag.toBytes ++ env.ciphertext) by simp [ByteArray.append_assoc]]
    simpa [hhdr_sz, hnonce] using
      byteArray_extract_append_mid envelopeHeader env.nonce (env.tag.toBytes ++ env.ciphertext)
  have htag_ext :
      (envelopeHeader ++ (env.nonce ++ env.tag.toBytes ++ env.ciphertext)).extract 28 92 = env.tag.toBytes := by
    have hp : (envelopeHeader ++ env.nonce).size = 28 := by simp [ByteArray.size_append, hhdr_sz, hnonce]
    rw [show envelopeHeader ++ (env.nonce ++ env.tag.toBytes ++ env.ciphertext) =
        (envelopeHeader ++ env.nonce) ++ env.tag.toBytes ++ env.ciphertext by simp [ByteArray.append_assoc]]
    simpa [hp, htag_sz] using
      byteArray_extract_append_mid (envelopeHeader ++ env.nonce) env.tag.toBytes env.ciphertext
  have hct_ext :
      (envelopeHeader ++ (env.nonce ++ env.tag.toBytes ++ env.ciphertext)).extract 92
        (envelopeHeader ++ (env.nonce ++ env.tag.toBytes ++ env.ciphertext)).size = env.ciphertext := by
    have hp : (envelopeHeader ++ env.nonce ++ env.tag.toBytes).size = 92 := by
      simp [ByteArray.size_append, hhdr_sz, hnonce, htag_sz]
    rw [show envelopeHeader ++ (env.nonce ++ env.tag.toBytes ++ env.ciphertext) =
        (envelopeHeader ++ env.nonce ++ env.tag.toBytes) ++ env.ciphertext by simp [ByteArray.append_assoc]]
    simpa [hp] using
      byteArray_extract_append_tail (envelopeHeader ++ env.nonce ++ env.tag.toBytes) env.ciphertext
  simp only [show (ObjectTag.sealedEnvelope == ObjectTag.sealedEnvelope) = true by rfl,
    show (some IxVersion.current == some IxVersion.current) = true by rfl,
    show ((4 : Nat) == 4) = true by rfl,
    Bool.and_self, ↓reduceIte, hnonce_ext, htag_ext, digest64_ofBytes_toBytes, hct_ext]

/-- Valid `(key[32], nonce[24], aad, pt)` seals and opens back to `some pt`. -/
theorem seal_open_roundtrip (key nonce aad pt : ByteArray)
    (hkey : key.size = keySize)
    (hnonce : nonce.size = nonce24Size)
    (hlen : pt.size ≤ maxPlaintextSize) :
    (sealEnvelope key nonce aad pt).bind (open? key aad) = some pt := by
  unfold sealEnvelope
  have hcond : (key.size != keySize || nonce.size != nonce24Size || pt.size > maxPlaintextSize) = false := by
    simp [hkey, hnonce, Nat.not_lt.mpr hlen]
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_some]
  unfold open?
  have hkcond : (key.size != keySize) = false := by simp [hkey]
  rw [hkcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [decodeEnvelope_encodeEnvelope _ hnonce]
  dsimp only
  have hct_sz : (xchacha20Xor (deriveKeys key nonce).encKey nonce 1 pt).size = pt.size := by
    unfold xchacha20Xor chacha20Xor
    exact xorWithKeystream_size _ pt
  have hct_le : ¬ ((xchacha20Xor (deriveKeys key nonce).encKey nonce 1 pt).size > maxPlaintextSize) := by
    rw [hct_sz]; exact Nat.not_lt.mpr hlen
  rw [ite_eq_right hct_le, ite_eq_left (ctEq_self _), xchacha20_xor_involution]

/-- Tag mismatch strictly causes `open?` to return `none` without releasing plaintext. -/
theorem open_wrong_tag_none (key aad : ByteArray) (env : SealedEnvelope)
    (hnonce : env.nonce.size = nonce24Size)
    (hbad : env.tag ≠ computeTag (deriveKeys key env.nonce) aad env.ciphertext env.nonce) :
    open? key aad (encodeEnvelope env) = none := by
  unfold open?
  by_cases hkey : key.size = keySize
  · have hkcond : (key.size != keySize) = false := by simp [hkey]
    rw [hkcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [decodeEnvelope_encodeEnvelope env hnonce]
    dsimp only
    by_cases hlen : env.ciphertext.size > maxPlaintextSize
    · rw [ite_eq_left hlen]
    · rw [ite_eq_right hlen]
      have hne_bytes : env.tag.toBytes ≠
          (computeTag (deriveKeys key env.nonce) aad env.ciphertext env.nonce).toBytes := by
        intro heq
        have h1 := digest64_ofBytes_toBytes env.tag
        rw [heq, digest64_ofBytes_toBytes] at h1
        exact hbad (Option.some.inj h1).symm
      have hct_false : ctEq env.tag.toBytes
          (computeTag (deriveKeys key env.nonce) aad env.ciphertext env.nonce).toBytes = false := by
        cases h : ctEq env.tag.toBytes
            (computeTag (deriveKeys key env.nonce) aad env.ciphertext env.nonce).toBytes with
        | false => rfl
        | true => exact absurd ((ctEq_eq_true_iff _ _).mp h) hne_bytes
      rw [hct_false]
      simp
  · have hkcond : (key.size != keySize) = true := by simp [hkey]
    rw [hkcond]
    simp

/-! ## Axiom Audit Fences -/

/-- info: 'Ix.Crypto.Aead.XChaCha20Blake2b512.header_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms header_roundtrip

/-- info: 'Ix.Crypto.Aead.XChaCha20Blake2b512.xchacha20_xor_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xchacha20_xor_involution

/-- info: 'Ix.Crypto.Aead.XChaCha20Blake2b512.seal_open_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seal_open_roundtrip

/-- info: 'Ix.Crypto.Aead.XChaCha20Blake2b512.open_wrong_tag_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open_wrong_tag_none

end Ix.Crypto.Aead.XChaCha20Blake2b512

import IxOS.FsAbi

/-!
# `IxOS.ObjectStoreCodec` — Canonical `IXOB` Wire Envelope, Verifier & Typed-Object Cache

Pure-`Init`, zero-`NatLib`, `IxCC`-safe codec, integrity/schema verifier, and bounded warm
`PF_R` typed-object cache for the §2.7 BLAKE3 content-addressed `StoreCap` ObjectStore SIP.

## Wire Layout (`IXOB` v1, 44-byte fixed header + `payload`, total `≤ 4,093` bytes)
- Bytes `0..3`:  magic `"IXOB"` (`[0x49, 0x58, 0x4F, 0x42]`)
- Bytes `4..7`:  version `1` (32-bit little-endian: `[0x01, 0x00, 0x00, 0x00]`)
- Bytes `8..39`: `typeAddr : Hash256` (8 × 32-bit big-endian lanes `h0..h7`, MSB first)
- Bytes `40..43`: `payloadLen : UInt64` (32-bit little-endian)
- Bytes `44..(44 + payloadLen - 1)`: pointer-free canonical `payload` bytes (zero trailing bytes)

Because `44 + 4049 = 4093 = IxOS.Fs.maxChunkBytes`, every valid `IXOB` blob persists in a
single atomic copy-on-write `DirCap` write (`IXOS_FS_O_ATOMIC`).
-/

set_option autoImplicit false

namespace IxOS.ObjectStoreCodec

open IxOS.Fs
open IxOS.Abi
open IxOS.FsAbi

/-! ## 1. Pointer-Free Canonical `IXOB` Typed-Object Wire Envelope -/

/-- Fixed `IXOB` v1 wire header size in bytes (`4 + 4 + 32 + 4 = 44`). -/
def envelopeHeaderBytes : UInt64 := 44

/-- Maximum canonical payload size in bytes (`44 + 4049 = 4093 = maxChunkBytes`). -/
def maxBlobPayload : UInt64 := 4049

/-- `IXOB` wire format version (`1`). -/
def envelopeVersion : UInt64 := 1

/-- Decoded pointer-free canonical `IXOB` typed-object envelope. -/
structure BlobEnvelope where
  typeAddr : Hash256
  payload  : List UInt8

/-- Prepend the low 32 bits of `w` in big-endian byte order (MSB first) to `rest`. -/
def putU32BE (w : UInt64) (rest : List UInt8) : List UInt8 :=
  let b0 := ((w >>> 24) &&& 0xFF).toUInt8
  let b1 := ((w >>> 16) &&& 0xFF).toUInt8
  let b2 := ((w >>> 8)  &&& 0xFF).toUInt8
  let b3 := (w &&& 0xFF).toUInt8
  b0 :: b1 :: b2 :: b3 :: rest

/-- Prepend the low 32 bits of `w` in little-endian byte order (LSB first) to `rest`. -/
def putU32LE (w : UInt64) (rest : List UInt8) : List UInt8 :=
  let b0 := (w &&& 0xFF).toUInt8
  let b1 := ((w >>> 8)  &&& 0xFF).toUInt8
  let b2 := ((w >>> 16) &&& 0xFF).toUInt8
  let b3 := ((w >>> 24) &&& 0xFF).toUInt8
  b0 :: b1 :: b2 :: b3 :: rest

/-- Parse 4 big-endian bytes as an immediate 32-bit `UInt64` (`< 2^32`). -/
def getU32BE : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let w :=
      (b0.toUInt64 <<< 24) |||
      (b1.toUInt64 <<< 16) |||
      (b2.toUInt64 <<< 8)  |||
      b3.toUInt64
    some (w, rest)
  | _ => none

/-- Parse 4 little-endian bytes as an immediate 32-bit `UInt64` (`< 2^32`). -/
def getU32LE : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let w :=
      b0.toUInt64          |||
      (b1.toUInt64 <<< 8)  |||
      (b2.toUInt64 <<< 16) |||
      (b3.toUInt64 <<< 24)
    some (w, rest)
  | _ => none

/-- Check whether all 8 lanes of `h` fit strictly below `2^32` (zero `NatLib`). -/
def Hash256.isWellBounded (h : Hash256) : Bool :=
  u64Eq (h.h0 >>> 32) 0 && u64Eq (h.h1 >>> 32) 0 &&
  u64Eq (h.h2 >>> 32) 0 && u64Eq (h.h3 >>> 32) 0 &&
  u64Eq (h.h4 >>> 32) 0 && u64Eq (h.h5 >>> 32) 0 &&
  u64Eq (h.h6 >>> 32) 0 && u64Eq (h.h7 >>> 32) 0

/-- Prepend a 256-bit `Hash256` as 8 × 32-bit big-endian lanes (`h0..h7`, 32 bytes). -/
def putHash256BE (h : Hash256) (rest : List UInt8) : List UInt8 :=
  putU32BE h.h0
    (putU32BE h.h1
      (putU32BE h.h2
        (putU32BE h.h3
          (putU32BE h.h4
            (putU32BE h.h5
              (putU32BE h.h6
                (putU32BE h.h7 rest)))))))

/-- Parse 32 bytes as 8 × 32-bit big-endian `Hash256` lanes (`h0..h7`). -/
def getHash256BE (bs : List UInt8) : Option (Hash256 × List UInt8) :=
  match getU32BE bs with
  | none => none
  | some (h0, r1) =>
    match getU32BE r1 with
    | none => none
    | some (h1, r2) =>
      match getU32BE r2 with
      | none => none
      | some (h2, r3) =>
        match getU32BE r3 with
        | none => none
        | some (h3, r4) =>
          match getU32BE r4 with
          | none => none
          | some (h4, r5) =>
            match getU32BE r5 with
            | none => none
            | some (h5, r6) =>
              match getU32BE r6 with
              | none => none
              | some (h6, r7) =>
                match getU32BE r7 with
                | none => none
                | some (h7, r8) =>
                  some (Hash256.mk8 h0 h1 h2 h3 h4 h5 h6 h7, r8)

/-- Encode `(typeAddr, payload)` into a canonical pointer-free `IXOB` v1 wire envelope. -/
def encodeEnvelopeBytes (typeAddr : Hash256) (payload : List UInt8) : List UInt8 :=
  let payloadLen := listLenU64 payload
  let body := putHash256BE typeAddr (putU32LE payloadLen payload)
  0x49 :: 0x58 :: 0x4F :: 0x42 :: putU32LE envelopeVersion body

/-- Encode `(typeAddr, payload)` as a `ByteArray`. -/
def encodeEnvelope (typeAddr : Hash256) (payload : ByteArray) : ByteArray :=
  byteArrayOfList (encodeEnvelopeBytes typeAddr (listOfByteArray payload))

/-- Exact non-wrapping length check: returns `true` iff `xs.length = rem.toNat`
(pure structural recursion on `List UInt8`, zero `NatLib`, early-aborts on oversized lists). -/
def listHasLenU64 (rem : UInt64) : List UInt8 → Bool
  | [] => u64Eq rem 0
  | _ :: rest => if u64Eq rem 0 then false else listHasLenU64 (rem - 1) rest

/-- Decode and validate a canonical `IXOB` v1 wire envelope from raw bytes:
- magic == `"IXOB"` (`0x49, 0x58, 0x4F, 0x42`)
- version == `1` (32-bit LE)
- 8 × 32-bit BE `typeAddr` lanes
- 32-bit LE `payloadLen ≤ maxBlobPayload` matching exact remaining byte count (zero trailing bytes) -/
def decodeEnvelopeBytes (raw : List UInt8) : Option BlobEnvelope :=
  match raw with
  | b0 :: b1 :: b2 :: b3 :: r0 =>
    if u8Eq b0 0x49 && u8Eq b1 0x58 && u8Eq b2 0x4F && u8Eq b3 0x42 then
      match getU32LE r0 with
      | none => none
      | some (ver, r1) =>
        if u64Eq ver envelopeVersion then
          match getHash256BE r1 with
          | none => none
          | some (ta, r2) =>
            match getU32LE r2 with
            | none => none
            | some (payloadLen, payload) =>
              if !(u64Lt maxBlobPayload payloadLen) &&
                 listHasLenU64 payloadLen payload then
                some { typeAddr := ta, payload := payload }
              else
                none
        else
          none
    else
      none
  | _ => none

/-- Decode a canonical `IXOB` v1 wire envelope from a `ByteArray`. -/
def decodeEnvelope (raw : ByteArray) : Option BlobEnvelope :=
  decodeEnvelopeBytes (listOfByteArray raw)

/-! ## 2. Parametric Integrity & Schema Verifier + Content-Addressed Filename -/

/-- Content-addressed relative filename bytes `"<hex64>.ixob"` (69 printable ASCII bytes,
zero `'/'`, zero `".."`). -/
def blobFileNameBytes (blobHash : Hash256) : List UInt8 :=
  listApp (hash256ToHexBytes blobHash) [46, 105, 120, 111, 98]

/-- Content-addressed relative filename `"<hex64>.ixob"`. -/
def blobFileName (blobHash : Hash256) : String :=
  strOfBytes (blobFileNameBytes blobHash)

/-- Verify a raw `IXOB` blob against `expectedHash` (via `hashFn`) and schema `expectedType`:
1. Digest mismatch (`hashFn raw ≠ expectedHash`) → `Except.error errCorrupt` (`74`)
2. Malformed `IXOB` wire envelope → `Except.error errCorrupt` (`74`)
3. Schema mismatch (`env.typeAddr ≠ expectedType`) → `Except.error errTypeMismatch` (`71`)
4. Valid digest, envelope, and schema → `Except.ok env.payload` -/
def verifyEnvelopeWith (hashFn : List UInt8 → Hash256)
    (expectedHash expectedType : Hash256) (raw : List UInt8) : Except UInt64 (List UInt8) :=
  if !Hash256.eq (hashFn raw) expectedHash then
    Except.error errCorrupt
  else
    match decodeEnvelopeBytes raw with
    | none => Except.error errCorrupt
    | some env =>
      if !Hash256.eq env.typeAddr expectedType then
        Except.error errTypeMismatch
      else
        Except.ok env.payload

/-! ## 3. Bounded Warm `PF_R` Typed-Object Cache (`StoreCacheEntry`) -/

/-- Maximum number of warm `PF_R` typed-object responses retained in the ObjectStore cache. -/
def maxStoreCache : UInt64 := 12

/-- One warm `PF_R` cache entry binding `(blobHash, typeAddr, size)` to its frozen `StoreResp`. -/
structure StoreCacheEntry where
  blobHash : Hash256
  typeAddr : Hash256
  size     : UInt64
  resp     : StoreResp

/-- Look up a cached `StoreResp`; hits ONLY when BOTH `blobHash` and `expectedType` match. -/
def lookupStoreCache (cache : List StoreCacheEntry)
    (blobHash expectedType : Hash256) : Option StoreResp :=
  match cache with
  | [] => none
  | e :: rest =>
    if Hash256.eq e.blobHash blobHash && Hash256.eq e.typeAddr expectedType then
      some e.resp
    else
      lookupStoreCache rest blobHash expectedType

/-- Look up cached `(typeAddr, size)` by `blobHash` regardless of expected schema (for `statBlob`). -/
def lookupStoreCacheAnyType (cache : List StoreCacheEntry)
    (blobHash : Hash256) : Option (Hash256 × UInt64) :=
  match cache with
  | [] => none
  | e :: rest =>
    if Hash256.eq e.blobHash blobHash then
      some (e.typeAddr, e.size)
    else
      lookupStoreCacheAnyType rest blobHash

private def takeStoreU64Go (rem : UInt64) (acc : List StoreCacheEntry) :
    List StoreCacheEntry → List StoreCacheEntry
  | [] => revAcc [] acc
  | e :: rest =>
    if u64Eq rem 0 then revAcc [] acc
    else takeStoreU64Go (rem - 1) (e :: acc) rest

/-- Truncate a cache list to at most `maxCap` entries, preserving order (zero `NatLib`). -/
def takeStoreU64 (maxCap : UInt64) (cache : List StoreCacheEntry) : List StoreCacheEntry :=
  takeStoreU64Go maxCap [] cache

/-- Remove any existing cache entries with the given `blobHash` (zero `NatLib`). -/
def removeStoreCacheHash (blobHash : Hash256) : List StoreCacheEntry → List StoreCacheEntry
  | [] => []
  | e :: rest =>
    if Hash256.eq e.blobHash blobHash then
      removeStoreCacheHash blobHash rest
    else
      e :: removeStoreCacheHash blobHash rest

/-- Insert `entry` at the front of `cache`, deduplicating any existing entry with the same
`blobHash` so repeated puts/fetches move it to the front instead of consuming extra slots,
and bound total entries to at most `maxCap`. -/
def insertStoreCache (maxCap : UInt64) (cache : List StoreCacheEntry)
    (entry : StoreCacheEntry) : List StoreCacheEntry :=
  takeStoreU64 maxCap (entry :: removeStoreCacheHash entry.blobHash cache)

/-- Evict all warm `PF_R` cache entries. -/
def evictStoreCache (_cache : List StoreCacheEntry) : List StoreCacheEntry := []

/-! ## 4. Machine-Checked Core Theorems -/

/-- Well-boundedness invariant on `Hash256`: every lane fits in 32 bits (`< 2^32`). -/
def Hash256.WellBounded (h : Hash256) : Prop :=
  h.h0.toNat < 2^32 ∧ h.h1.toNat < 2^32 ∧ h.h2.toNat < 2^32 ∧ h.h3.toNat < 2^32 ∧
  h.h4.toNat < 2^32 ∧ h.h5.toNat < 2^32 ∧ h.h6.toNat < 2^32 ∧ h.h7.toNat < 2^32

private theorem u64_shr32_eq_zero_iff (x : UInt64) :
    u64Eq (x >>> (32 : UInt64)) 0 = true ↔ x.toNat < 2 ^ 32 := by
  rw [u64Eq_iff]
  constructor
  · intro h
    have hnat : (x >>> (32 : UInt64)).toNat = 0 := by rw [h]; rfl
    rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 by decide,
        Nat.shiftRight_eq_div_pow] at hnat
    exact (Nat.div_eq_zero_iff.mp hnat).resolve_left (by decide)
  · intro hlt
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 by decide,
        Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hlt

/-- Exact specification of `Hash256.isWellBounded`: returns `true` iff all 8 lanes are `< 2^32`. -/
theorem Hash256.isWellBounded_iff (h : Hash256) :
    Hash256.isWellBounded h = true ↔ Hash256.WellBounded h := by
  unfold Hash256.isWellBounded Hash256.WellBounded
  simp only [Bool.and_eq_true, u64_shr32_eq_zero_iff, and_assoc]

/-- Branchless `Hash256.eq` agrees exactly with propositional equality. -/
theorem hash256_eq_iff (a b : Hash256) : Hash256.eq a b = true ↔ a = b := by
  cases a; cases b
  unfold Hash256.eq
  simp [Bool.and_eq_true, u64Eq_iff, and_assoc]

private theorem testBit_eq_false_of_lt {n k i : Nat} (hn : n < 2 ^ k) (hki : k ≤ i) :
    n.testBit i = false := by
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hki
  have hlt : n < 2 ^ i := Nat.lt_of_lt_of_le hn hpow
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  rfl

private theorem u64Eq_eq_decide (a b : UInt64) : u64Eq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h
    simp [(u64Eq_iff a a).mpr rfl]
  · have hf : u64Eq a b = false := by
      cases heq : u64Eq a b
      · rfl
      · exact absurd ((u64Eq_iff a b).mp heq) h
    simp [h, hf]

/-- Exact specification of branchless `IxOS.Fs.u64Lt` on `< 2^63` words. -/
theorem u64Lt_eq_decide {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    u64Lt a b = decide (a.toNat < b.toNat) := by
  unfold u64Lt
  rw [u64Eq_eq_decide, u64Eq_eq_decide]
  have hshift : ∀ x : UInt64, (x >>> (63 : UInt64)).toNat = x.toNat / 2 ^ 63 := by
    intro x
    rw [UInt64.toNat_shiftRight]
    have h63 : (63 : UInt64).toNat % 64 = 63 := by decide
    rw [h63, Nat.shiftRight_eq_div_pow]
  by_cases heq : a = b
  · subst heq; simp
  · have hneNat : a.toNat ≠ b.toNat := fun h => heq (UInt64.toNat_inj.mp h)
    by_cases hlt : a.toNat < b.toNat
    · have hle : a ≤ b := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt)
      have hsub : (b - a).toNat = b.toNat - a.toNat := UInt64.toNat_sub_of_le b a hle
      have hdiv : ((b - a) >>> (63 : UInt64)).toNat = 0 := by
        rw [hshift, hsub]; exact Nat.div_eq_of_lt (by omega)
      have hzero : (b - a) >>> (63 : UInt64) = 0 := UInt64.toNat_inj.mp hdiv
      simp [heq, hlt, hzero]
    · have hgt : b.toNat < a.toNat := by omega
      have hsub : (b - a).toNat = 2 ^ 64 - a.toNat + b.toNat := by
        rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
      have hdiv : ((b - a) >>> (63 : UInt64)).toNat ≠ 0 := by
        rw [hshift, hsub]
        have hpos : 1 ≤ (2 ^ 64 - a.toNat + b.toNat) / 2 ^ 63 :=
          Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 63) |>.mpr (by omega)
        omega
      have hnz : (b - a) >>> (63 : UInt64) ≠ 0 := fun hz => hdiv (by rw [hz]; rfl)
      simp [heq, hlt, hnz]

private theorem u64_byte_testBit (w : UInt64) (s : UInt64) (hs : s.toNat < 64) (i : Nat) :
    (((w >>> s) &&& (0xFF : UInt64)).toUInt8.toUInt64).toNat.testBit i =
      (w.toNat.testBit (s.toNat + i) && decide (i < 8)) := by
  rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, Nat.testBit_mod_two_pow]
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs]
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have hff : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := by decide
  rw [hff, Nat.testBit_two_pow_sub_one]
  cases decide (i < 8) <;> simp

private theorem u64_lowByte_testBit (w : UInt64) (i : Nat) :
    ((w &&& (0xFF : UInt64)).toUInt8.toUInt64).toNat.testBit i =
      (w.toNat.testBit i && decide (i < 8)) := by
  rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, Nat.testBit_mod_two_pow]
  rw [UInt64.toNat_and, Nat.testBit_and]
  have hff : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := by decide
  rw [hff, Nat.testBit_two_pow_sub_one]
  cases decide (i < 8) <;> simp

/-- 32-bit big-endian roundtrip theorem for any `< 2^32` lane. -/
theorem getU32BE_putU32BE (w : UInt64) (rest : List UInt8) (hw : w.toNat < 2 ^ 32) :
    getU32BE (putU32BE w rest) = some (w, rest) := by
  unfold putU32BE getU32BE
  dsimp only
  congr 2
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    show (24 : UInt64).toNat % 64 = 24 by decide,
    show (16 : UInt64).toNat % 64 = 16 by decide,
    show (8 : UInt64).toNat % 64 = 8 by decide]
  rw [u64_byte_testBit w 24 (by decide), u64_byte_testBit w 16 (by decide),
      u64_byte_testBit w 8 (by decide), u64_lowByte_testBit w]
  have h24 : (24 : UInt64).toNat = 24 := by decide
  have h16 : (16 : UInt64).toNat = 16 := by decide
  have h8  : (8  : UInt64).toNat = 8  := by decide
  rw [h24, h16, h8]
  by_cases h1 : i < 8
  · simp [h1, decide_eq_false (by omega : ¬ 24 ≤ i),
      decide_eq_false (by omega : ¬ 16 ≤ i), decide_eq_false (by omega : ¬ 8 ≤ i)]
  · by_cases h2 : i < 16
    · simp [h1, (by omega : 8 ≤ i), (by omega : i - 8 < 8), (by omega : 8 + (i - 8) = i),
        (by omega : i < 64), decide_eq_false (by omega : ¬ 24 ≤ i),
        decide_eq_false (by omega : ¬ 16 ≤ i)]
    · by_cases h3 : i < 24
      · simp [h1, (by omega : 16 ≤ i), (by omega : i - 16 < 8),
          (by omega : 16 + (i - 16) = i), (by omega : 8 ≤ i),
          decide_eq_false (by omega : ¬ i - 8 < 8), (by omega : i < 64),
          decide_eq_false (by omega : ¬ 24 ≤ i)]
      · by_cases h4 : i < 32
        · simp [h1, (by omega : 24 ≤ i), (by omega : i - 24 < 8),
            (by omega : 24 + (i - 24) = i), (by omega : 16 ≤ i),
            decide_eq_false (by omega : ¬ i - 16 < 8), (by omega : 8 ≤ i),
            decide_eq_false (by omega : ¬ i - 8 < 8), (by omega : i < 64)]
        · have hfalse : w.toNat.testBit i = false :=
            testBit_eq_false_of_lt hw (k := 32) (by omega)
          simp [hfalse, decide_eq_false h1, decide_eq_false (by omega : ¬ i - 8 < 8),
            decide_eq_false (by omega : ¬ i - 16 < 8),
            decide_eq_false (by omega : ¬ i - 24 < 8)]

/-- 32-bit little-endian roundtrip theorem for any `< 2^32` word. -/
theorem getU32LE_putU32LE (w : UInt64) (rest : List UInt8) (hw : w.toNat < 2 ^ 32) :
    getU32LE (putU32LE w rest) = some (w, rest) := by
  unfold putU32LE getU32LE
  dsimp only
  congr 2
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    show (24 : UInt64).toNat % 64 = 24 by decide,
    show (16 : UInt64).toNat % 64 = 16 by decide,
    show (8 : UInt64).toNat % 64 = 8 by decide]
  rw [u64_byte_testBit w 24 (by decide), u64_byte_testBit w 16 (by decide),
      u64_byte_testBit w 8 (by decide), u64_lowByte_testBit w]
  have h24 : (24 : UInt64).toNat = 24 := by decide
  have h16 : (16 : UInt64).toNat = 16 := by decide
  have h8  : (8  : UInt64).toNat = 8  := by decide
  rw [h24, h16, h8]
  by_cases h1 : i < 8
  · simp [h1, decide_eq_false (by omega : ¬ 24 ≤ i),
      decide_eq_false (by omega : ¬ 16 ≤ i), decide_eq_false (by omega : ¬ 8 ≤ i)]
  · by_cases h2 : i < 16
    · simp [h1, (by omega : 8 ≤ i), (by omega : i - 8 < 8), (by omega : 8 + (i - 8) = i),
        (by omega : i < 64), decide_eq_false (by omega : ¬ 24 ≤ i),
        decide_eq_false (by omega : ¬ 16 ≤ i)]
    · by_cases h3 : i < 24
      · simp [h1, (by omega : 16 ≤ i), (by omega : i - 16 < 8),
          (by omega : 16 + (i - 16) = i), (by omega : 8 ≤ i),
          decide_eq_false (by omega : ¬ i - 8 < 8), (by omega : i < 64),
          decide_eq_false (by omega : ¬ 24 ≤ i)]
      · by_cases h4 : i < 32
        · simp [h1, (by omega : 24 ≤ i), (by omega : i - 24 < 8),
            (by omega : 24 + (i - 24) = i), (by omega : 16 ≤ i),
            decide_eq_false (by omega : ¬ i - 16 < 8), (by omega : 8 ≤ i),
            decide_eq_false (by omega : ¬ i - 8 < 8), (by omega : i < 64)]
        · have hfalse : w.toNat.testBit i = false :=
            testBit_eq_false_of_lt hw (k := 32) (by omega)
          simp [hfalse, decide_eq_false h1, decide_eq_false (by omega : ¬ i - 8 < 8),
            decide_eq_false (by omega : ¬ i - 16 < 8),
            decide_eq_false (by omega : ¬ i - 24 < 8)]

/-- `getU32BE` always returns a 32-bit value (`< 2^32`). -/
theorem getU32BE_lt (bs : List UInt8) (w : UInt64) (rest : List UInt8)
    (h : getU32BE bs = some (w, rest)) : w.toNat < 2 ^ 32 := by
  cases bs with
  | nil => simp [getU32BE] at h
  | cons b0 r0 =>
    cases r0 with
    | nil => simp [getU32BE] at h
    | cons b1 r1 =>
      cases r1 with
      | nil => simp [getU32BE] at h
      | cons b2 r2 =>
        cases r2 with
        | nil => simp [getU32BE] at h
        | cons b3 r3 =>
          simp only [getU32BE, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          have hb0 : b0.toUInt64.toNat < 256 := by rw [UInt8.toNat_toUInt64]; exact b0.toBitVec.isLt
          have hb1 : b1.toUInt64.toNat < 256 := by rw [UInt8.toNat_toUInt64]; exact b1.toBitVec.isLt
          have hb2 : b2.toUInt64.toNat < 256 := by rw [UInt8.toNat_toUInt64]; exact b2.toBitVec.isLt
          have hb3 : b3.toUInt64.toNat < 256 := by rw [UInt8.toNat_toUInt64]; exact b3.toBitVec.isLt
          have hlt : ∀ a b : Nat, a < 2 ^ 32 → b < 2 ^ 32 → (a ||| b) < 2 ^ 32 := by
            intro a b ha hb
            exact Nat.or_lt_two_pow ha hb
          simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft,
            show (24 : UInt64).toNat % 64 = 24 by decide,
            show (16 : UInt64).toNat % 64 = 16 by decide,
            show (8 : UInt64).toNat % 64 = 8 by decide]
          apply hlt _ _ (hlt _ _ (hlt _ _ ?_ ?_) ?_) ?_
          · rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
          · omega

/-- `getU32LE` always returns a 32-bit value (`< 2^32`). -/
theorem getU32LE_lt (bs : List UInt8) (w : UInt64) (rest : List UInt8)
    (h : getU32LE bs = some (w, rest)) : w.toNat < 2 ^ 32 := by
  cases bs with
  | nil => simp [getU32LE] at h
  | cons b0 r0 =>
    cases r0 with
    | nil => simp [getU32LE] at h
    | cons b1 r1 =>
      cases r1 with
      | nil => simp [getU32LE] at h
      | cons b2 r2 =>
        cases r2 with
        | nil => simp [getU32LE] at h
        | cons b3 r3 =>
          simp only [getU32LE, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          have hb0 : b0.toUInt64.toNat < 256 := by rw [UInt8.toNat_toUInt64]; exact b0.toBitVec.isLt
          have hb1 : b1.toUInt64.toNat < 256 := by rw [UInt8.toNat_toUInt64]; exact b1.toBitVec.isLt
          have hb2 : b2.toUInt64.toNat < 256 := by rw [UInt8.toNat_toUInt64]; exact b2.toBitVec.isLt
          have hb3 : b3.toUInt64.toNat < 256 := by rw [UInt8.toNat_toUInt64]; exact b3.toBitVec.isLt
          simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft,
            show (24 : UInt64).toNat % 64 = 24 by decide,
            show (16 : UInt64).toNat % 64 = 16 by decide,
            show (8 : UInt64).toNat % 64 = 8 by decide]
          apply Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) ?_) ?_
          · omega
          · rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

/-- 256-bit `Hash256` big-endian roundtrip theorem. -/
theorem getHash256BE_putHash256BE (h : Hash256) (rest : List UInt8) (hh : Hash256.WellBounded h) :
    getHash256BE (putHash256BE h rest) = some (h, rest) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rcases hh with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [putHash256BE, getHash256BE,
    getU32BE_putU32BE h0 _ b0,
    getU32BE_putU32BE h1 _ b1,
    getU32BE_putU32BE h2 _ b2,
    getU32BE_putU32BE h3 _ b3,
    getU32BE_putU32BE h4 _ b4,
    getU32BE_putU32BE h5 _ b5,
    getU32BE_putU32BE h6 _ b6,
    getU32BE_putU32BE h7 _ b7,
    Hash256.mk8]

/-- `getHash256BE` always returns a well-bounded 32-bit-per-lane `Hash256`. -/
theorem getHash256BE_wellBounded (bs : List UInt8) (h : Hash256) (rest : List UInt8)
    (heq : getHash256BE bs = some (h, rest)) : Hash256.WellBounded h := by
  unfold getHash256BE at heq
  split at heq; · cases heq
  rename_i h0 r1 hg0
  split at heq; · cases heq
  rename_i h1 r2 hg1
  split at heq; · cases heq
  rename_i h2 r3 hg2
  split at heq; · cases heq
  rename_i h3 r4 hg3
  split at heq; · cases heq
  rename_i h4 r5 hg4
  split at heq; · cases heq
  rename_i h5 r6 hg5
  split at heq; · cases heq
  rename_i h6 r7 hg6
  split at heq; · cases heq
  rename_i h7 r8 hg7
  simp only [Option.some.injEq, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, _⟩
  exact ⟨getU32BE_lt _ _ _ hg0, getU32BE_lt _ _ _ hg1,
         getU32BE_lt _ _ _ hg2, getU32BE_lt _ _ _ hg3,
         getU32BE_lt _ _ _ hg4, getU32BE_lt _ _ _ hg5,
         getU32BE_lt _ _ _ hg6, getU32BE_lt _ _ _ hg7⟩

private theorem listLenU64Go_eq {α : Type} (acc : UInt64) (xs : List α) :
    listLenU64Go acc xs = acc + UInt64.ofNat xs.length := by
  induction xs generalizing acc with
  | nil => simp [listLenU64Go]
  | cons _ rest ih =>
    simp only [listLenU64Go, List.length_cons, ih]
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, UInt64.toNat_ofNat]
    omega

/-- Exact specification of `IxOS.FsAbi.listLenU64`. -/
theorem listLenU64_eq {α : Type} (xs : List α) :
    listLenU64 xs = UInt64.ofNat xs.length := by
  unfold listLenU64
  rw [listLenU64Go_eq]
  simp

/-- Exact non-wrapping specification of `listHasLenU64`: `listHasLenU64 rem xs = true` iff
`xs.length = rem.toNat` (modulo-`2^64` wraparound is impossible). -/
theorem listHasLenU64_iff (rem : UInt64) (xs : List UInt8) :
    listHasLenU64 rem xs = true ↔ xs.length = rem.toNat := by
  induction xs generalizing rem with
  | nil =>
    simp only [listHasLenU64, u64Eq_iff, List.length_nil]
    constructor
    · intro h; subst h; rfl
    · intro h; exact UInt64.toNat_inj.mp h.symm
  | cons _ rest ih =>
    unfold listHasLenU64
    cases hz : u64Eq rem 0
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      have hne : rem ≠ 0 := fun h0 => by rw [(u64Eq_iff rem 0).mpr h0] at hz; cases hz
      have hpos : 0 < rem.toNat := by
        cases hn : rem.toNat with
        | zero => exact absurd (UInt64.toNat_inj.mp hn) hne
        | succ _ => omega
      have hsub : (rem - 1).toNat = rem.toNat - 1 := by
        have hle : (1 : UInt64) ≤ rem := UInt64.le_iff_toNat_le.mpr hpos
        rw [UInt64.toNat_sub_of_le rem 1 hle]
        rfl
      rw [hsub, List.length_cons]
      omega
    · have h0 : rem = 0 := (u64Eq_iff rem 0).mp hz
      subst h0
      simp

/-- Encoded `IXOB` envelope byte length is always `44 + payload.length`. -/
theorem encodeEnvelopeBytes_length (ta : Hash256) (payload : List UInt8) :
    (encodeEnvelopeBytes ta payload).length = envelopeHeaderBytes.toNat + payload.length := by
  simp [encodeEnvelopeBytes, putHash256BE, putU32BE, putU32LE, envelopeHeaderBytes]
  omega

/-- **Canonical `IXOB` wire roundtrip theorem:** encoding any well-bounded `typeAddr` and
payload of at most `maxBlobPayload` (4,049) bytes decodes back losslessly. -/
theorem decodeEnvelopeBytes_encodeEnvelopeBytes (ta : Hash256) (payload : List UInt8)
    (hta : Hash256.WellBounded ta) (hlen : payload.length ≤ maxBlobPayload.toNat) :
    decodeEnvelopeBytes (encodeEnvelopeBytes ta payload) =
      some { typeAddr := ta, payload := payload } := by
  have hmax : maxBlobPayload.toNat = 4049 := by decide
  have hlenU64 : (listLenU64 payload).toNat = payload.length := by
    rw [listLenU64_eq]
    simp [Nat.mod_eq_of_lt (by omega : payload.length < 2 ^ 64)]
  have hlen32 : (listLenU64 payload).toNat < 2 ^ 32 := by omega
  have hver32 : envelopeVersion.toNat < 2 ^ 32 := by decide
  have hmagic : u8Eq 0x49 0x49 = true ∧ u8Eq 0x58 0x58 = true ∧
      u8Eq 0x4F 0x4F = true ∧ u8Eq 0x42 0x42 = true :=
    ⟨(u8Eq_iff _ _).mpr rfl, (u8Eq_iff _ _).mpr rfl,
     (u8Eq_iff _ _).mpr rfl, (u8Eq_iff _ _).mpr rfl⟩
  have hverEq : u64Eq envelopeVersion envelopeVersion = true := (u64Eq_iff _ _).mpr rfl
  have hhasLen : listHasLenU64 (listLenU64 payload) payload = true :=
    (listHasLenU64_iff _ _).mpr hlenU64.symm
  have hnotOver : u64Lt maxBlobPayload (listLenU64 payload) = false := by
    rw [u64Lt_eq_decide (by omega) (by omega), hlenU64]
    exact decide_eq_false (by omega)
  unfold encodeEnvelopeBytes decodeEnvelopeBytes
  simp only [hmagic.1, hmagic.2.1, hmagic.2.2.1, hmagic.2.2.2,
    Bool.and_true, ↓reduceIte,
    getU32LE_putU32LE envelopeVersion _ hver32, hverEq,
    getHash256BE_putHash256BE ta _ hta,
    getU32LE_putU32LE (listLenU64 payload) payload hlen32,
    hhasLen, hnotOver, Bool.not_false]

/-- `ByteArray`-level canonical `IXOB` wire roundtrip corollary. -/
theorem decodeEnvelope_encodeEnvelope (ta : Hash256) (payload : ByteArray)
    (hta : Hash256.WellBounded ta)
    (hlen : (listOfByteArray payload).length ≤ maxBlobPayload.toNat) :
    decodeEnvelope (encodeEnvelope ta payload) =
      some { typeAddr := ta, payload := listOfByteArray payload } :=
  decodeEnvelopeBytes_encodeEnvelopeBytes ta (listOfByteArray payload) hta hlen

/-- Any successfully decoded `IXOB` envelope carries a well-bounded 32-bit-per-lane `typeAddr`. -/
theorem decodeEnvelopeBytes_wellBounded (raw : List UInt8) (env : BlobEnvelope)
    (h : decodeEnvelopeBytes raw = some env) : Hash256.WellBounded env.typeAddr := by
  unfold decodeEnvelopeBytes at h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · rename_i ta r2 hhash
            split at h
            · cases h
            · split at h
              · simp only [Option.some.injEq] at h
                subst h
                exact getHash256BE_wellBounded _ ta r2 hhash
              · cases h
        · cases h
    · cases h
  · cases h

/-- Any successfully decoded `IXOB` envelope unconditionally satisfies
`env.payload.length ≤ maxBlobPayload.toNat` (4,049 bytes), with zero `UInt64` wraparound. -/
theorem decodeEnvelopeBytes_payload_le (raw : List UInt8) (env : BlobEnvelope)
    (h : decodeEnvelopeBytes raw = some env) :
    env.payload.length ≤ maxBlobPayload.toNat := by
  unfold decodeEnvelopeBytes at h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · rename_i payloadLen payload hlen
              split at h
              · rename_i hchk
                simp only [Option.some.injEq] at h
                subst h
                rw [Bool.and_eq_true, Bool.not_eq_true', listHasLenU64_iff] at hchk
                rcases hchk with ⟨hnotlt, hlenEq⟩
                have hpl32 : payloadLen.toNat < 2 ^ 32 := getU32LE_lt _ _ _ hlen
                have hmax : maxBlobPayload.toNat = 4049 := by decide
                rw [u64Lt_eq_decide (by omega) (by omega), decide_eq_false_iff_not] at hnotlt
                dsimp only
                omega
              · cases h
        · cases h
    · cases h
  · cases h

private theorem u8_extract_byte_testBit (w : UInt64) (s : UInt64) (hs : s.toNat < 64) (i : Nat) :
    (((w >>> s) &&& (0xFF : UInt64)).toUInt8).toNat.testBit i =
      (w.toNat.testBit (s.toNat + i) && decide (i < 8)) := by
  rw [UInt64.toNat_toUInt8, Nat.testBit_mod_two_pow, UInt64.toNat_and,
      UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs, Nat.testBit_and, Nat.testBit_shiftRight]
  have hff : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := by decide
  rw [hff, Nat.testBit_two_pow_sub_one]
  cases decide (i < 8) <;> simp

private theorem u8_extract_lowByte_testBit (w : UInt64) (i : Nat) :
    ((w &&& (0xFF : UInt64)).toUInt8).toNat.testBit i =
      (w.toNat.testBit i && decide (i < 8)) := by
  rw [UInt64.toNat_toUInt8, Nat.testBit_mod_two_pow, UInt64.toNat_and, Nat.testBit_and]
  have hff : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := by decide
  rw [hff, Nat.testBit_two_pow_sub_one]
  cases decide (i < 8) <;> simp

private theorem pack4_testBit (b0 b1 b2 b3 : UInt8) (j : Nat) :
    ((b0.toUInt64 <<< 24) ||| (b1.toUInt64 <<< 16) ||| (b2.toUInt64 <<< 8) ||| b3.toUInt64).toNat.testBit j =
      ((decide (j < 64) && decide (24 ≤ j) && b0.toNat.testBit (j - 24)) ||
       (decide (j < 64) && decide (16 ≤ j) && b1.toNat.testBit (j - 16)) ||
       (decide (j < 64) && decide (8 ≤ j) && b2.toNat.testBit (j - 8)) ||
       b3.toNat.testBit j) := by
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    UInt8.toNat_toUInt64,
    show (24 : UInt64).toNat % 64 = 24 by decide,
    show (16 : UInt64).toNat % 64 = 16 by decide,
    show (8 : UInt64).toNat % 64 = 8 by decide,
    Bool.and_assoc]

private theorem pack4_bytes_roundtrip (b0 b1 b2 b3 : UInt8) :
    let w := (b0.toUInt64 <<< 24) ||| (b1.toUInt64 <<< 16) ||| (b2.toUInt64 <<< 8) ||| b3.toUInt64
    ((w >>> 24) &&& 0xFF).toUInt8 = b0 ∧
    ((w >>> 16) &&& 0xFF).toUInt8 = b1 ∧
    ((w >>> 8)  &&& 0xFF).toUInt8 = b2 ∧
    (w &&& 0xFF).toUInt8 = b3 := by
  intro w
  have hb0 : b0.toNat < 2 ^ 8 := b0.toBitVec.isLt
  have hb1 : b1.toNat < 2 ^ 8 := b1.toBitVec.isLt
  have hb2 : b2.toNat < 2 ^ 8 := b2.toBitVec.isLt
  have hb3 : b3.toNat < 2 ^ 8 := b3.toBitVec.isLt
  have h24 : (24 : UInt64).toNat = 24 := by decide
  have h16 : (16 : UInt64).toNat = 16 := by decide
  have h8  : (8  : UInt64).toNat = 8  := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    rw [u8_extract_byte_testBit w 24 (by decide), h24]
    by_cases hi : i < 8
    · rw [pack4_testBit b0 b1 b2 b3 (24 + i)]
      have f1 := testBit_eq_false_of_lt hb1 (k := 8) (i := 24 + i - 16) (by omega)
      have f2 := testBit_eq_false_of_lt hb2 (k := 8) (i := 24 + i - 8) (by omega)
      have f3 := testBit_eq_false_of_lt hb3 (k := 8) (i := 24 + i) (by omega)
      simp [hi, (by omega : 24 + i < 64), (by omega : 24 ≤ 24 + i),
            (by omega : 24 + i - 24 = i), f1, f2, f3]
    · simp [decide_eq_false hi, testBit_eq_false_of_lt hb0 (k := 8) (i := i) (by omega)]
  · apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    rw [u8_extract_byte_testBit w 16 (by decide), h16]
    by_cases hi : i < 8
    · rw [pack4_testBit b0 b1 b2 b3 (16 + i)]
      have f2 := testBit_eq_false_of_lt hb2 (k := 8) (i := 16 + i - 8) (by omega)
      have f3 := testBit_eq_false_of_lt hb3 (k := 8) (i := 16 + i) (by omega)
      simp [hi, (by omega : 16 + i < 64), decide_eq_false (by omega : ¬ 24 ≤ 16 + i),
            (by omega : 16 ≤ 16 + i), (by omega : 16 + i - 16 = i), f2, f3]
    · simp [decide_eq_false hi, testBit_eq_false_of_lt hb1 (k := 8) (i := i) (by omega)]
  · apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    rw [u8_extract_byte_testBit w 8 (by decide), h8]
    by_cases hi : i < 8
    · rw [pack4_testBit b0 b1 b2 b3 (8 + i)]
      have f3 := testBit_eq_false_of_lt hb3 (k := 8) (i := 8 + i) (by omega)
      simp [hi, (by omega : 8 + i < 64), decide_eq_false (by omega : ¬ 24 ≤ 8 + i),
            decide_eq_false (by omega : ¬ 16 ≤ 8 + i),
            (by omega : 8 ≤ 8 + i), (by omega : 8 + i - 8 = i), f3]
    · simp [decide_eq_false hi, testBit_eq_false_of_lt hb2 (k := 8) (i := i) (by omega)]
  · apply UInt8.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    rw [u8_extract_lowByte_testBit w]
    by_cases hi : i < 8
    · rw [pack4_testBit b0 b1 b2 b3 i]
      simp [hi, decide_eq_false (by omega : ¬ 24 ≤ i),
            decide_eq_false (by omega : ¬ 16 ≤ i), decide_eq_false (by omega : ¬ 8 ≤ i)]
    · simp [decide_eq_false hi, testBit_eq_false_of_lt hb3 (k := 8) (i := i) (by omega)]

/-- 32-bit big-endian reverse-roundtrip theorem. -/
theorem putU32BE_getU32BE (bs : List UInt8) (w : UInt64) (rest : List UInt8)
    (h : getU32BE bs = some (w, rest)) : putU32BE w rest = bs := by
  cases bs with
  | nil => simp [getU32BE] at h
  | cons b0 r0 =>
    cases r0 with
    | nil => simp [getU32BE] at h
    | cons b1 r1 =>
      cases r1 with
      | nil => simp [getU32BE] at h
      | cons b2 r2 =>
        cases r2 with
        | nil => simp [getU32BE] at h
        | cons b3 r3 =>
          simp only [getU32BE, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hr := pack4_bytes_roundtrip b0 b1 b2 b3
          unfold putU32BE
          simp only [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]

/-- 32-bit little-endian reverse-roundtrip theorem. -/
theorem putU32LE_getU32LE (bs : List UInt8) (w : UInt64) (rest : List UInt8)
    (h : getU32LE bs = some (w, rest)) : putU32LE w rest = bs := by
  cases bs with
  | nil => simp [getU32LE] at h
  | cons b0 r0 =>
    cases r0 with
    | nil => simp [getU32LE] at h
    | cons b1 r1 =>
      cases r1 with
      | nil => simp [getU32LE] at h
      | cons b2 r2 =>
        cases r2 with
        | nil => simp [getU32LE] at h
        | cons b3 r3 =>
          simp only [getU32LE, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have heq :
              (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)) =
              ((b3.toUInt64 <<< 24) ||| (b2.toUInt64 <<< 16) ||| (b1.toUInt64 <<< 8) ||| b0.toUInt64) := by
            apply UInt64.toNat_inj.mp
            apply Nat.eq_of_testBit_eq
            intro i
            simp only [UInt64.toNat_or, Nat.testBit_or]
            cases (b0.toUInt64).toNat.testBit i <;>
            cases (b1.toUInt64 <<< 8).toNat.testBit i <;>
            cases (b2.toUInt64 <<< 16).toNat.testBit i <;>
            cases (b3.toUInt64 <<< 24).toNat.testBit i <;> rfl
          rw [heq]
          have hr := pack4_bytes_roundtrip b3 b2 b1 b0
          unfold putU32LE
          simp only [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]

/-- 256-bit `Hash256` big-endian reverse-roundtrip theorem. -/
theorem putHash256BE_getHash256BE (bs : List UInt8) (h : Hash256) (rest : List UInt8)
    (heq : getHash256BE bs = some (h, rest)) : putHash256BE h rest = bs := by
  unfold getHash256BE at heq
  split at heq; · cases heq
  rename_i h0 r1 hg0
  split at heq; · cases heq
  rename_i h1 r2 hg1
  split at heq; · cases heq
  rename_i h2 r3 hg2
  split at heq; · cases heq
  rename_i h3 r4 hg3
  split at heq; · cases heq
  rename_i h4 r5 hg4
  split at heq; · cases heq
  rename_i h5 r6 hg5
  split at heq; · cases heq
  rename_i h6 r7 hg6
  split at heq; · cases heq
  rename_i h7 r8 hg7
  simp only [Option.some.injEq, Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  unfold putHash256BE Hash256.mk8
  dsimp only
  rw [putU32BE_getU32BE _ _ _ hg7,
      putU32BE_getU32BE _ _ _ hg6,
      putU32BE_getU32BE _ _ _ hg5,
      putU32BE_getU32BE _ _ _ hg4,
      putU32BE_getU32BE _ _ _ hg3,
      putU32BE_getU32BE _ _ _ hg2,
      putU32BE_getU32BE _ _ _ hg1,
      putU32BE_getU32BE _ _ _ hg0]

/-- **Canonicality (reverse-roundtrip) theorem:** every byte sequence accepted by
`decodeEnvelopeBytes` is bit-for-bit identical to `encodeEnvelopeBytes env.typeAddr env.payload`
(no non-canonical framing, padding, or trailing bytes can ever decode). -/
theorem encodeEnvelopeBytes_decodeEnvelopeBytes (raw : List UInt8) (env : BlobEnvelope)
    (h : decodeEnvelopeBytes raw = some env) :
    encodeEnvelopeBytes env.typeAddr env.payload = raw := by
  unfold decodeEnvelopeBytes at h
  split at h
  · rename_i b0 b1 b2 b3 r0
    split at h
    · rename_i hmagic
      simp only [Bool.and_eq_true, u8Eq_iff] at hmagic
      rcases hmagic with ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩
      subst hb0; subst hb1; subst hb2; subst hb3
      split at h; · cases h
      rename_i ver r1 hver
      split at h
      · rename_i hverEq
        have hverV : ver = envelopeVersion := (u64Eq_iff _ _).mp hverEq
        subst hverV
        split at h; · cases h
        rename_i ta r2 hta
        split at h; · cases h
        rename_i payloadLen payload hlen
        split at h
        · rename_i hchk
          simp only [Option.some.injEq] at h
          subst h
          rw [Bool.and_eq_true, listHasLenU64_iff] at hchk
          have hlenEq : listLenU64 payload = payloadLen := by
            rw [listLenU64_eq, hchk.2]
            exact UInt64.ofNat_toNat
          unfold encodeEnvelopeBytes
          dsimp only
          rw [hlenEq,
              putU32LE_getU32LE _ _ _ hlen,
              putHash256BE_getHash256BE _ _ _ hta,
              putU32LE_getU32LE _ _ _ hver]
        · cases h
      · cases h
    · cases h
  · cases h

/-- **Integrity rejection theorem:** any raw blob whose hash disagrees with `expectedHash`
(disk bit-flip / tampering) is rejected with `errCorrupt` (`74`). -/
theorem verifyEnvelopeWith_rejects_bad_hash (hashFn : List UInt8 → Hash256)
    (expectedHash expectedType : Hash256) (raw : List UInt8)
    (hbad : hashFn raw ≠ expectedHash) :
    verifyEnvelopeWith hashFn expectedHash expectedType raw = Except.error errCorrupt := by
  unfold verifyEnvelopeWith
  have hne : Hash256.eq (hashFn raw) expectedHash = false := by
    cases heq : Hash256.eq (hashFn raw) expectedHash
    · rfl
    · exact absurd ((hash256_eq_iff _ _).mp heq) hbad
  simp [hne]

/-- **Schema rejection theorem:** any hash-valid decoded envelope whose `typeAddr` disagrees
with `expectedType` is rejected with `errTypeMismatch` (`71`). -/
theorem verifyEnvelopeWith_rejects_bad_type (hashFn : List UInt8 → Hash256)
    (expectedHash expectedType : Hash256) (raw : List UInt8) (env : BlobEnvelope)
    (hhash : hashFn raw = expectedHash)
    (hdec : decodeEnvelopeBytes raw = some env)
    (hbadType : env.typeAddr ≠ expectedType) :
    verifyEnvelopeWith hashFn expectedHash expectedType raw = Except.error errTypeMismatch := by
  unfold verifyEnvelopeWith
  have hok : Hash256.eq (hashFn raw) expectedHash = true := (hash256_eq_iff _ _).mpr hhash
  have hne : Hash256.eq env.typeAddr expectedType = false := by
    cases heq : Hash256.eq env.typeAddr expectedType
    · rfl
    · exact absurd ((hash256_eq_iff _ _).mp heq) hbadType
  simp [hok, hdec, hne]

/-- **Malformed-envelope rejection theorem:** any hash-valid blob whose wire framing fails
`decodeEnvelopeBytes` is rejected with `errCorrupt` (`74`). -/
theorem verifyEnvelopeWith_rejects_malformed (hashFn : List UInt8 → Hash256)
    (expectedHash expectedType : Hash256) (raw : List UInt8)
    (hhash : hashFn raw = expectedHash)
    (hbadEnv : decodeEnvelopeBytes raw = none) :
    verifyEnvelopeWith hashFn expectedHash expectedType raw = Except.error errCorrupt := by
  unfold verifyEnvelopeWith
  have hok : Hash256.eq (hashFn raw) expectedHash = true := (hash256_eq_iff _ _).mpr hhash
  simp [hok, hbadEnv]

/-- **Honest acceptance theorem:** an honestly encoded `IXOB` blob passes `verifyEnvelopeWith`
against its own digest and `typeAddr`, returning the exact original `payload`. -/
theorem verifyEnvelopeWith_accepts_honest (hashFn : List UInt8 → Hash256)
    (ta : Hash256) (payload : List UInt8)
    (hta : Hash256.WellBounded ta) (hlen : payload.length ≤ maxBlobPayload.toNat) :
    let raw := encodeEnvelopeBytes ta payload
    verifyEnvelopeWith hashFn (hashFn raw) ta raw = Except.ok payload := by
  intro raw
  unfold verifyEnvelopeWith
  have hhash : Hash256.eq (hashFn raw) (hashFn raw) = true := (hash256_eq_iff _ _).mpr rfl
  have htaEq : Hash256.eq ta ta = true := (hash256_eq_iff _ _).mpr rfl
  have hdec : decodeEnvelopeBytes raw = some { typeAddr := ta, payload := payload } :=
    decodeEnvelopeBytes_encodeEnvelopeBytes ta payload hta hlen
  simp [hhash, hdec, htaEq]

/-- **Accept-means-fidelity theorem:** `verifyEnvelopeWith` returns `Except.ok payload` only
when both the content digest equals `expectedHash` and the envelope decodes with schema
`expectedType` and exact `payload`. -/
theorem verifyEnvelopeWith_ok_implies (hashFn : List UInt8 → Hash256)
    (expectedHash expectedType : Hash256) (raw payload : List UInt8)
    (h : verifyEnvelopeWith hashFn expectedHash expectedType raw = Except.ok payload) :
    hashFn raw = expectedHash ∧
      decodeEnvelopeBytes raw = some { typeAddr := expectedType, payload := payload } := by
  unfold verifyEnvelopeWith at h
  cases hh : Hash256.eq (hashFn raw) expectedHash
  · simp [hh] at h
  · simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hd : decodeEnvelopeBytes raw with
    | none => simp [hd] at h
    | some env =>
      simp only [hd] at h
      cases ht : Hash256.eq env.typeAddr expectedType
      · simp [ht] at h
      · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
        have hhashEq : hashFn raw = expectedHash := (hash256_eq_iff _ _).mp hh
        have htypeEq : env.typeAddr = expectedType := (hash256_eq_iff _ _).mp ht
        cases env with
        | mk ta pl =>
          simp only at htypeEq h
          subst htypeEq; subst h
          exact ⟨hhashEq, rfl⟩

/-- **Cache type-safety theorem:** a hit in `lookupStoreCache` guarantees a cached entry
matching BOTH `blobHash` and `expectedType`. -/
theorem lookupStoreCache_hit_matches_both (cache : List StoreCacheEntry)
    (bh et : Hash256) (r : StoreResp)
    (h : lookupStoreCache cache bh et = some r) :
    ∃ e ∈ cache, e.blobHash = bh ∧ e.typeAddr = et ∧ e.resp = r := by
  induction cache with
  | nil => simp [lookupStoreCache] at h
  | cons e rest ih =>
    unfold lookupStoreCache at h
    cases hmatch : (Hash256.eq e.blobHash bh && Hash256.eq e.typeAddr et)
    · simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨e', hmem, hbh, het, hr⟩
      exact ⟨e', List.mem_cons_of_mem e hmem, hbh, het, hr⟩
    · simp only [hmatch, ↓reduceIte, Option.some.injEq] at h
      rw [Bool.and_eq_true, hash256_eq_iff, hash256_eq_iff] at hmatch
      exact ⟨e, List.mem_cons_self .., hmatch.1, hmatch.2, h⟩

private theorem takeStoreU64Go_eq_take (rem : UInt64) (acc xs : List StoreCacheEntry) :
    takeStoreU64Go rem acc xs = acc.reverse ++ xs.take rem.toNat := by
  induction xs generalizing rem acc with
  | nil =>
    simp [takeStoreU64Go, revAcc_eq]
  | cons e rest ih =>
    unfold takeStoreU64Go
    cases hz : u64Eq rem 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : rem ≠ 0 := fun h0 => by rw [(u64Eq_iff rem 0).mpr h0] at hz; cases hz
      have hpos : 0 < rem.toNat := by
        cases hn : rem.toNat with
        | zero => exact absurd (UInt64.toNat_inj.mp hn) hne
        | succ _ => omega
      have hsub : (rem - 1).toNat = rem.toNat - 1 := by
        have hle : (1 : UInt64) ≤ rem := UInt64.le_iff_toNat_le.mpr hpos
        rw [UInt64.toNat_sub_of_le rem 1 hle]
        rfl
      rw [ih (rem - 1) (e :: acc), hsub, List.reverse_cons, List.append_assoc]
      cases hn : rem.toNat with
      | zero => omega
      | succ k => simp
    · have h0 : rem = 0 := (u64Eq_iff rem 0).mp hz
      subst h0
      simp [revAcc_eq]

/-- Exact specification of `takeStoreU64`: equals `cache.take maxCap.toNat`. -/
theorem takeStoreU64_eq_take (maxCap : UInt64) (cache : List StoreCacheEntry) :
    takeStoreU64 maxCap cache = cache.take maxCap.toNat := by
  simpa [takeStoreU64] using takeStoreU64Go_eq_take maxCap [] cache

/-- Truncation bound for `takeStoreU64`. -/
theorem takeStoreU64_length (maxCap : UInt64) (cache : List StoreCacheEntry) :
    (takeStoreU64 maxCap cache).length ≤ maxCap.toNat := by
  rw [takeStoreU64_eq_take, List.length_take]
  exact Nat.min_le_left _ _

/-- `removeStoreCacheHash` returns a sublist of the input cache. -/
theorem removeStoreCacheHash_sublist (bh : Hash256) (cache : List StoreCacheEntry) :
    (removeStoreCacheHash bh cache).Sublist cache := by
  induction cache with
  | nil => exact List.Sublist.slnil
  | cons e rest ih =>
    unfold removeStoreCacheHash
    split
    · exact List.Sublist.cons e ih
    · exact List.Sublist.cons_cons e ih

/-- No entry remaining after `removeStoreCacheHash bh` carries `blobHash = bh`. -/
theorem removeStoreCacheHash_not_mem (bh : Hash256) (cache : List StoreCacheEntry)
    (e : StoreCacheEntry) (h : e ∈ removeStoreCacheHash bh cache) :
    e.blobHash ≠ bh := by
  induction cache with
  | nil => simp [removeStoreCacheHash] at h
  | cons x rest ih =>
    unfold removeStoreCacheHash at h
    cases hmatch : Hash256.eq x.blobHash bh
    · simp only [hmatch, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hrest
      · intro heq
        rw [(hash256_eq_iff _ _).mpr heq] at hmatch
        cases hmatch
      · exact ih hrest
    · simp only [hmatch, ↓reduceIte] at h
      exact ih h

/-- `removeStoreCacheHash` never increases cache length. -/
theorem removeStoreCacheHash_length_le (bh : Hash256) (cache : List StoreCacheEntry) :
    (removeStoreCacheHash bh cache).length ≤ cache.length :=
  (removeStoreCacheHash_sublist bh cache).length_le

/-- If `cache` already contains an entry with `blobHash = bh`, `removeStoreCacheHash bh`
strictly decreases its length by at least 1. -/
theorem removeStoreCacheHash_length_lt_of_mem (bh : Hash256) (cache : List StoreCacheEntry)
    (e : StoreCacheEntry) (hmem : e ∈ cache) (hbh : e.blobHash = bh) :
    (removeStoreCacheHash bh cache).length < cache.length := by
  induction cache with
  | nil => cases hmem
  | cons x rest ih =>
    unfold removeStoreCacheHash
    cases hmatch : Hash256.eq x.blobHash bh
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · rw [(hash256_eq_iff _ _).mpr hbh] at hmatch; cases hmatch
      · exact Nat.succ_lt_succ (ih hrest)
    · simp only [↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (removeStoreCacheHash_length_le bh rest)

/-- **Cache capacity bound theorem:** `insertStoreCache` always preserves the `maxCap` bound. -/
theorem insertStoreCache_bounded (maxCap : UInt64) (cache : List StoreCacheEntry)
    (entry : StoreCacheEntry) :
    (insertStoreCache maxCap cache entry).length ≤ maxCap.toNat :=
  takeStoreU64_length maxCap (entry :: removeStoreCacheHash entry.blobHash cache)

/-- Evicting the cache guarantees every subsequent lookup misses. -/
theorem lookupStoreCache_evict (cache : List StoreCacheEntry) (bh et : Hash256) :
    lookupStoreCache (evictStoreCache cache) bh et = none := rfl

/-- A hit in `lookupStoreCacheAnyType` witnesses a cached entry with matching `blobHash`. -/
theorem lookupStoreCacheAnyType_hit_mem (cache : List StoreCacheEntry)
    (bh ta : Hash256) (sz : UInt64)
    (h : lookupStoreCacheAnyType cache bh = some (ta, sz)) :
    ∃ e ∈ cache, e.blobHash = bh ∧ e.typeAddr = ta ∧ e.size = sz := by
  induction cache with
  | nil => simp [lookupStoreCacheAnyType] at h
  | cons e rest ih =>
    unfold lookupStoreCacheAnyType at h
    cases hmatch : Hash256.eq e.blobHash bh
    · simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨e', hmem, hbh, hta, hsz⟩
      exact ⟨e', List.mem_cons_of_mem e hmem, hbh, hta, hsz⟩
    · simp only [hmatch, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨e, List.mem_cons_self .., (hash256_eq_iff _ _).mp hmatch, h.1, h.2⟩

/-- Every entry retained by `insertStoreCache` is either the newly inserted entry or already
present in `cache` (preserving cache validity invariants across insertions). -/
theorem insertStoreCache_mem (maxCap : UInt64) (cache : List StoreCacheEntry)
    (entry x : StoreCacheEntry) (h : x ∈ insertStoreCache maxCap cache entry) :
    x = entry ∨ x ∈ cache := by
  unfold insertStoreCache at h
  rw [takeStoreU64_eq_take] at h
  have hmem := List.mem_of_mem_take h
  rcases List.mem_cons.mp hmem with rfl | hrem
  · exact Or.inl rfl
  · exact Or.inr ((removeStoreCacheHash_sublist entry.blobHash cache).subset hrem)

end IxOS.ObjectStoreCodec

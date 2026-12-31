/-!
# Standalone Pure-Lean RFC 7693 `BLAKE2b-512` & `B2M16` (`IxCC.Crypto.B2M16`)

Self-contained zero-import implementation of RFC 7693 `BLAKE2b-512` and the
`Ix 1.0` `B2M16` 16 KiB streaming Merkle tree for `IxCC` (keeping `IxCC`
dependency-free from root `Ix`).

Wire-identical to `Ix.Crypto.Blake2b512` and `Ix.Address.B2M16`:
- `chunkSize = 16,384` bytes (`N = max(1, ceil(L / 16384))`)
- `leftSplit N = 2 ^ floor(log2(N - 1))` for `N >= 2`
- `ix/b2m/leaf/v1\0\0` `salt[0..16]`: `idx_u64_le || len_u32_le || is_root_u32_le`
- `ix/b2m/node/v1\0\0` `salt[0..16]`: `is_root_u32_le || 0u96`
- `ix/comm/v1\0\0\0\0\0\0`: single-block 128 B `secret[64] || payload[64]`
- Zero `sorry`, zero `native_decide`, zero `bv_decide`, zero `@[extern]`,
  zero `@[implemented_by]`.
-/

set_option autoImplicit false

namespace IxCC.Crypto.B2M16

/-! ## Little-Endian Helpers & `Digest64` -/

/-- Byte `i` of `bytes`, or zero past the end. -/
@[inline] def byteOrZero (bytes : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bytes.size then bytes[i]'h else 0

/-- 64-bit little-endian word at byte offset `i`, zero-padded past the end. -/
@[inline] def word64 (bytes : ByteArray) (i : Nat) : UInt64 :=
  (byteOrZero bytes i).toUInt64
    ||| ((byteOrZero bytes (i + 1)).toUInt64 <<< 8)
    ||| ((byteOrZero bytes (i + 2)).toUInt64 <<< 16)
    ||| ((byteOrZero bytes (i + 3)).toUInt64 <<< 24)
    ||| ((byteOrZero bytes (i + 4)).toUInt64 <<< 32)
    ||| ((byteOrZero bytes (i + 5)).toUInt64 <<< 40)
    ||| ((byteOrZero bytes (i + 6)).toUInt64 <<< 48)
    ||| ((byteOrZero bytes (i + 7)).toUInt64 <<< 56)

/-- Append eight little-endian bytes of `w` to `bytes`. -/
@[inline] def pushWord64 (bytes : ByteArray) (w : UInt64) : ByteArray :=
  (((((((bytes.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
    (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push
    (w >>> 48).toUInt8).push (w >>> 56).toUInt8

/-- Append four little-endian bytes of `w` to `bytes`. -/
@[inline] def pushWord32 (bytes : ByteArray) (w : UInt32) : ByteArray :=
  (((bytes.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8

/-- A 64-byte (512-bit) `BLAKE2b-512` digest as eight little-endian `UInt64` words. -/
structure Digest64 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64
  w6 : UInt64
  w7 : UInt64
  deriving BEq, DecidableEq, Inhabited, Hashable

namespace Digest64

/-- All-zero 64-byte digest. -/
def zero : Digest64 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Encode `d` as exact 64 little-endian bytes. -/
def toBytes (d : Digest64) : ByteArray :=
  [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7].foldl
    pushWord64 (ByteArray.emptyWithCapacity 64)

/-- Decode `Digest64` from exactly 64 bytes. -/
def ofBytes? (bytes : ByteArray) : Option Digest64 :=
  if bytes.size = 64 then
    some ⟨word64 bytes 0, word64 bytes 8, word64 bytes 16, word64 bytes 24,
      word64 bytes 32, word64 bytes 40, word64 bytes 48, word64 bytes 56⟩
  else none

/-- Decode `Digest64` at byte offset `offset` (requires `offset + 64 ≤ bytes.size`). -/
def ofBytesAt? (bytes : ByteArray) (offset : Nat) : Option Digest64 :=
  if offset + 64 ≤ bytes.size then
    some ⟨word64 bytes offset, word64 bytes (offset + 8),
      word64 bytes (offset + 16), word64 bytes (offset + 24),
      word64 bytes (offset + 32), word64 bytes (offset + 40),
      word64 bytes (offset + 48), word64 bytes (offset + 56)⟩
  else none

def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

def hexValue? (c : Char) : Option UInt8 :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48).toUInt8
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87).toUInt8
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 55).toUInt8
  else none

def hexBytes? : List Char → ByteArray → Option ByteArray
  | [], acc => some acc
  | [_], _ => none
  | hi :: lo :: rest, acc =>
    match hexValue? hi, hexValue? lo with
    | some h, some l => hexBytes? rest (acc.push ((h <<< 4) ||| l))
    | _, _ => none

/-- Lowercase 128-char hex string. -/
def toHex (d : Digest64) : String :=
  String.ofList <| d.toBytes.data.toList.flatMap fun (byte : UInt8) =>
    [hexDigit (byte >>> 4), hexDigit (byte &&& 15)]

/-- Parse 128-char hex string. -/
def ofHex? (text : String) : Option Digest64 :=
  (hexBytes? text.toList ByteArray.empty).bind ofBytes?

instance : Repr Digest64 := ⟨fun d _ => Std.Format.text d.toHex⟩

private def word64Bytes (w : UInt64) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
    (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]

private theorem pushWord64_toList (bytes : ByteArray) (w : UInt64) :
    (pushWord64 bytes w).data.toList = bytes.data.toList ++ word64Bytes w := by
  simp [pushWord64, word64Bytes, ByteArray.push, List.append_assoc]

private theorem foldl_pushWord64_toList (acc : ByteArray) (ws : List UInt64) :
    (ws.foldl pushWord64 acc).data.toList =
      acc.data.toList ++ ws.flatMap word64Bytes := by
  induction ws generalizing acc with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, pushWord64_toList, List.append_assoc]

/-- Little-endian digest for consumers that already store their expected
value as a list. No intermediate byte buffer is needed for comparison. -/
def toByteList (d : Digest64) : List UInt8 :=
  [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7].flatMap word64Bytes

theorem toByteList_eq (d : Digest64) : d.toByteList = d.toBytes.data.toList := by
  unfold toBytes
  rw [foldl_pushWord64_toList]
  rfl

/-- Every `Digest64.toBytes` has exact size 64. -/
theorem toBytes_size (d : Digest64) : d.toBytes.size = 64 := by
  rw [ByteArray.size, ← Array.length_toList]
  unfold toBytes
  rw [foldl_pushWord64_toList]
  simp only [ByteArray.emptyWithCapacity, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.length_append, word64Bytes, List.length_cons, List.length_nil]
  rfl

end Digest64

/-! ## RFC 7693 `BLAKE2b` Compression Core -/

/-- RFC 7693 §2.6 initialization vector `IV[0..7]`. -/
def iv : Digest64 :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

/-- A 128-byte message block as sixteen little-endian `UInt64` words. -/
structure Block where
  m0 : UInt64
  m1 : UInt64
  m2 : UInt64
  m3 : UInt64
  m4 : UInt64
  m5 : UInt64
  m6 : UInt64
  m7 : UInt64
  m8 : UInt64
  m9 : UInt64
  m10 : UInt64
  m11 : UInt64
  m12 : UInt64
  m13 : UInt64
  m14 : UInt64
  m15 : UInt64
  deriving BEq, DecidableEq, Inhabited

/-- All-zero 128-byte block. -/
def Block.zero : Block := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Working vector `v[0..15]`. -/
structure State where
  v0 : UInt64
  v1 : UInt64
  v2 : UInt64
  v3 : UInt64
  v4 : UInt64
  v5 : UInt64
  v6 : UInt64
  v7 : UInt64
  v8 : UInt64
  v9 : UInt64
  v10 : UInt64
  v11 : UInt64
  v12 : UInt64
  v13 : UInt64
  v14 : UInt64
  v15 : UInt64
  deriving BEq, DecidableEq, Inhabited

@[inline] def rotR64 (x n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

/-- RFC 7693 §3.1 quarter-round `G`. -/
@[inline] def mix (a b c d x y : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let a := a + b + x
  let d := rotR64 (d ^^^ a) 32
  let c := c + d
  let b := rotR64 (b ^^^ c) 24
  let a := a + b + y
  let d := rotR64 (d ^^^ a) 16
  let c := c + d
  let b := rotR64 (b ^^^ c) 63
  (a, b, c, d)

/-- RFC 7693 §2.7 message word permutation `SIGMA[r mod 10]` for rounds `0..11`
(direct 12-arm match avoids pulling `Nat.mod` into the `B2M16` closure). -/
def sigmaBlock (r : Nat) (m : Block) : Block :=
  match r with
  | 0 | 10 => m
  | 1 | 11 => ⟨m.m14, m.m10, m.m4, m.m8, m.m9, m.m15, m.m13, m.m6,
               m.m1, m.m12, m.m0, m.m2, m.m11, m.m7, m.m5, m.m3⟩
  | 2 => ⟨m.m11, m.m8, m.m12, m.m0, m.m5, m.m2, m.m15, m.m13,
          m.m10, m.m14, m.m3, m.m6, m.m7, m.m1, m.m9, m.m4⟩
  | 3 => ⟨m.m7, m.m9, m.m3, m.m1, m.m13, m.m12, m.m11, m.m14,
          m.m2, m.m6, m.m5, m.m10, m.m4, m.m0, m.m15, m.m8⟩
  | 4 => ⟨m.m9, m.m0, m.m5, m.m7, m.m2, m.m4, m.m10, m.m15,
          m.m14, m.m1, m.m11, m.m12, m.m6, m.m8, m.m3, m.m13⟩
  | 5 => ⟨m.m2, m.m12, m.m6, m.m10, m.m0, m.m11, m.m8, m.m3,
          m.m4, m.m13, m.m7, m.m5, m.m15, m.m14, m.m1, m.m9⟩
  | 6 => ⟨m.m12, m.m5, m.m1, m.m15, m.m14, m.m13, m.m4, m.m10,
          m.m0, m.m7, m.m6, m.m3, m.m9, m.m2, m.m8, m.m11⟩
  | 7 => ⟨m.m13, m.m11, m.m7, m.m14, m.m12, m.m1, m.m3, m.m9,
          m.m5, m.m0, m.m15, m.m4, m.m8, m.m6, m.m2, m.m10⟩
  | 8 => ⟨m.m6, m.m15, m.m14, m.m9, m.m11, m.m3, m.m0, m.m8,
          m.m12, m.m2, m.m13, m.m7, m.m1, m.m4, m.m10, m.m5⟩
  | _ => ⟨m.m10, m.m2, m.m8, m.m4, m.m7, m.m6, m.m1, m.m5,
          m.m15, m.m11, m.m9, m.m14, m.m3, m.m12, m.m13, m.m0⟩

def roundCol (s : State) (pm : Block) : State :=
  let (v0, v4, v8, v12) := mix s.v0 s.v4 s.v8 s.v12 pm.m0 pm.m1
  let (v1, v5, v9, v13) := mix s.v1 s.v5 s.v9 s.v13 pm.m2 pm.m3
  let (v2, v6, v10, v14) := mix s.v2 s.v6 s.v10 s.v14 pm.m4 pm.m5
  let (v3, v7, v11, v15) := mix s.v3 s.v7 s.v11 s.v15 pm.m6 pm.m7
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩

def roundDiag (s : State) (pm : Block) : State :=
  let (v0, v5, v10, v15) := mix s.v0 s.v5 s.v10 s.v15 pm.m8 pm.m9
  let (v1, v6, v11, v12) := mix s.v1 s.v6 s.v11 s.v12 pm.m10 pm.m11
  let (v2, v7, v8, v13) := mix s.v2 s.v7 s.v8 s.v13 pm.m12 pm.m13
  let (v3, v4, v9, v14) := mix s.v3 s.v4 s.v9 s.v14 pm.m14 pm.m15
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩

def round (r : Nat) (s : State) (m : Block) : State :=
  let pm := sigmaBlock r m
  roundDiag (roundCol s pm) pm

def roundsFrom (r : Nat) : Nat → State → Block → State
  | 0, s, _ => s
  | k + 1, s, m => roundsFrom (r + 1) k (round r s m) m

def rounds12 (s : State) (m : Block) : State :=
  roundsFrom 0 12 s m

def initCompressState (h : Digest64) (tLo tHi : UInt64) (isLast : Bool) : State :=
  let f0 : UInt64 := if isLast then 0xffffffffffffffff else 0
  ⟨h.w0, h.w1, h.w2, h.w3, h.w4, h.w5, h.w6, h.w7,
   iv.w0, iv.w1, iv.w2, iv.w3, iv.w4 ^^^ tLo, iv.w5 ^^^ tHi, iv.w6 ^^^ f0, iv.w7⟩

def finalizeCompress (h : Digest64) (v : State) : Digest64 :=
  ⟨h.w0 ^^^ v.v0 ^^^ v.v8, h.w1 ^^^ v.v1 ^^^ v.v9,
   h.w2 ^^^ v.v2 ^^^ v.v10, h.w3 ^^^ v.v3 ^^^ v.v11,
   h.w4 ^^^ v.v4 ^^^ v.v12, h.w5 ^^^ v.v5 ^^^ v.v13,
   h.w6 ^^^ v.v6 ^^^ v.v14, h.w7 ^^^ v.v7 ^^^ v.v15⟩

/-- RFC 7693 §3.2 BLAKE2b compression function `F(h, m, t, f)`. -/
def compress (h : Digest64) (m : Block) (tLo tHi : UInt64) (isLast : Bool) : Digest64 :=
  finalizeCompress h (rounds12 (initCompressState h tLo tHi isLast) m)

/-- Read a 128-byte little-endian block from `bytes` starting at `offset`, zero-padded. -/
def bytesBlock (bytes : ByteArray) (offset : Nat) : Block :=
  ⟨word64 bytes offset, word64 bytes (offset + 8),
   word64 bytes (offset + 16), word64 bytes (offset + 24),
   word64 bytes (offset + 32), word64 bytes (offset + 40),
   word64 bytes (offset + 48), word64 bytes (offset + 56),
   word64 bytes (offset + 64), word64 bytes (offset + 72),
   word64 bytes (offset + 80), word64 bytes (offset + 88),
   word64 bytes (offset + 96), word64 bytes (offset + 104),
   word64 bytes (offset + 112), word64 bytes (offset + 120)⟩

/-- Assemble `left || right` (128 bytes) directly into a single `Block`. -/
def pair64Block (left right : Digest64) : Block :=
  ⟨left.w0, left.w1, left.w2, left.w3, left.w4, left.w5, left.w6, left.w7,
   right.w0, right.w1, right.w2, right.w3, right.w4, right.w5, right.w6, right.w7⟩

/-- RFC 7693 §2.5 parameter-block initialization with `salt[0..16]` and `personal[0..16]`. -/
def initState (outLen : UInt8 := 64) (keyLen : UInt8 := 0)
    (salt : ByteArray := ByteArray.empty)
    (personal : ByteArray := ByteArray.empty) : Digest64 :=
  let p0 : UInt64 := (0x01010000 : UInt64) ||| (keyLen.toUInt64 <<< 8) ||| outLen.toUInt64
  let p4 : UInt64 := word64 salt 0
  let p5 : UInt64 := word64 salt 8
  let p6 : UInt64 := word64 personal 0
  let p7 : UInt64 := word64 personal 8
  ⟨iv.w0 ^^^ p0, iv.w1, iv.w2, iv.w3,
   iv.w4 ^^^ p4, iv.w5 ^^^ p5, iv.w6 ^^^ p6, iv.w7 ^^^ p7⟩

def initState512 (salt : ByteArray := ByteArray.empty)
    (personal : ByteArray := ByteArray.empty) : Digest64 :=
  initState 64 0 salt personal

def initState512Plain : Digest64 :=
  initState 64 0 ByteArray.empty ByteArray.empty

@[inline] def addCounter (tLo tHi delta : UInt64) : UInt64 × UInt64 :=
  let nextLo := tLo + delta
  let nextHi := if nextLo < tLo then tHi + 1 else tHi
  (nextLo, nextHi)

def chainBlocks (h : Digest64) (blockAt : Nat → Block) (tLo tHi : UInt64) (startIdx : Nat) :
    Nat → Digest64 × UInt64 × UInt64
  | 0 => (h, tLo, tHi)
  | n + 1 =>
    let (tLo', tHi') := addCounter tLo tHi 128
    let h' := compress h (blockAt startIdx) tLo' tHi' false
    chainBlocks h' blockAt tLo' tHi' (startIdx + 1) n

def hashBlocksFrom (h : Digest64) (tLo tHi : UInt64) (totalLen : Nat)
    (blockAt : Nat → Block) : Digest64 :=
  if totalLen = 0 then
    compress h Block.zero tLo tHi true
  else
    let numFull := ((totalLen - 1).toUInt64 >>> 7).toNat
    let finalLen := totalLen - (numFull.toUInt64 <<< 7).toNat
    let pre := chainBlocks h blockAt tLo tHi 0 numFull
    let fin := addCounter pre.2.1 pre.2.2 finalLen.toUInt64
    compress pre.1 (blockAt numFull) fin.1 fin.2 true

def hashWithInit (h : Digest64) (bytes : ByteArray) : Digest64 :=
  hashBlocksFrom h 0 0 bytes.size (fun i => bytesBlock bytes (i.toUInt64 <<< 7).toNat)

/-- Unkeyed RFC 7693 `BLAKE2b-512` with `salt[0..16]` and `personal[0..16]`. -/
def hashWithSaltPersonal (salt personal bytes : ByteArray) : Digest64 :=
  hashWithInit (initState512 salt personal) bytes

/-- Standard unkeyed, unpersonalized RFC 7693 `BLAKE2b-512`. -/
def hash (bytes : ByteArray) : Digest64 :=
  hashWithInit initState512Plain bytes

/-- Single-block 2-to-1 compression of `left || right` (128 bytes = 1 compression). -/
def hashPair64WithSaltPersonal (salt personal : ByteArray) (left right : Digest64) : Digest64 :=
  compress (initState512 salt personal) (pair64Block left right) 128 0 true

/-! ## Frozen `/v1` `personal` Tags (Bit-Identical to `Ix.Crypto.Blake2b512.DomainTag`) -/

/-- Exact 16-byte `personal` for `B2M16` leaf (`"ix/b2m/leaf/v1\0\0"`). -/
def ixB2mLeafPersonal : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x62, 0x32, 0x6d, 0x2f, 0x6c,
                 0x65, 0x61, 0x66, 0x2f, 0x76, 0x31, 0x00, 0x00]

/-- Exact 16-byte `personal` for `B2M16` internal node (`"ix/b2m/node/v1\0\0"`). -/
def ixB2mNodePersonal : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x62, 0x32, 0x6d, 0x2f, 0x6e,
                 0x6f, 0x64, 0x65, 0x2f, 0x76, 0x31, 0x00, 0x00]

/-- Exact 16-byte `personal` for `Ix 1.0` `CommV1` (`"ix/comm/v1\0\0\0\0\0\0"`). -/
def ixCommPersonal : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x63, 0x6f, 0x6d, 0x6d, 0x2f,
                 0x76, 0x31, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- Exact 16-byte `personal` for `MerkleV1` leaf (`"ix/mrk/leaf/v1\0\0"`). -/
def ixMrkLeafPersonal : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x6d, 0x72, 0x6b, 0x2f, 0x6c,
                 0x65, 0x61, 0x66, 0x2f, 0x76, 0x31, 0x00, 0x00]

/-- Exact 16-byte `personal` for `MerkleV1` internal node (`"ix/mrk/node/v1\0\0"`). -/
def ixMrkNodePersonal : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x6d, 0x72, 0x6b, 0x2f, 0x6e,
                 0x6f, 0x64, 0x65, 0x2f, 0x76, 0x31, 0x00, 0x00]

/-! ## `B2M16` 16 KiB Streaming Merkle Tree (Wire-Identical to `Ix.Address.B2M16`) -/

/-- Leaf chunk size in bytes (16 KiB). -/
def chunkSize : Nat := 16384

/-- Number of leaf chunks for a message of length `byteLen` (`>= 1`). -/
def chunkCount (byteLen : Nat) : Nat :=
  if byteLen = 0 then 1 else ((byteLen + 16383).toUInt64 >>> 14).toNat

/-- Exact expected byte length of chunk `idx` within a message of length `byteLen`. -/
def chunkLen (byteLen idx : Nat) : Nat :=
  if byteLen = 0 then 0
  else
    let start := (idx.toUInt64 <<< 14).toNat
    if start + chunkSize ≤ byteLen then chunkSize
    else if start < byteLen then byteLen - start
    else 0

def largestPow2LtAux (fuel p n : Nat) : Nat :=
  match fuel with
  | 0 => p
  | fuel + 1 =>
    if p + p < n then largestPow2LtAux fuel (p + p) n else p

/-- Largest power of 2 strictly less than `n` (`n >= 2`). -/
def leftSplit (n : Nat) : Nat :=
  if n ≤ 1 then 0 else largestPow2LtAux 64 1 n

/-- 16-byte `salt` for `IxB2mLeaf`: `idx_u64_le || len_u32_le || is_root_u32_le`. -/
def leafSalt (idx : UInt64) (len : UInt32) (isRoot : Bool) : ByteArray :=
  let b := pushWord64 (ByteArray.emptyWithCapacity 16) idx
  let b := pushWord32 b len
  pushWord32 b (if isRoot then 1 else 0)

/-- 16-byte `salt` for `IxB2mNode`: `is_root_u32_le || 0u96`. -/
def nodeSalt (isRoot : Bool) : ByteArray :=
  let b := pushWord32 (ByteArray.emptyWithCapacity 16) (if isRoot then 1 else 0)
  let b := pushWord32 b 0
  pushWord64 b 0

/-- Hash one `B2M16` leaf chunk (`<= 16,384` bytes). -/
def hashLeaf (chunk : ByteArray) (idx : UInt64) (isRoot : Bool) : Digest64 :=
  hashWithSaltPersonal (leafSalt idx chunk.size.toUInt32 isRoot) ixB2mLeafPersonal chunk

/-- Hash one `B2M16` internal node (`left_cv[64] || right_cv[64]`, 1 compression). -/
def hashNode (left right : Digest64) (isRoot : Bool) : Digest64 :=
  hashPair64WithSaltPersonal (nodeSalt isRoot) ixB2mNodePersonal left right

def hashSubtree (bytes : ByteArray) (startChunk count : Nat) (isRoot : Bool)
    (fuel : Nat) : Digest64 :=
  match fuel with
  | 0 => Digest64.zero
  | fuel + 1 =>
    if count ≤ 1 then
      let start := (startChunk.toUInt64 <<< 14).toNat
      let len := chunkLen bytes.size startChunk
      let chunk := bytes.extract start (start + len)
      hashLeaf chunk startChunk.toUInt64 isRoot
    else
      let split := leftSplit count
      let leftCv := hashSubtree bytes startChunk split false fuel
      let rightCv := hashSubtree bytes (startChunk + split) (count - split) false fuel
      hashNode leftCv rightCv isRoot

/-- Compute the 64-byte `B2M16` root digest of `bytes`. -/
def root (bytes : ByteArray) : Digest64 :=
  let n := chunkCount bytes.size
  hashSubtree bytes 0 n true (n + 1)

/-! ## `AddressV1` (Exact 64-Byte `B2M16` Content Address) -/

/-- Exact 64-byte `Ix 1.0` content address (`B2M16` over `BLAKE2b-512`). -/
structure AddressV1 where
  hash : ByteArray
  deriving BEq, DecidableEq, Inhabited

instance : ReflBEq AddressV1 where
  rfl := by
    intro a
    change (a.hash == a.hash) = true
    exact beq_self_eq_true a.hash

instance : LawfulBEq AddressV1 where
  eq_of_beq := by
    intro ⟨a⟩ ⟨b⟩ h
    change (a == b) = true at h
    exact congrArg AddressV1.mk (eq_of_beq h)

namespace AddressV1

/-- Fixed byte width of an `AddressV1`. -/
def size : Nat := 64

/-- All-zero 64-byte sentinel address. -/
def zero : AddressV1 := ⟨ByteArray.mk (Array.replicate 64 0)⟩

theorem zero_hash_size : zero.hash.size = 64 := by
  simp [zero, ByteArray.size]

/-- Construct an `AddressV1` from exact 64 bytes. -/
def ofBytes? (bytes : ByteArray) : Option AddressV1 :=
  if bytes.size == 64 then some ⟨bytes⟩ else none

/-- Read an `AddressV1` at offset `off` (requires `off + 64 ≤ bytes.size`). -/
def ofBytesAt? (bytes : ByteArray) (off : Nat) : Option AddressV1 :=
  if off + 64 ≤ bytes.size then some ⟨bytes.extract off (off + 64)⟩ else none

/-- Render lowercase 128-char hexadecimal string. -/
def toHex (a : AddressV1) : String :=
  String.ofList <| a.hash.data.toList.flatMap fun (byte : UInt8) =>
    [Digest64.hexDigit (byte >>> 4), Digest64.hexDigit (byte &&& 15)]

instance : Repr AddressV1 := ⟨fun a _ => Std.Format.text a.toHex⟩

/-- Compute the pure-Lean 64-byte `B2M16` content address of `bytes`. -/
def b2m16Pure (bytes : ByteArray) : AddressV1 :=
  ⟨(root bytes).toBytes⟩

theorem b2m16Pure_size (bytes : ByteArray) : (b2m16Pure bytes).hash.size = 64 :=
  Digest64.toBytes_size (root bytes)

/-- Single-block 128 B `CommV1` (`0xE1`) commitment: `BLAKE2b-512(ix/comm/v1, secret[64] || payload[64])`. -/
def commV1Commit (secret payload : AddressV1) : AddressV1 :=
  ⟨(hashWithSaltPersonal ByteArray.empty ixCommPersonal (secret.hash ++ payload.hash)).toBytes⟩

theorem commV1Commit_size (secret payload : AddressV1) :
    (commV1Commit secret payload).hash.size = 64 :=
  Digest64.toBytes_size _

theorem ofBytes?_eq_some_size {b : ByteArray} {a : AddressV1} (h : ofBytes? b = some a) :
    a.hash.size = 64 ∧ a.hash = b := by
  unfold ofBytes? at h
  split at h
  · rename_i hsz
    cases h
    exact ⟨by simpa using hsz, rfl⟩
  · cases h

theorem ofBytes?_self {a : AddressV1} (hsz : a.hash.size = 64) :
    ofBytes? a.hash = some a := by
  unfold ofBytes?
  simp [hsz]

end AddressV1

/-! ## Pure RFC 7693 KAT Constants & Boundary Theorems -/

/-- RFC 7693 `BLAKE2b-512("")`. -/
def katDigestEmpty : Digest64 :=
  ⟨0x03590142f7026a78, 0x72d2522585fdc6c6, 0x614758e140472f91, 0x19541ff717e2868a,
   0x5358eeaf31105ed2, 0x4bb04e9344648913, 0x55b748145b683a90, 0xcee29bfe1a706fd5⟩

/-- RFC 7693 Appendix A `BLAKE2b-512("abc")`. -/
def katDigestAbc : Digest64 :=
  ⟨0x0d4d1c983fa580ba, 0xe9f6129fb697276a, 0xb7c45a68142f214c, 0xd1a2ffdb6fbb124b,
   0x2d79ab2a39c5877d, 0x95cc3345ded552c2, 0x5a92f1dba88ad318, 0x239900d4ed8623b9⟩

/-- Pure byte literal for `"abc"`. -/
def katBytesAbc : ByteArray := ByteArray.mk #[0x61, 0x62, 0x63]

theorem leafSalt_size (idx : UInt64) (len : UInt32) (isRoot : Bool) :
    (leafSalt idx len isRoot).size = 16 := by
  simp [leafSalt, pushWord64, pushWord32, ByteArray.size_push, ByteArray.emptyWithCapacity, ByteArray.empty]

theorem nodeSalt_size (isRoot : Bool) :
    (nodeSalt isRoot).size = 16 := by
  simp [nodeSalt, pushWord64, pushWord32, ByteArray.size_push, ByteArray.emptyWithCapacity, ByteArray.empty]

theorem chunkCount_boundaries :
    chunkCount 0 = 1 ∧
    chunkCount 1 = 1 ∧
    chunkCount 16383 = 1 ∧
    chunkCount 16384 = 1 ∧
    chunkCount 16385 = 2 ∧
    chunkCount 32768 = 2 ∧
    chunkCount 65536 = 4 := by
  decide

theorem leftSplit_boundaries :
    leftSplit 2 = 1 ∧ leftSplit 3 = 2 ∧ leftSplit 4 = 2 ∧
    leftSplit 5 = 4 ∧ leftSplit 8 = 4 ∧ leftSplit 9 = 8 := by
  decide

/-! ## Zero-Allocation Pure-Lean `B2M16` Fast Path (`@[csimp]`, Standard Axioms Only) -/

private abbrev iv0 : UInt64 := 0x6a09e667f3bcc908
private abbrev iv1 : UInt64 := 0xbb67ae8584caa73b
private abbrev iv2 : UInt64 := 0x3c6ef372fe94f82b
private abbrev iv3 : UInt64 := 0xa54ff53a5f1d36f1
private abbrev iv4 : UInt64 := 0x510e527fade682d1
private abbrev iv5 : UInt64 := 0x9b05688c2b3e6c1f
private abbrev iv6 : UInt64 := 0x1f83d9abfb41bd6b
private abbrev iv7 : UInt64 := 0x5be0cd19137e2179

/-- `iv.w0 ^^^ 0x01010040` (`outLen = 64, keyLen = 0, fanout = 1, depth = 1`). -/
private abbrev h0Init512 : UInt64 := 0x6a09e667f2bdc948

/-- `iv.w6 ^^^ word64 ixB2mLeafPersonal 0` (`"ix/b2m/l"`). -/
private abbrev h6Leaf : UInt64 := iv6 ^^^ 0x6c2f6d32622f7869
/-- `iv.w7 ^^^ word64 ixB2mLeafPersonal 8` (`"eaf/v1\0\0"`). -/
private abbrev h7Leaf : UInt64 := iv7 ^^^ 0x000031762f666165

/-- `iv.w6 ^^^ word64 ixB2mNodePersonal 0` (`"ix/b2m/n"`). -/
private abbrev h6Node : UInt64 := iv6 ^^^ 0x6e2f6d32622f7869
/-- `iv.w7 ^^^ word64 ixB2mNodePersonal 8` (`"ode/v1\0\0"`). -/
private abbrev h7Node : UInt64 := iv7 ^^^ 0x000031762f65646f

@[inline] private def byteSlice (bytes : ByteArray) (base effLen i : Nat)
    (hBound : base + effLen ≤ bytes.size) : UInt8 :=
  if h : i < effLen then bytes[base + i]'(by omega) else 0

/-- Read an 8-byte little-endian `UInt64` at offset `i` inside `bytes[base .. base + effLen)`,
with zero-padding past `effLen`. Single fast-path bounds check lets `clang -O3` fuse the
8 byte loads into a single unaligned 64-bit load. -/
@[inline] private def word64Slice (bytes : ByteArray) (base effLen i : Nat)
    (hBound : base + effLen ≤ bytes.size) : UInt64 :=
  if h : i + 8 ≤ effLen then
    let p := base + i
    (bytes[p]'(by omega)).toUInt64
      ||| ((bytes[p + 1]'(by omega)).toUInt64 <<< 8)
      ||| ((bytes[p + 2]'(by omega)).toUInt64 <<< 16)
      ||| ((bytes[p + 3]'(by omega)).toUInt64 <<< 24)
      ||| ((bytes[p + 4]'(by omega)).toUInt64 <<< 32)
      ||| ((bytes[p + 5]'(by omega)).toUInt64 <<< 40)
      ||| ((bytes[p + 6]'(by omega)).toUInt64 <<< 48)
      ||| ((bytes[p + 7]'(by omega)).toUInt64 <<< 56)
  else
    (byteSlice bytes base effLen i hBound).toUInt64
      ||| ((byteSlice bytes base effLen (i + 1) hBound).toUInt64 <<< 8)
      ||| ((byteSlice bytes base effLen (i + 2) hBound).toUInt64 <<< 16)
      ||| ((byteSlice bytes base effLen (i + 3) hBound).toUInt64 <<< 24)
      ||| ((byteSlice bytes base effLen (i + 4) hBound).toUInt64 <<< 32)
      ||| ((byteSlice bytes base effLen (i + 5) hBound).toUInt64 <<< 40)
      ||| ((byteSlice bytes base effLen (i + 6) hBound).toUInt64 <<< 48)
      ||| ((byteSlice bytes base effLen (i + 7) hBound).toUInt64 <<< 56)

/-- Single unboxed BLAKE2b round matching `roundCol` + `roundDiag` on permuted words `p0..p15`. -/
@[inline] private def roundUnboxed
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
     p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : UInt64)
    (k : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
         UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Digest64) :
    Digest64 :=
  -- Column step
  let v0 := v0 + v4 + p0;  let v12 := rotR64 (v12 ^^^ v0) 32; let v8  := v8  + v12; let v4 := rotR64 (v4 ^^^ v8)  24
  let v0 := v0 + v4 + p1;  let v12 := rotR64 (v12 ^^^ v0) 16; let v8  := v8  + v12; let v4 := rotR64 (v4 ^^^ v8)  63
  let v1 := v1 + v5 + p2;  let v13 := rotR64 (v13 ^^^ v1) 32; let v9  := v9  + v13; let v5 := rotR64 (v5 ^^^ v9)  24
  let v1 := v1 + v5 + p3;  let v13 := rotR64 (v13 ^^^ v1) 16; let v9  := v9  + v13; let v5 := rotR64 (v5 ^^^ v9)  63
  let v2 := v2 + v6 + p4;  let v14 := rotR64 (v14 ^^^ v2) 32; let v10 := v10 + v14; let v6 := rotR64 (v6 ^^^ v10) 24
  let v2 := v2 + v6 + p5;  let v14 := rotR64 (v14 ^^^ v2) 16; let v10 := v10 + v14; let v6 := rotR64 (v6 ^^^ v10) 63
  let v3 := v3 + v7 + p6;  let v15 := rotR64 (v15 ^^^ v3) 32; let v11 := v11 + v15; let v7 := rotR64 (v7 ^^^ v11) 24
  let v3 := v3 + v7 + p7;  let v15 := rotR64 (v15 ^^^ v3) 16; let v11 := v11 + v15; let v7 := rotR64 (v7 ^^^ v11) 63
  -- Diagonal step
  let v0 := v0 + v5 + p8;  let v15 := rotR64 (v15 ^^^ v0) 32; let v10 := v10 + v15; let v5 := rotR64 (v5 ^^^ v10) 24
  let v0 := v0 + v5 + p9;  let v15 := rotR64 (v15 ^^^ v0) 16; let v10 := v10 + v15; let v5 := rotR64 (v5 ^^^ v10) 63
  let v1 := v1 + v6 + p10; let v12 := rotR64 (v12 ^^^ v1) 32; let v11 := v11 + v12; let v6 := rotR64 (v6 ^^^ v11) 24
  let v1 := v1 + v6 + p11; let v12 := rotR64 (v12 ^^^ v1) 16; let v11 := v11 + v12; let v6 := rotR64 (v6 ^^^ v11) 63
  let v2 := v2 + v7 + p12; let v13 := rotR64 (v13 ^^^ v2) 32; let v8  := v8  + v13; let v7 := rotR64 (v7 ^^^ v8)  24
  let v2 := v2 + v7 + p13; let v13 := rotR64 (v13 ^^^ v2) 16; let v8  := v8  + v13; let v7 := rotR64 (v7 ^^^ v8)  63
  let v3 := v3 + v4 + p14; let v14 := rotR64 (v14 ^^^ v3) 32; let v9  := v9  + v14; let v4 := rotR64 (v4 ^^^ v9)  24
  let v3 := v3 + v4 + p15; let v14 := rotR64 (v14 ^^^ v3) 16; let v9  := v9  + v14; let v4 := rotR64 (v4 ^^^ v9)  63
  k v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

/-- Zero-allocation RFC 7693 `BLAKE2b-512` compression function operating entirely on
unboxed `UInt64` registers (allocating only the returned `Digest64`). -/
def compressFast
    (h0 h1 h2 h3 h4 h5 h6 h7
     m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
     tLo tHi : UInt64) (isLast : Bool) : Digest64 :=
  let f0 : UInt64 := if isLast then 0xffffffffffffffff else 0
  let v0 := h0; let v1 := h1; let v2 := h2; let v3 := h3
  let v4 := h4; let v5 := h5; let v6 := h6; let v7 := h7
  let v8 := iv0; let v9 := iv1; let v10 := iv2; let v11 := iv3
  let v12 := iv4 ^^^ tLo; let v13 := iv5 ^^^ tHi; let v14 := iv6 ^^^ f0; let v15 := iv7
  -- Round 0 (SIGMA[0])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 1 (SIGMA[1])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m14 m10 m4 m8 m9 m15 m13 m6 m1 m12 m0 m2 m11 m7 m5 m3 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 2 (SIGMA[2])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m11 m8 m12 m0 m5 m2 m15 m13 m10 m14 m3 m6 m7 m1 m9 m4 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 3 (SIGMA[3])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m7 m9 m3 m1 m13 m12 m11 m14 m2 m6 m5 m10 m4 m0 m15 m8 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 4 (SIGMA[4])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m9 m0 m5 m7 m2 m4 m10 m15 m14 m1 m11 m12 m6 m8 m3 m13 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 5 (SIGMA[5])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m2 m12 m6 m10 m0 m11 m8 m3 m4 m13 m7 m5 m15 m14 m1 m9 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 6 (SIGMA[6])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m12 m5 m1 m15 m14 m13 m4 m10 m0 m7 m6 m3 m9 m2 m8 m11 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 7 (SIGMA[7])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m13 m11 m7 m14 m12 m1 m3 m9 m5 m0 m15 m4 m8 m6 m2 m10 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 8 (SIGMA[8])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m6 m15 m14 m9 m11 m3 m0 m8 m12 m2 m13 m7 m1 m4 m10 m5 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 9 (SIGMA[9])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m10 m2 m8 m4 m7 m6 m1 m5 m15 m11 m9 m14 m3 m12 m13 m0 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 10 (SIGMA[0])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  -- Round 11 (SIGMA[1])
  roundUnboxed v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    m14 m10 m4 m8 m9 m15 m13 m6 m1 m12 m0 m2 m11 m7 m5 m3 fun v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 =>
  ⟨h0 ^^^ v0 ^^^ v8,  h1 ^^^ v1 ^^^ v9,  h2 ^^^ v2 ^^^ v10, h3 ^^^ v3 ^^^ v11,
   h4 ^^^ v4 ^^^ v12, h5 ^^^ v5 ^^^ v13, h6 ^^^ v6 ^^^ v14, h7 ^^^ v7 ^^^ v15⟩

/-- Drop-in `@[csimp]` replacement for `compress`. -/
def compressUnboxed (h : Digest64) (m : Block) (tLo tHi : UInt64) (isLast : Bool) : Digest64 :=
  compressFast h.w0 h.w1 h.w2 h.w3 h.w4 h.w5 h.w6 h.w7
    m.m0 m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
    m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14 m.m15 tLo tHi isLast

@[inline] private def compressSliceBlock
    (h : Digest64) (bytes : ByteArray) (base effLen off : Nat)
    (hBound : base + effLen ≤ bytes.size) (tLo tHi : UInt64) (isLast : Bool) : Digest64 :=
  compressFast h.w0 h.w1 h.w2 h.w3 h.w4 h.w5 h.w6 h.w7
    (word64Slice bytes base effLen off hBound)
    (word64Slice bytes base effLen (off + 8) hBound)
    (word64Slice bytes base effLen (off + 16) hBound)
    (word64Slice bytes base effLen (off + 24) hBound)
    (word64Slice bytes base effLen (off + 32) hBound)
    (word64Slice bytes base effLen (off + 40) hBound)
    (word64Slice bytes base effLen (off + 48) hBound)
    (word64Slice bytes base effLen (off + 56) hBound)
    (word64Slice bytes base effLen (off + 64) hBound)
    (word64Slice bytes base effLen (off + 72) hBound)
    (word64Slice bytes base effLen (off + 80) hBound)
    (word64Slice bytes base effLen (off + 88) hBound)
    (word64Slice bytes base effLen (off + 96) hBound)
    (word64Slice bytes base effLen (off + 104) hBound)
    (word64Slice bytes base effLen (off + 112) hBound)
    (word64Slice bytes base effLen (off + 120) hBound)
    tLo tHi isLast

private def chainSliceLoop (bytes : ByteArray) (base effLen : Nat)
    (hBound : base + effLen ≤ bytes.size)
    (h : Digest64) (tLo tHi : UInt64) (startIdx : Nat) :
    Nat → Digest64 × UInt64 × UInt64
  | 0 => (h, tLo, tHi)
  | n + 1 =>
    let (tLo', tHi') := addCounter tLo tHi 128
    let h' := compressSliceBlock h bytes base effLen (startIdx.toUInt64 <<< 7).toNat hBound tLo' tHi' false
    chainSliceLoop bytes base effLen hBound h' tLo' tHi' (startIdx + 1) n

private def hashLeafSliceFast (bytes : ByteArray) (base effLen : Nat)
    (hBound : base + effLen ≤ bytes.size) (idx : UInt64) (isRoot : Bool) : Digest64 :=
  let p5 : UInt64 := effLen.toUInt32.toUInt64 ||| ((if isRoot then (1 : UInt64) else 0) <<< 32)
  let h0 : Digest64 := ⟨h0Init512, iv1, iv2, iv3, iv4 ^^^ idx, iv5 ^^^ p5, h6Leaf, h7Leaf⟩
  if effLen = 0 then
    compressFast h0.w0 h0.w1 h0.w2 h0.w3 h0.w4 h0.w5 h0.w6 h0.w7
      0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 true
  else
    let numFull := ((effLen - 1).toUInt64 >>> 7).toNat
    let finalLen := effLen - (numFull.toUInt64 <<< 7).toNat
    let pre := chainSliceLoop bytes base effLen hBound h0 0 0 0 numFull
    let fin := addCounter pre.2.1 pre.2.2 finalLen.toUInt64
    compressSliceBlock pre.1 bytes base effLen (numFull.toUInt64 <<< 7).toNat hBound fin.1 fin.2 true

@[inline] private def hashNodeFast (left right : Digest64) (isRoot : Bool) : Digest64 :=
  let p4 : UInt64 := if isRoot then 1 else 0
  compressFast h0Init512 iv1 iv2 iv3 (iv4 ^^^ p4) iv5 h6Node h7Node
    left.w0 left.w1 left.w2 left.w3 left.w4 left.w5 left.w6 left.w7
    right.w0 right.w1 right.w2 right.w3 right.w4 right.w5 right.w6 right.w7
    128 0 true

private def rootSubtreeSliceFast (bytes : ByteArray) (base len : Nat)
    (hBound : base + len ≤ bytes.size) (startChunk count : Nat) (isRoot : Bool) :
    Nat → Digest64
  | 0 => Digest64.zero
  | fuel + 1 =>
    if count ≤ 1 then
      let start := (startChunk.toUInt64 <<< 14).toNat
      let clen := chunkLen len startChunk
      if h : start + clen ≤ len then
        hashLeafSliceFast bytes (base + start) clen (by omega) startChunk.toUInt64 isRoot
      else
        hashLeafSliceFast bytes base 0 (by omega) startChunk.toUInt64 isRoot
    else
      let split := leftSplit count
      let leftCv := rootSubtreeSliceFast bytes base len hBound startChunk split false fuel
      let rightCv := rootSubtreeSliceFast bytes base len hBound (startChunk + split) (count - split) false fuel
      hashNodeFast leftCv rightCv isRoot

/-- Direct 64-byte serialization of `Digest64` without building a `List UInt64`. -/
@[inline] def digestToBytesFast (d : Digest64) : ByteArray :=
  let b := ByteArray.emptyWithCapacity 64
  let b := pushWord64 b d.w0
  let b := pushWord64 b d.w1
  let b := pushWord64 b d.w2
  let b := pushWord64 b d.w3
  let b := pushWord64 b d.w4
  let b := pushWord64 b d.w5
  let b := pushWord64 b d.w6
  pushWord64 b d.w7

/-- Zero-allocation `B2M16` root digest for slice `bytes[base .. base + len)`. -/
def rootSliceFast (bytes : ByteArray) (base len : Nat)
    (hBound : base + len ≤ bytes.size) : Digest64 :=
  let n := chunkCount len
  if n ≤ 1 then
    let clen := chunkLen len 0
    if h : clen ≤ len then
      hashLeafSliceFast bytes base clen (by omega) 0 true
    else
      hashLeafSliceFast bytes base 0 (by omega) 0 true
  else
    rootSubtreeSliceFast bytes base len hBound 0 n true (n + 1)

/-- Zero-allocation `B2M16` root digest for `bytes`. -/
def rootFast (bytes : ByteArray) : Digest64 :=
  rootSliceFast bytes 0 bytes.size (by omega)

/-- Zero-allocation `B2M16` content address for `bytes`. -/
def b2m16PureFast (bytes : ByteArray) : AddressV1 :=
  ⟨digestToBytesFast (rootFast bytes)⟩

/-! ### Soundness Proofs & `@[csimp]` Bridges (Standard Axioms Only) -/

private theorem roundUnboxed_eq (s : State) (pm : Block)
    (k : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
         UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Digest64) :
    roundUnboxed s.v0 s.v1 s.v2 s.v3 s.v4 s.v5 s.v6 s.v7
                 s.v8 s.v9 s.v10 s.v11 s.v12 s.v13 s.v14 s.v15
                 pm.m0 pm.m1 pm.m2 pm.m3 pm.m4 pm.m5 pm.m6 pm.m7
                 pm.m8 pm.m9 pm.m10 pm.m11 pm.m12 pm.m13 pm.m14 pm.m15 k =
      let s' := roundDiag (roundCol s pm) pm
      k s'.v0 s'.v1 s'.v2 s'.v3 s'.v4 s'.v5 s'.v6 s'.v7
        s'.v8 s'.v9 s'.v10 s'.v11 s'.v12 s'.v13 s'.v14 s'.v15 := rfl

theorem compressFast_eq (h : Digest64) (m : Block) (tLo tHi : UInt64) (isLast : Bool) :
    compressFast h.w0 h.w1 h.w2 h.w3 h.w4 h.w5 h.w6 h.w7
      m.m0 m.m1 m.m2 m.m3 m.m4 m.m5 m.m6 m.m7
      m.m8 m.m9 m.m10 m.m11 m.m12 m.m13 m.m14 m.m15 tLo tHi isLast =
      compress h m tLo tHi isLast := by
  unfold compressFast
  refine Eq.trans (roundUnboxed_eq (initCompressState h tLo tHi isLast) (sigmaBlock 0 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 0 (initCompressState h tLo tHi isLast) m) (sigmaBlock 1 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) (sigmaBlock 2 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) (sigmaBlock 3 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 3 (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) m) (sigmaBlock 4 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 4 (round 3 (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) m) m) (sigmaBlock 5 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 5 (round 4 (round 3 (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) m) m) m) (sigmaBlock 6 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 6 (round 5 (round 4 (round 3 (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) m) m) m) m) (sigmaBlock 7 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 7 (round 6 (round 5 (round 4 (round 3 (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) m) m) m) m) m) (sigmaBlock 8 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 8 (round 7 (round 6 (round 5 (round 4 (round 3 (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) m) m) m) m) m) m) (sigmaBlock 9 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 9 (round 8 (round 7 (round 6 (round 5 (round 4 (round 3 (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) m) m) m) m) m) m) m) (sigmaBlock 10 m) _) ?_
  dsimp only
  refine Eq.trans (roundUnboxed_eq (round 10 (round 9 (round 8 (round 7 (round 6 (round 5 (round 4 (round 3 (round 2 (round 1 (round 0 (initCompressState h tLo tHi isLast) m) m) m) m) m) m) m) m) m) m) m) (sigmaBlock 11 m) _) ?_
  dsimp only
  rfl

@[csimp] theorem compress_eq_unboxed : @compress = @compressUnboxed := by
  funext h m tLo tHi isLast
  exact (compressFast_eq h m tLo tHi isLast).symm

private theorem byteSlice_eq_byteOrZero_extract (bytes : ByteArray) (base effLen i : Nat)
    (hBound : base + effLen ≤ bytes.size) :
    byteSlice bytes base effLen i hBound = byteOrZero (bytes.extract base (base + effLen)) i := by
  unfold byteSlice byteOrZero
  have hsize : (bytes.extract base (base + effLen)).size = effLen := by
    rw [ByteArray.size_extract]; omega
  by_cases hi : i < effLen
  · have hi' : i < (bytes.extract base (base + effLen)).size := by omega
    simp only [hi, hi', ↓reduceDIte]
    rw [ByteArray.getElem_extract]
  · have hi' : ¬ i < (bytes.extract base (base + effLen)).size := by omega
    simp only [hi, hi', ↓reduceDIte]

private theorem word64Slice_eq_word64_extract (bytes : ByteArray) (base effLen i : Nat)
    (hBound : base + effLen ≤ bytes.size) :
    word64Slice bytes base effLen i hBound = word64 (bytes.extract base (base + effLen)) i := by
  unfold word64Slice word64
  split
  · next h8 =>
    have hbyte : ∀ (k : Nat) (hk : k < 8),
        bytes[base + i + k]'(by omega) = byteOrZero (bytes.extract base (base + effLen)) (i + k) := by
      intro k hk
      rw [← byteSlice_eq_byteOrZero_extract bytes base effLen (i + k) hBound]
      unfold byteSlice
      have hlt : i + k < effLen := by omega
      simp only [hlt, ↓reduceDIte]
      have hidx : base + i + k = base + (i + k) := by omega
      congr 1
    have h0 : bytes[base + i]'(by omega) = byteOrZero (bytes.extract base (base + effLen)) i := by
      simpa using hbyte 0 (by omega)
    dsimp only
    rw [h0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]
  · simp only [byteSlice_eq_byteOrZero_extract bytes base effLen _ hBound]

private theorem compressSliceBlock_eq (h : Digest64) (bytes : ByteArray) (base effLen off : Nat)
    (hBound : base + effLen ≤ bytes.size) (tLo tHi : UInt64) (isLast : Bool) :
    compressSliceBlock h bytes base effLen off hBound tLo tHi isLast =
      compress h (bytesBlock (bytes.extract base (base + effLen)) off) tLo tHi isLast := by
  unfold compressSliceBlock
  let m : Block := bytesBlock (bytes.extract base (base + effLen)) off
  have hm := compressFast_eq h m tLo tHi isLast
  dsimp only [m, bytesBlock] at hm
  simp only [word64Slice_eq_word64_extract bytes base effLen _ hBound]
  exact hm

private theorem chainSliceLoop_eq (bytes : ByteArray) (base effLen : Nat)
    (hBound : base + effLen ≤ bytes.size) :
    ∀ (n : Nat) (h : Digest64) (tLo tHi : UInt64) (startIdx : Nat),
      chainSliceLoop bytes base effLen hBound h tLo tHi startIdx n =
        chainBlocks h (fun i => bytesBlock (bytes.extract base (base + effLen)) (i.toUInt64 <<< 7).toNat)
          tLo tHi startIdx n
  | 0, _, _, _, _ => rfl
  | n + 1, h, tLo, tHi, startIdx => by
    unfold chainSliceLoop chainBlocks
    simp only [compressSliceBlock_eq]
    exact chainSliceLoop_eq bytes base effLen hBound n _ _ _ (startIdx + 1)

private theorem u64_reassemble (w : UInt64) :
    w.toUInt8.toUInt64
      ||| ((w >>> 8).toUInt8.toUInt64 <<< 8)
      ||| ((w >>> 16).toUInt8.toUInt64 <<< 16)
      ||| ((w >>> 24).toUInt8.toUInt64 <<< 24)
      ||| ((w >>> 32).toUInt8.toUInt64 <<< 32)
      ||| ((w >>> 40).toUInt8.toUInt64 <<< 40)
      ||| ((w >>> 48).toUInt8.toUInt64 <<< 48)
      ||| ((w >>> 56).toUInt8.toUInt64 <<< 56) = w := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.getElem_or, BitVec.getElem_setWidth]
  have hi64 : i < 64 := hi
  by_cases h1 : i < 8
  · simp [h1, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
      show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
      BitVec.getLsbD_eq_getElem, hi64]
  · by_cases h2 : i < 16
    · simp [h1, h2, show i - 8 < 8 by omega, show i < 24 by omega, show i < 32 by omega,
        show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
        show 8 + (i - 8) = i by omega, show i - 8 < 64 by omega, hi64,
        BitVec.getLsbD_eq_getElem]
    · by_cases h3 : i < 24
      · simp [h1, h2, h3, show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega,
          show i < 32 by omega, show i < 40 by omega, show i < 48 by omega,
          show i < 56 by omega, show 16 + (i - 16) = i by omega, hi64,
          BitVec.getLsbD_eq_getElem]
      · by_cases h4 : i < 32
        · simp [h1, h2, h3, h4, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
            show i - 24 < 8 by omega, show i < 40 by omega, show i < 48 by omega,
            show i < 56 by omega, show 24 + (i - 24) = i by omega, hi64,
            BitVec.getLsbD_eq_getElem]
        · by_cases h5 : i < 40
          · simp [h1, h2, h3, h4, h5, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
              show ¬ (i - 24 < 8) by omega, show i - 32 < 8 by omega, show i < 48 by omega,
              show i < 56 by omega, show 32 + (i - 32) = i by omega, hi64,
              BitVec.getLsbD_eq_getElem]
          · by_cases h6 : i < 48
            · simp [h1, h2, h3, h4, h5, h6, show ¬ (i - 8 < 8) by omega,
                show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                show ¬ (i - 32 < 8) by omega, show i - 40 < 8 by omega, show i < 56 by omega,
                show 40 + (i - 40) = i by omega, hi64, BitVec.getLsbD_eq_getElem]
            · by_cases h7 : i < 56
              · simp [h1, h2, h3, h4, h5, h6, h7, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega,
                  show i - 48 < 8 by omega, show 48 + (i - 48) = i by omega, hi64,
                  BitVec.getLsbD_eq_getElem]
              · simp [h1, h2, h3, h4, h5, h6, h7, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega,
                  show ¬ (i - 48 < 8) by omega, show i - 56 < 8 by omega,
                  show 56 + (i - 56) = i by omega, hi64, BitVec.getLsbD_eq_getElem]

private theorem u32_pair_reassemble (a b : UInt32) :
    a.toUInt8.toUInt64
      ||| ((a >>> 8).toUInt8.toUInt64 <<< 8)
      ||| ((a >>> 16).toUInt8.toUInt64 <<< 16)
      ||| ((a >>> 24).toUInt8.toUInt64 <<< 24)
      ||| (b.toUInt8.toUInt64 <<< 32)
      ||| ((b >>> 8).toUInt8.toUInt64 <<< 40)
      ||| ((b >>> 16).toUInt8.toUInt64 <<< 48)
      ||| ((b >>> 24).toUInt8.toUInt64 <<< 56) = a.toUInt64 ||| (b.toUInt64 <<< 32) := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    UInt32.toBitVec_toUInt8, UInt32.toBitVec_toUInt64, UInt32.toBitVec_shiftRight,
    BitVec.getElem_or, BitVec.getElem_setWidth]
  have hi64 : i < 64 := hi
  by_cases h1 : i < 8
  · simp [h1, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
      show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  · by_cases h2 : i < 16
    · simp [h1, h2, show i - 8 < 8 by omega, show i < 24 by omega, show i < 32 by omega,
        show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
        show 8 + (i - 8) = i by omega]
    · by_cases h3 : i < 24
      · simp [h1, h2, h3, show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega,
          show i < 32 by omega, show i < 40 by omega, show i < 48 by omega,
          show i < 56 by omega, show 16 + (i - 16) = i by omega]
      · by_cases h4 : i < 32
        · simp [h1, h2, h3, h4, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
            show i - 24 < 8 by omega, show i < 40 by omega, show i < 48 by omega,
            show i < 56 by omega, show 24 + (i - 24) = i by omega]
        · have haFalse : a.toBitVec.getLsbD i = false := by
            rw [BitVec.getLsbD]
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toBitVec.isLt
              (Nat.pow_le_pow_right (by omega) (by omega)))
          by_cases h5 : i < 40
          · simp [h1, h2, h3, h4, h5, haFalse, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
              show ¬ (i - 24 < 8) by omega, show i - 32 < 8 by omega, show i - 32 < 32 by omega,
              show i < 48 by omega, show i < 56 by omega]
          · by_cases h6 : i < 48
            · simp [h1, h2, h3, h4, h5, h6, haFalse, show ¬ (i - 8 < 8) by omega,
                show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                show ¬ (i - 32 < 8) by omega, show i - 32 < 32 by omega,
                show i - 40 < 8 by omega, show i < 56 by omega, show 8 + (i - 40) = i - 32 by omega]
            · by_cases h7 : i < 56
              · simp [h1, h2, h3, h4, h5, h6, h7, haFalse, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show i - 32 < 32 by omega,
                  show ¬ (i - 40 < 8) by omega, show i - 48 < 8 by omega,
                  show 16 + (i - 48) = i - 32 by omega]
              · simp [h1, h2, h3, h4, h5, h6, h7, haFalse, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show i - 32 < 32 by omega,
                  show ¬ (i - 40 < 8) by omega, show ¬ (i - 48 < 8) by omega,
                  show i - 56 < 8 by omega, show 24 + (i - 56) = i - 32 by omega]

private theorem byteOrZero_push (bs : ByteArray) (b : UInt8) (i : Nat) :
    byteOrZero (bs.push b) i =
      if i < bs.size then byteOrZero bs i
      else if i = bs.size then b else 0 := by
  unfold byteOrZero
  by_cases hlt : i < bs.size
  · have hlt' : i < (bs.push b).size := by rw [ByteArray.size_push]; omega
    simp only [hlt, hlt', ↓reduceDIte, ↓reduceIte]
    change (bs.data.push b)[i]'hlt' = bs.data[i]'hlt
    exact Array.getElem_push_lt hlt
  · by_cases heq : i = bs.size
    · subst heq
      have hlt' : bs.size < (bs.push b).size := by rw [ByteArray.size_push]; omega
      simp only [hlt, hlt', ↓reduceDIte, ↓reduceIte]
      change (bs.data.push b)[bs.size]'hlt' = b
      exact Array.getElem_push_eq
    · have hge : ¬ i < (bs.push b).size := by rw [ByteArray.size_push]; omega
      simp only [hlt, heq, hge, ↓reduceDIte, ↓reduceIte]

private theorem size_emptyWithCapacity_16 : (ByteArray.emptyWithCapacity 16).size = 0 := rfl

private theorem word64_leafSalt_0 (idx : UInt64) (len : UInt32) (isRoot : Bool) :
    word64 (leafSalt idx len isRoot) 0 = idx := by
  have h : ∀ (idx : UInt64) (len b : UInt32),
      word64 (pushWord32 (pushWord32 (pushWord64 (ByteArray.emptyWithCapacity 16) idx) len) b) 0 = idx := by
    intro idx len b
    unfold word64 pushWord32 pushWord64
    simp only [byteOrZero_push, ByteArray.size_push, size_emptyWithCapacity_16, Nat.reduceAdd,
      Nat.reduceLT, ↓reduceIte]
    exact u64_reassemble idx
  unfold leafSalt
  exact h idx len (if isRoot then 1 else 0)

private theorem word64_leafSalt_8 (idx : UInt64) (len : UInt32) (isRoot : Bool) :
    word64 (leafSalt idx len isRoot) 8 =
      len.toUInt64 ||| ((if isRoot then (1 : UInt64) else 0) <<< 32) := by
  have h : ∀ (idx : UInt64) (len b : UInt32),
      word64 (pushWord32 (pushWord32 (pushWord64 (ByteArray.emptyWithCapacity 16) idx) len) b) 8 =
        len.toUInt64 ||| (b.toUInt64 <<< 32) := by
    intro idx len b
    unfold word64 pushWord32 pushWord64
    simp only [byteOrZero_push, ByteArray.size_push, size_emptyWithCapacity_16, Nat.reduceAdd,
      Nat.reduceLT, ↓reduceIte]
    exact u32_pair_reassemble len b
  unfold leafSalt
  rw [h]
  cases isRoot <;> rfl

private theorem word64_nodeSalt_0 (isRoot : Bool) :
    word64 (nodeSalt isRoot) 0 = if isRoot then 1 else 0 := by
  cases isRoot <;> rfl

private theorem word64_nodeSalt_8 (isRoot : Bool) :
    word64 (nodeSalt isRoot) 8 = 0 := by
  cases isRoot <;> rfl

private theorem leafInit_eq (idx : UInt64) (len : UInt32) (isRoot : Bool) :
    (⟨h0Init512, iv1, iv2, iv3, iv4 ^^^ idx,
      iv5 ^^^ (len.toUInt64 ||| ((if isRoot then (1 : UInt64) else 0) <<< 32)),
      h6Leaf, h7Leaf⟩ : Digest64) =
      initState512 (leafSalt idx len isRoot) ixB2mLeafPersonal := by
  unfold initState512 initState
  rw [word64_leafSalt_0, word64_leafSalt_8]
  rfl

private theorem nodeInit_eq (isRoot : Bool) :
    (⟨h0Init512, iv1, iv2, iv3, iv4 ^^^ (if isRoot then 1 else 0), iv5, h6Node, h7Node⟩ : Digest64) =
      initState512 (nodeSalt isRoot) ixB2mNodePersonal := by
  unfold initState512 initState
  rw [word64_nodeSalt_0, word64_nodeSalt_8]
  cases isRoot <;> rfl

private theorem hashLeafSliceFast_eq (bytes : ByteArray) (base effLen : Nat)
    (hBound : base + effLen ≤ bytes.size) (idx : UInt64) (isRoot : Bool) :
    hashLeafSliceFast bytes base effLen hBound idx isRoot =
      hashLeaf (bytes.extract base (base + effLen)) idx isRoot := by
  have hsize : (bytes.extract base (base + effLen)).size = effLen := by
    rw [ByteArray.size_extract]; omega
  unfold hashLeafSliceFast hashLeaf hashWithSaltPersonal hashWithInit hashBlocksFrom
  rw [hsize]
  dsimp only
  generalize hInit : (⟨h0Init512, iv1, iv2, iv3, iv4 ^^^ idx,
      iv5 ^^^ (effLen.toUInt32.toUInt64 ||| ((if isRoot = true then (1 : UInt64) else 0) <<< 32)),
      h6Leaf, h7Leaf⟩ : Digest64) = h0
  have hInitEq : h0 = initState512 (leafSalt idx effLen.toUInt32 isRoot) ixB2mLeafPersonal :=
    hInit ▸ leafInit_eq idx effLen.toUInt32 isRoot
  rw [← hInitEq]
  split
  · have h0w : h0.w0 = h0Init512 ∧ h0.w1 = iv1 ∧ h0.w2 = iv2 ∧ h0.w3 = iv3 ∧
        h0.w4 = (iv4 ^^^ idx) ∧
        h0.w5 = (iv5 ^^^ (effLen.toUInt32.toUInt64 ||| ((if isRoot = true then (1 : UInt64) else 0) <<< 32))) ∧
        h0.w6 = h6Leaf ∧ h0.w7 = h7Leaf := by
      rw [← hInit]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [← h0w.1, ← h0w.2.1, ← h0w.2.2.1, ← h0w.2.2.2.1, ← h0w.2.2.2.2.1, ← h0w.2.2.2.2.2.1,
      ← h0w.2.2.2.2.2.2.1, ← h0w.2.2.2.2.2.2.2]
    have hz := compressFast_eq h0 Block.zero 0 0 true
    dsimp only [Block.zero] at hz
    exact hz
  · rw [chainSliceLoop_eq]
    exact compressSliceBlock_eq _ bytes base effLen _ hBound _ _ true

private theorem hashNodeFast_eq (left right : Digest64) (isRoot : Bool) :
    hashNodeFast left right isRoot = hashNode left right isRoot := by
  unfold hashNodeFast hashNode hashPair64WithSaltPersonal
  dsimp only
  generalize hInit : (⟨h0Init512, iv1, iv2, iv3,
      iv4 ^^^ (if isRoot = true then 1 else 0), iv5, h6Node, h7Node⟩ : Digest64) = h0
  have hInitEq : h0 = initState512 (nodeSalt isRoot) ixB2mNodePersonal :=
    hInit ▸ nodeInit_eq isRoot
  rw [← hInitEq]
  have h0w : h0.w0 = h0Init512 ∧ h0.w1 = iv1 ∧ h0.w2 = iv2 ∧ h0.w3 = iv3 ∧
      h0.w4 = (iv4 ^^^ (if isRoot = true then 1 else 0)) ∧ h0.w5 = iv5 ∧
      h0.w6 = h6Node ∧ h0.w7 = h7Node := by
    rw [← hInit]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← h0w.1, ← h0w.2.1, ← h0w.2.2.1, ← h0w.2.2.2.1, ← h0w.2.2.2.2.1, ← h0w.2.2.2.2.2.1,
    ← h0w.2.2.2.2.2.2.1, ← h0w.2.2.2.2.2.2.2]
  exact compressFast_eq h0 (pair64Block left right) 128 0 true

private theorem extract_extract (bytes : ByteArray) (base len start clen : Nat)
    (hBound : base + len ≤ bytes.size) (hSub : start + clen ≤ len) :
    (bytes.extract base (base + len)).extract start (start + clen) =
      bytes.extract (base + start) (base + start + clen) := by
  apply ByteArray.ext
  apply Array.ext
  · change ((bytes.extract base (base + len)).extract start (start + clen)).size =
      (bytes.extract (base + start) (base + start + clen)).size
    rw [ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_extract]
    omega
  · intro i hi1 hi2
    have h1 : i < ((bytes.extract base (base + len)).extract start (start + clen)).size := hi1
    have h2 : i < (bytes.extract (base + start) (base + start + clen)).size := hi2
    change ((bytes.extract base (base + len)).extract start (start + clen))[i]'h1 =
      (bytes.extract (base + start) (base + start + clen))[i]'h2
    rw [ByteArray.getElem_extract, ByteArray.getElem_extract, ByteArray.getElem_extract]
    congr 1; omega

private theorem extract_empty_eq (a b : ByteArray) (p q : Nat) :
    a.extract p p = b.extract q q := by
  apply ByteArray.ext
  apply Array.ext
  · change (a.extract p p).size = (b.extract q q).size
    rw [ByteArray.size_extract, ByteArray.size_extract]; omega
  · intro i hi1 _
    have h1 : i < (a.extract p p).size := hi1
    rw [ByteArray.size_extract] at h1
    omega

private theorem chunkLen_zero_of_not_le (len idx : Nat)
    (h : ¬ ((idx.toUInt64 <<< 14).toNat + chunkLen len idx ≤ len)) :
    chunkLen len idx = 0 := by
  unfold chunkLen at h ⊢
  by_cases h0 : len = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte] at h ⊢
    generalize (idx.toUInt64 <<< 14).toNat = start at h ⊢
    change ¬ (start + (if start + chunkSize ≤ len then chunkSize
      else if start < len then len - start else 0) ≤ len) at h
    change (if start + chunkSize ≤ len then chunkSize
      else if start < len then len - start else 0) = 0
    by_cases h1 : start + chunkSize ≤ len
    · have hEq : (if start + chunkSize ≤ len then chunkSize
        else if start < len then len - start else 0) = chunkSize := by
        split <;> first | rfl | contradiction
      rw [hEq] at h; omega
    · have hEq : (if start + chunkSize ≤ len then chunkSize
        else if start < len then len - start else 0) =
        (if start < len then len - start else 0) := by
        split <;> first | rfl | contradiction
      rw [hEq] at h ⊢
      by_cases h2 : start < len
      · have hEq2 : (if start < len then len - start else 0) = len - start := by
          split <;> first | rfl | contradiction
        rw [hEq2] at h; omega
      · split <;> first | rfl | contradiction

private theorem rootSubtreeSliceFast_eq (bytes : ByteArray) (base len : Nat)
    (hBound : base + len ≤ bytes.size) :
    ∀ (fuel startChunk count : Nat) (isRoot : Bool),
      rootSubtreeSliceFast bytes base len hBound startChunk count isRoot fuel =
        hashSubtree (bytes.extract base (base + len)) startChunk count isRoot fuel
  | 0, _, _, _ => rfl
  | fuel + 1, startChunk, count, isRoot => by
    unfold rootSubtreeSliceFast hashSubtree
    have hsize : (bytes.extract base (base + len)).size = len := by
      rw [ByteArray.size_extract]; omega
    rw [hsize]
    split
    · dsimp only
      split
      · rename_i hSub
        rw [hashLeafSliceFast_eq, extract_extract bytes base len _ _ hBound hSub]
      · rename_i hNot
        have hcz := chunkLen_zero_of_not_le len startChunk hNot
        rw [hashLeafSliceFast_eq, hcz, Nat.add_zero, Nat.add_zero]
        exact congrArg (fun c => hashLeaf c startChunk.toUInt64 isRoot)
          (extract_empty_eq bytes (bytes.extract base (base + len)) base _)
    · have hL := rootSubtreeSliceFast_eq bytes base len hBound fuel startChunk (leftSplit count) false
      have hR := rootSubtreeSliceFast_eq bytes base len hBound fuel (startChunk + leftSplit count) (count - leftSplit count) false
      exact (congr (congrArg (fun l r => hashNodeFast l r isRoot) hL) hR).trans
        (hashNodeFast_eq _ _ isRoot)

theorem rootSliceFast_eq (bytes : ByteArray) (base len : Nat)
    (hBound : base + len ≤ bytes.size) :
    rootSliceFast bytes base len hBound = root (bytes.extract base (base + len)) := by
  have hsize : (bytes.extract base (base + len)).size = len := by
    rw [ByteArray.size_extract]; omega
  unfold rootSliceFast root
  rw [hsize]
  dsimp only
  split
  · rename_i hle
    unfold hashSubtree
    simp only [hle, ↓reduceIte, hsize]
    have hz : ((0 : Nat).toUInt64 <<< 14).toNat = 0 := rfl
    rw [hz]
    split
    · rename_i hSub
      rw [hashLeafSliceFast_eq, Nat.zero_add]
      have hex := extract_extract bytes base len 0 (chunkLen len 0) hBound (by omega)
      simpa using congrArg (fun x => hashLeaf x 0 true) hex.symm
    · rename_i hNot
      have hcz : chunkLen len 0 = 0 := by
        have hNot' : ¬ (((0 : Nat).toUInt64 <<< 14).toNat + chunkLen len 0 ≤ len) := by
          rw [hz, Nat.zero_add]; exact hNot
        exact chunkLen_zero_of_not_le len 0 hNot'
      rw [hashLeafSliceFast_eq, hcz, Nat.add_zero]
      exact congrArg (fun c => hashLeaf c 0 true)
        (extract_empty_eq bytes (bytes.extract base (base + len)) base 0)
  · exact rootSubtreeSliceFast_eq bytes base len hBound _ 0 _ true

private theorem extract_full_eq (bytes : ByteArray) :
    bytes.extract 0 bytes.size = bytes := by
  apply ByteArray.ext
  apply Array.ext
  · change (bytes.extract 0 bytes.size).size = bytes.size
    rw [ByteArray.size_extract]; simp
  · intro i hi1 hi2
    have h1 : i < (bytes.extract 0 bytes.size).size := hi1
    change (bytes.extract 0 bytes.size)[i]'h1 = bytes[i]'hi2
    rw [ByteArray.getElem_extract]; simp

@[csimp] theorem root_eq_fast : @root = @rootFast := by
  funext bytes
  unfold rootFast
  rw [rootSliceFast_eq, Nat.zero_add, extract_full_eq]

@[csimp] theorem Digest64.toBytes_eq_fast : @Digest64.toBytes = @digestToBytesFast := by
  funext d
  unfold Digest64.toBytes digestToBytesFast
  rfl

@[csimp] theorem AddressV1.b2m16Pure_eq_fast : @AddressV1.b2m16Pure = @b2m16PureFast := by
  funext bytes
  unfold AddressV1.b2m16Pure b2m16PureFast
  rw [root_eq_fast, Digest64.toBytes_eq_fast]

end IxCC.Crypto.B2M16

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

end IxCC.Crypto.B2M16

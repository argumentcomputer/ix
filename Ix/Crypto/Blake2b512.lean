/-
  Pure RFC 7693 `BLAKE2b-512` with `outLen`, `key`, `salt[0..16]` (`p4`/`p5`),
  `personal[0..16]`, and the frozen 28-tag `/v1` `Ix 1.0` `personal` registry
  (plus disjointness against all 15 `CertiFRI v7` tags).

  Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
  Core compression and RFC 7693 Appendix A KAT traces follow `CertiFriP3/Blake2b.lean`
  with full RFC 7693 §2.5 `salt[0..16]` parameter-block support (`p4`, `p5`) and
  `hashKeyedWithSaltPersonal` added.
-/

module

set_option autoImplicit false

@[expose] public section

namespace Ix.Crypto.Blake2b512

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

/-- RFC 7693 §2.7 message word permutation `SIGMA[r mod 10]`. -/
def sigmaBlock (r : Nat) (m : Block) : Block :=
  match r % 10 with
  | 0 => m
  | 1 => ⟨m.m14, m.m10, m.m4, m.m8, m.m9, m.m15, m.m13, m.m6,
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

/-- Read a 128-byte little-endian block from `bytes` starting at `offset`,
zero-padded past the end. -/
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

/-- RFC 7693 §2.5 parameter-block initialization for sequential mode
(`fanout = 1`, `depth = 1`), supporting `outLen` (`1..64`), `keyLen` (`0..64`),
**`salt[0..16]`** (`p4`/`p5` XORed into `iv.w4`/`iv.w5`), and **`personal[0..16]`**
(`p6`/`p7` XORed into `iv.w6`/`iv.w7`). -/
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
    let numFull := (totalLen - 1) / 128
    let finalLen := totalLen - 128 * numFull
    let (hPre, tLoPre, tHiPre) := chainBlocks h blockAt tLo tHi 0 numFull
    let (tLoF, tHiF) := addCounter tLoPre tHiPre finalLen.toUInt64
    compress hPre (blockAt numFull) tLoF tHiF true

def hashWithInit (h : Digest64) (bytes : ByteArray) : Digest64 :=
  hashBlocksFrom h 0 0 bytes.size (fun i => bytesBlock bytes (128 * i))

/-- Unkeyed RFC 7693 `BLAKE2b-512` with optional `personal` (backward-compatible signature). -/
def hashWithPersonal (personal : ByteArray) (bytes : ByteArray) : Digest64 :=
  hashWithInit (initState512 ByteArray.empty personal) bytes

/-- Unkeyed RFC 7693 `BLAKE2b-512` with `salt[0..16]` and `personal[0..16]`. -/
def hashWithSaltPersonal (salt personal : ByteArray) (bytes : ByteArray) : Digest64 :=
  hashWithInit (initState512 salt personal) bytes

/-- Full RFC 7693 `BLAKE2b` with `outLen` (`1..64`), `key` (`0..64`),
`salt` (`0..16`), and `personal` (`0..16`), failing closed on out-of-range
parameters. -/
def hashChecked (outLen : UInt8) (key salt personal bytes : ByteArray) :
    Except String ByteArray := do
  if outLen = 0 || outLen > 64 then
    throw s!"BLAKE2b: outLen {outLen} outside 1..64"
  if key.size > 64 then
    throw s!"BLAKE2b: key length {key.size} > 64"
  if salt.size > 16 then
    throw s!"BLAKE2b: salt length {salt.size} > 16"
  if personal.size > 16 then
    throw s!"BLAKE2b: personal length {personal.size} > 16"
  let digest :=
    if key.size = 0 then
      hashWithInit (initState outLen 0 salt personal) bytes
    else
      let h0 := initState outLen key.size.toUInt8 salt personal
      let keyBlock := bytesBlock key 0
      if bytes.size = 0 then
        compress h0 keyBlock 128 0 true
      else
        let h1 := compress h0 keyBlock 128 0 false
        hashBlocksFrom h1 128 0 bytes.size (fun i => bytesBlock bytes (128 * i))
  return digest.toBytes.extract 0 outLen.toNat

/-- Keyed RFC 7693 `BLAKE2b-512` with `salt[0..16]` and `personal[0..16]`. -/
def hashKeyedWithSaltPersonal (key salt personal bytes : ByteArray) : Digest64 :=
  if key.size = 0 then
    hashWithSaltPersonal salt personal bytes
  else
    let h0 := initState 64 key.size.toUInt8 salt personal
    let keyBlock := bytesBlock key 0
    if bytes.size = 0 then
      compress h0 keyBlock 128 0 true
    else
      let h1 := compress h0 keyBlock 128 0 false
      hashBlocksFrom h1 128 0 bytes.size (fun i => bytesBlock bytes (128 * i))

/-- Keyed RFC 7693 `BLAKE2b-512` (`salt = empty`). -/
def hashKeyed (key : ByteArray) (personal : ByteArray := ByteArray.empty)
    (bytes : ByteArray) : Digest64 :=
  hashKeyedWithSaltPersonal key ByteArray.empty personal bytes

/-- Standard unkeyed, unpersonalized RFC 7693 `BLAKE2b-512`. -/
def hash (bytes : ByteArray) : Digest64 :=
  hashWithInit initState512Plain bytes

/-- Single-block 2-to-1 Merkle compression of `left || right` (128 bytes = 1 compression). -/
def hashPair64WithInit (h left right : Digest64) : Digest64 :=
  compress h (pair64Block left right) 128 0 true

/-- Single-block 2-to-1 compression with `salt[0..16]` and `personal[0..16]`. -/
def hashPair64WithSaltPersonal (salt personal : ByteArray) (left right : Digest64) : Digest64 :=
  hashPair64WithInit (initState512 salt personal) left right

/-! ## Frozen 28-Tag `/v1` `personal` Registry (+ 15 `CertiFRI v7` Tags = 43 Total) -/

/-- All 28 `Ix 1.0` schema-major `/v1` RFC 7693 `personal` domain roles.
Zero `minor` bytes appear in any tag, preserving addresses across `1.0 -> 1.x`. -/
inductive DomainTag where
  | ixB2mLeaf
  | ixB2mNode
  | ixMrkLeaf
  | ixMrkNode
  | ixComm
  | ixNsName
  | ixNsSegKey
  | ixNsNode
  | ixNsChildLeaf
  | ixNsChildBranch
  | ixNsPkHash
  | ixNsAuthMsg
  | ixNsDelegMsg
  | ixNsUpdateMsg
  | ixNsForcedAcc
  | ixKemComb
  | ixKemCtx
  | ixKemCt1
  | ixKemCt2
  | ixLetoC2s
  | ixLetoS2c
  | ixAeadKdf
  | ixAeadMac
  | slhDsaF
  | slhDsaH
  | slhDsaTl
  | slhDsaHmsg
  | slhDsaPrf
  | slhDsaPrfMsg
  | ixHachCom
  | ixHachTrn
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace DomainTag

/-- Exact 16-byte ASCII `personal` tag padded with `0x00` (pure kernel bytes, no `@[extern]` `toUTF8`). -/
def personalList : DomainTag → List UInt8
  | .ixB2mLeaf       => [0x69, 0x78, 0x2f, 0x62, 0x32, 0x6d, 0x2f, 0x6c, 0x65, 0x61, 0x66, 0x2f, 0x76, 0x31, 0x00, 0x00] -- "ix/b2m/leaf/v1\0\0"
  | .ixB2mNode       => [0x69, 0x78, 0x2f, 0x62, 0x32, 0x6d, 0x2f, 0x6e, 0x6f, 0x64, 0x65, 0x2f, 0x76, 0x31, 0x00, 0x00] -- "ix/b2m/node/v1\0\0"
  | .ixMrkLeaf       => [0x69, 0x78, 0x2f, 0x6d, 0x72, 0x6b, 0x2f, 0x6c, 0x65, 0x61, 0x66, 0x2f, 0x76, 0x31, 0x00, 0x00] -- "ix/mrk/leaf/v1\0\0"
  | .ixMrkNode       => [0x69, 0x78, 0x2f, 0x6d, 0x72, 0x6b, 0x2f, 0x6e, 0x6f, 0x64, 0x65, 0x2f, 0x76, 0x31, 0x00, 0x00] -- "ix/mrk/node/v1\0\0"
  | .ixComm          => [0x69, 0x78, 0x2f, 0x63, 0x6f, 0x6d, 0x6d, 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] -- "ix/comm/v1\0\0\0\0\0\0"
  | .ixNsName        => [0x69, 0x78, 0x2f, 0x6e, 0x73, 0x2f, 0x6e, 0x61, 0x6d, 0x65, 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00] -- "ix/ns/name/v1\0\0\0"
  | .ixNsSegKey      => [0x69, 0x78, 0x2f, 0x6e, 0x73, 0x2f, 0x73, 0x65, 0x67, 0x6b, 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00] -- "ix/ns/segk/v1\0\0\0"
  | .ixNsNode        => [0x69, 0x78, 0x2f, 0x6e, 0x73, 0x2f, 0x6e, 0x6f, 0x64, 0x65, 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00] -- "ix/ns/node/v1\0\0\0"
  | .ixNsChildLeaf   => [0x69, 0x78, 0x2f, 0x6e, 0x73, 0x2f, 0x63, 0x6c, 0x65, 0x61, 0x66, 0x2f, 0x76, 0x31, 0x00, 0x00] -- "ix/ns/cleaf/v1\0\0"
  | .ixNsChildBranch => [0x69, 0x78, 0x2f, 0x6e, 0x73, 0x2f, 0x63, 0x62, 0x72, 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00, 0x00] -- "ix/ns/cbr/v1\0\0\0\0"
  | .ixNsPkHash      => [0x69, 0x78, 0x2f, 0x6e, 0x73, 0x2f, 0x70, 0x6b, 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00, 0x00, 0x00] -- "ix/ns/pk/v1\0\0\0\0\0"
  | .ixNsAuthMsg     => [0x69, 0x78, 0x2f, 0x6e, 0x73, 0x2f, 0x61, 0x75, 0x74, 0x68, 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00] -- "ix/ns/auth/v1\0\0\0"
  | .ixNsDelegMsg    => [0x69, 0x78, 0x2f, 0x6e, 0x73, 0x2f, 0x64, 0x65, 0x6c, 0x65, 0x67, 0x2f, 0x76, 0x31, 0x00, 0x00] -- "ix/ns/deleg/v1\0\0"
  | .ixNsUpdateMsg   => [0x69, 0x78, 0x2f, 0x6e, 0x73, 0x2f, 0x75, 0x70, 0x64, 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00, 0x00] -- "ix/ns/upd/v1\0\0\0\0"
  | .ixNsForcedAcc   => [0x69, 0x78, 0x2f, 0x6e, 0x73, 0x2f, 0x66, 0x71, 0x75, 0x65, 0x75, 0x65, 0x2f, 0x76, 0x31, 0x00] -- "ix/ns/fqueue/v1\0"
  | .ixKemComb       => [0x69, 0x78, 0x2f, 0x6b, 0x65, 0x6d, 0x2f, 0x63, 0x6f, 0x6d, 0x62, 0x2f, 0x76, 0x31, 0x00, 0x00] -- "ix/kem/comb/v1\0\0"
  | .ixKemCtx        => [0x69, 0x78, 0x2f, 0x6b, 0x65, 0x6d, 0x2f, 0x63, 0x74, 0x78, 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00] -- "ix/kem/ctx/v1\0\0\0"
  | .ixKemCt1        => [0x69, 0x78, 0x2f, 0x6b, 0x65, 0x6d, 0x2f, 0x63, 0x74, 0x31, 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00] -- "ix/kem/ct1/v1\0\0\0"
  | .ixKemCt2        => [0x69, 0x78, 0x2f, 0x6b, 0x65, 0x6d, 0x2f, 0x63, 0x74, 0x32, 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00] -- "ix/kem/ct2/v1\0\0\0"
  | .ixLetoC2s       => [0x69, 0x78, 0x2f, 0x6c, 0x65, 0x74, 0x6f, 0x2f, 0x63, 0x32, 0x73, 0x2f, 0x76, 0x31, 0x00, 0x00] -- "ix/leto/c2s/v1\0\0"
  | .ixLetoS2c       => [0x69, 0x78, 0x2f, 0x6c, 0x65, 0x74, 0x6f, 0x2f, 0x73, 0x32, 0x63, 0x2f, 0x76, 0x31, 0x00, 0x00] -- "ix/leto/s2c/v1\0\0"
  | .ixAeadKdf       => [0x69, 0x78, 0x2f, 0x61, 0x65, 0x61, 0x64, 0x2f, 0x6b, 0x64, 0x66, 0x2f, 0x76, 0x31, 0x00, 0x00] -- "ix/aead/kdf/v1\0\0"
  | .ixAeadMac       => [0x69, 0x78, 0x2f, 0x61, 0x65, 0x61, 0x64, 0x2f, 0x6d, 0x61, 0x63, 0x2f, 0x76, 0x31, 0x00, 0x00] -- "ix/aead/mac/v1\0\0"
  | .slhDsaF         => [0x69, 0x78, 0x2f, 0x73, 0x6c, 0x68, 0x2f, 0x66, 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00, 0x00, 0x00] -- "ix/slh/f/v1\0\0\0\0\0"
  | .slhDsaH         => [0x69, 0x78, 0x2f, 0x73, 0x6c, 0x68, 0x2f, 0x68, 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00, 0x00, 0x00] -- "ix/slh/h/v1\0\0\0\0\0"
  | .slhDsaTl        => [0x69, 0x78, 0x2f, 0x73, 0x6c, 0x68, 0x2f, 0x74, 0x6c, 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00, 0x00] -- "ix/slh/tl/v1\0\0\0\0"
  | .slhDsaHmsg      => [0x69, 0x78, 0x2f, 0x73, 0x6c, 0x68, 0x2f, 0x68, 0x6d, 0x73, 0x67, 0x2f, 0x76, 0x31, 0x00, 0x00] -- "ix/slh/hmsg/v1\0\0"
  | .slhDsaPrf       => [0x69, 0x78, 0x2f, 0x73, 0x6c, 0x68, 0x2f, 0x70, 0x72, 0x66, 0x2f, 0x76, 0x31, 0x00, 0x00, 0x00] -- "ix/slh/prf/v1\0\0\0"
  | .slhDsaPrfMsg    => [0x69, 0x78, 0x2f, 0x73, 0x6c, 0x68, 0x2f, 0x70, 0x72, 0x66, 0x6d, 0x73, 0x67, 0x2f, 0x76, 0x31] -- "ix/slh/prfmsg/v1"
  | .ixHachCom       => [0x69, 0x78, 0x2f, 0x68, 0x61, 0x63, 0x68, 0x2f, 0x63, 0x6f, 0x6d, 0x2f, 0x76, 0x31, 0x00, 0x00] -- "ix/hach/com/v1\0\0"
  | .ixHachTrn       => [0x69, 0x78, 0x2f, 0x68, 0x61, 0x63, 0x68, 0x2f, 0x74, 0x72, 0x6e, 0x2f, 0x76, 0x31, 0x00, 0x00] -- "ix/hach/trn/v1\0\0"

def personal (d : DomainTag) : ByteArray :=
  ByteArray.mk d.personalList.toArray

def all : List DomainTag := [
  .ixB2mLeaf, .ixB2mNode, .ixMrkLeaf, .ixMrkNode, .ixComm,
  .ixNsName, .ixNsSegKey, .ixNsNode, .ixNsChildLeaf, .ixNsChildBranch,
  .ixNsPkHash, .ixNsAuthMsg, .ixNsDelegMsg, .ixNsUpdateMsg, .ixNsForcedAcc,
  .ixKemComb, .ixKemCtx, .ixKemCt1, .ixKemCt2,
  .ixLetoC2s, .ixLetoS2c,
  .ixAeadKdf, .ixAeadMac,
  .slhDsaF, .slhDsaH, .slhDsaTl, .slhDsaHmsg, .slhDsaPrf, .slhDsaPrfMsg,
  .ixHachCom, .ixHachTrn
]

/-- Initial `BLAKE2b-512` chaining state for `d` and optional `salt[0..16]`. -/
def initState (d : DomainTag) (salt : ByteArray := ByteArray.empty) : Digest64 :=
  initState512 salt d.personal

end DomainTag

/-- Exact 16-byte `CertiFRI v7` / `v7-zk` / `Plain` tags (15 total) checked for
disjointness against the 28 `Ix 1.0` `DomainTag` values. -/
def certifriV7PersonalLists : List (List UInt8) := [
  List.replicate 16 0,
  [0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x6d, 0x65, 0x72, 0x6b, 0x6c, 0x65, 0x2f, 0x6c, 0x66, 0x00], -- "ix/v7/merkle/lf\0"
  [0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x6d, 0x65, 0x72, 0x6b, 0x6c, 0x65, 0x2f, 0x6e, 0x64, 0x00], -- "ix/v7/merkle/nd\0"
  [0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x66, 0x73, 0x2f, 0x61, 0x62, 0x73, 0x2f, 0x73, 0x67, 0x00], -- "ix/v7/fs/abs/sg\0"
  [0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x66, 0x73, 0x2f, 0x73, 0x71, 0x7a, 0x2f, 0x73, 0x67, 0x00], -- "ix/v7/fs/sqz/sg\0"
  [0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x66, 0x73, 0x2f, 0x61, 0x62, 0x73, 0x2f, 0x62, 0x74, 0x00], -- "ix/v7/fs/abs/bt\0"
  [0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x66, 0x73, 0x2f, 0x73, 0x71, 0x7a, 0x2f, 0x62, 0x74, 0x00], -- "ix/v7/fs/sqz/bt\0"
  [0x69, 0x78, 0x2f, 0x76, 0x37, 0x2f, 0x76, 0x6b, 0x2f, 0x64, 0x69, 0x67, 0x65, 0x73, 0x74, 0x00], -- "ix/v7/vk/digest\0"
  [0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x6d, 0x72, 0x6b, 0x2f, 0x6c, 0x66, 0x00, 0x00], -- "ix/v7zk/mrk/lf\0\0"
  [0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x6d, 0x72, 0x6b, 0x2f, 0x6e, 0x64, 0x00, 0x00], -- "ix/v7zk/mrk/nd\0\0"
  [0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x61, 0x62, 0x73, 0x2f, 0x73, 0x67, 0x00, 0x00], -- "ix/v7zk/abs/sg\0\0"
  [0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x73, 0x71, 0x7a, 0x2f, 0x73, 0x67, 0x00, 0x00], -- "ix/v7zk/sqz/sg\0\0"
  [0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x61, 0x62, 0x73, 0x2f, 0x62, 0x74, 0x00, 0x00], -- "ix/v7zk/abs/bt\0\0"
  [0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x73, 0x71, 0x7a, 0x2f, 0x62, 0x74, 0x00, 0x00], -- "ix/v7zk/sqz/bt\0\0"
  [0x69, 0x78, 0x2f, 0x76, 0x37, 0x7a, 0x6b, 0x2f, 0x76, 0x6b, 0x2f, 0x64, 0x69, 0x67, 0x73, 0x00]  -- "ix/v7zk/vk/digs\0"
]

/-- Kernel-checked: exact count is 31 `Ix 1.0` tags + 15 `CertiFRI` tags = 46 total. -/
theorem domain_tag_counts :
    DomainTag.all.length = 31 ∧ certifriV7PersonalLists.length = 15 := by
  decide

/-- Kernel-checked: every one of the 31 `Ix 1.0` + 15 `CertiFRI` tags is exact 16 bytes. -/
theorem all_personal_exact_16_bytes :
    (DomainTag.all.map DomainTag.personalList ++ certifriV7PersonalLists).all
      (fun tag => tag.length == 16) = true := by
  decide

/-- Kernel-checked: all 46 `personal` blocks (31 `/v1` + 14 `v7`/`v7zk` + `Plain`)
are pairwise distinct. -/
theorem all_46_personal_pairwise_disjoint :
    let allTags := DomainTag.all.map DomainTag.personalList ++ certifriV7PersonalLists
    allTags.length == allTags.eraseDups.length := by
  decide

/-- Kernel-checked: every `Ix 1.0` `personal` tag ends its non-zero ASCII string
with `/v1` (zero `minor` version bytes anywhere in Layer 1). -/
def endsWithV1 (tag : List UInt8) : Bool :=
  let stripped := tag.reverse.dropWhile (· == 0) |>.reverse
  match stripped.reverse with
  | 0x31 :: 0x76 :: 0x2F :: _ => true  -- "/v1" reversed
  | _ => false

theorem all_31_tags_bind_v1_major_only :
    DomainTag.all.all (fun d => endsWithV1 d.personalList) = true := by
  decide

/-- Kernel-checked: `salt` XORs cleanly into `w4`/`w5` without touching `w6`/`w7` (`personal`). -/
theorem initState_salt_and_personal_orthogonal (salt personal : ByteArray) :
    let plain := initState 64 0 ByteArray.empty ByteArray.empty
    let salted := initState 64 0 salt ByteArray.empty
    let pers := initState 64 0 ByteArray.empty personal
    let both := initState 64 0 salt personal
    both.w0 = plain.w0 ∧ both.w1 = plain.w1 ∧ both.w2 = plain.w2 ∧ both.w3 = plain.w3 ∧
    both.w4 = salted.w4 ∧ both.w5 = salted.w5 ∧
    both.w6 = pers.w6 ∧ both.w7 = pers.w7 := by
  simp [initState, word64, byteOrZero]

/-! ## Kernel-Checked RFC 7693 KAT Proofs (Zero `native_decide`) -/

private def checkHalfRounds (r : Nat) :
    Nat → State → Block → List (State × State) → Option State
  | 0, s, _, [] => some s
  | k + 1, s, m, (sc, sd) :: rest =>
    let pm := sigmaBlock r m
    if roundCol s pm = sc ∧ roundDiag sc pm = sd then
      checkHalfRounds (r + 1) k sd m rest
    else none
  | _, _, _, _ => none

private theorem roundsFrom_of_checkHalfRounds :
    ∀ r k s m trace res,
      checkHalfRounds r k s m trace = some res → roundsFrom r k s m = res
  | _, 0, s, _, [], res, h => by
    simp only [checkHalfRounds, Option.some.injEq] at h
    exact h
  | r, k + 1, s, m, (sc, sd) :: rest, res, h => by
    simp only [checkHalfRounds] at h
    split at h
    · next hcd =>
      have hround : round r s m = sd := by
        unfold round; dsimp only; rw [hcd.1, hcd.2]
      rw [roundsFrom, hround]
      exact roundsFrom_of_checkHalfRounds (r + 1) k sd m rest res h
    · cases h
  | _, 0, _, _, _ :: _, _, h => by simp [checkHalfRounds] at h
  | _, _ + 1, _, _, [], _, h => by simp [checkHalfRounds] at h

private theorem compress_of_trace (h : Digest64) (m : Block) (tLo tHi : UInt64) (isLast : Bool)
    (trace : List (State × State)) (final : State) (out : Digest64)
    (htr : checkHalfRounds 0 12 (initCompressState h tLo tHi isLast) m trace = some final)
    (hout : finalizeCompress h final = out) :
    compress h m tLo tHi isLast = out := by
  unfold compress rounds12
  rw [roundsFrom_of_checkHalfRounds 0 12 _ m trace final htr, hout]

private theorem hashWithInit_singleBlock_of_trace (h : Digest64) (bytes : ByteArray)
    (m : Block) (trace : List (State × State)) (final : State) (out : Digest64)
    (hpos : 0 < bytes.size) (hle : bytes.size ≤ 128)
    (hm : bytesBlock bytes 0 = m)
    (htr : checkHalfRounds 0 12 (initCompressState h bytes.size.toUInt64 0 true) m trace = some final)
    (hout : finalizeCompress h final = out) :
    hashWithInit h bytes = out := by
  have hne : bytes.size ≠ 0 := by omega
  have hfull : (bytes.size - 1) / 128 = 0 := by omega
  unfold hashWithInit hashBlocksFrom
  simp only [hne, ↓reduceIte, hfull, Nat.mul_zero, Nat.sub_zero, chainBlocks, addCounter]
  have h0 : (0 : UInt64) + bytes.size.toUInt64 = bytes.size.toUInt64 := by
    apply UInt64.toNat_inj.mp; simp
  have hlt : ¬ (bytes.size.toUInt64 < 0) := by
    intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; simp at this
  rw [h0, ite_eq_right hlt, hm]
  exact compress_of_trace h m bytes.size.toUInt64 0 true trace final out htr hout

/-- RFC 7693 `BLAKE2b-512("")`. -/
def katDigestEmpty : Digest64 :=
  ⟨0x03590142f7026a78, 0x72d2522585fdc6c6, 0x614758e140472f91, 0x19541ff717e2868a,
   0x5358eeaf31105ed2, 0x4bb04e9344648913, 0x55b748145b683a90, 0xcee29bfe1a706fd5⟩

/-- RFC 7693 Appendix A `BLAKE2b-512("abc")`. -/
def katDigestAbc : Digest64 :=
  ⟨0x0d4d1c983fa580ba, 0xe9f6129fb697276a, 0xb7c45a68142f214c, 0xd1a2ffdb6fbb124b,
   0x2d79ab2a39c5877d, 0x95cc3345ded552c2, 0x5a92f1dba88ad318, 0x239900d4ed8623b9⟩

private def katTraceEmpty : List (State × State) := [
  (⟨0xf0c9aa0de38b9b89, 0x63b7dedf4a4e5ad3, 0xbe50eb454e0a93d7, 0x949804b0483ead14, 0xbbdf873400fee49a, 0xed49c30cd311d50e, 0xa056671704b00d71, 0x75e6432fc4661b06, 0x685eb2bc42983d3d, 0x7bee264bf3cdadfe, 0xb2752dadd66bd8f9, 0xa99463cb37905929, 0xf111fd8b64c5099d, 0x254ef880a19a8726, 0x789d43381c47f584, 0xa25ef57d7da312ee⟩, ⟨0x86b7dbabb0f09c18, 0x042b1d69e8a11a6c, 0xa84662dec110476d, 0x9709cc4f004ad3ca, 0x55da1906e421bacd, 0x552d6643edbe2b38, 0xebf8498c61853a98, 0xb3df98146350f817, 0xade0f8639f37e49b, 0xec7f4ce9c51d9f7a, 0x8232ddb10c8c3e1d, 0x75e0f3b5a9602f64, 0xa2112e107cb01dbe, 0x91981bac4b25d069, 0x1b16c273a86528a0, 0x047f4d89b9d2ccbd⟩),
  (⟨0x7597e574ee6d10de, 0xb974c78aaae43a04, 0xc5d55a51fe575cff, 0xf18abe4759fed175, 0xf1f45e6d2565d3a7, 0x97c68a326942dbfe, 0xe338f534aed18e9c, 0xdcd0fe6c8ee4ea45, 0x61ffdff4cbe8502a, 0x2bff06c5e025999f, 0x400ad77c8ca91db4, 0x48c926d5b11170b6, 0xca7c9c35ae2f90ed, 0xa205240e52476224, 0x32e74f25f0f4717f, 0xf89f2bc3b91b1768⟩, ⟨0x36185660d108f0c7, 0xcfcd9962b53fe049, 0x11ccf85c39377f86, 0xbbbdb3fefae9e9b0, 0x5b1f303ac5bcb86b, 0x97b49ace92cf0a15, 0x6472d7b32530c50e, 0x572e972204667c58, 0x44b1d40ca9c8066e, 0x75b10f57195b18a1, 0xe363abde303e86e1, 0x0126b77ac912752e, 0xc0c33857c12fe3ee, 0x0336ceb7dd3c3994, 0xba21342d679d2b71, 0xb4a3d8acadd424c9⟩),
  (⟨0x91b4d86319f47b70, 0x469b66ce9f88da4a, 0xe3eddd888a34b56d, 0x17612d2583bd8473, 0xc44b69001aa5be08, 0xe95308acc8d9c31f, 0x060df14b0a0d83e8, 0xdfbd444ab656618e, 0x6258e5478e7c0d3a, 0x2bb0b6cb33150e63, 0x6ea8f5dcaecab12d, 0x6baa4021df462eac, 0xc5bcc65e92bf4800, 0x20ccd3a9b504fb3c, 0x514fda18b26d462a, 0x17ff45e56fe425f2⟩, ⟨0x959ce92262e83562, 0xa2f873ba883d7d94, 0x79495c5b96225cc2, 0x39913eb994355f22, 0x6e72f0501a64cba2, 0x2f9c44071c7725e9, 0xb9d3d70a2689a2f3, 0x667ecabcec2e627d, 0x06a15fd6238074f9, 0x6addd0bbf8e07976, 0x8d5b2a110e226427, 0x8aa6f025cde3ce1b, 0xe3d399d165880128, 0xaeb88cc6b19c7545, 0x131f159f3ae81ed6, 0x918818b6f25f0e10⟩),
  (⟨0x3c8e17e391dd5415, 0x4e264c713f9796e6, 0xe047061009887dbd, 0xf5cdb0111dd8c9b2, 0x18c5747e6f78f118, 0xacf32d592b6e16a2, 0x879f47a6b2979547, 0x01d7c279c4de0811, 0x341c844e232c2b9d, 0x2de802030f55f838, 0x6ee671791597b4ab, 0xd55647a67f1a0c1b, 0x14b6244b17cf7601, 0xade15b0e9a4943bb, 0x5b476604e773298a, 0xd87287f17f9e2c40⟩, ⟨0xcee31fda05e09423, 0xefeec4549c15a21f, 0xd7d5fe1369ef4085, 0x615f00105d32f7d4, 0x3f44f6806f36fd46, 0xdb903c77d05b05ce, 0xaea137baedc0d85f, 0x5df3f6686032bf07, 0x5b4ecebdab91e534, 0x4d69a0c0f87a43a9, 0x88a9c4a6a0b8ab8b, 0xcd79abe1df0619dd, 0x12430a0e9e785d66, 0xd30283fa38662610, 0xb55f0b7d935008e6, 0x56ee0c36592d3413⟩),
  (⟨0xda24e4d46f83de11, 0x784212467c8f71ad, 0xa6a997b180932b22, 0xb0fe2364ef3e7983, 0x85fe04dc156873b1, 0x71b0bcd1695bc422, 0x8652ae22e6ef1f8e, 0x88495f1ab76fb00b, 0x0903cc17f0d87570, 0x941b4f12a4b32bd1, 0x631b36f25b949df9, 0x358f83616a6f1aad, 0xc245314b28db73e8, 0xf29b2c5493bb64f2, 0x1591624987b3b3bb, 0x83cd54b6a1ac0682⟩, ⟨0x422cd0531747177d, 0xaca90170cb46a77c, 0x5cd2fa092cd7c8a7, 0x7f0290d3d3506b11, 0xe0998256b1a83796, 0x9154735d4dee0e42, 0xf300188dda5a2a4e, 0xd63b00bfcf9b5b79, 0xc6fd8363131940c6, 0x384aa9b9967d6616, 0xbefd17039890726b, 0xd7944d418ae50366, 0x565ee70ce3a3f797, 0x123ff76b45d6f0be, 0x2119fc17ce5cf03d, 0xe26e3b5f74e2df5f⟩),
  (⟨0x3c884fbc9ca90049, 0x0fe56dd291d29a49, 0x511db812713334d2, 0xf932dd0f49536f17, 0x63ef5d7d5aa6df55, 0xfdfd71892f1e8680, 0xc7ec2e8f50698272, 0xa11bba5142e8097f, 0xa83653ac7eeade9c, 0xaf1941c0ef12a7cb, 0x62bcb23cc23580e4, 0x737896530713ac32, 0xb5ec17c4f738e831, 0x19ec530728d2be10, 0xda529870bada1ff9, 0xc5db2f3bc4dafe00⟩, ⟨0xc56fa3d1f32216b7, 0x108741b173e06ef4, 0x1a42f2499884fd79, 0x82b7cd387ac87998, 0x0c17788b8bfec6a7, 0xc0942feb77ede861, 0xaaf66a5d1e50371a, 0x12284b38714398f2, 0x211d5a79dcc87351, 0xa39e2eee1331487f, 0x6aa3f5799cac7bde, 0x6dce90611e8c49b4, 0xe5510583b53b11dd, 0xdc1d868b72087351, 0xdb649b979cadfdb8, 0xf8c9ca72db180c7c⟩),
  (⟨0x31d2a544ad7f53f8, 0xa6f3699adc4b70ac, 0x1fad71e6a1aa2e38, 0x8a635d27b6f08285, 0xaa575442aa70a084, 0x2190cbb53b541368, 0x48a3c28b3219f546, 0x01d250f008c732e8, 0x356022c67b6626d8, 0xc51f92276dd710e3, 0x7e25f47a73d80306, 0xf56a6ccece87f68f, 0x4a26fbc969c799a9, 0x87bb3f354d9ed14d, 0xe90935d5b8cdbff7, 0x5087bd7743d1dad9⟩, ⟨0x3c276d02a14cedac, 0x0fd2643bbd110738, 0x0d9615f347f5254a, 0x2eefd79efcdc87ea, 0xb02e00ba1b23a7e0, 0x43116aa3e003eae1, 0x1bbfd31d44648cb0, 0x33dfdd62b493838c, 0xf5f9bdadc7ca05ec, 0xa222266996eab711, 0x494b49594878733c, 0x2de4d19b0c99e71e, 0xd0d76870986018a0, 0xd8a9ea79a59ee131, 0x0355f7434b60216f, 0x20229725d0bba2a8⟩),
  (⟨0x5c01c666e0baf5ab, 0x8a1525795a6823da, 0x4573281bc764a530, 0x775a83be21162771, 0xcbbb3482d7b90fde, 0xaa337551d5ab3431, 0xafeac664201b1b8b, 0x031eb96c2c82ed8d, 0x0a71c2eb4f96e7f0, 0xe228ec315786abd9, 0xcbe85c392b077ef3, 0x9505920a79e76d3d, 0xf06778114b4adc38, 0x077cb29f3651d022, 0xbb63824ab88eed64, 0x055516912a6063fb⟩, ⟨0xd2cd698694395bd7, 0xd51a6e46a0364bc8, 0x4f68675b2aa47970, 0x88fff62acac216e7, 0x156565e554198e1e, 0x24e9b1cd1fb4e51c, 0x0b9db0a5ea50cda8, 0xf88c2b77e7e88dc5, 0xfa909068c548a051, 0x4f588f1b7bfe1897, 0xdeecf52b52094375, 0x9ed45a3bd09b6ab7, 0xd804e4d38d1b69ae, 0x2a688ade25c46549, 0x2cedc8be2c0132b4, 0x76fe4ecb23a19759⟩),
  (⟨0x4f74e6b6a7c81096, 0xd82a98e12e403537, 0x00dfb41d91cfb93b, 0x66e4077a064feadb, 0xf8945897c632854d, 0xaf48bc04efc58b86, 0x49787e3feef910f6, 0xa18ac7ef5e711ae4, 0x9b083b015c6c6407, 0x898226cf19b7c190, 0x8165a3038ba6fa58, 0xb5928620fc9dcb5d, 0x3b2e2a3d66ed97fe, 0x9ffa4205cd4cfe2c, 0x6984382bc1b1e624, 0x85b2f7ef348ff13d⟩, ⟨0x7281cd46b839be05, 0xf3bba6993c631226, 0x302370868ee3afe6, 0xe614e77fee66bcbe, 0xfb4c5ed9c7877de5, 0xf8fb96470f646616, 0x6572de3722b9c93d, 0xcf770c34d4211c89, 0x6a037263f4b25583, 0x7b3aa802c227f264, 0x0fb9e1a8a71e12e2, 0x60a1e0638e752f67, 0x2f3a886f774a26ee, 0x91ef0d2f5ab5b373, 0xe484eb277173d89a, 0xeb51d183a067c336⟩),
  (⟨0x8f5263aa4292edda, 0xd0f96254a2ac8d6c, 0x1f0790738bface5d, 0x23d90ac1b97eb980, 0x3b404190e90a9791, 0x5a2623537cf2222f, 0x6a0245fd274dccbd, 0x62e8560211edb2f6, 0xbc241741b654fa38, 0x495134dde89c0427, 0x3c70634b49fbb364, 0x5f393c0dfe003942, 0x499587d97eae0066, 0xbca3c18ba91bdff4, 0x6bc7dfe931cafae8, 0x9bb7413910b0e7a4⟩, ⟨0x22d18eaf3ffebbc9, 0x5ea01fce59cdfa7f, 0xce80a7099d0c6c35, 0xcf19c03a772a9905, 0x2ea69dacbb393845, 0xbdd5ded96b68c732, 0x9e43ee5a72786677, 0xe0e7619e24d85128, 0x3ce3705ced4fc276, 0xe7533d31893ddbd6, 0x67b3e8dd35cdc859, 0xec858051b6ef936d, 0xd5f7e9f445812aa3, 0x4bcbfa73f9aea040, 0x0abe5c5a6bc343f4, 0x7c0d8de479024d31⟩),
  (⟨0x38288d31380a9ad8, 0xaf9d97460378bd3c, 0x9dbc75b9c819429a, 0xd46fa309fd49dad3, 0x7b436afbf35dc4c1, 0x9de7556dd3e59df6, 0xceaf28c8737ca028, 0xd837b3d9ccaf0090, 0x5b11d5a8c57c44aa, 0xddd43228d7b33570, 0x57a07431812a3ffa, 0x487558dd871170ee, 0x5f77869e539cbc85, 0xb9e89305f6b754c6, 0x8ba4f9fbe4e1ae63, 0x76ef316f04153145⟩, ⟨0xc49dff996e1909bf, 0xae6416b1e707d43f, 0xadf3f9f93c268f87, 0xe69cbd8f49b67afc, 0xd3e9f2e4e29ac0cf, 0x5eb6ab98f46a6425, 0x613326dfdf1e16c2, 0x8abada8fb1e1464f, 0xf2a2bd227faeef7a, 0x7f1d56fb2843bb0f, 0x41d54936181de2e3, 0x008ec5cc9f9d7dba, 0x92af8b0df750c63c, 0x3511cf8cee15f03a, 0x8d02f2da8c788da1, 0xda4fcb78f612cef9⟩),
  (⟨0xe63014c7bceefaf9, 0x31c7b3350f26f9f8, 0x6cc945913d98678e, 0xc5ef07a3a4a7b246, 0xa77053dd9cec5fb0, 0x18dfa627d01d832d, 0xa67aab5855dd6bcd, 0x7747e4dbf7922049, 0x1e100ba7a24d1fb3, 0xa8c323f9dbba0002, 0x8e9f711408bd74a3, 0xef349de952c6e0df, 0x838a41d31875b6c6, 0xf43e04a07b6b372d, 0xb58dfbf56e79bfbd, 0xe120c86a08110fbf⟩, ⟨0xf073bffaf051091c, 0x2aae4f5841e01ac0, 0xd27ff3884b83021c, 0xce5f22010215aa1e, 0x07c8eb0f00adc62b, 0xfc64ba212c28bea0, 0x405e700d2c635d3c, 0xee9b2389c76da0d2, 0x992358dff5eeaa2c, 0xe31bb3f840d77b3d, 0x8f56581bf550d5a6, 0x7244c8cc4aea1a65, 0x059e57df9c5b1a28, 0x2cd19c3e43725bac, 0x0a6ae1b28c4adac7, 0x7b99756ece63ee7e⟩)
]

private def katFinalEmpty : State :=
  ⟨0xf073bffaf051091c, 0x2aae4f5841e01ac0, 0xd27ff3884b83021c, 0xce5f22010215aa1e,
   0x07c8eb0f00adc62b, 0xfc64ba212c28bea0, 0x405e700d2c635d3c, 0xee9b2389c76da0d2,
   0x992358dff5eeaa2c, 0xe31bb3f840d77b3d, 0x8f56581bf550d5a6, 0x7244c8cc4aea1a65,
   0x059e57df9c5b1a28, 0x2cd19c3e43725bac, 0x0a6ae1b28c4adac7, 0x7b99756ece63ee7e⟩

private def katBlockAbc : Block :=
  ⟨0x0000000000636261, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def katTraceAbc : List (State × State) := [
  (⟨0xf0c9aa0f86491dea, 0x63b7dedf4a4e5ad3, 0xbe50eb454e0a93d7, 0x949804b0483ead14, 0xb7defc3d0277e11f, 0xed49c30cd311d50e, 0xa056671704b00d71, 0x75e6432fc4661b06, 0xee5e0f39647a9fff, 0x7bee264bf3cdadfe, 0xb2752dadd66bd8f9, 0xa99463cb37905929, 0x7772fc2886a76c5f, 0x254ef880a19a8726, 0x789d43381c47f584, 0xa25ef57d7da312ee⟩, ⟨0x86b7c1568029bb79, 0xc12cbcc809ff59f3, 0xc6a5214cc0eaca8e, 0x0c87cd524c14cc5d, 0x44ee6039bd86a9f7, 0xa447c850aa694a7e, 0xde080f1bb1c0f84b, 0x595cb8a9a1aca66c, 0xbec3ae837eac4887, 0x6267fc79df9d6ad1, 0xfa87b01273fa6dbe, 0x521a715c63e08d8a, 0xe02d0975b8d37a83, 0x1c7b754f08b7d193, 0x8f885a76b6e578fe, 0x2318a24e2140fc64⟩),
  (⟨0x7d7ebc91065eb487, 0x2985dbd3b522b163, 0x83dcc7c95110e507, 0xd5f7d943ae7a12d4, 0xa2a2bb290a6fa0ac, 0x48daa2180cca574f, 0x25804d5986d6e07f, 0x47dc958f84e67b9c, 0xe089c6944d999f41, 0x607c07b706df2755, 0x4defb1cc1d0e5211, 0x53fd198002cb9dc5, 0x9c62f81da3622dd5, 0x4134955aae31cc2d, 0x8f1947927dee7a35, 0x3561197657eee886⟩, ⟨0x53281e83806010f2, 0x3594b403f81b4393, 0x8cd63c7462de0dff, 0x85f693f3da53f974, 0xbaabdbb2f386d9ae, 0xca5425aec65a10a8, 0xc6a22e2ff0f7aa48, 0xc6a56a51cb89c595, 0x224e6a3369224f96, 0x500e125e58a92923, 0xe9e4ad0d0e1a0d48, 0x85df9dc143c59a74, 0x92a3aaaa6d952b7f, 0xc5fdf71090fae853, 0x2a8a40f15a462dd0, 0x572d17effdd37358⟩),
  (⟨0x224d9730ddde8c9b, 0xe430476788c41ef0, 0x4f163fda2e4243bf, 0x41dd8960f0de029d, 0x1161e9566cec8636, 0x956fe864884ac584, 0x4dfeb83fd06a086b, 0x78c811fddf5c5824, 0x1cc968515f81e2e0, 0xaef099868dce0a96, 0x5d62892a32598f4d, 0xc92583e5a4ae6f86, 0xdc073c3e56ef42ae, 0x3052cabffb0fb2d1, 0x69ea4685aa4d57b0, 0xeb3719d34531eb68⟩, ⟨0x60ed96aa7ad41725, 0xe46a743c71800b9d, 0x1a04b543a01f156b, 0xa2f8716e775c4877, 0xda0a61bcde4267ea, 0xb1dd230754d7bdee, 0x25a1422779e06d14, 0xe6823ae4c3ff58a5, 0xa1677e19f37fd5da, 0x22bdce6976b08c51, 0xf1de8696bec11bf1, 0xa0ebd586a4a1d2c8, 0xc804ebab11c99fa9, 0x8e0cec959c715793, 0x7c45557fae0d4d89, 0x716343f52fdd265e⟩),
  (⟨0x6b864497a655fb47, 0xc1fd6110ffa75065, 0x817908f78a142cfa, 0xce1577a72bc1ce7b, 0xc4b99c558f3684e9, 0x065b83216e96ed93, 0xf2d93929736e5b04, 0x2795f81cfb8f7633, 0xd2d2821a8aa43e4c, 0xa898085d8e04f013, 0x38bf8d18c9a387f9, 0xd750375d8da19646, 0xe88b2359a43154a6, 0x2bb39bdbff08e7ec, 0x8eee368bc701c9f4, 0x21ddda93f0e5d3d8⟩, ⟨0xbb2a77d3a8382351, 0x45eb47971f23b103, 0x98be297f6e45c684, 0xa36077dee3370b89, 0x8a03c4cb7e97590a, 0x24192e49ebf54ea0, 0x4f82c9401cb32d7a, 0x8ccd013726420dc4, 0xa9c9a8f17b1fc614, 0x55908187977514a0, 0x5b44273e66b19d27, 0xb6d5c9fca2579327, 0x086092cfb858437e, 0x5c4be2156dbeecf9, 0x2efede99ed4eff16, 0x3e7b5f234cd1f804⟩),
  (⟨0x3e5bab618a5fbc72, 0x9be6aa793ad3a7c9, 0xc5252a4d03f65b2f, 0x1fe21186bd238be3, 0x475dcc427f3fcd87, 0xbb2d4d7552ba222d, 0xcdcfc26e59d1d349, 0x8bc33bc025ae3c8e, 0x5a8388e35cb33b75, 0xec74922286e7b930, 0x3a03d6ba54158e95, 0xaa550590a17d6cd1, 0x1222a0cc9444c711, 0x303dfd40b9230c9c, 0x7709a29326a5c548, 0xadd65a4af0cfb375⟩, ⟨0xc79c15b3d423b099, 0x2da2224e8da97556, 0x77d2b26df1c45c55, 0x8934eb09a3456052, 0x0f6d9eeed157da2a, 0x6fe66467af88c0a9, 0x4eb0b76284c7aafb, 0x299c8e725d954697, 0xb2240b59e6d567d3, 0x2643c2370e49ebfd, 0x79e02eef20cdb1ae, 0x64b3eed7bb602f39, 0xb97d2d439e4df63d, 0xc718e755294c9111, 0x1f0893f2772bb373, 0x1205ea4a7859807d⟩),
  (⟨0xf4e55384dc924147, 0xf015d00b613578c6, 0x648495058cae3d2f, 0x54567270ac75c4ea, 0xb7b58d9367a4043d, 0x02ca058bf3799684, 0xb9668b8ebf3fa717, 0x292f756a3507a223, 0xc601582b84c4b49a, 0x53e84b90ddbf8985, 0x42b26ef24a2100f5, 0x35134241b118cf10, 0xd8a6cfd32f7ab2e6, 0x1925e46b74e53ba5, 0xc70d65404fc75525, 0x57dc2cd554e40ca1⟩, ⟨0xe58f97d6385baee4, 0x7640aa9764da137a, 0xdeb4c7c23efe287e, 0x70f6f41c8783c9f6, 0x7127cd48c76a7708, 0x9e472af0be3db3f6, 0x0f244c62ddf71788, 0x219828aa83880842, 0x41cca9073c8c4d0d, 0x5c7912bc10df3b4b, 0xa2c3abbd37510ee2, 0xcb5668cc2a9f7859, 0x8733794f07ac1500, 0xc67a6be42335aa6f, 0xacb22b28681e4c82, 0xdb2161604cbc9828⟩),
  (⟨0xd0d5bb6a10dae2b5, 0xf5d2174aff6cf2cd, 0x39337b3da7e963ab, 0x588d5ef9a0a6492f, 0x860aa9f111072cea, 0x90ee681d04ce182a, 0x7e1ec202f5042fa8, 0x04d72048395b53ff, 0x391b02b399972abc, 0xa93d75cc5e322748, 0x74550619f0763471, 0x4795d2168937df08, 0xfee428bf8b86c15e, 0x4ca1f5f07a552d91, 0x5ca64dd877b9e682, 0x34881f3a14e9e908⟩, ⟨0x6e2d286eeadedc81, 0xbcf02c0787e86358, 0x57d56a56dd015edf, 0x55d899d40a5d0d0a, 0x819415b56220c459, 0xb63c479a6a769f02, 0x258e55e0ec1f362a, 0x3a3b4ec60e19dfdc, 0x04d769b3fcb048db, 0xb78a9a33e9bff4dd, 0x5777272ae1e930c0, 0x5a387849e578dbf6, 0x92aac307cf2c0afc, 0x30aaccc4f06dafaa, 0x483893cc094f8863, 0xe03c6cc89c26bf92⟩),
  (⟨0x2c42e52d8c060ff2, 0xa357b3b1736ec0a1, 0xd916516a31320b04, 0x41d37d7ecbfc6541, 0x8ffac8c5ec5cb0e6, 0x1355530d9510b6da, 0x56af9e7816abf9be, 0x1c460b4a606cc880, 0x7b7cc36bc928376b, 0x3981e9894b87e52a, 0x70e55e0e63448924, 0xbf9c914183b31c1b, 0xf2d1af914f0bf16d, 0x7fc4a1651e4130e8, 0x58ff19794c000469, 0xe113c5832e0abbd3⟩, ⟨0xffc83ece76024d01, 0x1be7bffb8c5cc5f9, 0xa35a18cbac4c65b7, 0xb7c2c7e6d88c285f, 0x81937da314a50838, 0xe1179523a2541963, 0x3a1fad7106232b8f, 0x1c7ede92ab8b9c46, 0xa3c2d35e4f685c10, 0xa53d3f73aa619624, 0x30bbcc0285a22f65, 0xbcefbb6a81539e5d, 0x3841def6f4c9848a, 0x98662c85fba726d4, 0x7762439bd5a851bd, 0xb0b9f0d443d1a889⟩),
  (⟨0xa9126c152d800655, 0xac1632ba715ebf08, 0x7c1849df4e91206f, 0x94aaf312690f9253, 0x4165a65ac9e3c45b, 0xdfe2d8cd3101f453, 0x41aa56fe49862d7f, 0x13e3a2c50cfad099, 0x87047c8ec6295331, 0x40e7b1fdda2d2585, 0x3e4ba8ddb8e29996, 0x49989dfa62e90301, 0x64d2d77cbda6949a, 0xc6927901cb3215c7, 0xa5c81bdf8924e48a, 0xc4fe53007c9d0df7⟩, ⟨0x753a70a1e8faeadd, 0x6b0d43ca2c25d629, 0xf8343ba8b94f8c0b, 0xbc7d062b0db5cf35, 0x58540ee1b1aebc47, 0x63c5b9b80d294cb9, 0x490870ecad27debd, 0xb2a90ddf667287fe, 0x316cc9ebeefad8fc, 0x4a466bcd021526a4, 0x5da7f7638cec5669, 0xd9c8826727d306fc, 0x88ed6c4f3bd7a537, 0x19ae688ddf67f026, 0x4d8707aab40f7e6d, 0xfd3f572687fea4f1⟩),
  (⟨0xc0df0f0e596ec5a9, 0x87ca07d5e3d64cb6, 0xd11bc20e8ef44efc, 0x0df3ea89aaa44e12, 0xb4014455ff7c2ca0, 0x65bf544e084bb313, 0x3478342ab05ecf87, 0x88274463ca98e874, 0xa9502da0417b08d5, 0x0a28a074aea2f05d, 0x15e30f6c705383f7, 0xdade744ed33782e5, 0xd66561a10d1d1c0d, 0xd9b961e2d51134aa, 0xe5c30363d6ab824f, 0x0d3efe25194b38bd⟩, ⟨0xe630c747ccd59c4f, 0xbc713d41127571ca, 0x46db183025025078, 0x6727e81260610140, 0x2d04185eac2a8cba, 0x5f311b88904056ec, 0x40bd313009201aab, 0x0099d4f82a2a1eab, 0x6dd4fbc1de60165d, 0xb3b0b51de3c86270, 0x900aee2f233b08e5, 0xa07199d87ad058d8, 0x2c6b25593d717852, 0x37e8ca471beaa5f8, 0x2cfc1bac10ef4457, 0x01369ec18746e775⟩),
  (⟨0xfdd2c6435d5a301b, 0x6e446afbc3efad36, 0x46d963ee934efeea, 0x5523c5b930d1aeb6, 0x2ca29c4d619bafa1, 0xfcd5d76a6de20047, 0x8b7f1e6cfc2a0039, 0xadbdc7977150b805, 0x7ccca8ba533b7361, 0xacc8f98717c8e4a3, 0x7afe95b81b3993db, 0x3bbceb651eeed2c9, 0xcae4b9c0357b6205, 0x3fb8d71b07b5efa5, 0xac2678144c9a382a, 0x8d7d58ee3d275626⟩, ⟨0xe801f73b9768c760, 0x35c6d22320be511d, 0x306f27584f65495e, 0xb51776adf569a77b, 0xf4f1be86690b3c34, 0x3cc88735d1475e4b, 0x5dac67921ff76949, 0x1cdb9d31ad70cc4e, 0x35ba354a9c7df448, 0x4929cbe45679d73e, 0x733d1a17248f39db, 0x92d57b736f5f170a, 0x61b5c0a41d491399, 0xb5c333457e12844a, 0xbd696be010d0d889, 0x02231e1a917fe0bd⟩),
  (⟨0xac495068076fe1c4, 0xf3ae6a427a75e234, 0x83933b99d54089ee, 0x31db95ba436e4db7, 0x5198d8d539a3fbce, 0xb8eacc53aead98b1, 0x55b2599798b3a4a1, 0xb20b2179d2dcd8c6, 0xe799f6cc9a2a23d7, 0x5d6a76c05f26fe94, 0x5fae8064a9ba0517, 0x06ed116649fdb58d, 0x94a2b1744065ba29, 0x88297fb94160bd39, 0x6ce4fc1f51b7e632, 0x4072027e06ce90be⟩, ⟨0x12ef8a641ec4f6d6, 0xbced5de977c9faf5, 0x733ca476c5148639, 0x97df596b0610f6fc, 0xf42c16519ad5afa7, 0xaa5ac1888e10467e, 0x217d930aa51787f3, 0x906a6ff19e573942, 0x75ab709bd3dcbf24, 0xee7ce1f345947aa4, 0xf8960d6c2faf5f5e, 0xe332538a36b6d246, 0x885bef040ef6aa0b, 0xa4939a417bfb78a3, 0x646cbb7af6dce980, 0xe813a23c60af3b82⟩)
]

private def katFinalAbc : State :=
  ⟨0x12ef8a641ec4f6d6, 0xbced5de977c9faf5, 0x733ca476c5148639, 0x97df596b0610f6fc,
   0xf42c16519ad5afa7, 0xaa5ac1888e10467e, 0x217d930aa51787f3, 0x906a6ff19e573942,
   0x75ab709bd3dcbf24, 0xee7ce1f345947aa4, 0xf8960d6c2faf5f5e, 0xe332538a36b6d246,
   0x885bef040ef6aa0b, 0xa4939a417bfb78a3, 0x646cbb7af6dce980, 0xe813a23c60af3b82⟩

section KatProofs
set_option maxRecDepth 8192

theorem kat_empty : hash ByteArray.empty = katDigestEmpty := by
  unfold hash hashWithInit hashBlocksFrom
  have h0 : ByteArray.empty.size = 0 := rfl
  simp only [h0, ↓reduceIte]
  exact compress_of_trace initState512Plain Block.zero 0 0 true
    katTraceEmpty katFinalEmpty katDigestEmpty (by decide) (by decide)

theorem kat_empty_hex :
    (hash ByteArray.empty).toHex =
      String.ofList
        "786a02f742015903c6c6fd852552d272912f4740e15847618a86e217f71f5419d25e1031afee585313896444934eb04b903a685b1448b755d56f701afe9be2ce".toList := by
  rw [kat_empty]
  unfold Digest64.toHex
  congr 1

/-- Pure byte literal for `"abc"` so kernel `decide` avoids `@[extern]` `String.toUTF8`. -/
def katBytesAbc : ByteArray := ByteArray.mk #[0x61, 0x62, 0x63]

theorem kat_abc : hash katBytesAbc = katDigestAbc :=
  hashWithInit_singleBlock_of_trace initState512Plain katBytesAbc katBlockAbc
    katTraceAbc katFinalAbc katDigestAbc (by decide) (by decide) (by decide) (by decide) (by decide)

theorem kat_abc_hex :
    (hash katBytesAbc).toHex =
      String.ofList
        "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923".toList := by
  rw [kat_abc]
  unfold Digest64.toHex
  congr 1

end KatProofs

end Ix.Crypto.Blake2b512

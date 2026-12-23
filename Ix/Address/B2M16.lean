/-
  Ix 1.0 Universal Content Address: `B2M16` (`BLAKE2b-512` 16 KiB Streaming Merkle Tree).

  - `CHUNK_SIZE = 16,384` bytes (`N = max(1, ceil(L / 16384))`).
  - `leftSplit N = 2 ^ floor(log2(N - 1))` for `N >= 2`.
  - `N = 1` (`L <= 16,384`): single `IxB2mLeaf` hash with `is_root = 1` (zero
    overhead over raw `BLAKE2b-512`).
  - `IxB2mLeaf` `salt[0..16]`: `idx_u64_le || len_u32_le || is_root_u32_le`.
  - `IxB2mNode` `salt[0..16]`: `is_root_u32_le || 0u96`.
  - Pre-order outboard (`E9 08`):
      `[0xE9, 0x08, 0x00, 0x06] || byte_len:u64_le || (N - 1) * (left_cv[64] || right_cv[64])`
    overhead `0.78125%` (+ 12-byte header).
  - Chunk-by-chunk verification rejects header/version mismatches (`0xFF.*`,
    non-`IxVersion.current`), length/outboard mismatches, trailing bytes, and any 1-bit flip
    in data, leaf salt, parent pair, or root.
-/

module

public import Ix.Version
public import Ix.TagRegistry
public import Ix.Crypto.Blake2b512

set_option autoImplicit false

@[expose] public section

namespace Ix.Address.B2M16

open Ix.Crypto.Blake2b512

/-- Leaf chunk size in bytes (16 KiB). -/
def chunkSize : Nat := 16384

/-- Byte length of an `E9 08` outboard header (`[0xE9, 0x08, 0x00, 0x06] || byte_len:u64_le`). -/
def outboardHeaderSize : Nat := 12

/-- Byte length of one `(left_cv[64], right_cv[64])` internal node pair. -/
def nodePairSize : Nat := 128

/-- Number of leaf chunks for a message of length `byteLen` (`>= 1`, even for empty input). -/
def chunkCount (byteLen : Nat) : Nat :=
  if byteLen = 0 then 1 else (byteLen + chunkSize - 1) / chunkSize

/-- Exact expected byte length of chunk `idx` within a message of length `byteLen`. -/
def chunkLen (byteLen idx : Nat) : Nat :=
  if byteLen = 0 then 0
  else
    let start := idx * chunkSize
    if start + chunkSize ≤ byteLen then chunkSize
    else if start < byteLen then byteLen - start
    else 0

def largestPow2LtAux (fuel p n : Nat) : Nat :=
  match fuel with
  | 0 => p
  | fuel + 1 =>
    if p * 2 < n then largestPow2LtAux fuel (p * 2) n else p

/-- Largest power of 2 strictly less than `n` (`n >= 2`), i.e. `2 ^ floor(log2(n - 1))`. -/
def leftSplit (n : Nat) : Nat :=
  if n ≤ 1 then 0 else largestPow2LtAux 64 1 n

/-- Exact expected byte length of the `E9 08` outboard for a message of length `byteLen`. -/
def expectedOutboardSize (byteLen : Nat) : Nat :=
  outboardHeaderSize + (chunkCount byteLen - 1) * nodePairSize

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
  let salt := leafSalt idx chunk.size.toUInt32 isRoot
  hashWithSaltPersonal salt DomainTag.ixB2mLeaf.personal chunk

/-- Hash one `B2M16` internal node (`left_cv[64] || right_cv[64]`, 1 compression). -/
def hashNode (left right : Digest64) (isRoot : Bool) : Digest64 :=
  let salt := nodeSalt isRoot
  hashPair64WithSaltPersonal salt DomainTag.ixB2mNode.personal left right

def hashSubtree (bytes : ByteArray) (startChunk count : Nat) (isRoot : Bool)
    (outboard : ByteArray) (fuel : Nat) : Digest64 × ByteArray :=
  match fuel with
  | 0 => (Digest64.zero, outboard)
  | fuel + 1 =>
    if count ≤ 1 then
      let start := startChunk * chunkSize
      let len := chunkLen bytes.size startChunk
      let chunk := bytes.extract start (start + len)
      (hashLeaf chunk startChunk.toUInt64 isRoot, outboard)
    else
      let split := leftSplit count
      -- Reserve slot for `(left_cv, right_cv)` in pre-order before recursing.
      let pairOffset := outboard.size
      let zeroPair := ByteArray.mk (Array.replicate nodePairSize 0)
      let ob0 := outboard ++ zeroPair
      let (leftCv, ob1) := hashSubtree bytes startChunk split false ob0 fuel
      let (rightCv, ob2) := hashSubtree bytes (startChunk + split) (count - split) false ob1 fuel
      let pairBytes := leftCv.toBytes ++ rightCv.toBytes
      let obFinal :=
        (ob2.extract 0 pairOffset) ++ pairBytes ++ (ob2.extract (pairOffset + nodePairSize) ob2.size)
      (hashNode leftCv rightCv isRoot, obFinal)

/-- Compute the `B2M16` root and pre-order `E9 08` outboard for `bytes`. -/
def hashAndOutboard (bytes : ByteArray) (ver : IxVersion := IxVersion.current) :
    Digest64 × ByteArray :=
  let n := chunkCount bytes.size
  let header := (TagRegistry.encodeHeader .b2m16Outboard ver) |> fun h =>
    pushWord64 h bytes.size.toUInt64
  hashSubtree bytes 0 n true header (n + 1)

/-- Compute only the 64-byte `B2M16` root digest of `bytes`. -/
def root (bytes : ByteArray) : Digest64 :=
  (hashAndOutboard bytes).1

/-- Structured fail-closed error for `B2M16` outboard & chunk verification. -/
inductive VerifyError where
  | headerError (err : TagRegistry.HeaderError)
  | wrongTag (actual : TagRegistry.ObjectTag)
  | outboardTruncated (needed actual : Nat)
  | outboardLengthMismatch (expected actual : Nat)
  | outboardTrailingBytes (consumed total : Nat)
  | dataLengthMismatch (expected actual : Nat)
  | chunkLengthMismatch (chunkIdx expected actual : Nat)
  | nodeHashMismatch (chunkStart count : Nat)
  | leafHashMismatch (chunkIdx : Nat)
  | byteLenOverflow (byteLen : Nat)
  deriving BEq, DecidableEq, Repr

/-- Parse and validate an `E9 08` outboard header (`[0xE9, 0x08, major, minor] || byte_len:u64_le`).
Rejects `0xFF.*` dev versions, non-`0x01` majors, wrong tags, and mismatched outboard sizes. -/
def parseOutboardHeader (outboard : ByteArray) (maxMinor? : Option UInt8 := none) :
    Except VerifyError (IxVersion × Nat) := do
  if outboard.size < outboardHeaderSize then
    throw (.outboardTruncated outboardHeaderSize outboard.size)
  match TagRegistry.peekHeader outboard (allowTestOnly := false) (maxMinor? := maxMinor?) with
  | .error e => throw (.headerError e)
  | .ok h =>
    if h.tag != .b2m16Outboard then
      throw (.wrongTag h.tag)
    let ver := h.version?.getD IxVersion.current
    let len := (word64 outboard 4).toNat
    let expected := expectedOutboardSize len
    if outboard.size != expected then
      throw (.outboardLengthMismatch expected outboard.size)
    return (ver, len)

def verifySubtreeAt (expectedRoot : Digest64) (outboard : ByteArray) (obIdx : Nat)
    (bytes : ByteArray) (byteLen startChunk count : Nat) (isRoot : Bool) (fuel : Nat) :
    Except VerifyError Nat :=
  match fuel with
  | 0 => .error (.nodeHashMismatch startChunk count)
  | fuel + 1 =>
    if count ≤ 1 then
      let start := startChunk * chunkSize
      let expectedLen := chunkLen byteLen startChunk
      if start + expectedLen > bytes.size then
        .error (.chunkLengthMismatch startChunk expectedLen (bytes.size - min start bytes.size))
      else
        let chunk := bytes.extract start (start + expectedLen)
        let actual := hashLeaf chunk startChunk.toUInt64 isRoot
        if actual == expectedRoot then .ok obIdx
        else .error (.leafHashMismatch startChunk)
    else
      match Digest64.ofBytesAt? outboard obIdx, Digest64.ofBytesAt? outboard (obIdx + 64) with
      | some leftCv, some rightCv =>
        let computed := hashNode leftCv rightCv isRoot
        if computed != expectedRoot then
          .error (.nodeHashMismatch startChunk count)
        else
          let split := leftSplit count
          match verifySubtreeAt leftCv outboard (obIdx + nodePairSize)
                  bytes byteLen startChunk split false fuel with
          | .error e => .error e
          | .ok nextOb =>
            verifySubtreeAt rightCv outboard nextOb
              bytes byteLen (startChunk + split) (count - split) false fuel
      | _, _ =>
        .error (.outboardTruncated (obIdx + nodePairSize) outboard.size)

/-- Verify `bytes` chunk-by-chunk against `expectedRoot` and an `E9 08` `outboard`. -/
def verifyWithOutboard (expectedRoot : Digest64) (outboard bytes : ByteArray)
    (maxMinor? : Option UInt8 := none) : Except VerifyError Unit := do
  let (_, declaredLen) ← parseOutboardHeader outboard maxMinor?
  if bytes.size != declaredLen then
    throw (.dataLengthMismatch declaredLen bytes.size)
  let n := chunkCount declaredLen
  let consumed ← verifySubtreeAt expectedRoot outboard outboardHeaderSize bytes declaredLen 0 n true (n + 1)
  if consumed != outboard.size then
    throw (.outboardTrailingBytes consumed outboard.size)

/-- Verify a single leaf chunk (`0 <= chunkIdx < chunkCount declaredLen`) against a
pre-verified expected chunk chaining value (for streaming ingestion). -/
def verifySingleChunk (expectedCv : Digest64) (declaredLen chunkIdx : Nat)
    (chunk : ByteArray) : Except VerifyError Unit := do
  let n := chunkCount declaredLen
  if chunkIdx ≥ n then
    throw (.chunkLengthMismatch chunkIdx 0 chunk.size)
  let expectedLen := chunkLen declaredLen chunkIdx
  if chunk.size != expectedLen then
    throw (.chunkLengthMismatch chunkIdx expectedLen chunk.size)
  let isRoot := n == 1
  if hashLeaf chunk chunkIdx.toUInt64 isRoot != expectedCv then
    throw (.leafHashMismatch chunkIdx)

/-! ## Pure Boundary Lemmas -/

theorem chunkSize_eq : chunkSize = 16384 := rfl

theorem chunkCount_boundaries :
    chunkCount 0 = 1 ∧
    chunkCount 1 = 1 ∧
    chunkCount 16383 = 1 ∧
    chunkCount 16384 = 1 ∧
    chunkCount 16385 = 2 ∧
    chunkCount 32768 = 2 ∧
    chunkCount 65536 = 4 ∧
    chunkCount 1048576 = 64 := by
  decide

theorem leftSplit_boundaries :
    leftSplit 2 = 1 ∧ leftSplit 3 = 2 ∧ leftSplit 4 = 2 ∧
    leftSplit 5 = 4 ∧ leftSplit 8 = 4 ∧ leftSplit 9 = 8 ∧
    leftSplit 64 = 32 := by
  decide

theorem leafSalt_size (idx : UInt64) (len : UInt32) (isRoot : Bool) :
    (leafSalt idx len isRoot).size = 16 := by
  simp [leafSalt, pushWord64, pushWord32, ByteArray.size_push, ByteArray.emptyWithCapacity, ByteArray.empty]

theorem nodeSalt_size (isRoot : Bool) :
    (nodeSalt isRoot).size = 16 := by
  simp [nodeSalt, pushWord64, pushWord32, ByteArray.size_push, ByteArray.emptyWithCapacity, ByteArray.empty]

theorem expectedOutboardSize_small :
    expectedOutboardSize 0 = 12 ∧
    expectedOutboardSize 1 = 12 ∧
    expectedOutboardSize 16384 = 12 ∧
    expectedOutboardSize 16385 = 140 ∧
    expectedOutboardSize 32768 = 140 ∧
    expectedOutboardSize 65536 = 396 ∧
    expectedOutboardSize 1048576 = 8076 := by
  decide

end Ix.Address.B2M16
